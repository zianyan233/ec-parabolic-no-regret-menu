import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Support comparison and rigidity of a parabolic extension. -/
namespace MenuArc
noncomputable section

/-- Mesh proof: the one-step loss is charged to a slope increment. -/
theorem comparison {F G f g : ℝ → ℝ}
    (hf : ∀ a b, F a + (b-a)*f a ≤ F b)
    (hg : ∀ a b, G a + (b-a)*g a ≤ G b)
    (h : ∀ a, f a ≤ g a) {a b : ℝ} (hab : a ≤ b) :
    F b - G b ≤ F a - G a := by
  by_contra! bad
  let D := F b - G b - (F a - G a)
  have hd : 0 < D := sub_pos.mpr bad
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 ((b-a)*(f b-f a)/D))
  have hn0 := (max_lt_iff.mp hn).1
  have hl := (div_lt_iff₀ hd).mp (max_lt_iff.mp hn).2
  let d := (b-a)/(n : ℝ)
  have hd0 : 0 ≤ d := div_nonneg (sub_nonneg.mpr hab) hn0.le
  have walk (i : ℕ) : F (a+i*d) - G (a+i*d) ≤
      F a - G a + d*(f (a+i*d) - f a) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      let x := a + i*d
      have h₁ := hf (x+d) x
      have h₂ := hg x (x+d)
      have h₃ := mul_le_mul_of_nonneg_left (h x) hd0
      dsimp [x] at h₁ h₂ h₃
      linarith only [h₁, h₂, h₃, ih]
  have he : a + n*d = b := by
    unfold d
    rw [mul_div_cancel₀ _ hn0.ne']
    ring
  have w := walk n
  rw [he] at w
  have ww : D ≤ d*(f b-f a) := by unfold D; linarith
  unfold d at ww
  rw [div_mul_eq_mul_div] at ww
  linarith only [(le_div_iff₀ hn0).mp ww, hl]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
abbrev Score (E : Type*) [AddCommGroup E] [Module ℝ E] := E →ₗ[ℝ] ℝ

def Win (S : Set E) (w : Score E) (x : E) :=
  x ∈ S ∧ ∀ z ∈ S, w z ≤ w x

/-- Even arbitrary selections suffice if ordered; optimistic tie breaking
provides such selections under weak Pareto improvement. -/
def Ordered (M K : Set E) (u : Score E) :=
  ∀ w : Score E, ∃ x y, Win M w x ∧ Win K w y ∧ u x ≤ u y

variable {M K C : Set E} {u v : Score E} {p : ℝ → E}

/-- A bound on the gap at the left transfers to the right. -/
theorem transfer (ord : Ordered M K u) (w : Score E) {a b e : ℝ}
    (ab : a ≤ b) (left : ∃ y ∈ K, ∀ x ∈ M, w x + a*u x ≤ w y + a*u y + e)
    (right : ∃ x ∈ M, ∀ y ∈ K, w y + b*u y + e < w x + b*u x) : False := by
  choose X Y hX hY h using fun t : ℝ => ord (w + t • u)
  let F (t : ℝ) := w (X t) + t*u (X t)
  let G (t : ℝ) := w (Y t) + t*u (Y t)
  have mx (t : ℝ) (z) (hz : z ∈ M) : w z + t*u z ≤ F t :=
    (hX t).2 z hz
  have my (t : ℝ) (z) (hz : z ∈ K) : w z + t*u z ≤ G t :=
    (hY t).2 z hz
  have hf (i j : ℝ) : F i + (j-i)*u (X i) ≤ F j := by
    have l := mx j _ (hX i).1
    unfold F at *
    linarith
  have hg (i j : ℝ) : G i + (j-i)*u (Y i) ≤ G j := by
    have l := my j _ (hY i).1
    unfold G at *
    linarith
  have mono := comparison (f := fun i => u (X i)) (g := fun i => u (Y i)) hf hg h ab
  obtain ⟨y, hy, ly⟩ := left
  obtain ⟨x, hx, rx⟩ := right
  have l := ly _ (hX a).1
  have r := rx _ (hY b).1
  have s := my a _ hy
  have t := mx b _ hx
  unfold F G at mono
  unfold G at s
  unfold F at t
  linarith only [mono,l,r,s,t]


/-- Separation from M and a common eventual upper support imply containment. -/
theorem containment (ord : Ordered M K u)
    (sep : ∀ y ∈ K, y ∉ M → ∃ w : Score E, ∀ x ∈ M, w x < w y)
    (cap : ∀ w : Score E, ∃ b : ℝ, 0 ≤ b ∧ ∃ z ∈ M,
      ∀ y ∈ K, w y + b*u y ≤ w z + b*u z) : K ⊆ M := by
  intro y hy
  by_contra no
  obtain ⟨w,hw⟩ := sep y hy no
  obtain ⟨x,_,hx,_,_⟩ := ord w
  obtain ⟨b,hb,z,hz,high⟩ := cap w
  apply transfer ord w (e := w x - w y) hb
  · refine ⟨y,hy,fun t ht => ?_⟩
    linarith [hx.2 t ht]
  · refine ⟨z,hz,fun t ht => ?_⟩
    linarith [high t ht, hw x hx.1]

def Body (C : Set E) (p : ℝ → E) :=
  convexHull ℝ (C ∪ p '' Set.Icc 0 (1/5))

structure Shape (C : Set E) (p : ℝ → E) (u v : Score E) : Prop where
  core : ∀ x ∈ C, 0 ≤ u x ∧ v x ≤ 0
  height : ∀ t, u (p t) = t^2
  width : ∀ t, v (p t) = t

theorem contactHull (w : Score E) (z : E) {b : ℝ} (hz : w z = b)
    {S : Set E} (h : ∀ x ∈ S, w x < b ∨ x = z) :
    ∀ x ∈ convexHull ℝ S, w x < b ∨ x = z := by
  have hc : Convex ℝ {x | w x < b ∨ x = z} := by
    intro x hx y hy a d ha hd had
    change w x < b ∨ x = z at hx
    change w y < b ∨ y = z at hy
    change w (a • x + d • y) < b ∨ a • x + d • y = z
    rcases ha.eq_or_lt with rfl | ha'
    · simpa [show d = 1 by linarith] using hy
    rcases hd.eq_or_lt with rfl | hd'
    · simpa [show a = 1 by linarith] using hx
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    rcases hx with hx | rfl <;> rcases hy with hy | rfl
    · left; nlinarith [mul_lt_mul_of_pos_left hx ha', mul_lt_mul_of_pos_left hy hd',
          congrArg (fun r : ℝ => r*b) had]
    · left; rw [hz]; nlinarith [mul_lt_mul_of_pos_left hx ha', congrArg (fun r : ℝ => r*b) had]
    · left; rw [hz]; nlinarith [mul_lt_mul_of_pos_left hy hd', congrArg (fun r : ℝ => r*b) had]
    · right; rw [← add_smul,had,one_smul]
  exact fun _ hx => convexHull_min (fun _ => h _) hc hx

theorem exposed (sh : Shape C p u v) {s : ℝ} (hs : 0 < s) :
    ∀ x ∈ Body C p, 2*s*v x - u x < s^2 ∨ x = p s := by
  let w := (2*s) • v - u
  have ew (x) : w x = 2*s*v x - u x := rfl
  have eq : w (p s) = s^2 := by rw [ew,sh.width,sh.height]; ring
  have h : ∀ x ∈ C ∪ p '' Set.Icc 0 (1/5), w x < s^2 ∨ x = p s := by
    rintro x (hx|⟨t,_,rfl⟩)
    · left
      obtain ⟨a,b⟩ := sh.core x hx
      rw [ew]
      nlinarith
    · by_cases e : t = s
      · exact Or.inr (congrArg p e)
      left
      rw [ew, sh.width, sh.height]
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr e)]
  exact contactHull w _ eq h

theorem far (sh : Shape C p u v) {s n : ℝ} (hs : 0 < s) (hn : 0 < n) :
    ∀ x ∈ Body C p, 2*s*v x - n*u x ≤ s^2/n := by
  let w := (2*s) • v - n • u
  have hc : Convex ℝ {x | w x ≤ s^2/n} := convex_halfSpace_le w.isLinear _
  have h : C ∪ p '' Set.Icc 0 (1/5) ⊆ {x | w x ≤ s^2/n} := by
    intro x hx
    change 2*s*v x - n*u x ≤ s^2/n
    rcases hx with hx|⟨t,_,rfl⟩
    · obtain ⟨a,b⟩ := sh.core x hx
      exact le_trans (by nlinarith : 2*s*v x - n*u x ≤ 0) (div_nonneg (sq_nonneg _) hn.le)
    · rw [sh.width,sh.height,le_div_iff₀ hn]
      nlinarith [sq_nonneg (s-n*t)]
  exact fun _ hx => convexHull_min h hc hx

/-- A competitor cannot discard a single positive point of the arc. -/
theorem forced (sh : Shape C p u v) (ord : Ordered (Body C p) K u)
    (sub : K ⊆ Body C p) (base : ∃ z ∈ K, u z = 0 ∧ v z = 0)
    {s : ℝ} (hs : 0 < s) (hb : s ≤ 1/5) : p s ∈ K := by
  let w := (2*s) • v
  obtain ⟨_,y,_,hy,_⟩ := ord (w-u)
  rcases exposed sh hs y (sub hy.1) with small | eq
  · exfalso
    let D := s^2 - (2*s*v y - u y)
    have hd : 0 < D := sub_pos.mpr small
    obtain ⟨n,hn⟩ := exists_gt (max 1 (s^2/D))
    have hn1 := (max_lt_iff.mp hn).1
    have hn0 : 0 < n := by linarith
    have hd' : s^2/n < D := by
      rw [div_lt_iff₀ hn0]
      linarith [(div_lt_iff₀ hd).mp (max_lt_iff.mp hn).2]
    apply transfer ord w (a := -n) (b := -1) (e := s^2/n) (by linarith)
    · obtain ⟨z,hz,hu,hv⟩ := base
      refine ⟨z,hz,fun x hx => ?_⟩
      change 2*s*v x + -n*u x ≤ 2*s*v z + -n*u z + s^2/n
      rw [hu,hv]
      linarith [far sh hs hn0 x hx]
    · refine ⟨p s,subset_convexHull ℝ _ (Or.inr ⟨s,⟨hs.le,hb⟩,rfl⟩),fun x hx => ?_⟩
      have win : 2*s*v x - u x ≤ 2*s*v y - u y := hy.2 x hx
      change 2*s*v x + -1*u x + s^2/n < 2*s*v (p s) + -1*u (p s)
      rw [sh.width,sh.height]
      unfold D at hd'
      linarith
  · exact eq ▸ hy.1

theorem rigidity (sh : Shape C p u v) (ord : Ordered (Body C p) K u)
    (sep : ∀ y ∈ K, y ∉ Body C p → ∃ w : Score E, ∀ x ∈ Body C p, w x < w y)
    (cap : ∀ w : Score E, ∃ b : ℝ, 0 ≤ b ∧ ∃ z ∈ Body C p,
      ∀ y ∈ K, w y + b*u y ≤ w z + b*u z)
    (response : K ⊆ Body C p → C ⊆ K)
    (origin : ∃ z ∈ C, u z = 0 ∧ v z = 0)
    (closedEnd : (∀ s : ℝ, 0 < s → s ≤ 1/5 → p s ∈ K) → p 0 ∈ K)
    (cv : Convex ℝ K) : K = Body C p := by
  have sub := containment ord sep cap
  have core := response sub
  obtain ⟨z,hz,ez⟩ := origin
  have arc : ∀ s : ℝ, 0 < s → s ≤ 1/5 → p s ∈ K :=
    fun _ => forced sh ord sub ⟨z,core hz,ez⟩
  apply Set.Subset.antisymm sub
  apply convexHull_min _ cv
  rintro x (hx|⟨t,⟨a,b⟩,rfl⟩)
  · exact core hx
  · rcases a.eq_or_lt with rfl|lt
    · exact closedEnd arc
    · exact arc t lt b

namespace Example
inductive Cell | a | b | c | d | e | f | g | h | i deriving DecidableEq
open Cell
instance : Fintype Cell := ⟨{a,b,c,d,e,f,g,h,i}, by intro j; cases j <;> simp⟩
abbrev Law := Cell → ℝ
def coord (j : Cell) : Score Law := LinearMap.proj j

def A (x y z : ℝ) := x - y + z/2
def B (x y z : ℝ) := -x/2 + y/2 + z/2
def D (x y z : ℝ) := -x - y + 3*z/4

def prob (q : Law) : Prop := (∀ j, 0 ≤ q j) ∧
    q a + q b + q c + q d + q e + q f + q g + q h + q i = 1

def beats (r x y z : ℝ) : Prop :=
  A x y z ≤ r ∧ B x y z ≤ r ∧ D x y z ≤ r

def U : Score Law :=
  (4/3 : ℝ) • (coord a - coord d + (1/2 : ℝ) • coord g -
    (1/2 : ℝ) • coord b + (1/2 : ℝ) • coord e + (1/2 : ℝ) • coord h -
    coord c - coord f + (3/4 : ℝ) • coord i)

def V : Score Law := (2/3 : ℝ) • coord c - (1/6 : ℝ) • coord i
theorem uEval (q : Law) : U q = (4/3) *
    (A (q a) (q d) (q g) + B (q b) (q e) (q h) + D (q c) (q f) (q i)) := by
  simp only [U,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,smul_eq_mul,
    coord,LinearMap.proj_apply,A,B,D]
  ring
theorem vEval (q : Law) : V q = 2/3*q c - 1/6*q i := rfl

def NS : Set Law := {q | prob q ∧
    beats (A (q a) (q d) (q g)) (q a) (q d) (q g) ∧
    beats (B (q b) (q e) (q h)) (q b) (q e) (q h) ∧
    beats (D (q c) (q f) (q i)) (q c) (q f) (q i)}

def NR (q : Law) : Prop := prob q ∧
    beats (3/4 * U q) (q a + q b + q c) (q d + q e + q f) (q g + q h + q i)

def arc (t : ℝ) : Law
  | a => (1-3*t)/2
  | c => 3*t/2
  | e => (4*t+t^2)/2
  | f => (1-4*t-t^2)/2
  | _ => 0

theorem arcU (t : ℝ) : U (arc t) = t^2 := by
  rw [uEval]; simp only [A,B,D,arc]; ring

theorem arcV (t : ℝ) : V (arc t) = t := by
  rw [vEval]; simp only [arc]; ring

theorem feasible {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1/5)) : NR (arc t) := by
  obtain ⟨h0,h1⟩ := ht
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j
    cases j <;> simp only [arc] <;> nlinarith
  · simp only [arc]; ring
  · rw [arcU]
    simp only [beats,A,B,D,arc]
    constructor
    · nlinarith
    constructor <;> nlinarith

theorem extra : arc 0 ∉ NS := by
  intro h0
  have h1 := h0.2.2.2.2.1
  norm_num [B,D,arc] at h1

theorem coreBound (q) (hq : q ∈ NS) : 0 ≤ U q ∧ V q ≤ 0 := by
  obtain ⟨⟨nn,_⟩,⟨a1,a2,_⟩,⟨b1,b2,_⟩,⟨c1,c2,_⟩⟩ := hq
  rw [uEval,vEval]
  unfold A B D at *
  constructor
  · linarith only [a2,b1,c1,c2,nn g,nn h,nn i]
  · linarith only [c1,c2,nn f]

theorem exampleShape : Shape NS arc U V := ⟨coreBound,arcU,arcV⟩

def anchor : Law
  | a | d => 1/2
  | _ => 0
theorem origin : ∃ z ∈ NS, U z = 0 ∧ V z = 0 := by
  refine ⟨anchor,?_,?_,?_⟩
  · refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
    · intro j; cases j <;> norm_num [anchor]
    all_goals norm_num [beats,A,B,D,anchor]
  · rw [uEval]; norm_num [anchor,A,B,D]
  · rw [vEval]; norm_num [anchor]

abbrev Menu := Body NS arc
theorem lowest_extra : ∃ z ∈ Menu, z ∉ NS ∧ ∀ x ∈ Menu, U z ≤ U x := by
  refine ⟨arc 0, subset_convexHull ℝ _ (Or.inr ⟨0,by constructor <;> norm_num,rfl⟩), extra, ?_⟩
  rw [arcU,zero_pow (by decide : 2 ≠ 0)]
  have cv : Convex ℝ {q | 0 ≤ U q} := convex_halfSpace_ge U.isLinear _
  have sub : NS ∪ arc '' Set.Icc 0 (1/5) ⊆ {q | 0 ≤ U q} := by
    rintro q (hq|⟨t,_,rfl⟩)
    · exact (coreBound q hq).1
    · change 0 ≤ U (arc t)
      rw [arcU]; exact sq_nonneg _
  exact fun _ hx => convexHull_min sub cv hx
end Example
namespace Example

theorem coreNR {q : Law} (hq : q ∈ NS) : NR q := by
  obtain ⟨pr,⟨aa,ab,ac⟩,⟨ba,bb,bc⟩,⟨ca,cb,cc⟩⟩ := hq
  refine ⟨pr,?_⟩
  rw [uEval]
  unfold beats A B D
  simp only [A,B,D] at aa ab ac ba bb bc ca cb cc
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem convexNR : Convex ℝ {q | NR q} := by
  intro x hx y hy r s hr hs hrs
  obtain ⟨⟨xn,xt⟩,xa,xb,xc⟩ := hx
  obtain ⟨⟨yn,yt⟩,ya,yb,yc⟩ := hy
  refine ⟨⟨fun j => add_nonneg (mul_nonneg hr (xn j)) (mul_nonneg hs (yn j)),?_⟩,?_,?_,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [congrArg (fun z => r*z) xt,congrArg (fun z => s*z) yt,hrs]
  all_goals
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,A,B,D] at *
  · linarith only [mul_le_mul_of_nonneg_left xa hr,mul_le_mul_of_nonneg_left ya hs]
  · linarith only [mul_le_mul_of_nonneg_left xb hr,mul_le_mul_of_nonneg_left yb hs]
  · linarith only [mul_le_mul_of_nonneg_left xc hr,mul_le_mul_of_nonneg_left yc hs]

theorem menuNR : ∀ q ∈ Menu, NR q := by
  have sub : NS ∪ arc '' Set.Icc 0 (1/5) ⊆ {q | NR q} := by
    rintro q (hq|⟨t,ht,rfl⟩)
    · exact coreNR hq
    · exact feasible ht
  exact fun _ hx => convexHull_min sub convexNR hx

theorem endClosed {T : Set Law} (cl : IsClosed T)
    (pos : ∀ s : ℝ, 0 < s → s ≤ 1/5 → arc s ∈ T) : arc 0 ∈ T := by
  have ct : Continuous arc := by
    apply continuous_pi
    intro j
    cases j <;> simp only [arc] <;> fun_prop
  have h : Set.Ioc (0 : ℝ) (1/5) ⊆ arc ⁻¹' T := fun t ht => pos t ht.1 ht.2
  have q := closure_minimal h (cl.preimage ct)
  rw [closure_Ioc (by norm_num : (0 : ℝ) ≠ 1/5)] at q
  exact q (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1/5) by constructor <;> norm_num)

open Cell
def atom (j : Cell) : Law := fun k => if j = k then 1 else 0

theorem topCell : atom a ∈ Menu := by
  apply subset_convexHull
  left
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro j; cases j <;> norm_num [atom]
  all_goals norm_num [atom,beats,A,B,D]

theorem topStrict (j : Cell) (ne : j ≠ a) : U (atom j) < U (atom a) := by
  rw [uEval,uEval]
  cases j <;> norm_num [A,B,D,atom] at *

theorem capAll (w : Score Law) : ∃ r : ℝ, 0 ≤ r ∧ ∃ z ∈ Menu,
    ∀ q : Law, prob q → w q + r*U q ≤ w z + r*U z := by
  obtain ⟨m,hm⟩ := Finite.bddAbove_range (fun j : Cell =>
    (w (atom j)-w (atom a))/(U (atom a)-U (atom j)))
  let r := max m 0
  refine ⟨r,le_max_right _ _,atom a,topCell,?_⟩
  let W := w + r • U
  have point (j : Cell) : W (atom j) ≤ W (atom a) := by
    by_cases ne : j = a
    · rw [ne]
    have l : (w (atom j)-w (atom a))/(U (atom a)-U (atom j)) ≤ r :=
      (hm (Set.mem_range_self j)).trans (le_max_left _ _)
    have hle := (div_le_iff₀ (sub_pos.mpr (topStrict j ne))).mp l
    change w (atom j) + r*U (atom j) ≤ w (atom a) + r*U (atom a)
    linarith
  intro q hq
  change W q ≤ W (atom a)
  have total : ∑ j, q j = 1 := by
    change ∑ j ∈ ({a,b,c,d,e,f,g,h,i} : Finset Cell), q j = 1
    simp [Finset.sum_insert]
    linarith [hq.2]
  have decomp : ∑ j, q j • atom j = q := by
    funext k
    simp [Finset.sum_apply,atom]
  calc
    W q = W (∑ j, q j • atom j) := congrArg W decomp.symm
    _ = ∑ j, q j * W (atom j) := by simp only [map_sum,map_smul,smul_eq_mul]
    _ ≤ ∑ j, q j * W (atom a) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (point j) (hq.1 j)
    _ = W (atom a) := by rw [← Finset.sum_mul,total,one_mul]

/-- The remaining geometric inputs are closedness of the constructed body,
and the response-to-core implication. -/
theorem noImprovement {T : Set Law} (ord : Ordered Menu T U)
    (hm : IsClosed Menu) (ht : IsClosed T) (cv : Convex ℝ T)
    (pr : ∀ q ∈ T, prob q)
    (resp : (∀ q ∈ T, NR q) → NS ⊆ T) : T = Menu := by
  apply rigidity exampleShape ord _ _ _ origin (endClosed ht) cv
  · intro y _ no
    have cm : Convex ℝ Menu := convex_convexHull _ _
    obtain ⟨w,r,hw,hy⟩ := geometric_hahn_banach_closed_point cm hm no
    exact ⟨w.toLinearMap,fun x hx => (hw x hx).trans hy⟩
  · intro w
    obtain ⟨r,hr,z,hz,bound⟩ := capAll w
    exact ⟨r,hr,z,hz,fun q hq => bound q (pr q hq)⟩
  · exact fun sub => resp (fun q hq => menuNR q (sub hq))

end Example
end
end MenuArc

open MenuArc MenuArc.Example
#print axioms comparison
#print axioms transfer
#print axioms containment
#print axioms exposed
#print axioms far
#print axioms forced
#print axioms rigidity
#print axioms exampleShape
#print axioms menuNR
#print axioms lowest_extra
#print axioms capAll
#print axioms noImprovement
