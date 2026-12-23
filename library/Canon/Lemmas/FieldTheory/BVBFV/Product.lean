/-
The algebra of formal functionals: product and exponential.
-/
import Canon.FieldTheory.BVBFV.FormalFunctional
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Products and exponentials of formal functionals

Writing `∂ₓ f` for the insertion derivative `l ↦ f (x :: l)` and `σₐ f` for the twist
`l ↦ (-1) ^ (a deg l) f l`, the product obeys `∂ₓ (f g) = ∂ₓ f · g + σ f · ∂ₓ g` for every pair
of functionals.  The laws of the graded algebra follow by induction on the list, and the
exponential of an even functional is the solution of `∂ₓ E = ∂ₓ f · E` with value one at zero.

## Main results

* `BVBFV.mul_cons`, `BVBFV.mul_assoc'`, `BVBFV.mul_comm_of_twist`, `BVBFV.one_mul'`.
* `BVBFV.exp_cons`, `BVBFV.eq_exp`, `BVBFV.exp_add`.
-/

universe u w u'

noncomputable section

namespace BVBFV

variable {W : GradedSpace.{u}} {R : Type w} [CommRing R]

/-! ### Signs -/

/-- Exchanging is symmetric. -/
theorem koszulSign_comm (a b : ℤ) : koszulSign R a b = koszulSign R b a := by
  rw [koszulSign, koszulSign, mul_comm a b]

/-- The sign is multiplicative in the second degree. -/
theorem koszulSign_add_right (a b c : ℤ) :
    koszulSign R a (b + c) = koszulSign R a b * koszulSign R a c := by
  simp only [koszulSign, mul_add, Int.negOnePow_add, Units.val_mul, Int.cast_mul]

/-- The sign is multiplicative in the first degree. -/
theorem koszulSign_add_left (a b c : ℤ) :
    koszulSign R (a + b) c = koszulSign R a c * koszulSign R b c := by
  simp only [koszulSign, add_mul, Int.negOnePow_add, Units.val_mul, Int.cast_mul]

/-- Degree zero gives no sign. -/
@[simp]
theorem koszulSign_zero_right (a : ℤ) : koszulSign R a 0 = 1 := by simp [koszulSign]

/-- Degree zero gives no sign. -/
@[simp]
theorem koszulSign_zero_left (a : ℤ) : koszulSign R 0 a = 1 := by simp [koszulSign]

/-- The square of the sign is one. -/
theorem koszulSign_mul_self (a b : ℤ) : koszulSign R a b * koszulSign R a b = 1 := by
  rw [koszulSign, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

/-- The sign is one in an even degree. -/
theorem koszulSign_of_even (a : ℤ) {b : ℤ} (h : Even b) : koszulSign R a b = 1 := by
  rw [koszulSign, Int.negOnePow_even _ (h.mul_left a)]
  simp

/-! ### Insertion and twist -/

/-- The insertion derivative `∂ₓ f : l ↦ f (x :: l)`. -/
def insertion (x : W.Point) (f : List W.Point → R) : List W.Point → R := fun l => f (x :: l)

/-- The twist `σₐ f : l ↦ (-1) ^ (a deg l) f l`. -/
def twist (a : ℤ) (f : List W.Point → R) : List W.Point → R := fun l =>
  koszulSign R a (W.listDegree l) * f l

/-- The twist of degree zero is the identity. -/
@[simp]
theorem twist_zero (f : List W.Point → R) : twist 0 f = f := by
  funext l; simp [twist]

/-- Twists add. -/
theorem twist_twist (a b : ℤ) (f : List W.Point → R) : twist a (twist b f) = twist (a + b) f := by
  funext l; simp [twist, koszulSign_add_left, mul_assoc]

/-- A twist is an involution. -/
theorem twist_self (a : ℤ) (f : List W.Point → R) : twist a (twist a f) = f := by
  funext l; simp [twist, ← mul_assoc, koszulSign_mul_self]

/-- The degree of a list with one more entry. -/
theorem listDegree_cons (x : W.Point) (l : List W.Point) :
    W.listDegree (x :: l) = W.degree x.1 + W.listDegree l := by simp [GradedSpace.listDegree]

omit [CommRing R] in
/-- A map of vectors that keeps degrees keeps the degrees of lists. -/
theorem listDegree_map {W' : GradedSpace.{u'}} (φ : W'.Point → W.Point)
    (hφ : ∀ x, W.degree (φ x).1 = W'.degree x.1) (l : List W'.Point) :
    W.listDegree (l.map φ) = W'.listDegree l := by
  simp [GradedSpace.listDegree, Function.comp_def, hφ]

/-- Insertion commutes with a twist up to sign. -/
theorem insertion_twist (x : W.Point) (a : ℤ) (f : List W.Point → R) :
    insertion x (twist a f) = koszulSign R a (W.degree x.1) • twist a (insertion x f) := by
  funext l
  simp [insertion, twist, listDegree_cons, koszulSign_add_right, mul_assoc]

/-- A functional of parity `m`, differentiated in a direction of degree `a`, has parity
`a + m`. -/
theorem twist_insertion_of_twist {f : List W.Point → R} {m : ℤ}
    (hf : ∀ b, twist b f = koszulSign R b m • f) (x : W.Point) (b : ℤ) :
    twist b (insertion x f) = koszulSign R b (W.degree x.1 + m) • insertion x f := by
  funext l
  have h := congrFun (hf b) (x :: l)
  simp only [twist, listDegree_cons, koszulSign_add_right, Pi.smul_apply, smul_eq_mul] at h
  simp only [twist, insertion, Pi.smul_apply, smul_eq_mul, koszulSign_add_right]
  calc koszulSign R b (W.listDegree l) * f (x :: l)
      = koszulSign R b (W.degree x.1) * (koszulSign R b (W.degree x.1) *
          koszulSign R b (W.listDegree l) * f (x :: l)) := by
        rw [← mul_assoc, ← mul_assoc, koszulSign_mul_self, one_mul]
    _ = _ := by rw [h, mul_assoc]

/-- A homogeneous functional has the parity of its degree. -/
theorem twist_of_hasDegree {f : List W.Point → R} {m : ℤ} (hf : HasDegree m f) (b : ℤ) :
    twist b f = koszulSign R b m • f := by
  funext l
  simp only [twist, Pi.smul_apply, smul_eq_mul]
  by_cases h : W.listDegree l = m
  · rw [h]
  · rw [hf l h, mul_zero, mul_zero]

/-! ### The product -/

/-- The parts of a division add up to the list, in length and in degree. -/
theorem length_and_degree_of_mem_splits {l : List W.Point}
    {s : List W.Point × List W.Point × R} (h : s ∈ splits R l) :
    s.1.length + s.2.1.length = l.length ∧
      W.listDegree s.1 + W.listDegree s.2.1 = W.listDegree l := by
  induction l generalizing s with
  | nil =>
    simp only [splits, List.mem_singleton] at h
    subst h
    simp [GradedSpace.listDegree]
  | cons x l ih =>
    simp only [splits, List.mem_flatMap] at h
    obtain ⟨t, ht, hs⟩ := h
    obtain ⟨h1, h2⟩ := ih ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;>
      exact ⟨by simp [← h1]; omega, by simp [listDegree_cons, ← h2]; ring⟩

/-- The product at zero. -/
@[simp]
theorem mul_nil (f g : List W.Point → R) : mul f g [] = f [] * g [] := by simp [mul, splits]

/-- A sum over pairs is the sum of the two sums. -/
theorem sum_map_flatMap_pair {α β : Type*} (L : List α) (f g : α → β) (F : β → R) :
    ((L.flatMap fun s => [f s, g s]).map F).sum =
      (L.map fun s => F (f s)).sum + (L.map fun s => F (g s)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      ih, List.map_nil, List.sum_nil, add_zero]
    ring

/-- **The Leibniz rule of insertion**, for all functionals. -/
theorem mul_cons (f g : List W.Point → R) (x : W.Point) (l : List W.Point) :
    mul f g (x :: l) =
      mul (insertion x f) g l + mul (twist (W.degree x.1) f) (insertion x g) l := by
  simp only [mul, splits, sum_map_flatMap_pair]
  refine congrArg₂ (· + ·) rfl (congrArg List.sum (List.map_congr_left fun s _ => ?_))
  simp only [twist, insertion]
  ring

/-- The product is additive in the first factor. -/
theorem add_mul' (f g h : List W.Point → R) : mul (f + g) h = mul f h + mul g h := by
  funext l
  simp only [mul, Pi.add_apply, ← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left fun s _ => by ring)

/-- The product is additive in the second factor. -/
theorem mul_add' (f g h : List W.Point → R) : mul f (g + h) = mul f g + mul f h := by
  funext l
  simp only [mul, Pi.add_apply, ← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left fun s _ => by ring)

/-- Scalars move out of the first factor. -/
theorem smul_mul' (c : R) (f g : List W.Point → R) : mul (c • f) g = c • mul f g := by
  funext l
  simp only [mul, Pi.smul_apply, smul_eq_mul, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun s _ => by ring)

/-- Scalars move out of the second factor. -/
theorem mul_smul' (c : R) (f g : List W.Point → R) : mul f (c • g) = c • mul f g := by
  funext l
  simp only [mul, Pi.smul_apply, smul_eq_mul, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun s _ => by ring)

/-- The product with zero on the left. -/
@[simp]
theorem zero_mul' (f : List W.Point → R) : mul 0 f = 0 := by
  funext l; simp [mul]

/-- The product with zero on the right. -/
@[simp]
theorem mul_zero' (f : List W.Point → R) : mul f 0 = 0 := by
  funext l; simp [mul]

/-- The twist is multiplicative. -/
theorem twist_mul (a : ℤ) (f g : List W.Point → R) :
    twist a (mul f g) = mul (twist a f) (twist a g) := by
  funext l
  simp only [twist, mul, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
  rw [← (length_and_degree_of_mem_splits hs).2, koszulSign_add_right]
  ring

/-- **The product is associative.** -/
theorem mul_assoc' (f g h : List W.Point → R) : mul (mul f g) h = mul f (mul g h) := by
  funext l
  induction l generalizing f g h with
  | nil => simp [mul_assoc]
  | cons x l ih =>
    have e : ∀ p q : List W.Point → R, insertion x (mul p q) =
        mul (insertion x p) q + mul (twist (W.degree x.1) p) (insertion x q) :=
      fun p q => funext fun m => mul_cons p q x m
    rw [mul_cons, mul_cons, e, e, add_mul', mul_add', twist_mul, Pi.add_apply, Pi.add_apply,
      ih, ih, ih, add_assoc]

/-- The constant one is a unit on the left. -/
theorem one_mul' (f : List W.Point → R) : mul one f = f := by
  funext l
  induction l generalizing f with
  | nil => simp [one]
  | cons x l ih =>
    have h1 : insertion x (one : List W.Point → R) = 0 := by funext m; simp [insertion, one]
    have h2 : twist (W.degree x.1) (one : List W.Point → R) = one := by
      funext m
      rcases m with _ | ⟨y, m⟩ <;> simp [twist, one, GradedSpace.listDegree]
    rw [mul_cons, h1, h2, zero_mul', ih]
    simp [insertion]

/-- **Graded commutativity**: a functional of parity `m` passes another at the cost of twisting
it by `m`. -/
theorem mul_comm_of_twist {f : List W.Point → R} {m : ℤ}
    (hf : ∀ b, twist b f = koszulSign R b m • f) (g : List W.Point → R) :
    mul f g = mul (twist m g) f := by
  funext l
  induction l generalizing f g m with
  | nil => simp [twist, GradedSpace.listDegree, mul_comm]
  | cons x l ih =>
    set a := W.degree x.1
    rw [mul_cons, mul_cons, insertion_twist, smul_mul', hf a, smul_mul', twist_twist,
      Pi.smul_apply, Pi.smul_apply, ih hf, ih (twist_insertion_of_twist hf x),
      koszulSign_comm m a, add_comm]

/-- The constant one is a unit on the right. -/
theorem mul_one' (f : List W.Point → R) : mul f one = f := by
  have hone : ∀ b, twist b (one : List W.Point → R) = koszulSign R b 0 • one := fun b => by
    funext m
    rcases m with _ | ⟨y, m⟩ <;> simp [twist, one, GradedSpace.listDegree]
  have h := mul_comm_of_twist hone f
  rw [one_mul', twist_zero] at h
  exact h.symm

/-- An even functional commutes with all. -/
theorem mul_comm_of_even {f : List W.Point → R} (hf : ∀ b, twist b f = f)
    (g : List W.Point → R) : mul f g = mul g f := by
  rw [mul_comm_of_twist (m := 0) (fun b => by rw [hf b, koszulSign_zero_right, one_smul]) g,
    twist_zero]

/-- The product of two even functionals is even. -/
theorem twist_mul_of_even {f g : List W.Point → R} (hf : ∀ b, twist b f = f)
    (hg : ∀ b, twist b g = g) (b : ℤ) : twist b (mul f g) = mul f g := by
  rw [twist_mul, hf, hg]

/-- A product depends on the second factor only through the lists no longer than the given one. -/
theorem mul_congr_right (f : List W.Point → R) {g g' : List W.Point → R} (l : List W.Point)
    (h : ∀ m, m.length ≤ l.length → g m = g' m) : mul f g l = mul f g' l := by
  refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
  have hlen := (length_and_degree_of_mem_splits hs).1
  rw [h s.2.1 (by omega)]

/-! ### The exponential -/

/-- A power of a functional without constant term vanishes on shorter lists. -/
theorem pow_apply_of_lt {f : List W.Point → R} (hf : f [] = 0) (m : ℕ) (l : List W.Point)
    (h : l.length < m) : pow f m l = 0 := by
  induction m generalizing l with
  | zero => omega
  | succ m ih =>
    show mul f (pow f m) l = 0
    refine List.sum_eq_zero fun r hr => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
    have hlen := (length_and_degree_of_mem_splits hs).1
    rcases s1 : s.1 with _ | ⟨y, t⟩
    · simp [hf]
    · have h1 : 1 ≤ s.1.length := by simp [s1]
      simp [ih s.2.1 (by omega)]

/-- Powers of an even functional are even. -/
theorem twist_pow {f : List W.Point → R} (hf : ∀ b, twist b f = f) (m : ℕ) (b : ℤ) :
    twist b (pow f m) = pow f m := by
  induction m with
  | zero =>
    funext l
    rcases l with _ | ⟨y, l⟩ <;> simp [twist, pow, one, GradedSpace.listDegree]
  | succ m ih => exact twist_mul b f _ |>.trans (by rw [hf, ih]; rfl)

/-- The derivative of a power of an even functional. -/
theorem insertion_pow {f : List W.Point → R} (hf : ∀ b, twist b f = f) (x : W.Point) (m : ℕ) :
    insertion x (pow f (m + 1)) = (m + 1 : R) • mul (insertion x f) (pow f m) := by
  induction m with
  | zero =>
    funext l
    show mul f one (x :: l) = _
    rw [mul_one']
    simp [insertion, pow, mul_one']
  | succ m ih =>
    have e : insertion x (pow f (m + 1 + 1)) = mul (insertion x f) (pow f (m + 1)) +
        mul (twist (W.degree x.1) f) (insertion x (pow f (m + 1))) :=
      funext fun l => mul_cons f _ x l
    rw [e, hf, ih, mul_smul', ← mul_assoc' f, mul_comm_of_even hf, mul_assoc' _ f]
    show mul (insertion x f) (pow f (m + 1)) +
      (m + 1 : R) • mul (insertion x f) (pow f (m + 1)) = _
    push_cast
    module

variable [Algebra ℝ R]

/-- The exponential at zero. -/
@[simp]
theorem exp_nil (f : List W.Point → R) : exp f [] = 1 := by simp [exp, pow, one]

/-- **The derivative of the exponential** of an even functional: `∂ₓ eᶠ = ∂ₓ f · eᶠ`. -/
theorem exp_cons {f : List W.Point → R} (hf : ∀ b, twist b f = f) (x : W.Point)
    (l : List W.Point) : exp f (x :: l) = mul (insertion x f) (exp f) l := by
  set f₀ : List W.Point → R := fun k => if k.length = 0 then 0 else f k
  have hf₀ : ∀ b, twist b f₀ = f₀ := fun b => by
    funext k
    rcases k with _ | ⟨y, k⟩
    · simp [twist, f₀]
    · simpa [twist, f₀] using congrFun (hf b) (y :: k)
  have hins : insertion x f₀ = insertion x f := by funext k; simp [insertion, f₀]
  have hext : mul (insertion x f) (exp f) l =
      mul (insertion x f)
        (fun k => ∑ m ∈ Finset.range (l.length + 1), ((m.factorial : ℝ)⁻¹) • pow f₀ m k) l := by
    refine mul_congr_right _ l fun k hk => ?_
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm => ?_
    rw [Finset.mem_range] at hm
    rw [pow_apply_of_lt (by simp) m k (by omega), smul_zero]
  have hzero : ((0 : ℕ).factorial : ℝ)⁻¹ • pow f₀ 0 (x :: l) = (0 : R) := by simp [pow, one]
  rw [hext, exp, List.length_cons, Finset.sum_range_succ', hzero, add_zero]
  have hlin : mul (insertion x f)
      (fun k => ∑ m ∈ Finset.range (l.length + 1), ((m.factorial : ℝ)⁻¹) • pow f₀ m k) l =
      ∑ m ∈ Finset.range (l.length + 1),
        ((m.factorial : ℝ)⁻¹) • mul (insertion x f) (pow f₀ m) l := by
    generalize Finset.range (l.length + 1) = T
    classical
    induction T using Finset.induction_on with
    | empty => simp [mul]
    | insert a T ha ih =>
      simp only [Finset.sum_insert ha]
      rw [← ih, show (fun k => (a.factorial : ℝ)⁻¹ • pow f₀ a k +
          ∑ m ∈ T, (m.factorial : ℝ)⁻¹ • pow f₀ m k) =
        algebraMap ℝ R (a.factorial : ℝ)⁻¹ • pow f₀ a +
          fun k => ∑ m ∈ T, (m.factorial : ℝ)⁻¹ • pow f₀ m k from
        funext fun k => by simp [Algebra.smul_def], mul_add', mul_smul', Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
  rw [hlin]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h := congrFun (insertion_pow hf₀ x m) l
  rw [hins] at h
  show ((m + 1).factorial : ℝ)⁻¹ • pow f₀ (m + 1) (x :: l) = _
  rw [show pow f₀ (m + 1) (x :: l) = (m + 1 : R) * mul (insertion x f) (pow f₀ m) l from h,
    show (m + 1 : R) = algebraMap ℝ R (m + 1 : ℝ) by simp, Nat.factorial_succ, Nat.cast_mul,
    mul_inv, ← Algebra.smul_def, smul_smul]
  congr 1
  field_simp
  push_cast
  rfl

/-- **Uniqueness of the exponential.** -/
theorem eq_exp {f : List W.Point → R} (hf : ∀ b, twist b f = f) {E : List W.Point → R}
    (h0 : E [] = 1) (hE : ∀ x l, E (x :: l) = mul (insertion x f) E l) : E = exp f := by
  funext l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ N ih =>
    subst hn
    rcases l with _ | ⟨x, l⟩
    · rw [h0, exp_nil]
    · rw [hE, exp_cons hf]
      exact mul_congr_right _ l fun m hm => ih m.length (by simp; omega) m rfl

/-- The exponential of an even functional is even. -/
theorem twist_exp {f : List W.Point → R} (hf : ∀ b, twist b f = f) (b : ℤ) :
    twist b (exp f) = exp f := by
  refine eq_exp hf (by simp [twist, GradedSpace.listDegree]) fun x l => ?_
  have hp := twist_insertion_of_twist (m := 0)
    (fun c => by rw [hf c, koszulSign_zero_right, one_smul]) x b
  rw [add_zero] at hp
  have hx : insertion x (exp f) = mul (insertion x f) (exp f) := funext fun m => exp_cons hf x m
  have e : insertion x (twist b (exp f)) = mul (insertion x f) (twist b (exp f)) := by
    rw [insertion_twist, hx, twist_mul, hp, smul_mul', smul_smul, koszulSign_mul_self, one_smul]
  exact congrFun e l

/-- **The exponential of a sum** of even functionals. -/
theorem exp_add {f g : List W.Point → R} (hf : ∀ b, twist b f = f) (hg : ∀ b, twist b g = g) :
    exp (f + g) = mul (exp f) (exp g) := by
  have hfg : ∀ b, twist b (f + g) = f + g := fun b => by
    funext l
    have h1 := congrFun (hf b) l
    have h2 := congrFun (hg b) l
    simp only [twist, Pi.add_apply] at h1 h2 ⊢
    rw [mul_add, h1, h2]
  refine (eq_exp hfg (by simp) fun x l => ?_).symm
  have h1 : insertion x (exp f) = mul (insertion x f) (exp f) := funext fun m => exp_cons hf x m
  have h2 : insertion x (exp g) = mul (insertion x g) (exp g) := funext fun m => exp_cons hg x m
  have h3 : insertion x (f + g) = insertion x f + insertion x g := rfl
  rw [mul_cons, h1, h2, h3, add_mul', Pi.add_apply, twist_exp hf, mul_assoc',
    ← mul_assoc' (exp f), mul_comm_of_even (twist_exp hf) (insertion x g), mul_assoc']

end BVBFV
