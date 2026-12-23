/-
Frames of monomials with non-negative exponents, and their Laurent quotients.
-/
import Canon.Lemmas.Cluster.TorusModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Field.Rat

/-!
# Frames of monomials with non-negative exponents and their Laurent quotients

Let `Λ` be a skew-symmetric integer matrix indexed by a finite type `E`, and `v` a unit of a
commutative ring `R`.  A *frame* in an `R`-algebra is a family `μ` of elements indexed by the
vectors of natural numbers with `μ 0 = 1` and `μ a * μ b = v ^ Λ(a, b) • μ (a + b)`: the
monomials in elements which commute up to powers of `v ^ 2`, normalised.  In a division ring,
a frame of non-zero elements extends to all integer vectors by the *Laurent quotients*
`v ^ Λ(β, β') • (μ β)⁻¹ * μ β'`, which depend on `β' - β` only and multiply by the same rule.

## Main results

* `Cluster.LaurentFrame.IsFrame.ext`: a frame is determined by its values on the basis vectors.
* `Cluster.LaurentFrame.IsFrame.laurent_eq_of_sub_eq`: the Laurent quotient depends on the
  difference of the two exponents only.
* `Cluster.LaurentFrame.IsFrame.laurent_mul_laurent`: the product of two Laurent quotients.
* `Cluster.LaurentFrame.exists_isFrame_of_injective`: a frame in a division ring whose values on
  the basis vectors lie in the image of an injective algebra map comes from a frame in the
  source.
* `Cluster.LaurentFrame.isFrame_e`, `Cluster.LaurentFrame.laurent_monomial`: the frame of the
  generators of the quantum torus of `Λ`, and its Laurent quotients in the skew field of
  fractions.
-/

namespace Cluster

namespace LaurentFrame

open Matrix

variable {E : Type*}

/-- The vector of integers of a vector of natural numbers. -/
def up (a : E → ℕ) : E → ℤ := fun e => (a e : ℤ)

/-- The entry of `up a` at `e` is the integer `a e`. -/
@[simp]
theorem up_apply (a : E → ℕ) (e : E) : up a e = a e :=
  rfl

/-- The vector of integers of the zero vector is zero. -/
@[simp]
theorem up_zero : up (0 : E → ℕ) = 0 := by
  funext e
  simp [up]

/-- The vector of integers of a sum is the sum of the vectors of integers. -/
@[simp]
theorem up_add (a b : E → ℕ) : up (a + b) = up a + up b := by
  funext e
  simp [up]

/-- The vector of integers of `n` times a basis vector is `n` times that basis vector. -/
theorem up_single [DecidableEq E] (e : E) (n : ℕ) : up (Pi.single e n) = Pi.single e (n : ℤ) := by
  funext i
  by_cases h : i = e
  · subst h
    simp [up]
  · simp [up, h]

/-- Induction on vectors of natural numbers over a finite type: from `0`, by adding basis
vectors. -/
theorem induction_on [Fintype E] [DecidableEq E] {P : (E → ℕ) → Prop} (h0 : P 0)
    (hs : ∀ a e, P a → P (a + Pi.single e 1)) (a : E → ℕ) : P a := by
  suffices h : ∀ (n : ℕ) (a : E → ℕ), ∑ e, a e = n → P a from h _ a rfl
  intro n
  induction n with
  | zero =>
    intro a ha
    have h : a = 0 := by
      funext e
      exact (Finset.sum_eq_zero_iff.1 ha) e (Finset.mem_univ e)
    rw [h]
    exact h0
  | succ n ih =>
    intro a ha
    have h1 : ∃ e, 0 < a e := by
      by_contra hcon
      have h2 : ∑ e, a e = 0 := Finset.sum_eq_zero fun e _ => by
        by_contra he
        exact hcon ⟨e, Nat.pos_of_ne_zero he⟩
      omega
    obtain ⟨e, he⟩ := h1
    have hdec : a = (a - Pi.single e 1) + Pi.single e 1 := by
      funext i
      by_cases hi : i = e
      · subst hi
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [hi]
    rw [hdec]
    refine hs _ e (ih _ ?_)
    have h3 : ∑ i, a i =
        ∑ i, (a - Pi.single e 1 : E → ℕ) i + ∑ i, (Pi.single e 1 : E → ℕ) i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => congrFun hdec i
    rw [Finset.sum_pi_single' e 1 Finset.univ, if_pos (Finset.mem_univ e)] at h3
    omega

variable [Fintype E]

/-- The form of a skew-symmetric matrix is skew-symmetric. -/
theorem form_skew {Λ : Matrix E E ℤ} (hΛ : ∀ i j, Λ i j = -Λ j i) (a b : E → ℤ) :
    TorusModel.form Λ a b = -TorusModel.form Λ b a := by
  simp only [TorusModel.form_apply, dotProduct, mulVec, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hΛ j i]
  ring

/-- The form of a skew-symmetric matrix vanishes on the diagonal. -/
theorem form_self {Λ : Matrix E E ℤ} (hΛ : ∀ i j, Λ i j = -Λ j i) (a : E → ℤ) :
    TorusModel.form Λ a a = 0 := by
  have h := form_skew hΛ a a
  omega

variable {R : Type*} [CommRing R]

/-- The family `μ`, indexed by the vectors of natural numbers, is a *frame* for the matrix `Λ`
and the unit `v`: `μ 0 = 1` and `μ a * μ b = v ^ Λ(a, b) • μ (a + b)`. -/
structure IsFrame {B : Type*} [Ring B] [Algebra R B] (v : Rˣ) (Λ : Matrix E E ℤ)
    (μ : (E → ℕ) → B) : Prop where
  /-- The monomial without factors is the unit. -/
  zero : μ 0 = 1
  /-- The rule of multiplication. -/
  mul : ∀ a b, μ a * μ b = (v ^ (TorusModel.form Λ (up a) (up b))) • μ (a + b)

namespace IsFrame

variable {B : Type*} [Ring B] [Algebra R B] {v : Rˣ} {Λ : Matrix E E ℤ} {μ μ' : (E → ℕ) → B}

/-- The monomial of a sum is a scalar multiple of the product of the monomials. -/
theorem add (h : IsFrame v Λ μ) (a b : E → ℕ) :
    μ (a + b) = (v ^ (-(TorusModel.form Λ (up a) (up b)))) • (μ a * μ b) := by
  rw [h.mul, smul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]

/-- The image of a frame under a homomorphism of algebras is a frame. -/
theorem map {C : Type*} [Ring C] [Algebra R C] (φ : B →ₐ[R] C) (h : IsFrame v Λ μ) :
    IsFrame v Λ fun a => φ (μ a) :=
  ⟨by rw [h.zero, map_one], fun a b => by
    rw [← map_mul, h.mul, Units.smul_def, map_smul, Units.smul_def]⟩

/-- A frame is determined by its values on the basis vectors. -/
theorem ext [DecidableEq E] (h : IsFrame v Λ μ) (h' : IsFrame v Λ μ')
    (h1 : ∀ e, μ (Pi.single e 1) = μ' (Pi.single e 1)) : μ = μ' := by
  funext a
  refine induction_on (P := fun a => μ a = μ' a) ?_ ?_ a
  · rw [h.zero, h'.zero]
  · intro a e ih
    rw [h.add, h'.add, ih, h1]

/-- For a skew-symmetric matrix the monomials of a frame commute up to a power of `v ^ 2`. -/
theorem comm (hΛ : ∀ i j, Λ i j = -Λ j i) (h : IsFrame v Λ μ) (a b : E → ℕ) :
    μ a * μ b = (v ^ (2 * TorusModel.form Λ (up a) (up b))) • (μ b * μ a) := by
  rw [h.mul, h.mul, smul_smul, ← zpow_add, add_comm b a, form_skew hΛ (up b) (up a)]
  congr 2
  ring

end IsFrame

variable {K : Type*} [DivisionRing K] [Algebra R K]

/-- In a division ring, the monomials of a frame are non-zero when those of the basis vectors
are. -/
theorem IsFrame.ne_zero [DecidableEq E] {v : Rˣ} {Λ : Matrix E E ℤ} {μ : (E → ℕ) → K}
    (h : IsFrame v Λ μ) (h1 : ∀ e, μ (Pi.single e 1) ≠ 0) (a : E → ℕ) : μ a ≠ 0 := by
  refine induction_on (P := fun a => μ a ≠ 0) ?_ ?_ a
  · rw [h.zero]
    exact one_ne_zero
  · intro a e ih
    rw [h.add]
    exact (smul_ne_zero_iff_ne _).2 (mul_ne_zero ih (h1 e))

/-- The *Laurent quotient* of a family `μ` at the exponents `β`, `β'`:
`v ^ Λ(β, β') • (μ β)⁻¹ * μ β'`. -/
def laurent (v : Rˣ) (Λ : Matrix E E ℤ) (μ : (E → ℕ) → K) (β β' : E → ℕ) : K :=
  (v ^ (TorusModel.form Λ (up β) (up β'))) • ((μ β)⁻¹ * μ β')

section Laurent

variable {v : Rˣ} {Λ : Matrix E E ℤ} {μ : (E → ℕ) → K} {β β' γ γ' : E → ℕ}

/-- The Laurent quotient is the solution `y` of `μ β * y = v ^ Λ(β, β') • μ β'`. -/
theorem eq_laurent_iff (hβ : μ β ≠ 0) (y : K) :
    y = laurent v Λ μ β β' ↔ μ β * y = (v ^ (TorusModel.form Λ (up β) (up β'))) • μ β' := by
  rw [laurent]
  constructor
  · rintro rfl
    rw [mul_smul_comm, mul_inv_cancel_left₀ hβ]
  · intro h
    rw [← inv_mul_cancel_left₀ hβ y, h, mul_smul_comm]

/-- The defining equation of the Laurent quotient. -/
theorem mul_laurent (hβ : μ β ≠ 0) :
    μ β * laurent v Λ μ β β' = (v ^ (TorusModel.form Λ (up β) (up β'))) • μ β' :=
  (eq_laurent_iff hβ _).1 rfl

/-- The Laurent quotient of non-zero monomials is not zero. -/
theorem laurent_ne_zero (hβ : μ β ≠ 0) (hβ' : μ β' ≠ 0) : laurent v Λ μ β β' ≠ 0 :=
  (smul_ne_zero_iff_ne _).2 (mul_ne_zero (inv_ne_zero hβ) hβ')

/-- The Laurent quotient with first exponent `0` is the monomial. -/
theorem IsFrame.laurent_zero_left (h : IsFrame v Λ μ) (β' : E → ℕ) :
    laurent v Λ μ 0 β' = μ β' := by
  rw [laurent, h.zero, inv_one, one_mul, up_zero, map_zero, AddMonoidHom.zero_apply, zpow_zero,
    one_smul]

/-- The Laurent quotient with second exponent `0` is the inverse of the monomial. -/
theorem IsFrame.laurent_zero_right (h : IsFrame v Λ μ) (β : E → ℕ) :
    laurent v Λ μ β 0 = (μ β)⁻¹ := by
  rw [laurent, h.zero, mul_one, up_zero, map_zero, zpow_zero, one_smul]

/-- Adding the same vector to both exponents does not change the Laurent quotient. -/
theorem IsFrame.laurent_add_right (hΛ : ∀ i j, Λ i j = -Λ j i) (h : IsFrame v Λ μ)
    (hne : ∀ a, μ a ≠ 0) (β β' γ : E → ℕ) :
    laurent v Λ μ (β + γ) (β' + γ) = laurent v Λ μ β β' := by
  symm
  rw [eq_laurent_iff (hne _), add_comm β γ, h.add γ β, smul_mul_assoc, mul_assoc,
    mul_laurent (hne β), mul_smul_comm, smul_smul, h.mul, smul_smul, add_comm γ β']
  congr 1
  rw [← zpow_add, ← zpow_add]
  congr 1
  simp only [up_add, map_add, AddMonoidHom.add_apply]
  linarith [form_skew hΛ (up γ) (up β), form_self hΛ (up γ)]

/-- The Laurent quotient depends only on the difference of its two exponents. -/
theorem IsFrame.laurent_eq_of_sub_eq (hΛ : ∀ i j, Λ i j = -Λ j i) (h : IsFrame v Λ μ)
    (hne : ∀ a, μ a ≠ 0) (hd : ∀ e, (β' e : ℤ) - β e = (γ' e : ℤ) - γ e) :
    laurent v Λ μ β β' = laurent v Λ μ γ γ' := by
  have h1 : β' + γ = γ' + β := by
    funext e
    have := hd e
    simp only [Pi.add_apply]
    omega
  rw [← h.laurent_add_right hΛ hne β β' γ, ← h.laurent_add_right hΛ hne γ γ' β, h1,
    add_comm β γ]

/-- The product of two Laurent quotients is a power of `v` times the Laurent quotient of the
sums of the exponents. -/
theorem IsFrame.laurent_mul_laurent (hΛ : ∀ i j, Λ i j = -Λ j i) (h : IsFrame v Λ μ)
    (hne : ∀ a, μ a ≠ 0) (β β' γ γ' : E → ℕ) :
    laurent v Λ μ β β' * laurent v Λ μ γ γ' =
      (v ^ (TorusModel.form Λ (up β' - up β) (up γ' - up γ))) •
        laurent v Λ μ (β + γ) (β' + γ') := by
  have key : (v ^ (-(TorusModel.form Λ (up β' - up β) (up γ' - up γ)))) •
      (laurent v Λ μ β β' * laurent v Λ μ γ γ') = laurent v Λ μ (β + γ) (β' + γ') := by
    rw [eq_laurent_iff (hne _), add_comm β γ, h.add γ β, mul_smul_comm, smul_mul_assoc,
      smul_smul, mul_assoc, ← mul_assoc (μ β), mul_laurent (hne β), smul_mul_assoc,
      mul_smul_comm, smul_smul, ← mul_assoc, h.comm hΛ γ β', smul_mul_assoc, smul_smul,
      mul_assoc (μ β'), mul_laurent (hne γ), mul_smul_comm, smul_smul, h.mul, smul_smul]
    congr 1
    simp only [← zpow_add]
    congr 1
    simp only [up_add, map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply]
    linarith [form_skew hΛ (up γ) (up β), form_skew hΛ (up γ) (up β')]
  rw [← key, smul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]

end Laurent

/-- A frame in a division ring whose values on the basis vectors are the images of a family `x`
under an injective homomorphism of algebras is the image of a frame in the source, with the
values `x` on the basis vectors. -/
theorem exists_isFrame_of_injective [DecidableEq E] {A : Type*} [Ring A] [Algebra R A]
    (φ : A →ₐ[R] K) (hφ : Function.Injective φ) {v : Rˣ} {Λ : Matrix E E ℤ}
    {μ : (E → ℕ) → K} (hμ : IsFrame v Λ μ) {x : E → A}
    (hx : ∀ e, μ (Pi.single e 1) = φ (x e)) :
    ∃ m : (E → ℕ) → A, IsFrame v Λ m ∧ (∀ e, m (Pi.single e 1) = x e) ∧ ∀ a, φ (m a) = μ a := by
  have hex : ∀ a, ∃ z : A, φ z = μ a := by
    intro a
    refine induction_on (P := fun a => ∃ z : A, φ z = μ a) ⟨1, ?_⟩ ?_ a
    · rw [map_one, hμ.zero]
    · rintro a e ⟨z, hz⟩
      refine ⟨(v ^ (-(TorusModel.form Λ (up a) (up (Pi.single e 1))))) • (z * x e), ?_⟩
      rw [hμ.add]
      simp only [Units.smul_def, map_smul, map_mul, hz, hx]
  choose m hm using hex
  refine ⟨m, ⟨hφ ?_, fun a b => hφ ?_⟩, fun e => hφ ?_, hm⟩
  · rw [hm, hμ.zero, map_one]
  · rw [map_mul, hm, hm, hμ.mul]
    simp only [Units.smul_def, map_smul, hm]
  · rw [hm, hx]

/-! ### The quantum torus of a matrix -/

section Model

open Skein

variable {k : Type*} [CommRing k] [IsDomain k] (v : kˣ) (Λ : Matrix E E ℤ)

omit [IsDomain k] in
/-- The generators of the quantum torus of `Λ` at the vectors of natural numbers form a
frame. -/
theorem isFrame_e :
    IsFrame v Λ fun a : E → ℕ => QuantumTorus.e v (TorusModel.form Λ) (up a) :=
  ⟨by rw [up_zero, QuantumTorus.e_zero], fun a b => by
    rw [QuantumTorus.e_mul_e, Units.smul_def, up_add]⟩

/-- The monomials of the vectors of natural numbers form a frame in the skew field of fractions
of the quantum torus of `Λ`. -/
theorem isFrame_monomial :
    IsFrame v Λ fun a : E → ℕ => TorusModel.monomial v Λ (up a) :=
  (isFrame_e v Λ).map (QuantumTorus.toFractionField v (TorusModel.form Λ))

/-- The monomials are not zero. -/
theorem monomial_ne_zero (a : E → ℤ) : TorusModel.monomial v Λ a ≠ 0 :=
  (TorusModel.linearIndependent_monomial v Λ).ne_zero a

/-- The monomials of different vectors are different. -/
theorem monomial_injective : Function.Injective (TorusModel.monomial v Λ) :=
  (TorusModel.linearIndependent_monomial v Λ).injective

/-- Two scalar multiples of a monomial are equal only if the scalars are. -/
theorem smul_monomial_injective (a : E → ℤ) :
    Function.Injective fun c : k => c • TorusModel.monomial v Λ a := by
  intro c c' h
  have h1 : (c - c') • TorusModel.monomial v Λ a = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact h
  have h2 := linearIndependent_iff.1 (TorusModel.linearIndependent_monomial v Λ)
    (Finsupp.single a (c - c')) (by rw [Finsupp.linearCombination_single]; exact h1)
  exact sub_eq_zero.1 (Finsupp.single_eq_zero.1 h2)

/-- A monomial is not a scalar multiple of the monomial of another vector. -/
theorem monomial_ne_smul_monomial {a b : E → ℤ} (hab : a ≠ b) (c : k) :
    TorusModel.monomial v Λ b ≠ c • TorusModel.monomial v Λ a := by
  intro h
  have h1 : Finsupp.linearCombination k (TorusModel.monomial v Λ)
      (Finsupp.single b 1 - Finsupp.single a c) = 0 := by
    rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
      sub_eq_zero]
    exact h
  have h2 := linearIndependent_iff.1 (TorusModel.linearIndependent_monomial v Λ) _ h1
  have h3 := DFunLike.congr_fun h2 b
  rw [Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab.symm,
    Finsupp.zero_apply, sub_zero] at h3
  exact one_ne_zero h3

/-- A power of `v` fixes a monomial only if it is `1`. -/
theorem zpow_smul_monomial_eq_iff (n : ℤ) (a : E → ℤ) :
    (v ^ n) • TorusModel.monomial v Λ a = TorusModel.monomial v Λ a ↔
      ((v ^ n : kˣ) : k) = 1 := by
  rw [Units.smul_def]
  constructor
  · intro h
    exact smul_monomial_injective v Λ a (h.trans (one_smul k _).symm)
  · intro h
    rw [h, one_smul]

variable {Λ}

/-- The quotient of two monomials, for a skew-symmetric matrix. -/
theorem inv_monomial_mul_monomial (hΛ : ∀ i j, Λ i j = -Λ j i) (a b : E → ℤ) :
    (TorusModel.monomial v Λ a)⁻¹ * TorusModel.monomial v Λ b =
      (v ^ (-(TorusModel.form Λ a b))) • TorusModel.monomial v Λ (b - a) := by
  have h1 := TorusModel.monomial_mul v Λ a (b - a)
  rw [add_sub_cancel] at h1
  have h2 : a ⬝ᵥ Λ *ᵥ (b - a) = TorusModel.form Λ a b := by
    have h3 : TorusModel.form Λ a (b - a) = TorusModel.form Λ a b - TorusModel.form Λ a a :=
      map_sub _ _ _
    rw [form_self hΛ, sub_zero] at h3
    exact h3
  rw [h2] at h1
  rw [inv_mul_eq_iff_eq_mul₀ (monomial_ne_zero v Λ a), mul_smul_comm, h1, smul_smul,
    ← zpow_add, neg_add_cancel, zpow_zero, one_smul]

/-- The Laurent quotients of the frame of monomials are the monomials of the differences of the
exponents. -/
theorem laurent_monomial (hΛ : ∀ i j, Λ i j = -Λ j i) (β β' : E → ℕ) :
    laurent v Λ (fun a : E → ℕ => TorusModel.monomial v Λ (up a)) β β' =
      TorusModel.monomial v Λ (up β' - up β) := by
  rw [laurent, inv_monomial_mul_monomial v hΛ, smul_smul, ← zpow_add, add_neg_cancel,
    zpow_zero, one_smul]

end Model

/-! ### A model over the rational numbers -/

/-- The unit `2` of the rational numbers. -/
def two : ℚˣ :=
  Units.mk0 2 (by norm_num)

/-- A power of `2` is `1` only for the exponent `0`. -/
theorem two_zpow_eq_one_iff (n : ℤ) : ((two ^ n : ℚˣ) : ℚ) = 1 ↔ n = 0 := by
  rw [Units.val_zpow_eq_zpow_val]
  constructor
  · intro h
    have h1 : (2 : ℚ) ^ n = (2 : ℚ) ^ (0 : ℤ) := by
      rw [zpow_zero]
      exact h
    exact zpow_right_injective₀ (by norm_num) (by norm_num) h1
  · rintro rfl
    rw [zpow_zero]

/-- The standard skew-symmetric matrix of size two. -/
def J : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1; -1, 0]

/-- The matrix `J` is skew-symmetric. -/
theorem J_skew (i j : Fin 2) : J i j = -J j i := by
  fin_cases i <;> fin_cases j <;> simp [J]

/-- The form of the matrix `J`. -/
theorem form_J (a b : Fin 2 → ℤ) : TorusModel.form J a b = a 0 * b 1 - a 1 * b 0 := by
  simp [TorusModel.form_apply, dotProduct, mulVec, Fin.sum_univ_two, J]
  ring

end LaurentFrame

end Cluster
