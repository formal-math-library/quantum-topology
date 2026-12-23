import Canon.Algebra.TwistedBialgebra
import Canon.Lemmas.Algebra.TwistedBialgebra
import Canon.Lemmas.Algebra.DualNumberGrading
import Canon.Lemmas.Algebra.NonUnitalComul
import Canon.QuantumGroup.LusztigAlgebra.Sanity
import Canon.QuantumGroup.LusztigComul.Sanity
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Canon.Lemmas.Algebra.TwistedBialgebraDual

/-!
# Tests for twisted bialgebras

* The twisted multiplication: its rule on homogeneous tensors, associativity, the unit `1 ⊗ 1`,
  the untwisted cases `q = 1` and `b = 0` (the multiplication of the tensor product of algebras),
  and values in the tensor square of the Laurent polynomials over `ℚ` with `q = 2`.
* The example of the sources: for every Cartan datum, Lusztig's algebra `f` over `ℚ(q)`, graded
  by its weight spaces, with his map `r` is a twisted bialgebra for the variable `q` and the
  pairing of `ℕ[I]`; the laws give back `r (θ_i θ_j)`; in type `A₂` it is one for a unit `q'`
  exactly when `q' = q`, so neither for `q' = 1` nor for Lusztig's `v = q⁻¹`.
* Twisted bialgebras: the dual numbers `R[ε]` (the exterior algebra on one generator) with
  `Δ ε = ε ⊗ 1 + 1 ⊗ ε` form a twisted bialgebra exactly when `q ^ (-b 1 1) = -1`; graded
  bialgebras in the sense of Mathlib are the case `q = 1`; the comultiplication of a product of
  two primitive elements; uniqueness of the counit; non-examples: a comultiplication without
  counit, one that is not coassociative (`X ↦ X ⊗ 1 + 1 ⊗ X + X ^ 2 ⊗ X` on `ℚ[X]`), one that
  does not respect the grading (`ε ↦ ε ⊗ 1 + 1 ⊗ ε + ε ⊗ ε` on `ℤ[ε]`), and one whose counit does
  not vanish in nonzero degrees (`Δ e = e ⊗ e` for `e` of degree `e = e + e`).
-/

namespace TwistedBialgebra

namespace Sanity

open scoped TensorProduct DualNumber

section General

variable {R : Type*} [CommRing R] (q : Rˣ) {Γ : Type*} [DecidableEq Γ] [AddCommMonoid Γ]
  (b : Γ →+ Γ →+ ℤ)
variable {B : Type*} [Ring B] [Algebra R B] (ℬ : Γ → Submodule R B) [GradedAlgebra ℬ]

/-- Property. The rule of the sources: for `x₂` of degree `μ` and `x₁'` of degree `ν`,
`(x₁ ⊗ x₂) (x₁' ⊗ x₂') = q ^ (-(μ · ν)) (x₁ x₁') ⊗ (x₂ x₂')`. -/
theorem mul_homogeneous {μ ν : Γ} (x₁ x₂ x₁' x₂' : B) (h₂ : x₂ ∈ ℬ μ) (h₁' : x₁' ∈ ℬ ν) :
    mul q b ℬ (x₁ ⊗ₜ[R] x₂) (x₁' ⊗ₜ[R] x₂') =
      ((q ^ (-b μ ν) : Rˣ) : R) • ((x₁ * x₁') ⊗ₜ[R] (x₂ * x₂')) :=
  mul_tmul_of_mem q b ℬ x₁ x₂' h₂ h₁'

/-- Property. The twisted multiplication is associative. -/
theorem mul_associative (s t u : B ⊗[R] B) :
    mul q b ℬ (mul q b ℬ s t) u = mul q b ℬ s (mul q b ℬ t u) :=
  mul_assoc q b ℬ s t u

/-- Property. `1 ⊗ 1` is a two-sided unit of the twisted multiplication. -/
theorem mul_unit (t : B ⊗[R] B) :
    mul q b ℬ (1 ⊗ₜ[R] 1) t = t ∧ mul q b ℬ t (1 ⊗ₜ[R] 1) = t :=
  ⟨one_mul q b ℬ t, mul_one q b ℬ t⟩

/-- Property. The two factors `B ⊗ 1` and `1 ⊗ B` multiply as `B` does, and an element of the
first factor times an element of the second is their tensor. -/
theorem mul_factors (x y : B) :
    mul q b ℬ (x ⊗ₜ[R] 1) (y ⊗ₜ[R] 1) = (x * y) ⊗ₜ[R] 1 ∧
      mul q b ℬ (1 ⊗ₜ[R] x) (1 ⊗ₜ[R] y) = 1 ⊗ₜ[R] (x * y) ∧
      mul q b ℬ (x ⊗ₜ[R] 1) (1 ⊗ₜ[R] y) = x ⊗ₜ[R] y := by
  refine ⟨?_, ?_, ?_⟩
  · induction y using DirectSum.Decomposition.inductionOn ℬ with
    | zero => simp only [TensorProduct.zero_tmul, map_zero, mul_zero]
    | add y y' hy hy' =>
      simp only [TensorProduct.add_tmul, map_add, mul_add, hy, hy']
    | homogeneous y =>
      rw [mul_tmul_of_mem q b ℬ x 1 SetLike.GradedOne.one_mem y.2, map_zero,
        AddMonoidHom.zero_apply, neg_zero, zpow_zero, Units.val_one, one_smul, _root_.mul_one]
  · induction x using DirectSum.Decomposition.inductionOn ℬ with
    | zero => simp only [TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply, zero_mul]
    | add x x' hx hx' =>
      simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, add_mul, hx, hx']
    | homogeneous x =>
      rw [mul_tmul_of_mem q b ℬ 1 y x.2 SetLike.GradedOne.one_mem, map_zero, neg_zero, zpow_zero,
        Units.val_one, one_smul, _root_.mul_one]
  · rw [mul_tmul_of_mem q b ℬ x y SetLike.GradedOne.one_mem SetLike.GradedOne.one_mem, map_zero,
      neg_zero, zpow_zero, Units.val_one, one_smul, _root_.mul_one, _root_.one_mul]

/-- Property. For `q = 1` the twisted multiplication is the multiplication of the tensor product
of algebras. -/
theorem mul_of_q_eq_one (s t : B ⊗[R] B) : mul 1 b ℬ s t = s * t :=
  mul_eq_mul_of_eq_one b ℬ s t

/-- Property. For the zero pairing the twisted multiplication is the multiplication of the
tensor product of algebras. -/
theorem mul_of_pairing_eq_zero (s t : B ⊗[R] B) : mul q 0 ℬ s t = s * t :=
  mul_eq_mul_of_pairing_eq_zero q ℬ s t

end General

section Laurent

open LaurentPolynomial

/-- The power `T ^ n` has degree `n` for the grading of the Laurent polynomials by exponent. -/
theorem T_mem (n : ℤ) : (T n : ℚ[T;T⁻¹]) ∈ AddMonoidAlgebra.grade ℚ n :=
  AddMonoidAlgebra.single_mem_grade n 1

/-- Value. In the tensor square of `ℚ[T, T⁻¹]` with `q = 2` and `m · n = m n`:
`(1 ⊗ T ^ m) (T ^ n ⊗ 1) = 2 ^ (-(m n)) T ^ n ⊗ T ^ m`. -/
theorem mul_T_T (m n : ℤ) :
    mul (Units.mk0 (2 : ℚ) two_ne_zero) AddMonoidHom.mul (AddMonoidAlgebra.grade ℚ)
        ((1 : ℚ[T;T⁻¹]) ⊗ₜ[ℚ] T m) (T n ⊗ₜ[ℚ] 1) =
      ((2 : ℚ) ^ (-(m * n))) • ((T n : ℚ[T;T⁻¹]) ⊗ₜ[ℚ] (T m : ℚ[T;T⁻¹])) := by
  rw [mul_tmul_of_mem _ AddMonoidHom.mul (AddMonoidAlgebra.grade ℚ) 1 1 (T_mem m) (T_mem n),
    _root_.one_mul, _root_.mul_one, AddMonoidHom.mul_apply, Units.val_zpow_eq_zpow_val]
  rfl

/-- Value. `(1 ⊗ T) (T ⊗ 1) = (1/2) T ⊗ T` for `q = 2`: the exponent of `q` is `-(1 · 1)`. -/
theorem mul_T_T_one :
    mul (Units.mk0 (2 : ℚ) two_ne_zero) AddMonoidHom.mul (AddMonoidAlgebra.grade ℚ)
        ((1 : ℚ[T;T⁻¹]) ⊗ₜ[ℚ] T 1) (T 1 ⊗ₜ[ℚ] 1) =
      (1 / 2 : ℚ) • ((T 1 : ℚ[T;T⁻¹]) ⊗ₜ[ℚ] (T 1 : ℚ[T;T⁻¹])) := by
  rw [mul_T_T]
  norm_num

/-- Value. `(1 ⊗ T ^ 2) (T ^ 3 ⊗ 1) = (1/64) T ^ 3 ⊗ T ^ 2` for `q = 2`. -/
theorem mul_T_T_two_three :
    mul (Units.mk0 (2 : ℚ) two_ne_zero) AddMonoidHom.mul (AddMonoidAlgebra.grade ℚ)
        ((1 : ℚ[T;T⁻¹]) ⊗ₜ[ℚ] T 2) (T 3 ⊗ₜ[ℚ] 1) =
      (1 / 64 : ℚ) • ((T 3 : ℚ[T;T⁻¹]) ⊗ₜ[ℚ] (T 2 : ℚ[T;T⁻¹])) := by
  rw [mul_T_T]
  norm_num

/-- Value. `(1 ⊗ T⁻¹) (T ⊗ 1) = 2 T ⊗ T⁻¹` for `q = 2`. -/
theorem mul_T_T_neg :
    mul (Units.mk0 (2 : ℚ) two_ne_zero) AddMonoidHom.mul (AddMonoidAlgebra.grade ℚ)
        ((1 : ℚ[T;T⁻¹]) ⊗ₜ[ℚ] T (-1)) (T 1 ⊗ₜ[ℚ] 1) =
      (2 : ℚ) • ((T 1 : ℚ[T;T⁻¹]) ⊗ₜ[ℚ] (T (-1) : ℚ[T;T⁻¹])) := by
  rw [mul_T_T]
  norm_num

/-- Value. In the other order there is no power of `q`:
`(T ^ n ⊗ 1) (1 ⊗ T ^ m) = T ^ n ⊗ T ^ m`. -/
theorem mul_T_T_untwisted (m n : ℤ) :
    mul (Units.mk0 (2 : ℚ) two_ne_zero) AddMonoidHom.mul (AddMonoidAlgebra.grade ℚ)
        ((T n : ℚ[T;T⁻¹]) ⊗ₜ[ℚ] 1) (1 ⊗ₜ[ℚ] T m) =
      (T n : ℚ[T;T⁻¹]) ⊗ₜ[ℚ] (T m : ℚ[T;T⁻¹]) :=
  (mul_factors _ AddMonoidHom.mul (AddMonoidAlgebra.grade ℚ) (T n) (T m)).2.2

/-- The tensor `T ⊗ T` is not zero. -/
theorem T_tmul_T_ne_zero : (T 1 : ℚ[T;T⁻¹]) ⊗ₜ[ℚ] (T 1 : ℚ[T;T⁻¹]) ≠ 0 := by
  intro h
  have h2 := congrArg (LinearMap.mul' ℚ ℚ[T;T⁻¹]) h
  rw [LinearMap.mul'_apply, map_zero] at h2
  have h3 : (1 : ℚ[T;T⁻¹]) = 0 := by
    rw [← T_zero, show (0 : ℤ) = 1 + 1 + -2 by norm_num, T_add, T_add, h2, zero_mul]
  exact one_ne_zero h3

/-- Non-example. For `q = 2` the twisted multiplication differs from the multiplication of the
tensor product of algebras: `(1 ⊗ T) (T ⊗ 1)` is `(1/2) T ⊗ T` and not `T ⊗ T`. -/
theorem mul_ne_untwisted :
    mul (Units.mk0 (2 : ℚ) two_ne_zero) AddMonoidHom.mul (AddMonoidAlgebra.grade ℚ)
        ((1 : ℚ[T;T⁻¹]) ⊗ₜ[ℚ] T 1) (T 1 ⊗ₜ[ℚ] 1) ≠
      ((1 : ℚ[T;T⁻¹]) ⊗ₜ[ℚ] T 1) * (T 1 ⊗ₜ[ℚ] 1) := by
  rw [mul_T_T_one, Algebra.TensorProduct.tmul_mul_tmul, _root_.one_mul, _root_.mul_one]
  intro h
  have h2 := congrArg (fun t => (2 : ℚ) • t) h
  simp only [smul_smul] at h2
  rw [show (2 : ℚ) * (1 / 2) = 1 by norm_num, one_smul, two_smul] at h2
  exact T_tmul_T_ne_zero (left_eq_add.mp h2)

end Laurent

section Dual

attribute [local instance] DualNumber.gradedAlgebra

variable {R : Type*} [CommRing R]

/-- Example. The exterior algebra on one generator, `R[ε]` with `ε` of degree `1` and
`Δ ε = ε ⊗ 1 + 1 ⊗ ε`, is a twisted bialgebra when `q ^ (-(1 · 1)) = -1`. -/
theorem isTwistedBialgebra_dualNumber (q : Rˣ) (b : ℕ →+ ℕ →+ ℤ)
    (h : ((q ^ (-b 1 1) : Rˣ) : R) = -1) :
    IsTwistedBialgebra q b (DualNumber.grading R) (DualNumber.primitiveComul R) :=
  TwistedBialgebra.isTwistedBialgebra_primitiveComul q b h

/-- Example and non-example. With `Δ ε = ε ⊗ 1 + 1 ⊗ ε`, the exterior algebra on one generator
is a twisted bialgebra exactly when `q ^ (-(1 · 1)) = -1`. -/
theorem isTwistedBialgebra_dualNumber_iff (q : Rˣ) (b : ℕ →+ ℕ →+ ℤ) :
    IsTwistedBialgebra q b (DualNumber.grading R) (DualNumber.primitiveComul R) ↔
      ((q ^ (-b 1 1) : Rˣ) : R) = -1 := by
  refine ⟨fun h => ?_, isTwistedBialgebra_dualNumber q b⟩
  have h2 := h.comul_mul (ε : R[ε]) ε
  rw [DualNumber.eps_mul_eps, map_zero, DualNumber.primitiveComul_eps, mul_primitive_eps] at h2
  have h3 := congrArg (DualNumber.epsCoeff R) h2
  rw [map_zero, map_smul, DualNumber.epsCoeff_tmul, DualNumber.snd_eps, smul_eq_mul,
    _root_.mul_one, _root_.mul_one] at h3
  exact (neg_eq_of_add_eq_zero_right h3.symm).symm

/-- Example. Over `ℤ` with `q = -1` and a pairing with `1 · 1 = 1`, the exterior algebra on one
generator is a twisted bialgebra: the sign rule of graded algebras. -/
theorem isTwistedBialgebra_dualNumber_int (b : ℕ →+ ℕ →+ ℤ) (hb : b 1 1 = 1) :
    IsTwistedBialgebra (-1 : ℤˣ) b (DualNumber.grading ℤ) (DualNumber.primitiveComul ℤ) :=
  isTwistedBialgebra_dualNumber (-1) b (by rw [hb]; rfl)

/-- Non-example. Without the twist (`q = 1`) the same comultiplication of `ℚ[ε]` is not
multiplicative: `Δ(ε) Δ(ε) = 2 ε ⊗ ε`, while `Δ(ε ε) = 0`. -/
theorem not_isTwistedBialgebra_dualNumber_untwisted (b : ℕ →+ ℕ →+ ℤ) :
    ¬ IsTwistedBialgebra (1 : ℚˣ) b (DualNumber.grading ℚ) (DualNumber.primitiveComul ℚ) := by
  rw [isTwistedBialgebra_dualNumber_iff, one_zpow, Units.val_one]
  norm_num

/-- Non-example. For `q = 2` over `ℚ` and a pairing with `1 · 1 = 1` the same comultiplication
of `ℚ[ε]` is not multiplicative for the twisted product either: `1 + 2⁻¹ ≠ 0`. -/
theorem not_isTwistedBialgebra_dualNumber_two (b : ℕ →+ ℕ →+ ℤ) (hb : b 1 1 = 1) :
    ¬ IsTwistedBialgebra (Units.mk0 (2 : ℚ) two_ne_zero) b (DualNumber.grading ℚ)
      (DualNumber.primitiveComul ℚ) := by
  rw [isTwistedBialgebra_dualNumber_iff, hb, Units.val_zpow_eq_zpow_val]
  change ¬ ((2 : ℚ) ^ (-1 : ℤ) = -1)
  norm_num

/-- Non-example. The map `x ↦ x ⊗ 1` is coassociative, graded, unital and multiplicative for
the twisted product, but it has no counit, so it does not make `ℚ[ε]` a twisted bialgebra. -/
theorem not_isTwistedBialgebra_inl (q : ℚˣ) (b : ℕ →+ ℕ →+ ℤ) :
    ¬ IsTwistedBialgebra q b (DualNumber.grading ℚ) ((TensorProduct.mk ℚ ℚ[ε] ℚ[ε]).flip 1) := by
  intro h
  obtain ⟨c, hc, hc1, -⟩ := h.exists_counit
  have h2 := LinearMap.congr_fun hc1 (ε : ℚ[ε])
  rw [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
    hc 1 ε one_ne_zero DualNumber.eps_mem_grading, TensorProduct.zero_tmul,
    TensorProduct.mk_apply] at h2
  have h3 := congrArg ((TensorProduct.lid ℚ ℚ[ε]).toLinearMap) h2
  rw [map_zero, LinearEquiv.coe_coe, TensorProduct.lid_tmul, one_smul] at h3
  have h4 := congrArg TrivSqZeroExt.snd h3
  rw [DualNumber.snd_eps] at h4
  exact zero_ne_one h4

end Dual

section Laws

variable {R : Type*} [CommRing R] (q : Rˣ) {Γ : Type*} [DecidableEq Γ] [AddCommMonoid Γ]
  (b : Γ →+ Γ →+ ℤ)
variable {B : Type*} [Ring B] [Algebra R B] (ℬ : Γ → Submodule R B) [GradedAlgebra ℬ]

/-- Property. In a twisted bialgebra, the comultiplication of a product of primitive elements
`x`, `y` of degrees `μ`, `ν` is `xy ⊗ 1 + x ⊗ y + q ^ (-(μ · ν)) y ⊗ x + 1 ⊗ xy`. -/
theorem comul_mul_primitive {Δ : B →ₗ[R] B ⊗[R] B} (h : IsTwistedBialgebra q b ℬ Δ) {μ ν : Γ}
    {x y : B} (hx : x ∈ ℬ μ) (hy : y ∈ ℬ ν) (hΔx : Δ x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x)
    (hΔy : Δ y = y ⊗ₜ[R] 1 + 1 ⊗ₜ[R] y) :
    Δ (x * y) = (x * y) ⊗ₜ[R] 1 + x ⊗ₜ[R] y + ((q ^ (-b μ ν) : Rˣ) : R) • (y ⊗ₜ[R] x) +
      1 ⊗ₜ[R] (x * y) := by
  have hf := mul_factors q b ℬ x y
  rw [h.comul_mul, hΔx, hΔy]
  simp only [map_add, LinearMap.add_apply]
  rw [hf.1, hf.2.1, hf.2.2, mul_tmul_of_mem q b ℬ 1 1 hx hy, _root_.one_mul, _root_.mul_one]
  abel

/-- Property. A twisted bialgebra has only one counit. -/
theorem counit_unique {Δ : B →ₗ[R] B ⊗[R] B} (c c' : B →ₗ[R] R)
    (hc : c.rTensor B ∘ₗ Δ = TensorProduct.mk R R B 1)
    (hc' : c'.lTensor B ∘ₗ Δ = (TensorProduct.mk R B R).flip 1) : c = c' := by
  ext x
  have h1 := congrArg (fun t => TensorProduct.lid R R (c'.lTensor R t)) (LinearMap.congr_fun hc x)
  have h2 := congrArg (fun t => TensorProduct.rid R R (c.rTensor R t)) (LinearMap.congr_fun hc' x)
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.flip_apply,
    LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    TensorProduct.rid_tmul, one_smul] at h1 h2
  rw [← h1, ← h2]
  have h3 : (c'.lTensor R) ((c.rTensor B) (Δ x)) = TensorProduct.map c c' (Δ x) := by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor]
  have h4 : (c.rTensor R) ((c'.lTensor B) (Δ x)) = TensorProduct.map c c' (Δ x) := by
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]
  rw [h3, h4]
  induction Δ x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [mul_comm]
  | add s t hs ht => simp only [map_add, hs, ht]

end Laws

section Untwisted

variable {R : Type*} [CommRing R] {Γ : Type*} [DecidableEq Γ] [AddCommMonoid Γ]
  (b : Γ →+ Γ →+ ℤ)
variable {B : Type*} [Ring B] [Bialgebra R B] (ℬ : Γ → Submodule R B) [GradedAlgebra ℬ]

/-- Example. A bialgebra in the sense of Mathlib whose comultiplication respects a grading and
whose counit vanishes in nonzero degrees is a twisted bialgebra for `q = 1`. -/
theorem isTwistedBialgebra_of_bialgebra
    (hΔ : ∀ (ν : Γ) (x : B), x ∈ ℬ ν → Coalgebra.comul (R := R) x ∈
      ⨆ p : {p : Γ × Γ // p.1 + p.2 = ν},
        LinearMap.range (TensorProduct.map (ℬ p.1.1).subtype (ℬ p.1.2).subtype))
    (hε : ∀ (ν : Γ) (x : B), ν ≠ 0 → x ∈ ℬ ν → Coalgebra.counit (R := R) x = 0) :
    IsTwistedBialgebra 1 b ℬ (Coalgebra.comul (R := R) (A := B)) where
  coassoc := Coalgebra.coassoc
  comul_mem := hΔ
  comul_one := Bialgebra.comul_one
  comul_mul := fun x y => by rw [Bialgebra.comul_mul, mul_eq_mul_of_eq_one]
  exists_counit := ⟨Bialgebra.counitAlgHom R B, hε, Coalgebra.rTensor_counit_comp_comul,
    Coalgebra.lTensor_counit_comp_comul⟩

/-- Property. For `q = 1` the comultiplication of a twisted bialgebra is multiplicative for the
multiplication of the tensor product of algebras, as for a bialgebra. -/
theorem comul_mul_of_q_eq_one {Δ : B →ₗ[R] B ⊗[R] B} (h : IsTwistedBialgebra 1 b ℬ Δ)
    (x y : B) : Δ (x * y) = Δ x * Δ y := by
  rw [h.comul_mul, mul_eq_mul_of_eq_one]

end Untwisted

section NonExamples

open scoped Polynomial

attribute [local instance] DualNumber.gradedAlgebra GradedAlgebra.trivial

/-- Non-example. On `ℚ[X]` with the trivial grading, the algebra homomorphism with
`X ↦ X ⊗ 1 + 1 ⊗ X + X ^ 2 ⊗ X` is unital, multiplicative and has the counit `X ↦ 0`, but it
is not coassociative, so it does not make `ℚ[X]` a twisted bialgebra. -/
theorem not_isTwistedBialgebra_nonassocComul (q : ℚˣ) (b : Unit →+ Unit →+ ℤ) :
    ¬ IsTwistedBialgebra q b (fun _ : Unit => (⊤ : Submodule ℚ ℚ[X]))
      (Polynomial.nonassocComul ℚ).toLinearMap :=
  fun h => Polynomial.nonassocComul_not_coassoc h.coassoc

/-- Non-example. On `ℤ[ε]` with `q = -1`, the map with `Δ ε = ε ⊗ 1 + 1 ⊗ ε + ε ⊗ ε` is
coassociative and unital and has a counit, and for a pairing with `1 · 1 = 1` it is
multiplicative for the twisted product, but it does not respect the grading: `ε ⊗ ε` has
degree `2`. So it does not make `ℤ[ε]` a twisted bialgebra. -/
theorem not_isTwistedBialgebra_nonGradedComul (b : ℕ →+ ℕ →+ ℤ) :
    ¬ IsTwistedBialgebra (-1 : ℤˣ) b (DualNumber.grading ℤ) (DualNumber.nonGradedComul ℤ) := by
  intro h
  have h1 := DualNumber.epsCoeff_eq_zero_of_mem ℤ (h.comul_mem 1 ε DualNumber.eps_mem_grading)
  rw [DualNumber.nonGradedComul_eps, map_add, map_add, DualNumber.epsCoeff_tmul,
    DualNumber.epsCoeff_tmul, DualNumber.epsCoeff_tmul, DualNumber.snd_eps,
    TrivSqZeroExt.snd_one] at h1
  norm_num at h1

end NonExamples

section Lusztig

open QuantumGroup

variable {I : Type*} (C : CartanDatum I)

/-- The weight spaces `f_ν` make Lusztig's algebra `f` an `ℕ[I]`-graded algebra: `1` has
weight `0`, `f_ν f_ν' ⊆ f_(ν + ν')`, and `f` is the direct sum of the `f_ν`. -/
@[instance_reducible]
noncomputable def lusztigGradedAlgebra [DecidableEq I] : GradedAlgebra (LusztigAlgebraB.weightSpace C) :=
  letI : SetLike.GradedMonoid (LusztigAlgebraB.weightSpace C) :=
    { one_mem := LusztigAlgebraSanity.one_mem_weightSpace C
      mul_mem := fun _ _ _ _ hx hy => LusztigAlgebraSanity.mul_mem_weightSpace C hx hy }
  letI : DirectSum.Decomposition (LusztigAlgebraB.weightSpace C) :=
    DirectSum.IsInternal.chooseDecomposition _ (by
      convert LusztigAlgebraSanity.isInternal_weightSpace C)
  { }

attribute [local instance] lusztigGradedAlgebra

/-- The pairing `ν · ν'` of `ℕ[I]`: the bilinear extension of the pairing `i · j` of the Cartan
datum. -/
noncomputable def lusztigPairing : (I →₀ ℕ) →+ (I →₀ ℕ) →+ ℤ :=
  Finsupp.liftAddHom fun i : I => multiplesHom ((I →₀ ℕ) →+ ℤ)
    (Finsupp.liftAddHom fun j : I => multiplesHom ℤ (C.pairing i j))

/-- Value. On the weights of two words the pairing of `ℕ[I]` is the sum of the `a · b` over the
letters `a` of the first word and `b` of the second. -/
theorem lusztigPairing_weight (u v : List I) :
    lusztigPairing C (LusztigFree.weight u) (LusztigFree.weight v) =
      LusztigFreeComulSanity.pairingWord C u v := by
  rw [LusztigFreeComulSanity.pairingWord_eq_sum_weight, lusztigPairing, Finsupp.liftAddHom_apply,
    Finsupp.sum, AddMonoidHom.finsetSum_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [multiplesHom_apply, AddMonoidHom.nsmul_apply, Finsupp.liftAddHom_apply, Finsupp.sum,
    Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [multiplesHom_apply, nsmul_eq_mul, nsmul_eq_mul, _root_.mul_assoc]

/-- Value. The pairing of `ℕ[I]` on two simple roots is the pairing of the Cartan datum. -/
theorem lusztigPairing_single (i j : I) :
    lusztigPairing C (Finsupp.single i 1) (Finsupp.single j 1) = C.pairing i j := by
  simp [lusztigPairing]

/-- Property. Lusztig's map `r` respects the weights: it sends `f_ν` into the sum of the
`f_ν' ⊗ f_ν''` with `ν' + ν'' = ν`. -/
theorem lusztig_comul_mem (ν : I →₀ ℕ) (x : LusztigAlgebraB C)
    (hx : x ∈ LusztigAlgebraB.weightSpace C ν) :
    LusztigAlgebraB.comul C x ∈ ⨆ p : {p : (I →₀ ℕ) × (I →₀ ℕ) // p.1 + p.2 = ν},
      LinearMap.range (TensorProduct.map (LusztigAlgebraB.weightSpace C p.1.1).subtype
        (LusztigAlgebraB.weightSpace C p.1.2).subtype) := by
  refine LusztigAlgebraSanity.weightSpace_induction C
    (P := fun x => LusztigAlgebraB.comul C x ∈
      ⨆ p : {p : (I →₀ ℕ) × (I →₀ ℕ) // p.1 + p.2 = ν},
        LinearMap.range (TensorProduct.map (LusztigAlgebraB.weightSpace C p.1.1).subtype
          (LusztigAlgebraB.weightSpace C p.1.2).subtype))
    (fun w hw => ?_) (by rw [map_zero]; exact zero_mem _)
    (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun a x hx => by rw [map_smul]; exact Submodule.smul_mem _ a hx) hx
  rw [LusztigComulSanity.comul_mk]
  refine Submodule.span_induction (p := fun t _ =>
    TensorProduct.map (LusztigAlgebraB.mk C).toLinearMap (LusztigAlgebraB.mk C).toLinearMap t ∈
      ⨆ p : {p : (I →₀ ℕ) × (I →₀ ℕ) // p.1 + p.2 = ν},
        LinearMap.range (TensorProduct.map (LusztigAlgebraB.weightSpace C p.1.1).subtype
          (LusztigAlgebraB.weightSpace C p.1.2).subtype)) ?_ ?_ ?_ ?_
    (LusztigFreeComulSanity.comul_word_mem_span C w)
  · rintro _ ⟨u, v, huv, rfl⟩
    rw [TensorProduct.map_tmul]
    exact tmul_mem_iSup_range (LusztigAlgebraB.weightSpace C) (huv.trans hw)
      (LusztigAlgebraSanity.mk_word_mem_weightSpace C u)
      (LusztigAlgebraSanity.mk_word_mem_weightSpace C v)
  · rw [map_zero]; exact zero_mem _
  · intro s t _ _ hs ht; rw [map_add]; exact add_mem hs ht
  · intro a s _ hs; rw [map_smul]; exact Submodule.smul_mem _ a hs

/-- Property. The projection `'f ⊗ 'f → f ⊗ f` carries the product of rule (3.1) on monomials
to the twisted multiplication of `f ⊗ f` for the grading by weight spaces, the unit `q` and the
pairing of `ℕ[I]`. -/
theorem lusztig_map_mk_twistedMul [DecidableEq I]
    (s t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I) :
    TensorProduct.map (LusztigAlgebraB.mk C).toLinearMap (LusztigAlgebraB.mk C).toLinearMap
        (LusztigFreeComulSanity.twistedMul C s t) =
      mul (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (lusztigPairing C)
        (LusztigAlgebraB.weightSpace C)
        (TensorProduct.map (LusztigAlgebraB.mk C).toLinearMap (LusztigAlgebraB.mk C).toLinearMap s)
        (TensorProduct.map (LusztigAlgebraB.mk C).toLinearMap
          (LusztigAlgebraB.mk C).toLinearMap t) := by
  induction s using LusztigFreeComulSanity.tensor_induction_word with
  | hw u₁ u₂ =>
    induction t using LusztigFreeComulSanity.tensor_induction_word with
    | hw v₁ v₂ =>
      rw [LusztigFreeComulSanity.twistedMul_word, map_smul, TensorProduct.map_tmul,
        TensorProduct.map_tmul, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul, map_mul,
        mul_tmul_of_mem _ (lusztigPairing C) (LusztigAlgebraB.weightSpace C) _ _
          (LusztigAlgebraSanity.mk_word_mem_weightSpace C u₂)
          (LusztigAlgebraSanity.mk_word_mem_weightSpace C v₁),
        lusztigPairing_weight, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    | hadd t t' ht ht' => rw [map_add, map_add, map_add, map_add, ht, ht']
    | hsmul a t ht => rw [map_smul, map_smul, map_smul, map_smul, ht]
  | hadd s s' hs hs' =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, map_add, LinearMap.add_apply, hs, hs']
  | hsmul a s hs =>
    rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, map_smul, LinearMap.smul_apply, hs]

/-- The constant term of Lusztig's algebra `f`: the algebra homomorphism `f → ℚ(q)` that sends
every `θ_i` to `0`, induced by the constant term of the free algebra `'f`, which vanishes on the
radical of the form. -/
noncomputable def lusztigCounit : LusztigAlgebraB C →ₐ[RatFunc ℚ] RatFunc ℚ :=
  Ideal.Quotient.liftₐ (LusztigFree.formRadical C) FreeAlgebra.algebraMapInv fun a ha => by
    rw [← LusztigComulSanity.form_one_mk, (LusztigAlgebraSanity.mk_eq_zero_iff C a).mpr ha,
      map_zero]

/-- Value. The constant term of `f` is the functional `(1, ·)` of Lusztig's form. -/
theorem lusztigCounit_apply (x : LusztigAlgebraB C) :
    lusztigCounit C x = LusztigAlgebraB.form C 1 x := by
  induction x using LusztigAlgebraSanity.induction_on with
  | h a => rw [LusztigComulSanity.form_one_mk]; rfl

/-- Value. The constant term of `f` kills the generators `θ_i`. -/
theorem lusztigCounit_theta (i : I) : lusztigCounit C (LusztigAlgebraB.theta C i) = 0 := by
  rw [lusztigCounit_apply, LusztigAlgebraSanity.form_one_theta]

/-- Example. The source's own: for every Cartan datum, Lusztig's algebra `f` over `ℚ(q)`,
graded by its weight spaces `f_ν`, with his map `r` is a twisted bialgebra for the variable `q`
of `ℚ(q)` and the pairing `ν · ν'` of `ℕ[I]`. The counit is the constant term `(1, ·)`. -/
theorem isTwistedBialgebra_lusztigAlgebra [DecidableEq I] :
    IsTwistedBialgebra (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (lusztigPairing C)
      (LusztigAlgebraB.weightSpace C) (LusztigAlgebraB.comul C) where
  coassoc := LinearMap.ext fun x => LusztigComulSanity.comul_coassoc C x
  comul_mem := lusztig_comul_mem C
  comul_one := LusztigComulSanity.comul_one C
  comul_mul := fun x y => by
    induction x using LusztigAlgebraSanity.induction_on with
    | h a =>
      induction y using LusztigAlgebraSanity.induction_on with
      | h b =>
        rw [LusztigComulSanity.comul_mk_mul_mk, lusztig_map_mk_twistedMul,
          LusztigComulSanity.comul_mk, LusztigComulSanity.comul_mk]
  exists_counit := by
    have hlin : (lusztigCounit C).toLinearMap = LusztigAlgebraB.form C 1 :=
      LinearMap.ext (lusztigCounit_apply C)
    refine ⟨lusztigCounit C, fun ν x hν hx => ?_, LinearMap.ext fun x => ?_,
      LinearMap.ext fun x => ?_⟩
    · rw [lusztigCounit_apply]
      exact LusztigAlgebraSanity.form_one_eq_zero_of_mem_weightSpace C hν hx
    · have h1 := LusztigComulSanity.lid_map_form_one_comul C x
      rw [hlin, LinearMap.comp_apply, TensorProduct.mk_apply, ← TensorProduct.lid_symm_apply,
        LinearEquiv.eq_symm_apply]
      exact h1
    · have h1 := LusztigComulSanity.rid_map_form_one_comul C x
      rw [hlin, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
        ← TensorProduct.rid_symm_apply, LinearEquiv.eq_symm_apply]
      exact h1

/-- Value. The laws of a twisted bialgebra give Lusztig's value of `r` on a product of two
generators: `r (θ_i θ_j) = θ_i θ_j ⊗ 1 + θ_i ⊗ θ_j + q ^ (-(i · j)) θ_j ⊗ θ_i + 1 ⊗ θ_i θ_j`. -/
theorem lusztig_comul_theta_mul_theta [DecidableEq I] (i j : I) :
    LusztigAlgebraB.comul C (LusztigAlgebraB.theta C i * LusztigAlgebraB.theta C j) =
      (LusztigAlgebraB.theta C i * LusztigAlgebraB.theta C j) ⊗ₜ[RatFunc ℚ] 1 +
        LusztigAlgebraB.theta C i ⊗ₜ[RatFunc ℚ] LusztigAlgebraB.theta C j +
        ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) •
          (LusztigAlgebraB.theta C j ⊗ₜ[RatFunc ℚ] LusztigAlgebraB.theta C i) +
        1 ⊗ₜ[RatFunc ℚ] (LusztigAlgebraB.theta C i * LusztigAlgebraB.theta C j) := by
  rw [comul_mul_primitive _ _ _ (isTwistedBialgebra_lusztigAlgebra C)
    (LusztigAlgebraSanity.theta_mem_weightSpace C i)
    (LusztigAlgebraSanity.theta_mem_weightSpace C j) (LusztigComulSanity.comul_theta C i)
    (LusztigComulSanity.comul_theta C j), lusztigPairing_single, Units.val_zpow_eq_zpow_val,
    Units.val_mk0]

/-- Example and non-example. In type `A₂`, Lusztig's algebra `f` with `r` is a twisted bialgebra
for a unit `q'` of `ℚ(q)` exactly when `q'` is the variable `q`: the untwisted product
(`q' = 1`) and the product twisted by Lusztig's `v = q⁻¹` do not make `r` multiplicative. -/
theorem isTwistedBialgebra_lusztigAlgebra_typeA_two_iff (q' : (RatFunc ℚ)ˣ) :
    IsTwistedBialgebra q' (lusztigPairing (CartanDatum.typeA 2))
        (LusztigAlgebraB.weightSpace (CartanDatum.typeA 2))
        (LusztigAlgebraB.comul (CartanDatum.typeA 2)) ↔
      (q' : RatFunc ℚ) = RatFunc.X := by
  constructor
  · intro h
    have h1 := comul_mul_primitive _ _ _ h
      (LusztigAlgebraSanity.theta_mem_weightSpace (CartanDatum.typeA 2) 0)
      (LusztigAlgebraSanity.theta_mem_weightSpace (CartanDatum.typeA 2) 1)
      (LusztigComulSanity.comul_theta (CartanDatum.typeA 2) 0)
      (LusztigComulSanity.comul_theta (CartanDatum.typeA 2) 1)
    rw [LusztigComulSanity.typeA_two_comul_theta_mul_theta, lusztigPairing_single,
      LusztigAlgebraSanity.typeA_two_pairing, neg_neg, zpow_one] at h1
    have h2 := congrArg (fun t => LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
      (TensorProduct.map
        (LusztigAlgebraB.form (CartanDatum.typeA 2) (LusztigAlgebraB.theta (CartanDatum.typeA 2) 1))
        (LusztigAlgebraB.form (CartanDatum.typeA 2) (LusztigAlgebraB.theta (CartanDatum.typeA 2) 0))
        t)) (add_left_cancel (add_right_cancel h1))
    simp only [map_smul, TensorProduct.map_tmul, LinearMap.mul'_apply, smul_eq_mul,
      LusztigAlgebraSanity.form_theta_theta_self] at h2
    have hc := LusztigFree.one_sub_sq_ne_zero (CartanDatum.typeA 2) 0
    have hc' := LusztigFree.one_sub_sq_ne_zero (CartanDatum.typeA 2) 1
    exact (mul_right_cancel₀ (mul_ne_zero (inv_ne_zero hc') (inv_ne_zero hc)) h2).symm
  · intro h
    have hq : q' = Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero := Units.ext h
    rw [hq]
    exact isTwistedBialgebra_lusztigAlgebra (CartanDatum.typeA 2)

/-- Non-example. In type `A₂`, Lusztig's map `r` is not multiplicative for the untwisted
product of `f ⊗ f`: with `q' = 1`, `f` with `r` is not a twisted bialgebra. -/
theorem not_isTwistedBialgebra_lusztigAlgebra_untwisted :
    ¬ IsTwistedBialgebra (1 : (RatFunc ℚ)ˣ) (lusztigPairing (CartanDatum.typeA 2))
      (LusztigAlgebraB.weightSpace (CartanDatum.typeA 2))
      (LusztigAlgebraB.comul (CartanDatum.typeA 2)) := by
  rw [isTwistedBialgebra_lusztigAlgebra_typeA_two_iff, Units.val_one]
  exact fun h => ratFunc_X_pow_ne_one one_ne_zero (by rw [pow_one]; exact h.symm)

/-- Non-example. In type `A₂`, `f` with `r` is not a twisted bialgebra for the unit `q⁻¹`,
Lusztig's `v`: the exponent of rule (3.1) is `-(|x₂| · |x₁'|)` in `q = v⁻¹`. -/
theorem not_isTwistedBialgebra_lusztigAlgebra_inv :
    ¬ IsTwistedBialgebra (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
      (lusztigPairing (CartanDatum.typeA 2))
      (LusztigAlgebraB.weightSpace (CartanDatum.typeA 2))
      (LusztigAlgebraB.comul (CartanDatum.typeA 2)) := by
  rw [isTwistedBialgebra_lusztigAlgebra_typeA_two_iff, Units.val_inv_eq_inv_val, Units.val_mk0]
  intro h
  refine ratFunc_X_pow_ne_one two_ne_zero ?_
  rw [pow_two]
  nth_rewrite 1 [← h]
  exact inv_mul_cancel₀ RatFunc.X_ne_zero

end Lusztig

section Counit

variable {R : Type*} [CommRing R] (q : Rˣ) {Γ : Type*} [DecidableEq Γ] [AddCommMonoid Γ]
  (b : Γ →+ Γ →+ ℤ)
variable {B : Type*} [Ring B] [Algebra R B] (ℬ : Γ → Submodule R B) [GradedAlgebra ℬ]

/-- Property. A twisted bialgebra has exactly one counit: one algebra homomorphism `c : B → R`
with `(c ⊗ id) ∘ Δ = id = (id ⊗ c) ∘ Δ`. So the counit, which the notion only asks to exist, is
determined by the comultiplication. -/
theorem existsUnique_counit {Δ : B →ₗ[R] B ⊗[R] B} (h : IsTwistedBialgebra q b ℬ Δ) :
    ∃! c : B →ₐ[R] R, c.toLinearMap.rTensor B ∘ₗ Δ = TensorProduct.mk R R B 1 ∧
      c.toLinearMap.lTensor B ∘ₗ Δ = (TensorProduct.mk R B R).flip 1 := by
  obtain ⟨c, -, h1, h2⟩ := h.exists_counit
  exact ⟨c, ⟨h1, h2⟩, fun c' h' =>
    AlgHom.toLinearMap_injective (counit_unique c'.toLinearMap c.toLinearMap h'.1 h2)⟩

end Counit

section GroupLike

variable {R : Type*} [CommRing R] (q : Rˣ) {Γ : Type*} [DecidableEq Γ] [AddCommMonoid Γ]
  (b : Γ →+ Γ →+ ℤ)
variable {B : Type*} [Ring B] [Algebra R B] (ℬ : Γ → Submodule R B) [GradedAlgebra ℬ]

/-- Property. In a twisted bialgebra the only element `x` of nonzero degree with `Δ x = x ⊗ x` is
`0`: the counit vanishes on it. -/
theorem eq_zero_of_comul_eq_tmul_self {Δ : B →ₗ[R] B ⊗[R] B} (h : IsTwistedBialgebra q b ℬ Δ)
    {ν : Γ} (hν : ν ≠ 0) {x : B} (hx : x ∈ ℬ ν) (hΔ : Δ x = x ⊗ₜ[R] x) : x = 0 := by
  obtain ⟨c, hc, h1, -⟩ := h.exists_counit
  have h2 := congrArg (TensorProduct.lid R B) (LinearMap.congr_fun h1 x)
  rw [LinearMap.comp_apply, hΔ, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, hc ν x hν hx,
    TensorProduct.zero_tmul, map_zero, TensorProduct.mk_apply, TensorProduct.lid_tmul,
    one_smul] at h2
  exact h2.symm

/-- Non-example. The algebra of the monoid with the two elements `0` and `e = e + e`, graded by
this monoid, with `Δ g = g ⊗ g`, is a bialgebra whose comultiplication respects the grading, but
no twisted bialgebra: its counit is `1` on the element `e` of degree `e`. Here the monoid is that
of the residues modulo `2` with their multiplication, written additively. -/
theorem not_isTwistedBialgebra_idempotentDegree (q : ℚˣ)
    (b : Additive (ZMod 2) →+ Additive (ZMod 2) →+ ℤ) :
    ¬ IsTwistedBialgebra q b
      (AddMonoidAlgebra.grade ℚ : Additive (ZMod 2) → Submodule ℚ (AddMonoidAlgebra ℚ _))
      Coalgebra.comul := by
  intro h
  have h0 := eq_zero_of_comul_eq_tmul_self q b _ h (ν := Additive.ofMul 0) (by decide)
    (AddMonoidAlgebra.single_mem_grade _ (1 : ℚ)) (by simp)
  simp at h0

end GroupLike

section NonUnital

attribute [local instance] GradedAlgebra.trivial

/-- Non-example. On `ℚ × ℚ` with the trivial grading, the map with `Δ e₁ = e₁ ⊗ e₁` and
`Δ e₂ = e₁ ⊗ e₂ + e₂ ⊗ e₁`, for the idempotents `e₁ = (1, 0)` and `e₂ = (0, 1)`, is
coassociative and multiplicative and has the first projection as a counit, but it is not
unital: `Δ 1 = 1 ⊗ 1 - e₂ ⊗ e₂`. So it does not make `ℚ × ℚ` a twisted bialgebra. -/
theorem not_isTwistedBialgebra_nonUnitalComul (q : ℚˣ) (b : Unit →+ Unit →+ ℤ) :
    ¬ IsTwistedBialgebra q b (fun _ : Unit => (⊤ : Submodule ℚ (ℚ × ℚ)))
      (Prod.nonUnitalComul ℚ) :=
  fun h => Prod.nonUnitalComul_one_ne ℚ h.comul_one

end NonUnital

end Sanity

end TwistedBialgebra
