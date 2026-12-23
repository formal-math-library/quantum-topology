import Canon.Algebra.TwistedTensorSquare
import Canon.Algebra.TwistedBialgebra.Sanity

/-!
# Tests for the twisted tensor square of a graded algebra

* The multiplication: its rule on tensors of homogeneous elements, the unit `1 ⊗ 1`, the
  structure map, the two factors `B ⊗ 1` and `1 ⊗ B` as subalgebras, the rule for exchanging
  them, and the untwisted cases `q = 1` and `b = 0`, in which the twisted tensor square is the
  tensor product of algebras.
* The comultiplication of a twisted bialgebra is a homomorphism of algebras into the twisted
  tensor square; this holds for Lusztig's algebra `f` of a Cartan datum with his map `r`, the
  example of the sources.
* Values in the twisted tensor square of the Laurent polynomials over `ℚ` with `q = 2`: the
  product `(1 ⊗ T) (T ⊗ 1)` is `(1/2) T ⊗ T` whereas `(T ⊗ 1) (1 ⊗ T)` is `T ⊗ T`, so this
  algebra is not commutative, although the Laurent polynomials are.
-/

namespace TwistedBialgebra

namespace TensorSquareSanity

open scoped TensorProduct

open TensorSquare

section General

variable {R : Type*} [CommRing R] (q : Rˣ) {Γ : Type*} [DecidableEq Γ] [AddCommMonoid Γ]
  (b : Γ →+ Γ →+ ℤ)
variable {B : Type*} [Ring B] [Algebra R B] (ℬ : Γ → Submodule R B) [GradedAlgebra ℬ]

/-- The rule of the sources: for `x₂` of degree `μ` and `x₁'` of degree `ν`,
`(x₁ ⊗ x₂) (x₁' ⊗ x₂') = q ^ (-(μ · ν)) (x₁ x₁') ⊗ (x₂ x₂')`. -/
theorem of_tmul_mul_of_tmul {μ ν : Γ} (x₁ x₂ x₁' x₂' : B) (h₂ : x₂ ∈ ℬ μ) (h₁' : x₁' ∈ ℬ ν) :
    of q b ℬ (x₁ ⊗ₜ[R] x₂) * of q b ℬ (x₁' ⊗ₜ[R] x₂') =
      ((q ^ (-b μ ν) : Rˣ) : R) • of q b ℬ ((x₁ * x₁') ⊗ₜ[R] (x₂ * x₂')) :=
  mul_tmul_of_mem q b ℬ x₁ x₂' h₂ h₁'

/-- The product is the twisted multiplication `TwistedBialgebra.mul` of the tensor square. -/
theorem of_mul_of (s t : B ⊗[R] B) :
    of q b ℬ s * of q b ℬ t = of q b ℬ (mul q b ℬ s t) :=
  rfl

/-- The unit is `1 ⊗ 1`. -/
theorem one_eq_of : (1 : TensorSquare q b ℬ) = of q b ℬ (1 ⊗ₜ[R] 1) :=
  rfl

/-- The structure map sends a scalar `r` to `r ⊗ 1`. -/
theorem algebraMap_eq_of (r : R) :
    algebraMap R (TensorSquare q b ℬ) r = of q b ℬ (algebraMap R B r ⊗ₜ[R] 1) := by
  rw [Algebra.algebraMap_eq_smul_one, one_eq_of, ← map_smul, TensorProduct.smul_tmul',
    Algebra.algebraMap_eq_smul_one]

/-- The two factors `B ⊗ 1` and `1 ⊗ B` multiply as `B` does, and an element of the first
factor times an element of the second is their tensor. -/
theorem of_factors (x y : B) :
    of q b ℬ (x ⊗ₜ[R] 1) * of q b ℬ (y ⊗ₜ[R] 1) = of q b ℬ ((x * y) ⊗ₜ[R] 1) ∧
      of q b ℬ (1 ⊗ₜ[R] x) * of q b ℬ (1 ⊗ₜ[R] y) = of q b ℬ (1 ⊗ₜ[R] (x * y)) ∧
      of q b ℬ (x ⊗ₜ[R] 1) * of q b ℬ (1 ⊗ₜ[R] y) = of q b ℬ (x ⊗ₜ[R] y) :=
  Sanity.mul_factors q b ℬ x y

/-- The exchange rule: for `y` of degree `μ` and `x` of degree `ν`,
`(1 ⊗ y) (x ⊗ 1) = q ^ (-(μ · ν)) x ⊗ y`. -/
theorem of_one_tmul_mul_of_tmul_one {μ ν : Γ} {y x : B} (hy : y ∈ ℬ μ) (hx : x ∈ ℬ ν) :
    of q b ℬ (1 ⊗ₜ[R] y) * of q b ℬ (x ⊗ₜ[R] 1) =
      ((q ^ (-b μ ν) : Rˣ) : R) • of q b ℬ (x ⊗ₜ[R] y) := by
  rw [of_tmul_mul_of_tmul q b ℬ 1 y x 1 hy hx, _root_.one_mul, _root_.mul_one]

/-- For `q = 1` the twisted tensor square is the tensor product of algebras. -/
theorem of_mul_of_q_eq_one (s t : B ⊗[R] B) : of 1 b ℬ s * of 1 b ℬ t = of 1 b ℬ (s * t) :=
  congrArg (of 1 b ℬ) (mul_eq_mul_of_eq_one b ℬ s t)

/-- For the zero pairing the twisted tensor square is the tensor product of algebras. -/
theorem of_mul_of_pairing_eq_zero (s t : B ⊗[R] B) :
    of q 0 ℬ s * of q 0 ℬ t = of q 0 ℬ (s * t) :=
  congrArg (of q 0 ℬ) (mul_eq_mul_of_pairing_eq_zero q ℬ s t)

/-- The comultiplication of a twisted bialgebra is a homomorphism of algebras into the twisted
tensor square. -/
theorem exists_algHom_of_isTwistedBialgebra {Δ : B →ₗ[R] B ⊗[R] B}
    (h : IsTwistedBialgebra q b ℬ Δ) :
    ∃ f : B →ₐ[R] TensorSquare q b ℬ, ∀ x, f x = of q b ℬ (Δ x) :=
  ⟨AlgHom.ofLinearMap ((of q b ℬ).toLinearMap ∘ₗ Δ) (congrArg (of q b ℬ) h.comul_one)
    fun x y => congrArg (of q b ℬ) (h.comul_mul x y), fun _ => rfl⟩

end General

section Lusztig

open QuantumGroup Sanity

variable {I : Type*} [DecidableEq I] (C : CartanDatum I)

attribute [local instance] lusztigGradedAlgebra

/-- The example of the sources: for every Cartan datum, Lusztig's map `r` is a homomorphism of
algebras from his algebra `f` over `ℚ(q)` into its twisted tensor square, for the variable `q`
and the pairing of `ℕ[I]`. -/
theorem exists_algHom_lusztigAlgebra :
    ∃ f : LusztigAlgebraB C →ₐ[RatFunc ℚ]
        TensorSquare (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (lusztigPairing C)
          (LusztigAlgebraB.weightSpace C),
      ∀ x, f x = of _ _ _ (LusztigAlgebraB.comul C x) :=
  exists_algHom_of_isTwistedBialgebra _ _ _ (isTwistedBialgebra_lusztigAlgebra C)

end Lusztig

section Laurent

open LaurentPolynomial Sanity

/-- The twisted tensor square of the Laurent polynomials over `ℚ`, graded by the exponent, for
`q = 2` and the pairing `m · n = m n`. -/
abbrev LaurentSquare : Type :=
  TensorSquare (Units.mk0 (2 : ℚ) two_ne_zero) AddMonoidHom.mul (AddMonoidAlgebra.grade ℚ (M := ℤ))

/-- The element of the twisted tensor square of the Laurent polynomials that a tensor is. -/
noncomputable def ofLaurent (t : ℚ[T;T⁻¹] ⊗[ℚ] ℚ[T;T⁻¹]) : LaurentSquare :=
  of (Units.mk0 (2 : ℚ) two_ne_zero) AddMonoidHom.mul (AddMonoidAlgebra.grade ℚ (M := ℤ)) t

/-- `(1 ⊗ T) (T ⊗ 1) = (1/2) T ⊗ T` for `q = 2`: the exponent of `q` is `-(1 · 1)`. -/
theorem ofLaurent_one_tmul_T_mul :
    ofLaurent ((1 : ℚ[T;T⁻¹]) ⊗ₜ[ℚ] T 1) * ofLaurent (T 1 ⊗ₜ[ℚ] 1) =
      (1 / 2 : ℚ) • ofLaurent ((T 1 : ℚ[T;T⁻¹]) ⊗ₜ[ℚ] (T 1 : ℚ[T;T⁻¹])) :=
  mul_T_T_one

/-- `(1 ⊗ T⁻¹) (T ⊗ 1) = 2 T ⊗ T⁻¹` for `q = 2`. -/
theorem ofLaurent_one_tmul_T_neg_mul :
    ofLaurent ((1 : ℚ[T;T⁻¹]) ⊗ₜ[ℚ] T (-1)) * ofLaurent (T 1 ⊗ₜ[ℚ] 1) =
      (2 : ℚ) • ofLaurent ((T 1 : ℚ[T;T⁻¹]) ⊗ₜ[ℚ] (T (-1) : ℚ[T;T⁻¹])) :=
  mul_T_T_neg

/-- In the other order there is no power of `q`: `(T ⊗ 1) (1 ⊗ T) = T ⊗ T`. -/
theorem ofLaurent_T_tmul_one_mul :
    ofLaurent ((T 1 : ℚ[T;T⁻¹]) ⊗ₜ[ℚ] 1) * ofLaurent (1 ⊗ₜ[ℚ] T 1) =
      ofLaurent ((T 1 : ℚ[T;T⁻¹]) ⊗ₜ[ℚ] (T 1 : ℚ[T;T⁻¹])) :=
  mul_T_T_untwisted 1 1

/-- The twisted tensor square of the Laurent polynomials for `q = 2` is not commutative: the
elements `1 ⊗ T` and `T ⊗ 1` do not commute. -/
theorem ofLaurent_not_commute :
    ofLaurent ((1 : ℚ[T;T⁻¹]) ⊗ₜ[ℚ] T 1) * ofLaurent (T 1 ⊗ₜ[ℚ] 1) ≠
      ofLaurent (T 1 ⊗ₜ[ℚ] 1) * ofLaurent ((1 : ℚ[T;T⁻¹]) ⊗ₜ[ℚ] T 1) := by
  rw [ofLaurent_one_tmul_T_mul, ofLaurent_T_tmul_one_mul]
  intro h
  have h2 := congrArg (fun t : LaurentSquare => (2 : ℚ) • t) h
  simp only [smul_smul] at h2
  rw [show (2 : ℚ) * (1 / 2) = 1 by norm_num, one_smul, two_smul] at h2
  exact T_tmul_T_ne_zero (left_eq_add.mp h2)

end Laurent

end TensorSquareSanity

end TwistedBialgebra
