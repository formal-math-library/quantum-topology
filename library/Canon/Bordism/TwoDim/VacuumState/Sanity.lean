import Canon.Bordism.TwoDim.VacuumState
import Canon.Bordism.TwoDim.CircleAlgebra.Sanity

namespace BordismB.TQFT.vacuumState.Tests

universe u

open scoped TensorProduct

open CategoryTheory MonoidalCategory Functor.LaxMonoidal BordismB.TQFT BordismB.Colouring

/-- The vacuum state is the image of `1` under the map that the theory assigns to the disc, read
through the identification of `k` with the value of the theory on the empty manifold. -/
theorem eq_map_disc_apply_one {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k)) :
    Z.vacuumState = (ε Z.toFunctor ≫ Z.map (Hom.mk disc)).hom 1 :=
  rfl

/-- The map that the theory assigns to the disc is determined by the vacuum state: it sends a
scalar `r` to `r` times the vacuum state. -/
theorem circleUnit_apply {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k)) (r : k) :
    Z.circleUnit r = r • Z.vacuumState := by
  rw [vacuumState, ← map_smul, smul_eq_mul, mul_one]

/-- The vacuum state is a left unit for the product of states that the pair of pants gives. -/
theorem circleMul_vacuumState_tmul {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    (a : Z.obj circle) : Z.circleMul (Z.vacuumState ⊗ₜ a) = a :=
  (CircleAlgebraSanity.circleMul_circleUnit_tmul Z 1 a).trans (one_smul k a)

/-- The vacuum state is a right unit for the product of states that the pair of pants gives. -/
theorem circleMul_tmul_vacuumState {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    (a : Z.obj circle) : Z.circleMul (a ⊗ₜ Z.vacuumState) = a :=
  (CircleAlgebraSanity.circleMul_tmul_circleUnit Z a 1).trans (one_smul k a)

/-- A morphism of theories sends the vacuum state to the vacuum state. -/
theorem app_circle_vacuumState {k : Type u} [CommRing k] {Z Z' : TQFT 1 (ModuleCat.{u} k)}
    (f : Z ⟶ Z') : (f.hom.hom.app circle).hom Z.vacuumState = Z'.vacuumState :=
  LinearMap.congr_fun (CircleAlgebraSanity.app_circle_comp_circleUnit f) 1

/-- Whenever the state space of the circle is identified with an algebra `A` so that the product
of states becomes the product of `A`, the vacuum state becomes the unit element of `A`. -/
theorem map_vacuumState_eq_one {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    {A : Type u} [Ring A] [Algebra k A] (φ : Z.obj circle ≃ₗ[k] A)
    (hφ : ∀ x y, φ (Z.circleMul (x ⊗ₜ y)) = φ x * φ y) : φ Z.vacuumState = 1 := by
  have h := hφ Z.vacuumState (φ.symm 1)
  rw [circleMul_vacuumState_tmul, LinearEquiv.apply_symm_apply, mul_one] at h
  exact h.symm

/-- The same over the rational numbers with the dual numbers `ℚ[X]/(X²)` as algebra: in a theory
whose algebra of states of the circle is the algebra of dual numbers, the vacuum state is `1`. -/
theorem map_vacuumState_dualNumber (Z : TQFT 1 (ModuleCat.{0} ℚ))
    (φ : Z.obj circle ≃ₗ[ℚ] DualNumber ℚ)
    (hφ : ∀ x y, φ (Z.circleMul (x ⊗ₜ y)) = φ x * φ y) : φ Z.vacuumState = 1 :=
  map_vacuumState_eq_one Z φ hφ

/-- In the state sum theory of a commutative Frobenius algebra `A`, whose state space of the
circle is identified with `A`, the vacuum state is the unit element of `A`. -/
theorem stateSumCircleEquiv_vacuumState (G : GenusData) (k : Type u) [CommRing k] (A : Type u)
    [CommRing A] [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A] :
    stateSumCircleEquiv k A (stateSumTQFT G k A).vacuumState = 1 :=
  (CircleAlgebraSanity.circleUnit_stateSumTQFT G k A 1).trans (map_one _)

/-- In the theory that counts colourings with colours in `κ`, a state of the circle is a function
on the colourings of the circle, and the vacuum state is the constant function `1`. -/
theorem vacuumState_colouringTQFT_apply (k : Type u) [CommRing k] (κ : Type) [Finite κ]
    (ψ : LocallyConstant circle.carrier κ) : (colouringTQFT k κ 1).vacuumState ψ = 1 :=
  CircleAlgebraSanity.circleUnit_colouringTQFT_apply k κ 1 ψ

/-- The source's case of complex coefficients: the vacuum state of the complex theory of
colourings is the constant function `1`. -/
theorem vacuumState_colouringTQFT_complex (κ : Type) [Finite κ]
    (ψ : LocallyConstant circle.carrier κ) : (colouringTQFT ℂ κ 1).vacuumState ψ = 1 :=
  vacuumState_colouringTQFT_apply ℂ κ ψ

/-- In the theory of colourings the reversed disc sends the vacuum state to the number of
colours, the value of the theory on the sphere. -/
theorem circleCounit_vacuumState_colouringTQFT (k : Type u) [CommRing k] (κ : Type)
    [Fintype κ] :
    (colouringTQFT k κ 1).circleCounit (colouringTQFT k κ 1).vacuumState = (Fintype.card κ : k) :=
  CircleAlgebraSanity.circleCounit_circleUnit_colouringTQFT k κ

/-- The vacuum state of the rational theory of colourings with two colours is not zero. -/
theorem vacuumState_colouringTQFT_ne_zero : (colouringTQFT ℚ Bool 1).vacuumState ≠ 0 := fun h =>
  one_ne_zero ((vacuumState_colouringTQFT_apply ℚ Bool (LocallyConstant.const _ true)).symm.trans
    (congrFun h (LocallyConstant.const _ true)))

/-- Not every state is the vacuum: in the rational theory of colourings a function that vanishes
at some colouring of the circle, such as the indicator function of another colouring, is not the
vacuum state. -/
theorem vacuumState_colouringTQFT_ne (κ : Type) [Finite κ]
    (s : LocallyConstant circle.carrier κ → ℚ) (ψ : LocallyConstant circle.carrier κ)
    (hs : s ψ = 0) : (colouringTQFT ℚ κ 1).vacuumState ≠ s := fun h =>
  one_ne_zero ((vacuumState_colouringTQFT_apply ℚ κ ψ).symm.trans ((congrFun h ψ).trans hs))

end BordismB.TQFT.vacuumState.Tests
