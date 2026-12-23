import Mathlib.CategoryTheory.Adjunction.Additive
import Canon.AlgebraicTopology.EllipticCohomology.TMF.ModuleAdamsSpectralSequence.SteenrodAlgebra

universe u v

open CategoryTheory MonoidalCategory Limits Pretriangulated
open scoped MonObj SteenrodAlgebra

noncomputable section

namespace SteenrodAlgebra.ModuleSteenrodSanity

variable {p : ℕ} {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C]

/-- The unit `1 = id_H ∈ A^0` of the tmf-module Steenrod algebra is nonzero, because `H ≠ 0`
(its unit `η : tmf → H` is nonzero). Fails if the unit is the zero class.
Catalogue: ht-def-the-tmf-module-steenrod-algebra-atmf. -/
theorem steenrodOne_ne_zero (H : EilenbergMacLaneAlgebra p C) : H.steenrodOne ≠ 0 := by
  intro h
  have h1 : (𝟙 H.obj : H.obj ⟶ H.obj) = 0 := by
    apply (ShiftedHom.homEquiv (X := H.obj) (Y := H.obj) (0 : ℤ) rfl).injective
    simp only [ShiftedHom.homEquiv_apply, ShiftedHom.mk₀_zero]
    exact h
  exact H.one_ne_zero (by rw [← Category.comp_id η[H.obj], h1, Limits.comp_zero])

/-- `1 · θ = θ = θ · 1` for every `θ ∈ A^n`: `id_H` is a two-sided unit of the composition product.
Fails if the unit is zero or `-id_H`.
Catalogue: ht-def-the-tmf-module-steenrod-algebra-atmf. -/
theorem steenrodMul_one (H : EilenbergMacLaneAlgebra p C) {n : ℤ} (θ : A^tmf[H] n) :
    H.steenrodMul H.steenrodOne θ (zero_add n) = θ ∧
      H.steenrodMul θ H.steenrodOne (add_zero n) = θ :=
  ⟨ShiftedHom.comp_mk₀_id (θ : ShiftedHom H.obj H.obj n) (0 : ℤ) rfl,
    ShiftedHom.mk₀_id_comp (0 : ℤ) rfl (θ : ShiftedHom H.obj H.obj n)⟩

/-- `H^*_tmf(X)` is a left `A^tmf`-module: `(θ · φ) · x = θ · (φ · x)` for `θ ∈ A^m`, `φ ∈ A^n`,
`x ∈ H^a_tmf(X)`. Fails if the product composes in the opposite order or if the action
carries the Koszul sign `(-1)^{m a}`.
Catalogue: ht-def-the-tmf-module-steenrod-algebra-atmf. -/
theorem steenrodAct_steenrodMul (H : EilenbergMacLaneAlgebra p C) {X : C} {m n a : ℤ}
    (θ : H.steenrod m) (φ : H.steenrod n) (x : H.moduleCohomology X a) :
    H.steenrodAct (H.steenrodMul θ φ rfl) x (add_assoc m n a) =
      H.steenrodAct θ (H.steenrodAct φ x rfl) rfl :=
  (ShiftedHom.comp_assoc (x : ShiftedHom X H.obj a) (φ : ShiftedHom H.obj H.obj n)
    (θ : ShiftedHom H.obj H.obj m) rfl rfl (add_assoc m n a)).symm

/-- The suspension isomorphism of tmf-module cohomology, `H^n_tmf(Σᵏ X) ≅ H^{n-k}_tmf(X)`
(cohomological grading: suspending the source lowers the degree). Fails under the homological
grading `H^n_tmf(X) = [X, Σ^{-n} H]`, where it would read `H^n(Σᵏ X) ≅ H^{n+k}(X)`.
Catalogue: ht-def-the-tmf-module-steenrod-algebra-atmf. -/
theorem moduleCohomology_shift (H : EilenbergMacLaneAlgebra p C)
    [∀ n : ℤ, (shiftFunctor C n).Additive] (X : C) (k n : ℤ) :
    Nonempty (H.moduleCohomology (X⟦k⟧) n ≃+ H.moduleCohomology X (n - k)) := by
  have : (shiftEquiv C k).functor.Additive := (inferInstance : (shiftFunctor C k).Additive)
  let i : H.obj⟦n⟧⟦-k⟧ ≅ H.obj⟦n - k⟧ :=
    ((shiftFunctorAdd' C n (-k) (n - k) (by omega)).app H.obj).symm
  let e₂ : (X ⟶ H.obj⟦n⟧⟦-k⟧) ≃+ (X ⟶ H.obj⟦n - k⟧) :=
    { toFun := fun f => f ≫ i.hom
      invFun := fun g => g ≫ i.inv
      left_inv := fun f => by simp
      right_inv := fun g => by simp
      map_add' := fun f g => Preadditive.add_comp _ _ _ _ _ _ }
  exact ⟨((shiftEquiv C k).toAdjunction.homAddEquiv X (H.obj⟦n⟧)).trans e₂⟩

end SteenrodAlgebra.ModuleSteenrodSanity

end
