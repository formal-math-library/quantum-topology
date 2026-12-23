/-
Weakly factorizable ribbon fusion categories are the modular ones.
-/
import Canon.Lemmas.TensorCat.Condensation.LagrangianCriterion
import Canon.Lemmas.TensorCat.GlobalDimRibbon
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.TensorCat.Factorizable.Proofs

/-!
# Weak factorizability and the S-matrix

The coend of `X ⊗ X*` in a braided tensor category has a pairing, which turns morphisms from the
unit to the coend into morphisms from the coend to the unit.  In a ribbon fusion category this map
is bijective exactly when the S-matrix is invertible.

## Main results

* `Checks.WeaklyFactorizable.isModular_iff`: a ribbon fusion category is modular exactly when the
  pairing of the coend is weakly factorizable.
-/

universe v

open CategoryTheory MonoidalCategory TensorCat

namespace Checks.WeaklyFactorizable

/-- **Weak factorizability is the invertibility of the S-matrix.**  For a ribbon fusion category
over an algebraically closed field of characteristic zero the S-matrix is invertible exactly when
the pairing of the coend of `X ⊗ X*` is weakly factorizable. -/
theorem isModular_iff {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {C : Type (v + 1)}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [BraidedCategory C] [LeftRigidCategory C] [RightRigidCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (hC : IsPremodular k θ) {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    {ω : F ⊗ F ⟶ 𝟙_ C} (hω : IsLeftCoendPairing F i ω) :
    IsModular k θ ↔ IsWeaklyFactorizablePairing ω := by
  have := hC.1
  rw [(isWeaklyFactorizablePairing_iff_hasTrivialMugerCenter_proved (k := k) inferInstance
    inferInstance).2 F i ω hω,
      isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ hC fun X _ =>
        IsLocallyFinite.bijective_algebraMap_end k X]
  refine and_iff_right ?_
  rw [← hC.2.globalDim_eq_premodularDim k]
  exact globalDim_ne_zero_of_charZero k C

end Checks.WeaklyFactorizable
