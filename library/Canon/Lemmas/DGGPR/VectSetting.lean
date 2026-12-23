/-
Vector spaces as a unimodular factorizable finite ribbon category.
-/
import Canon.Lemmas.CategoryTheory.FiniteAbelianFGModuleCat
import Canon.Lemmas.Lyubashenko.VectCoend
import Canon.Lemmas.TensorCat.NondegeneratePairing
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.CoendHopfPairing
import Canon.TensorCat.DistinguishedInvertible
import Canon.TensorCat.FiniteTensorCategory

/-!
# The setting of the non-semisimple TQFT for vector spaces

Finite-dimensional complex vector spaces are a finite tensor category with simple unit, unimodular
and factorizable: the coend of `X ⊗ X∨` is the unit object, and its pairing is the product of
scalars.

## Main results

* `DGGPR.isFiniteTensorCategory_vect`, `DGGPR.simple_unit_vect`
* `DGGPR.isDistinguishedInvertible_vect`: they are unimodular.
* `DGGPR.isLeftCoendPairing_vect`, `DGGPR.isNondegeneratePairing_vect`: they are factorizable.
-/

open CategoryTheory MonoidalCategory CategoryTheory.VectCoend

noncomputable section

namespace DGGPR

universe v u

/-- In a symmetric category the pairing of the coend is the product of two evaluations. -/
theorem coendPairingTangle_eq_of_symmetric {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [LeftRigidCategory C] (X Y : C) :
    TensorCat.coendPairingTangle X Y =
      (ε_ (ᘁX : C) X ⊗ₘ ε_ (ᘁY : C) Y) ≫ (λ_ (𝟙_ C)).hom := by
  simp [TensorCat.coendPairingTangle]

attribute [local instance] VectCoend.rigidV VectCoend.dualUnit

/-- Vector spaces are a finite tensor category. -/
theorem isFiniteTensorCategory_vect : TensorCat.IsFiniteTensorCategory ℂ V :=
  ⟨TensorCat.fgModuleCat_isMultitensor, TensorCat.fgModuleCat_isFiniteAbelian⟩

/-- The line is a simple object. -/
theorem simple_unit_vect : Simple (𝟙_ V) :=
  TensorCat.fgModuleCat_simple_field

/-- Vector spaces are unimodular. -/
theorem isDistinguishedInvertible_vect : TensorCat.IsDistinguishedInvertible (𝟙_ V) := by
  have := simple_unit_vect
  have : Projective (𝟙_ V) := FGModuleCat.projective ℂ _
  exact ⟨𝟙_ V, 𝟙 _, ⟨inferInstance, inferInstance, fun g _ hg => ⟨g, hg, Category.comp_id g⟩⟩, 𝟙 _,
    inferInstance, fun _ j _ _ => ⟨j, Category.comp_id j⟩,
    fun _ _ _ h => h _ (𝟙 _) inferInstance inferInstance⟩

/-- The pairing of the coend is the product of scalars. -/
theorem isLeftCoendPairing_vect :
    TensorCat.IsLeftCoendPairing (𝟙_ V) (fun L => ε_ (ᘁL : V) L) (λ_ (𝟙_ V)).hom := by
  exact ⟨Lyubashenko.isDualCoend_vect, fun X Y => (coendPairingTangle_eq_of_symmetric X Y).symm⟩

/-- The pairing of the coend is non-degenerate. -/
theorem isNondegeneratePairing_vect : TensorCat.IsNondegeneratePairing (λ_ (𝟙_ V)).hom :=
  (TensorCat.isNondegeneratePairing_iff_exists_exactPairing _).2
    ⟨exactPairingUnit, unitors_equal.symm⟩

end DGGPR
