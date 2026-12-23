/-
The cocentre of a fusion category as a module category over a category equivalent to its centre.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.CentreNondegenerate
import Canon.Lemmas.FurtherNotions.HigherFusion.CocentreModuleTransport
import Canon.Lemmas.FieldTheoryResults.TVRT.CocentreModuleExists

/-!
# The cocentre over a category equivalent to the centre

The centre of a fusion category acts on the objects with a twisted half-braiding by tensoring, and
a braided tensor equivalence from `B` to the centre lets `B` act as well.

* `FurtherProofs.TVRT.isCocentreModule_drinfeldCenter_ofRigid`
* `FurtherProofs.TVRT.exists_isCocentreModule_of_isCentreOf`
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat HigherFusion FieldTheoryResults.TVRT
open TensorCat.DrinfeldCocenter (ofRigid forget)

noncomputable section

namespace FurtherProofs.TVRT

attribute [local instance] cocentrePreadditive cocentreLinear

/-- The cocentre is a module category over the centre. -/
theorem isCocentreModule_drinfeldCenter_ofRigid (Φ : FinTensorCat.{0, 0, 1} ℂ)
    [RigidCategory Φ.carrier] :
    IsCocentreModule (DrinfeldCenter Φ.carrier) (ofRigid Φ.carrier) Φ (centreAction _) := by
  refine ⟨inferInstance, CategoryTheory.Equivalence.refl, 𝟭 _, inferInstance,
    fun z a => Iso.refl _, ⟨forget_additive, forget_linear⟩, IsTensorFunctor.id ℂ _, inferInstance,
    isModuleCategory_cocentre_of_isLocallyFinite ℂ Φ.carrier, fun {z z' a a'} f g => ?_,
    fun z a U => ?_, fun z z' a => ?_, fun a => ?_⟩
  · exact (Category.comp_id _).trans ((MonoidalCategory.tensorHom_def _ _).symm.trans
      (Category.id_comp _).symm)
  · change (productBraiding z a U).hom ≫ _ ◁ 𝟙 _ = 𝟙 _ ▷ U ≫ (productBraiding z a U).hom
    rw [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp]
  · change (α_ _ _ _).hom ≫ 𝟙 _ ≫ _ ◁ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ▷ _ ≫ (α_ _ _ _).hom
    rw [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.comp_id,
      Category.id_comp, Category.id_comp]
  · change (λ_ _).hom = 𝟙 _ ≫ 𝟙 _ ▷ _ ≫ (λ_ _).hom
    rw [id_whiskerRight, Category.id_comp, Category.id_comp]

/-- The cocentre is a module category over every braided category equivalent to the centre. -/
theorem exists_isCocentreModule_of_isCentreOf {Φ : FinTensorCat.{0, 0, 1} ℂ}
    [RigidCategory Φ.carrier] {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] (hB : IsCentreOf B Φ) :
    ∃ m, IsCocentreModule B (ofRigid Φ.carrier) Φ m :=
  FurtherNotions.exists_isCocentreModule_of_isBraidedEquivalent hB
    (isCocentreModule_drinfeldCenter_ofRigid Φ)

end FurtherProofs.TVRT

end
