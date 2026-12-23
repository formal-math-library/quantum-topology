/-
The formal composites of generating cells form a symmetric monoidal bicategory.
-/
import Canon.Lemmas.ComplementaryLemmas.StrictSymBicat.Formal
import Canon.Lemmas.Bicategory.FreeSymmetric.TensorComponents

/-!
# The free symmetric monoidal bicategory

The classes of formal composites satisfy every law of a symmetric monoidal bicategory, because
their values do.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas

namespace CellTypes

variable (X : CellTypes)

/-- The classes of formal composites satisfy the first layer of laws. -/
theorem freeOps_laws₁ : X.freeOps.Laws₁ := by
  have hom_inv_id {a b : X.Word} {f g : X.Path₁ a b} (x : SymCell X.ops₁ f g) :
      X.freeOps.vcomp (X.freeOps.cell x) (X.freeOps.cellInv x) = X.freeOps.id₂ f :=
    Quot.sound fun N φ => (SymOps.isoOfBicat N _).hom_inv_id
  have inv_hom_id {a b : X.Word} {f g : X.Path₁ a b} (x : SymCell X.ops₁ f g) :
      X.freeOps.vcomp (X.freeOps.cellInv x) (X.freeOps.cell x) = X.freeOps.id₂ g :=
    Quot.sound fun N φ => (SymOps.isoOfBicat N _).inv_hom_id
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ _ _ _ ⟨p⟩
    exact ⟨Quot.sound fun N φ => (Bicategory.homCategory (B := N.carrier) _ _).id_comp _,
      Quot.sound fun N φ => (Bicategory.homCategory (B := N.carrier) _ _).comp_id _⟩
  · rintro _ _ _ _ _ _ ⟨p⟩ ⟨q⟩ ⟨s⟩
    exact Quot.sound fun N φ => (Bicategory.homCategory (B := N.carrier) _ _).assoc _ _ _
  · intro _ _ _ _ f g k
    exact ⟨hom_inv_id _, inv_hom_id _⟩
  · intro _ _ f
    exact ⟨⟨hom_inv_id _, inv_hom_id _⟩, hom_inv_id _, inv_hom_id _⟩
  · intro _ _ _ f g
    exact ⟨Quot.sound fun N φ => Bicategory.whiskerLeft_id _ _,
      Quot.sound fun N φ => Bicategory.id_whiskerRight _ _⟩
  · rintro _ _ _ f _ _ _ ⟨p⟩ ⟨q⟩
    exact Quot.sound fun N φ => Bicategory.whiskerLeft_comp _ _ _
  · rintro _ _ _ _ _ _ ⟨p⟩ ⟨q⟩ k
    exact Quot.sound fun N φ => Bicategory.comp_whiskerRight _ _ _
  · rintro _ _ _ _ ⟨p⟩
    exact ⟨Quot.sound fun N φ => Bicategory.id_whiskerLeft _,
      Quot.sound fun N φ => Bicategory.whiskerRight_id _⟩
  · rintro _ _ _ _ f g _ _ ⟨p⟩
    exact Quot.sound fun N φ => Bicategory.comp_whiskerLeft _ _ _
  · rintro _ _ _ _ _ _ ⟨p⟩ g k
    exact Quot.sound fun N φ => Bicategory.whiskerRight_comp _ _ _
  · rintro _ _ _ _ f _ _ ⟨p⟩ k
    exact Quot.sound fun N φ => Bicategory.whisker_assoc _ _ _
  · rintro _ _ _ _ _ _ _ ⟨p⟩ ⟨q⟩
    exact Quot.sound fun N φ => Bicategory.whisker_exchange _ _
  · intro _ _ _ _ _ f g k l
    exact Quot.sound fun N φ => Bicategory.pentagon _ _ _ _
  · intro _ _ _ f g
    exact Quot.sound fun N φ => Bicategory.triangle _ _
  · intro _ _ _ _ x
    exact ⟨hom_inv_id _, inv_hom_id _⟩

/-- The classes of formal composites satisfy the second layer of laws. -/
theorem freeOps_laws₂ : SymOps.Laws₂ X.freeOps_laws₁ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ f
    exact Quot.sound fun N φ => tensorMap₂_id N.tensor.tensor _ _
  · rintro _ _ _ _ _ ⟨⟨p₁⟩, ⟨p₂⟩⟩ ⟨⟨q₁⟩, ⟨q₂⟩⟩
    exact Quot.sound fun N φ => tensorMap₂_comp N.tensor.tensor _ _ _ _
  · rintro _ _ _ f _ _ ⟨⟨p₁⟩, ⟨p₂⟩⟩
    exact Quot.sound fun N φ => tensorMap₂_whiskerLeft N.tensor.tensor _ _ _ _
  · rintro _ _ _ _ _ ⟨⟨p₁⟩, ⟨p₂⟩⟩ k
    exact Quot.sound fun N φ => tensorMap₂_whiskerRight N.tensor.tensor _ _ _ _
  · intro _ _ _ _ f g k
    exact Quot.sound fun N φ => tensorMap₂_associator N.tensor.tensor _ _ _ _ _ _
  · intro _ _ f
    exact Quot.sound fun N φ => tensorMap₂_leftUnitor N.tensor.tensor _ _
  · intro _ _ f
    exact Quot.sound fun N φ => tensorMap₂_rightUnitor N.tensor.tensor _ _

end CellTypes

end ComplementaryLemmas
