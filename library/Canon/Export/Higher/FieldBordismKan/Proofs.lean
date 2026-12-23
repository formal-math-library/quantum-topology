import Canon.Export.Higher.FieldBordismKan.Statements
import Canon.Lemmas.HigherCat.CodiscreteNerve

/-!
# Proof that bordisms with fields form Kan complexes

For a presheaf of sets the simplicial groupoid of bordisms with fields is constant, so the diagonal
of its nerve is the nerve of a groupoid.

## Main results

* `Export.kanComplex_fieldBordism_proved`
-/

open CategoryTheory Opposite HomotopicalAlgebra SSet.modelCategoryQuillen

namespace Export

open Manifold

variable {S : StructuredSite} {d : ℕ} (D : (S.FEmb d)ᵒᵖ ⥤ Type)

/-- For a presheaf of sets the value of the bordisms with fields is the nerve of the groupoid of
bordisms with a field. -/
noncomputable def fieldBordismNerveIso
    (x : ((ObjectProperty.FullSubcategory S.cartesian)ᵒᵖ × FinPointed) × (Multisimplex d)ᵒᵖ) :
    (fieldBordismSpace S d D).obj x ≅
      nerve (FieldBordismObj (D : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}) (x, op (SimplexCategory.mk 0))) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun θ => by
    ext s
    exact congrArg (fun F => (s.whiskerLeft _ ⋙ F)) (fieldTransform_id _)

/-- Every value of the bordisms with fields is a Kan complex.

Route: for a presheaf of sets the simplicial groupoid of bordisms with fields is constant, so the
diagonal of its nerve is the nerve of a groupoid, which fills every horn,
`HigherCat.kanComplex_nerve_of_groupoid`. -/
theorem kanComplex_fieldBordism_proved (S : Manifold.StructuredSite) (d : ℕ)
    (D : (S.FEmb d)ᵒᵖ ⥤ Type)
    (x : ((ObjectProperty.FullSubcategory S.cartesian)ᵒᵖ × FinPointed) × (Multisimplex d)ᵒᵖ) :
    SSet.KanComplex ((fieldBordismSpace S d D).obj x) :=
  have := HigherCat.kanComplex_nerve_of_groupoid
    (FieldBordismObj (D : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}) (x, op (SimplexCategory.mk 0)))
  isFibrant_of_fibration (fieldBordismNerveIso D x).hom

end Export
