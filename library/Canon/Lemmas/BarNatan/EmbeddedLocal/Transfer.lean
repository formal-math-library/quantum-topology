/-
Formal complexes over equivalent categories.
-/
import Canon.Lemmas.BarNatan.KomFullyFaithful

/-!
# Formal complexes over equivalent categories

An additive functor extends to formal complexes.  If it is an equivalence, then every formal complex
is isomorphic to an image.

## Main results

* `RefinedNotions.exists_komMapMat_iso`
-/

open CategoryTheory BarNatan

namespace RefinedNotions

universe v u u'

variable {A : Type u} [Category.{v} A] [Preadditive A] {B : Type u'} [Category.{v} B]
  [Preadditive B] (G : A ⥤ B) [G.Additive]

/-- **Every formal complex comes from one over an equivalent category.** -/
theorem exists_komMapMat_iso [G.IsEquivalence] (L : Kom (Mat_ B)) :
    ∃ K, Nonempty ((komMapMat G).obj K ≅ L) := by
  have : G.mapMat_.IsEquivalence := FurtherNotions.isEquivalence_mapMat G fun Y => ?_
  · let E := G.mapMat_.asEquivalence.mapHomologicalComplex (ComplexShape.up ℤ)
    refine ⟨⟨E.inverse.obj L.obj, L.property.imp fun _ => Exists.imp fun _ h i hi =>
      G.mapMat_.inv.map_isZero (h i hi)⟩, ⟨ObjectProperty.isoMk _ (E.counitIso.app L.obj)⟩⟩
  · refine ⟨(Mat_.embedding A).obj (G.objPreimage Y), fun _ => (G.objObjPreimageIso Y).hom,
      fun _ => (G.objObjPreimageIso Y).inv, fun _ => ?_, fun _ _ h => (h rfl).elim, ?_⟩
    · exact (G.objObjPreimageIso Y).hom_inv_id
    · exact (Fintype.sum_unique (ι := PUnit) _).trans (G.objObjPreimageIso Y).inv_hom_id

end RefinedNotions
