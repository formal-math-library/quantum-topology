import Canon.Bridge.Proofs.InfinityCat.IndCompletion.SliceFiltered
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedInitial
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Colimits
import Canon.Bridge.Proofs.InfinityCat.Presheaves.DensityExtension
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.Slice

/-!
# Representable presheaves and density for Yoneda embeddings

The values of a Yoneda embedding are representable presheaves, the identities being initial
elements, and a Yoneda embedding is dense: every presheaf is the colimit of the representable ones
over it.  Both are stated without hypotheses on the spaces.

See more: Lurie, *Higher topos theory*, Lemmas 5.1.5.2 and 5.1.5.3.

## Main results

* `InfinityFoundations.hasColimitsAlong_vertex`
* `InfinityFoundations.isRepresentable_app_of_isYonedaEmbedding`
* `InfinityFoundations.isExtendedAt_proj_of_isYonedaEmbedding`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet (mapCollage)
open InfinityCat.KanExtensions (HasColimitsAlong IsExtendedAt commaProj)

universe w

namespace InfinityFoundations

open InfinityCat

variable {C : SSet.{w + 1}} [SSet.Quasicategory C]

omit [SSet.Quasicategory C] in
/-- Diagrams of spaces have colimits along the vertices of a small simplicial set. -/
theorem hasColimitsAlong_vertex [∀ n, Small.{w} (C.obj n)] (x : C.op _⦋0⦌)
    (F : (Δ[0] : SSet.{w + 1}) ⟶ SSet.kanComplexNerve.{w}) :
    HasColimitsAlong (SSet.const x) F := fun d ↦ by
  have : ∀ n, Small.{w} (C.op.obj n) := fun n ↦ inferInstanceAs (Small.{w} (C.obj _))
  have : ∀ n, Small.{w} ((Δ[0] : SSet.{w + 1}).obj n) := fun n ↦
    small_map SSet.stdSimplex.objEquiv
  obtain ⟨k, e, hk, he⟩ := hasColimitsOfShape_kanComplexNerve
    (small_baseChange_slice (SSet.const x) hasSmallSimplices_of_small d)
    (commaProj (SSet.const x) d ≫ F)
  exact ⟨k, e, hk.trans (Category.assoc _ _ _), isColimitCocone_iff_isColimitCylinder.1 he⟩

/-- The values of a Yoneda embedding are representable. -/
theorem isRepresentable_app_of_isYonedaEmbedding {j : C ⟶ SSet.presheaves.{w} C}
    (hj : IsYonedaEmbedding j) (c : C _⦋0⦌) :
    SSet.presheaves.IsRepresentable (j.app _ c) := by
  have : SSet.Quasicategory SSet.kanComplexNerve.{w} := SSet.quasicategory_kanComplexNerve
  obtain ⟨v, -, hm, hi⟩ :=
    exists_stronglyInitial_classified j hj (SSet.opObjEquiv.symm c)
  let X := j.app _ c
  let π : altSliceUnder SSet.kanComplexNerve.point.{w} ⟶ SSet.kanComplexNerve.{w} :=
    altSlice.forget _
  obtain ⟨a, b, hba, hab⟩ := exists_classifiedFibration_elements X
  let Z := SSet.baseChange.complex π (SSet.homOfVertex X)
  let e : (Z : SSet.{w + 1}) ≅ classifiedFibration (SSet.homOfVertex X) :=
    (SSet.baseChange.isPullback π (SSet.homOfVertex X)).flip.isoPullback
  let e' : classifiedFibration (SSet.homOfVertex X) ≅ SSet.presheaves.elements X :=
    ⟨b, a, hba, hab⟩
  exact ⟨(e ≪≫ e').hom.app _ ⟨_, hm⟩, IsStronglyInitial.isHomInitial
    ((isStronglyInitial_app_iff_of_isIso (e ≪≫ e').hom _).2 hi)⟩

/-- A Yoneda embedding is dense: every presheaf is the colimit of the representables over it. -/
theorem isExtendedAt_proj_of_isYonedaEmbedding [∀ n, Small.{w} (C.obj n)]
    [SSet.Quasicategory (SSet.presheaves.{w} C)] {j : C ⟶ SSet.presheaves.{w} C}
    (hj : IsYonedaEmbedding j) (X : (SSet.presheaves.{w} C) _⦋0⦌) :
    IsExtendedAt (SSet.mapCollage.IsSource j) (SSet.mapCollage.proj j)
      ((SSet.mapCollage.inclBase j).app _ X) := by
  have : SSet.Quasicategory SSet.kanComplexNerve.{w} := SSet.quasicategory_kanComplexNerve
  refine isExtendedAt_proj_of_corepresented
    (fun k z θ ↦ isColimitCylinder_of_isWeakEquivalence_points k z θ) j (fun x ↦ ?_) X
  obtain ⟨v, hm, hi, η, hη, hu⟩ := exists_corepresented hj hasColimitsAlong_vertex
    (fun k z θ ↦ isColimitCylinder_of_isWeakEquivalence_points k z θ) x
  exact ⟨_, v, hm, hi, η, hη, hu⟩

end InfinityFoundations
