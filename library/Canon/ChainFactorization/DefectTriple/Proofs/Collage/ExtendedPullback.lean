/-
Functors extended by colimits pull back along maps with cofinal slices.
-/
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Monoidal
import Canon.ChainFactorization.DefectTriple.Proofs.KanMembers
import Canon.ChainFactorization.DefectTriple.Proofs.SliceCofinal
import Canon.HomologyTheories.Proofs.Parametrised.SectionNaturality

/-!
# Extended functors along maps with cofinal slices

A map over finite pointed sets whose slices at the vertices without the property are cofinal
carries functors extended by colimits from vertices with a property to such functors.

See more: Lurie, *Higher topos theory*, Propositions 4.1.1.8 and 4.3.2.8.

## Main results

* `FieldTheoryResults.DefectTriple.hasSectionColimit_comp_of_isCofinal`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification HomologyTheories
open Canon.RelativeExtension
open FactorizationHomology.Bridge (HasSectionColimit)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {X X' V : SSet.{u}} {π : X ⟶ NFin.{u}} {π' : X' ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}
  {P : X _⦋0⦌ → Prop} {P' : X' _⦋0⦌ → Prop} (j : X' ⟶ X) (hP : ∀ v, P' v → P (j.app _ v))

/-- Along a map with cofinal slices at a vertex the composite has a colimit cocone of sections
there exactly when the map has one at the image. -/
theorem hasSectionColimit_comp_of_isCofinal (hq : InfinityCat.IsSymmetricMonoidal q)
    (b : X ⟶ elements q)
    (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π)
    (hjb : ((j ≫ b) ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π')
    (x : X' _⦋0⦌) (hr : SSet.IsCofinal (sliceRestrict j hP x)) :
    HasSectionColimit P' (j ≫ b) hjb x ↔ HasSectionColimit P b hb (j.app _ x) := by
  obtain rfl : π' = j ≫ π := hjb.symm.trans (congrArg (j ≫ ·) hb)
  have : ∀ c, SSet.Quasicategory ((FinPtd.ofSegal.{u} ⋙ straighten q).obj c) := fun _ ↦
    quasicategory_straightenObj hq.isCoCartesianFibration _
  let Φ := sectionOfMap (b ≫ elementsToRelativeNerve q) hb
  refine Iff.trans (iff_of_eq (congrArg₂ SSet.IsColimitCylinder
    (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_) ?_))
    (b := SSet.IsColimitCylinder
      (sliceRestrict j hP x ▷ Δ[1] ≫ sliceCocone (π ≫ toSegalNerve) (P := P) Φ (j.app _ x) (𝟙 _))
      (vertexValue (π ≫ toSegalNerve) Φ (j.app _ x) (𝟙 _))) ?_
  · exact (restrictSection_sectionOfMap_val j _ hb
      ((Category.assoc j _ _).trans (congrArg (j ≫ ·) hb)) _).trans
        (congrArg (fun k => k.app m σ)
          (sliceCocone_restrictSection (p := π ≫ toSegalNerve) j hP Φ x (𝟙 _)))
  · exact restrictSection_sectionOfMap_val j _ hb
      ((Category.assoc j _ _).trans (congrArg (j ≫ ·) hb)) _
  · exact hr.isColimitCylinder_precomp_iff (ι₁_comp_sliceCocone Φ _ _)

end FieldTheoryResults.DefectTriple

end
