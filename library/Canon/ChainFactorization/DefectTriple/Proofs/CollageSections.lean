/-
Sections over the collage and their maps into the relative nerve.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.LargeSections
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.OfNerveSection
import Canon.Bridge.Proofs.InfinityCat.Rectification.SectionMap

/-!
# Sections over a simplicial set in two forms

A section on a small simplicial set, lifted to the universe of the values, is a section over the
lifted simplicial set; both have the same map into the relative nerve.

## Main results

* `FieldTheoryResults.DefectTriple.sectionMap_toNerveSection`
-/

universe u

open CategoryTheory Simplicial Opposite
open InfinityCat InfinityCat.Rectification
open Canon (SegalGamma)
open Canon.RelativeExtension

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- A section over a lifted simplicial set and the small section it gives have the same map into
the relative nerve. -/
theorem sectionMap_toNerveSection {X : SSet.{0}} {p : X ⟶ nerve SegalGamma}
    {G : FinPtd.{u} ⥤ SSet.{u}}
    (Φ : PartialSection (upMap.{u} p) (FinPtd.ofSegal.{u} ⋙ G) fun {_} _ ↦ True) :
    sectionMap Φ.toNerveSection = PartialSection.toMap Φ ≫ (segalReindexIso G).hom := by
  refine congrArg (· ≫ (segalReindexIso G).hom) ?_
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x⟩ ↦ ?_
  refine Canon.RelativeNerve.Simplex.ext rfl (Function.hfunext rfl fun j j' e ↦ ?_)
  obtain rfl : j = j' := eq_of_heq e
  refine heq_of_eq ?_
  refine (Φ.val_push _ _ trivial).symm.trans (Φ.val_congr ?_ _ trivial)
  exact (overMap_mk _ _ _).trans (congrArg (mk _ _) (Category.id_comp _))

end FieldTheoryResults.DefectTriple
