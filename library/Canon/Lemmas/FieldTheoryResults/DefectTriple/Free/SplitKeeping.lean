/-
Sections on split families restricted to the morphisms that absorb no algebra colour.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Actions.AlgebraModuleRestriction

/-!
# Sections on split families and their non-absorbing parts

The sections on split families of colours of left modules that keep coCartesian morphisms are the
modules in two variables; restricting them to the morphisms that absorb no algebra colour forgets
the action and keeps the algebra and the underlying object (Lurie, *Higher algebra*, 4.2.1.13).

## Main definitions

* `FieldTheoryResults.DefectTriple.splitKeepingSections`
* `FieldTheoryResults.DefectTriple.restrictNonAbsorbing`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {V : SSet.{u}} (q : V ⟶ NFin.{u})

/-- The sections on split families that keep coCartesian morphisms. -/
abbrev splitKeepingSections : ((ihom (nerve SplitFamily.{u})).obj V).Subcomplex :=
  fullSections q (nerveMap splitInclusion.{u} ≫ moduleEnvelope)
    {s | ∀ e : (nerve SplitFamily.{u}) _⦋1⦌,
      IsCoCartesianEdge moduleEnvelope ((nerveMap splitInclusion.{u}).app _ e) →
        IsCoCartesianEdge q (((homVertexEquiv (nerve SplitFamily.{u}) V).symm s).app _ e)}

/-- The underlying split families of the non-absorbing morphisms. -/
abbrev nonAbsorbingInclusion : NonAbsorbing.{u} ⥤ SplitFamily.{u} :=
  wideSubcategoryInclusion nonAbsorbing

/-- Restriction to the morphisms that absorb no algebra colour. -/
def restrictNonAbsorbing :
    (splitKeepingSections q : SSet.{u}) ⟶ (NonAbsorbing.keepingSections q : SSet.{u}) :=
  SectionKan.restrict (nerveMap nonAbsorbingInclusion.{u}) rfl fun s hs _ => by
    intro a b f hf
    rw [homVertexEquiv_symm_pre_app]
    refine (congrArg (fun x => IsCoCartesianEdge q
      (((homVertexEquiv (nerve SplitFamily.{u}) V).symm s).app _ x))
        (nerveMap_app_mk₁ nonAbsorbingInclusion f)).mpr ?_
    exact hs _ ((congrArg (IsCoCartesianEdge moduleEnvelope) (nerveMap_app_mk₁ _ _)).mpr hf)

end FieldTheoryResults.DefectTriple

end
