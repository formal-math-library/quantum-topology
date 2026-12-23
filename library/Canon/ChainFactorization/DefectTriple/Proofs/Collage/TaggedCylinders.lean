/-
Cofinal cylinders for the unions of tagged pieces.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.SelectionCylinders
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.TaggedShapes
import Canon.Lemmas.FieldTheoryResults.DefectTriple.TaggedSelections

/-!
# Cofinal cylinders for unions of tagged pieces

At every family of unions of tagged pieces a map onto one index lifts with a cylinder that is
cofinal on split unions.  With the small contractible shapes of split unions this lets algebras
on split unions extend symmetric monoidally to all unions of tagged pieces.

See more: Lurie, *Higher algebra*, proof of Theorem 3.1.2.3.

## Main results

* `FieldTheoryResults.DefectTriple.exists_lift_hasCofinalCylinder_taggedProj`
-/

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.DiskKanExtension

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ}

/-- **Maps onto one index lift at tagged families with cofinal cylinders on split unions.** -/
theorem exists_lift_hasCofinalCylinder_taggedProj (x : (taggedNerve d n) _⦋0⦌)
    (f : NFin.{1} _⦋1⦌) (hf : NFin.δ 1 f = (taggedProj d n).app _ x)
    (hf₀ : NFin.δ 0 f = NFin.pt 1) :
    ∃ e : (taggedNerve d n) _⦋1⦌, (taggedNerve d n).δ 1 e = x ∧
      (taggedProj d n).app _ e = f ∧ IsCoCartesianEdge (taggedProj d n) e ∧
      HasCofinalCylinder (taggedProj d n) IsSplitFamily e :=
  exists_lift_hasCofinalCylinder (TaggedCubes.hasSelections_points d n) TaggedCubes.IsSplit
    (fun h => TaggedCubes.isSplit_iff_of_isDisjointUnion h)
    (fun y hy => (isSmallContractibleShape_splitUnions y hy).2) x f hf hf₀

end FieldTheoryResults.DefectTriple

end
