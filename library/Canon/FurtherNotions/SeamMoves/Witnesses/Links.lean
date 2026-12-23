/-
Moves between markings by straight triangles as moves between pants decompositions with seams.
-/
import Canon.Lemmas.FurtherTheory.GraphMarking.SeamMoves
import Canon.Lemmas.FurtherNotions.SeamMoves
import Canon.Lemmas.FurtherNotions.SeamMovesTests.Pants
import Canon.Surface.LegoGraph.Sanity

/-!
# Links to pants decompositions with seams

The markings by straight triangles are the standard pants decompositions with seams, and the moves
between them correspond.

## Main results

* `FurtherNotions.SeamMoves.exists_isOfSeams`
* `FurtherNotions.SeamMoves.isBraidingMove_iff_seams`, `FurtherNotions.SeamMoves.isDehnTwistMove_iff_seams`
-/

open scoped Manifold ContDiff
open Set Surface FurtherTheory
open FurtherTheory.Marking (IsOfSeams)

noncomputable section

namespace FurtherNotions.SeamMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {M M' : FurtherTheory.Marking X IsStraightTriangle} {A A' : Surface.Marking X} {g n : ℕ}

/-- Every marking by straight triangles is a standard pants decomposition with seams. -/
theorem exists_isOfSeams (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n)
    (M : FurtherTheory.Marking X IsStraightTriangle) :
    ∃ A : Surface.Marking X, A.IsStandard ∧ IsOfSeams A M := by
  obtain ⟨A, rfl⟩ := (Marking.seamTriangleEquiv hS hgn).surjective M
  exact ⟨A.1, A.2, rfl, rfl, rfl, rfl⟩

/-- Braiding moves are those of pants decompositions with seams. -/
theorem isBraidingMove_iff_seams (h : IsOfSeams A M) (h' : IsOfSeams A' M') :
    IsBraidingMove M M' ↔ A.IsBraidingMove A' :=
  isBraidingMove_iff.trans (Marking.isBraidingMove_iff_of_seams h h')

/-- Twist moves are those of pants decompositions with seams. -/
theorem isDehnTwistMove_iff_seams [FiniteDimensional ℝ E] [T2Space S] (h : IsOfSeams A M)
    (h' : IsOfSeams A' M') : IsDehnTwistMove M M' ↔ A.IsTwistMove A' :=
  Marking.isTwistMove_iff_of_seams h h'

/-- Isotopic markings have isotopic seams. -/
theorem equiv_iff_seams (h : IsOfSeams A M) (h' : IsOfSeams A' M') :
    M ≈ M' ↔ A.toClass = A'.toClass := by
  refine Iff.trans ?_ (Quotient.eq (x := A) (y := A')).symm
  exact exists_congr fun _ => and_congr_right fun _ => Marking.isImage_iff_of_seams h h'

/-- The straight seams are those of the standard marking. -/
theorem isOfSeams_straight : IsOfSeams MarkingSanity.standardMarking straight :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The turned seams are those of its image under the half twist. -/
theorem isOfSeams_turned : IsOfSeams MarkingSanity.braidedMarking turned :=
  ⟨rfl, rfl, (image_congr fun _ _ => image_comp _ _ _).trans (image_image _ _ _).symm, rfl⟩

/-- The half twist leads from its image back to the straight seams. -/
theorem isBraidingMove_turned : IsBraidingMove turned straight :=
  (isBraidingMove_iff_seams isOfSeams_turned isOfSeams_straight).2
    LegoGraphSanity.isBraidingMove_braided

/-- The two markings of the pair of pants are not isotopic. -/
theorem not_equiv_turned : ¬ turned ≈ straight := fun h =>
  MarkingSanity.toClass_braidedMarking_ne
    ((equiv_iff_seams isOfSeams_turned isOfSeams_straight).1 h).symm

end FurtherNotions.SeamMoves
