/-
The Lego–Teichmüller game: connectedness for every surface, proved.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.Bridge
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.Connected
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.Existence
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.Subdivisions
import Canon.FurtherTheorems.MaximalMarkings.Statements

/-!
# The Lego–Teichmüller game on every surface: proof

* `FurtherTheorems.MaximalMarkings.moves_connected_proved`: the complex of maximal markings is
  connected, and so is the part of it that consists of the subdivisions of a marking.
-/

open scoped Manifold ContDiff
open Surface

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- **Bakalov and Kirillov: connectedness for every surface**, proved.

Route: the source compares this complex with that of all markings, for which it uses that the
complex of cut systems is connected (Hatcher–Thurston, Harer) and that braidings and twists generate
the mapping class group of a holed sphere (Birman); its lemma on subdivisions, the second claim, is
left to the reader.  Departure: maximal markings are joined directly
(`FurtherTheorems.MaximalMarkings.isJoined`).  Cuts next to discs and annuli are removed
(`FurtherTheorems.MaximalMarkings.exists_isReduced`).  Markings into pairs of pants are joined
(`FurtherTheorems.MaximalMarkings.isJoined_of_isPants`) because decompositions into pairs of pants with
seams are; the lemmas for the results above stand at `Surface.legoGraph_connected_proved`.  The
closed torus is `FurtherTheorems.MaximalMarkings.isJoined_of_torus`.  For the second claim
(`FurtherTheorems.MaximalMarkings.preconnected_subdivisions`) the cuts of a holed sphere are compared
like the diagonals of a polygon (`FurtherTheorems.MaximalMarkings.isRefinement`), and an induction
joins the subdivisions (`FurtherTheorems.MaximalMarkings.IsRefinement.joined`). -/
theorem moves_connected_proved (X : ESurface I S) :
    (SimpleGraph.fromEdgeSet (moves X)).Connected ∧ ∀ m : subdivisionOrder X,
      ((SimpleGraph.fromEdgeSet (cutMoves X)).induce (subdivisions m)).Preconnected := by
  refine ⟨SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ?_, preconnected_subdivisions⟩
  obtain ⟨M, hM⟩ := exists_isMaximal X
  refine ⟨hM.toClass, fun a => ?_⟩
  obtain ⟨N, hN, rfl⟩ := exists_toClass a
  exact (isJoined hM hN).reachable hM hN

end FurtherTheorems.MaximalMarkings
