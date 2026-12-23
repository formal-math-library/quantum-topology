/-
The closures of the straight strand.
-/
import Canon.Lemmas.Aarhus.StraightStrand
import Canon.Lemmas.Aarhus.Closure.Unique
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts

/-!
# The closures of the straight strand

The straight string link on one strand closes to the unknot, and to no other knot.

* `Aarhus.straightStrand_closesTo_iff`: a knot is a closure of the straight strand if and only if
  it is isotopic to the unknot.
-/

open scoped Manifold

namespace Aarhus

/-- A knot is a closure of the straight string link on one strand if and only if it is isotopic to
the unknot. -/
theorem straightStrand_closesTo_iff {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    straightStrand.ClosesTo K ↔ K.IsotopicB Knot.unknot := by
  refine ⟨fun h => (h.isotopicB straightStrand_closesTo).trans
    Kontsevich.Invariance.unknot_isotopic_hump.symm, fun h => ?_⟩
  obtain ⟨hp, T, L, hT, h0, hL, hf⟩ := straightStrand_closesTo
  exact ⟨hp, T, L, hT, h0, (h.trans Kontsevich.Invariance.unknot_isotopic_hump).trans hL, hf⟩

end Aarhus
