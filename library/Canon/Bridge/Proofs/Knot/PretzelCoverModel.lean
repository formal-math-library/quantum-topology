/-
The root cover of a pretzel knot with three odd parameters.
-/
import Canon.Bridge.Proofs.Knot.PretzelCoverDiffeomorph
import Canon.Knot.Pretzel
import Canon.Lemmas.Knot.DiagramUnique
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.PretzelCover.KnotDiagram

/-!
# The root cover of a pretzel knot is three refilled fibres

A knot `P(p, q, r)` with odd parameters is isotopic, up to its direction, to a knot on the branch
set of the mirrored parameters for a small `σ`; so its double root cover is diffeomorphic to the
glued space.

## Main results

* `Knot.IsPretzel.exists_diffeomorph_rootCover`.
-/

open Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

open PretzelCover

/-- **The root cover of a pretzel knot with three odd parameters.** -/
theorem IsPretzel.exists_diffeomorph_rootCover {p q r : ℤ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsPretzel [p, q, r] K)
    (hp : Odd p) (hq : Odd q) (hr : Odd r) (C : CutOut K) :
    ∃ (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1),
      letI := chartedSpace (p := mirrored ![p, q, r]) hσ hσ1
      Nonempty (space σ (mirrored ![p, q, r]) ≃ₘ⟮𝓡 3, 𝓡 3⟯ C.rootCover 2) := by
  have hodd : ∀ i, Odd (![p, q, r] i) := fun i => by fin_cases i <;> assumption
  obtain ⟨σ₀, hσ₀, hσ₀1, hσall⟩ := exists_isPretzel_branchSet hodd
  obtain ⟨L, ⟨o', ho'⟩, hL⟩ := hσall (σ₀ / 2) (by linarith) (by linarith)
  refine ⟨σ₀ / 2, by linarith, by linarith, ?_⟩
  obtain ⟨o, ho⟩ := h
  rcases ho.isotopicB_or_reverse ho' with hi | hi
  · exact nonempty_diffeomorph_rootCover (by linarith) (by linarith) hL hi.symm C
  · refine nonempty_diffeomorph_rootCover (by linarith) (by linarith) ?_ hi.symm C
    rw [Link.carrier_reverse, hL]

end Knot
