/-
Framed presentations of the results of surgery along closures of bottom tangle words.
-/
import Canon.Bridge.Proofs.Diagram.ClosureLinkPresentation
import Canon.Bridge.Proofs.Diagram.SlicedColours
import Canon.Bridge.Proofs.Surgery.FramedPresentation
import Canon.Other.Proofs.Knot.Tangle.BottomTangleClosure

/-!
# Surgery along closures of bottom tangle words as framed presentations

A surgery along the closure of a bottom tangle word with zero linking matrix, the framings
changed to signs, is given in the other part of the library by the diagram of the word with these signs and
a framed link of space that presents every bundled copy of the result.

## Main results

* `Diagram.Sliced.IsClosureLink.exists_isFramedPresentation`
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Diagram.Sliced

variable {w : List (List Elementary)} {n : ℕ}
  {K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- A result of surgery on the closure of a word with zero linking matrix, with signs for
framings, is presented through the diagram of the word with these signs. -/
theorem IsClosureLink.exists_isFramedPresentation (h : IsClosureLink w n K)
    (h0 : bottomLinkingMatrix w n = 0) (ε : Fin n → ℤˣ)
    (hS : Kirby.IsSurgery { toLink := K.toLink, framing := fun i => (ε i : ℤ) } M o)
    {T : Canon.ClosedOrientedManifold 3}
    (hT : o.Diffeomorphic (Manifold.Orientation.ofOther T.orientation)) :
    ∃ L : Canon.SpatialFramedLink,
      h.1.toDiagram.IsFramedPresentation (fun i => (ε i : ℤ)) L ∧ T.IsPresentedBy L := by
  obtain ⟨L, F, e, hiso, hl, hf, hrep, -⟩ := h.exists_framedClosure fun i => (ε i : ℤ)
  have hfr : (fun i => K.framing i + (ε i : ℤ)) = fun i => (ε i : ℤ) :=
    funext fun i => by rw [h.2.1 i, h0, Matrix.zero_apply, zero_add]
  rw [hfr] at hiso
  refine ⟨F, ⟨fun i => ?_, h.1.hasZeroLinkingMatrix_toDiagram h0, hrep⟩,
    hS.isPresentedBy_other hT hiso hl hf⟩
  rcases Int.units_eq_one_or (ε i) with hi | hi <;> simp [hi]

end Diagram.Sliced

end
