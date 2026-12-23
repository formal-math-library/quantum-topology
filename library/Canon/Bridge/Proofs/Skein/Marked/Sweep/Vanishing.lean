/-
A link with a null square over a collar vanishes in the reduced algebra.
-/
import Canon.Bridge.Proofs.Skein.Marked.NullLoop.Existence
import Canon.Bridge.Proofs.Skein.Marked.Sweep.CollarArc
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Corner
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Cross
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Marks
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Slide
import Canon.Bridge.Proofs.Skein.Marked.Sweep.SweepDisc

/-!
# Null squares kill links

An arc with a null square is slid along the wall, swept across the disc of its null knot into the
collar, and there it kills the link.

## Main results

* `Skein.MarkedBridge.IsNullSquare.toReduced_mk_eq_zero`
-/

noncomputable section

open Set Canon Canon.Skein
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier}
  {α : Canon.Skein.StatedTangle S.punctured} {i : Fin α.numArcs} {δ : ℝ} {x : α.End → ℝ × ℝ}
  {w : ℝ → ℝ × ℝ} {Q : ℝ × ℝ → S.carrier × ℝ}

/-- Isotopic links have one class in the skein algebra. -/
theorem mk_eq_mk_of_isIsotopic (R : Type*) [CommRing R] (A : Rˣ)
    {α β : Canon.Skein.StatedTangle S.punctured} (hα : S.IsLink α) (hβ : S.IsLink β)
    (h : α.IsIsotopic β) :
    Canon.MarkedSurface.MarkedSkeinAlgebra.mk R A α hα =
      Canon.MarkedSurface.MarkedSkeinAlgebra.mk R A β hβ := by
  have he : TangleClass.mk α = TangleClass.mk β := Quotient.sound h
  simp only [Canon.MarkedSurface.MarkedSkeinAlgebra.mk, Canon.MarkedSurface.linkVector, he]
  rfl

/-- **A straightened link with a null square vanishes in the reduced algebra.** -/
theorem IsNullSquare.toReduced_mk_eq_zero (hq : IsNullSquare π α i x w Q)
    (hs : IsStraightened π α δ x) (hb : S.BoundaryMarked) (R : Type*) [CommRing R] (A : Rˣ)
    (hα : S.IsLink α) :
    S.toReducedSkeinAlgebra R A (Canon.MarkedSurface.MarkedSkeinAlgebra.mk R A α hα) = 0 := by
  have hend := hq.mem_collarEnds
  obtain ⟨a, b, P, ρ, g, G, hk⟩ := exists_isNullKnot hs hq
  obtain ⟨sA, sB, hm⟩ := exists_isMarks hs hk hend
  obtain ⟨χ, κ, d, τ₀, e, hχ, hχ', hχp, hχA, hχB, hκ, hd, hd8, hτ₀, hed, hei, heint, herim,
      hein, heform⟩ :=
    exists_sweepDisc hs hk hm.a_lt hm.lt hm.lt_b hm.deriv_first hm.deriv_last
  obtain ⟨y, v, R', tL, tR, ψ, hc⟩ := exists_isCorner hs.pos hs.lt_quarter hχ hχ' hχp hχA hχB
    hk.lt_a hm.a_lt hm.lt_b hk.b_lt hk.contDiff_depth hk.depth_of_le hk.depth_of_ge hk.depth_mem
    hm.descend hm.ascend hκ hd
  obtain ⟨G₁, h₁, hG₁⟩ := exists_slide hs hk hend hm hχ hc
  obtain ⟨G₂, h₂, hG₂⟩ := exists_cross hs hk hend hm hχp (strictMono_of_deriv_pos hχ').monotone
    hχA hχB hκ hd hd8 hτ₀ hed hei heint herim hein heform hc h₁ hG₁
  obtain ⟨arc, hband, hiso, hlink, harc, hG⟩ := h₂.exists_isIsotopic hb
  rw [mk_eq_mk_of_isIsotopic R A hα (hlink hα) hiso]
  refine hs.toReduced_mk_eq_zero hb R A (hlink hα) harc fun t ht => ?_
  have h := hG₂ t ht
  rw [← hG t ht] at h
  exact h

end Skein.MarkedBridge
