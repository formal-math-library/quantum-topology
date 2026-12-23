/-
Links of the other part of the library with an arc parallel to the boundary go into the boundary ideal.
-/
import Canon.Bridge.Proofs.Skein.Marked.Assembly
import Canon.Bridge.Proofs.Skein.Marked.ParallelDisc
import Canon.Bridge.Proofs.Skein.Marked.PinnedClass

/-!
# Parallel arcs of tangles under a correspondence of classes

A correspondence of classes which takes a link to the class of the lowered axis of good bands of
it takes back a link of the other part of the library with an arc parallel to the boundary to the class of a
link with an arc parallel to the boundary, when every system of framed curves is the middle axis
of good bands.

## Main results

* `Skein.MarkedBridge.linkSkein_mem_boundaryParallelSubmodule`.
-/

noncomputable section

open Set Canon Canon.Skein
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {B : Set S.carrier}

/-- **Parallel arcs of tangles give parallel arcs of links**, under a correspondence of classes
which takes a link to the class of the lowered axis of good bands of it. -/
theorem linkSkein_mem_boundaryParallelSubmodule (hB : IsDual S B)
    (o : Manifold.Orientation (𝓡∂ 2) S.carrier) (R : Type*) [CommRing R] (A : Rˣ)
    (e : MarkedLinkClass (𝓡∂ 2) B ≃* (S.linkClasses)ᵐᵒᵖ)
    (hgood : ∀ T : MarkedCurves S.carrier B,
      ∃ (c : Fin T.numLoops → ℝ × ℝ → S.carrier × ℝ) (a : Fin T.numArcs → ℝ × ℝ → S.carrier × ℝ),
        IsGoodParam B c a ∧ IsAxis B c a T.loop T.arc ∧
          ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, coreLevel B (a j) t = 0)
    (he : ∀ (T : MarkedCurves S.carrier B) (c : Fin T.numLoops → ℝ × ℝ → S.carrier × ℝ)
      (a : Fin T.numArcs → ℝ × ℝ → S.carrier × ℝ) (L : MarkedLink (𝓡∂ 2) B),
      IsGoodParam B c a → IsAxis B c a T.loop T.arc → L.1 = bandSystemSet c a →
        e (MarkedLinkClass.mk L) = .op (lowerClass hB (Quot.mk _ T)))
    (α : Canon.Skein.StatedTangle S.punctured) (h : S.IsLink α)
    (hp : S.HasBoundaryParallelArc α) :
    linkSkein o R A e (.op ⟨TangleClass.mk α, Submonoid.subset_closure ⟨α, h, rfl⟩⟩) ∈
      boundaryParallelSubmodule o B R A := by
  obtain ⟨T, hT, hdisc⟩ := exists_curves_hasBoundaryParallelArc hB h hp
  obtain ⟨c, a, hg, hax, h0⟩ := hgood T
  obtain ⟨c', a', hg', hax', hpar⟩ := hdisc c a hg hax h0
  set L : MarkedLink (𝓡∂ 2) B := ⟨bandSystemSet c' a', _, _, c', a', hg'.1, rfl⟩
  have hcl : lowerClass hB (Quot.mk _ T) =
      ⟨TangleClass.mk α, Submonoid.subset_closure ⟨α, h, rfl⟩⟩ :=
    Subtype.ext ((coe_lowerClass_mk hB T).trans (Quotient.sound hT))
  rw [← hcl, ← he T c' a' L hg' hax' rfl, linkSkein_apply]
  exact Submodule.subset_span ⟨L, hpar L rfl, rfl⟩

end Skein.MarkedBridge
