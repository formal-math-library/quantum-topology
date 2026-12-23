/-
A finger family to a crossing sign with a sheet flow whose pattern makes domains vanish.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.ReachingRim
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Fingers
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.NotchedFlow
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.NotchedSign
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Start
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Triples
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Vanishing

/-!
# Saddle patterns after fingers

Fingers make every circle of the rim cross, so there is a sheet flow.  Two notches in a strip at
each saddle make a flow in which every saddle is in a subdivided triple.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_vanishingPattern`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {P : Piece N} {φ : N → ℂ}

/-- A crossing sign with zeros on all circles has, after fingers, a sheet flow whose pattern
makes domains vanish. -/
private theorem exists_notched (o : Manifold.Orientation (𝓡 3) N) (hφ : P.IsSheet φ)
    {s : N → ℝ} (hs : P.IsCrossingSign φ s)
    (hzero : ∀ x ∈ P.rim φ, ∃ z ∈ connectedComponentIn (P.rim φ) x, s z = 0)
    (hm : P.MeetsEdge φ) :
    ∃ s', P.IsFingerMove φ univ s s' ∧
      ∃ G' : SheetFlow o P.height s' φ, G'.HasVanishingPattern := by
  have hmeet : ∀ x ∈ P.sheet φ,
      ∃ q ∈ connectedComponentIn (P.sheet φ) x, P.height q = 0 ∧ s q = 0 := fun x hx => by
    obtain ⟨y, hy, hy0⟩ := hm x hx
    have hyr : y ∈ P.rim φ := ⟨hy0, (connectedComponentIn_subset _ _ hy).2⟩
    obtain ⟨q, hq, hq0⟩ := hzero y hyr
    refine ⟨q, ?_, (connectedComponentIn_subset _ _ hq).1, hq0⟩
    rw [connectedComponentIn_eq hy]
    exact connectedComponentIn_mono y
      (show P.rim φ ⊆ P.sheet φ from fun p hp => ⟨hp.1.ge, hp.2⟩) hq
  obtain ⟨G⟩ := hφ.exists_sheetFlow o hs.contMDiff hs.crossing hmeet
  obtain ⟨θ, hθ⟩ := exists_isFlowOf G.contMDiff_field
  obtain ⟨F⟩ := G.exists_stripFamily hφ hs.contMDiff hθ
  obtain ⟨ε, hc, hε, s', hmove, hzero', hrate, hsign, htop, hbot⟩ :=
    F.exists_notchedSign hφ hs hzero F.eventually_isCentred
  obtain ⟨G', e, hG⟩ :=
    F.exists_isNotched hφ hε hc hmove.isCrossingSign.contMDiff hrate hsign htop hbot
  exact ⟨s', hmove, G', (hG.isSubdivided hφ hmove.isCrossingSign.contMDiff).hasVanishingPattern hφ
    hmove.isCrossingSign.contMDiff hzero'⟩

/-- **The saddle pattern of a sheet with reaching rim.**  Fingers lead to a crossing sign with a
sheet flow whose pattern makes domains vanish. -/
theorem IsSheet.exists_vanishingPattern (o : Manifold.Orientation (𝓡 3) N) (hφ : P.IsSheet φ)
    (hm : P.MeetsEdge φ) (hr : P.HasReachingRim φ) :
    ∃ S, P.IsFingerFamily φ S ∧ S 0 = P.sign ∧ P.IsCrossingSign φ (S 1) ∧
      ∃ G : SheetFlow o P.height (S 1) φ, G.HasVanishingPattern := by
  obtain ⟨s, hmove, hzero⟩ := hr.exists_fingerMove_crossings hφ
  obtain ⟨s', hmove', hG⟩ := exists_notched o hφ hmove.isCrossingSign hzero hm
  obtain ⟨S₁, hS₁, h10, h11⟩ := hmove.exists_family
  obtain ⟨S₂, hS₂, h20, h21⟩ := hmove'.exists_family
  obtain ⟨S, hS, h0, h1⟩ := hS₁.exists_trans hS₂ (h11.trans h20.symm)
  obtain rfl : S 1 = s' := h1.trans h21
  exact ⟨S, hS, h0.trans h10, hmove'.isCrossingSign, hG⟩

end Canon.Sutured.Piece

end
