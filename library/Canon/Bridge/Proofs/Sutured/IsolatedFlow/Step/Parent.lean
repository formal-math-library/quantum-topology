/-
From the flow of a cut to a straight piece with fingers and a flow along the sheet.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.ReachingRim
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Cut
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Fingers.FromCut
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Fingers.Piece
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Congr
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Straight

/-!
# The parent of a cut

A finger family ends at a sign with a sheet flow whose pattern makes domains vanish; scaled and
made straight across the sheet it is the sign of a piece with such a flow.  When thin cuts of
pieces of this kind give a property `R`, the flow of a cut of the parent gives a piece with `R`
at the end of a finger family, from which isolated flows pass back to the parent.

## Main results

* `Canon.Sutured.Piece.exists_slabPiece`
* `Canon.Sutured.Piece.hasIsolatedFlow_of_slabPiece`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [PreconnectedSpace N]
  {o : Manifold.Orientation (𝓡 3) N}
  {R : Piece N → (N → ℂ) → Prop} {P : Piece N} {φ : N → ℂ} {ε : ℝ}
  (hsaddle : ∀ {P : Piece N} {φ : N → ℂ}, P.IsSheet φ → P.MeetsEdge φ → P.HasReachingRim φ →
    P.filled = ∅ → ∃ S, P.IsFingerFamily φ S ∧ S 0 = P.sign ∧ P.IsCrossingSign φ (S 1) ∧
      ∃ G : SheetFlow o P.height (S 1) φ, G.HasVanishingPattern)
  (hslab : ∀ {Q : Piece N} {φ : N → ℂ} {v : N → EuclideanSpace ℝ (Fin 3)}, Q.IsSheet φ →
    Q.MeetsEdge φ → Q.filled = ∅ →
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) N)) →
    (∀ᶠ x in 𝓝ˢ (Q.sheet φ), φ x ∈ Complex.slitPlane ∧
      rateAlong v (fun y => (φ y).arg) x = 1) →
    (∀ᶠ x in 𝓝ˢ (Q.rim φ), rateAlong v Q.height x = 0 ∧ rateAlong v Q.sign x = 0) →
    ∀ G : SheetFlow o Q.height Q.sign φ, G.HasVanishingPattern →
      ∃ e > 0, ∀ δ ∈ Ioc 0 e, Q.IsAdmissibleWidth φ δ →
        HasIsolatedFlow o (Q.cutHeight φ δ) (Q.cutSign φ) → R Q φ)
include hsaddle hslab

/-- **The parent of a cut.**  From an isolated flow of a cut along a sheet with reaching rim comes
a piece with `R` at the end of a finger family, from which isolated flows pass back to the
parent. -/
theorem exists_slabPiece (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) (hr : P.HasReachingRim φ)
    (hf : P.filled = ∅) (hε : P.IsAdmissibleWidth φ ε)
    (hflow : HasIsolatedFlow o (P.cutHeight φ ε) (P.cutSign φ)) :
    ∃ Q : Piece N, Q.height = P.height ∧ R Q φ ∧
      (∃ T, P.IsFingerFamily φ T ∧ T 0 = P.sign ∧ T 1 = Q.sign) ∧
      (HasIsolatedFlow o Q.height Q.sign → HasIsolatedFlow o P.height P.sign) := by
  obtain ⟨S, hS, h0, hend, G, hG⟩ := hsaddle hφ hm hr hf
  obtain ⟨Q₁, c, hc, hh₁, hf₁, hs₁, hφ₁, -, T₁, hT₁, hT₁0, hT₁1⟩ := hS.exists_piece hend hφ
  obtain ⟨Q, v, hh₂, hf₂, hsgn, ⟨c', hc', hnear⟩, hφ₂, ⟨S₂, hS₂, hS₂0, hS₂1⟩, hv, hvS, hvR⟩ :=
    hφ₁.exists_straight
  have hh : Q.height = P.height := hh₂.trans hh₁
  have hrim : ∀ {A B : Piece N}, A.height = B.height → A.rim φ = B.rim φ := fun h => by
    simp [rim, h]
  have hS₂' : P.IsFingerFamily φ S₂ := hS₂.congr_height hh₁
  obtain ⟨T, hT, hT0, hT1⟩ := hT₁.exists_trans hS₂' (hT₁1.trans hS₂0.symm)
  obtain ⟨G₀, hG₀⟩ : ∃ G₀ : SheetFlow o Q.height (S 1) φ, G₀.HasVanishingPattern := by
    rw [hh]
    exact ⟨G, hG⟩
  obtain ⟨G', -, -, hG'⟩ := G₀.exists_ofSign (s' := Q.sign) Q.isCompactSide.contMDiff.continuous
    hφ.contMDiff.continuous hend.contMDiff Q.contMDiff_sign.continuous
    (fun x _ _ => by
      rw [(hsgn x).1, (hsgn x).2, hs₁]
      exact ⟨mul_pos_iff_of_pos_left hc, mul_eq_zero.trans (or_iff_right hc.ne')⟩)
    (mul_pos hc' hc) fun x _ _ hz => (hnear x (by simp [hs₁, hz])).mono fun y hy => by
      simp only [hy, hs₁, mul_assoc]
  have hmQ : Q.MeetsEdge φ := by
    unfold MeetsEdge sheet edge
    rw [hh]
    exact hm
  have hR : ∃ e > 0, ∀ δ ∈ Ioc 0 e, Q.IsAdmissibleWidth φ δ →
      HasIsolatedFlow o (Q.cutHeight φ δ) (Q.cutSign φ) → R Q φ := by
    exact hslab hφ₂ hmQ (hf₂.trans hf₁) hv
      (by rwa [show Q.sheet φ = Q₁.sheet φ by simp [sheet, hh₂]])
      (by rw [hrim hh₂, hh₂]; exact hvR) G' (hG' hG₀)
  obtain ⟨hRQ, hback⟩ := hT.of_cut (Q := Q) (hT0.trans (hT₁0.trans h0)) (hT1.trans hS₂1) hh hφ
    hφ₂ hε  hR hflow
  exact ⟨Q, hh, hRQ, ⟨T, hT, hT0.trans (hT₁0.trans h0), hT1.trans hS₂1⟩, hback⟩

/-- If `R` gives an isolated flow, the flows of the children of a sheet with reaching rim give
one of the parent. -/
theorem hasIsolatedFlow_of_slabPiece (hR : ∀ Q φ, R Q φ → HasIsolatedFlow o Q.height Q.sign)
    (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) (hr : P.HasReachingRim φ) (hf : P.filled = ∅)
    (hε : P.IsAdmissibleWidth φ ε)
    (H : ∀ P', P.IsChildOfWidth φ ε P' → HasIsolatedFlow o P'.height P'.sign) :
    HasIsolatedFlow o P.height P.sign := by
  obtain ⟨Q, -, hRQ, -, hback⟩ :=
    exists_slabPiece  hsaddle hslab hφ hm hr hf hε (.cut hφ hε H)
  exact hback (hR Q φ hRQ)

end Canon.Sutured.Piece

end
