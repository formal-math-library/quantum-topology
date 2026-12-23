/-
The piece with the sign at the end of a finger family.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FingerFamily
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Scaled

/-!
# The piece at the end of a finger family

A sign that crosses the rim becomes, multiplied by a large constant, the sign of a piece with the
same side and the same sheet, and a finger family leads to it.

## Main results

* `Canon.Sutured.Piece.IsFingerFamily.exists_piece`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ} {V W : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [IsManifold (𝓡 3) ∞ N] in
/-- A map that is a submersion at a point stays one after a linear surjection. -/
private theorem surjective_mfderiv_comp_clm {G : N → V} {x : N}
    (hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) G x) {L : V →L[ℝ] W} (hL : Surjective L)
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, W) (fun y => L (G y)) x) := by
  rw [show (fun y => L (G y)) = L ∘ G from rfl,
    mfderiv_comp x L.differentiableAt.mdifferentiableAt hG, L.mfderiv_eq]
  exact hL.comp h

omit [IsManifold (𝓡 3) ∞ N] in
/-- A positive multiple of a crossing sign crosses. -/
theorem IsCrossingSign.const_mul {s : N → ℝ} (hs : P.IsCrossingSign φ s)
    (hI : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im) {c : ℝ} (hc : 0 < c) :
    P.IsCrossingSign φ fun y => c * s y where
  contMDiff := contMDiff_const.mul hs.contMDiff
  transverse x hx h0 := by
    exact surjective_mfderiv_comp_clm
      ((P.isCompactSide.contMDiff.prodMk_space hs.contMDiff x).mdifferentiableAt (by simp))
      (L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (fun p => ⟨(p.1, p.2 / c), by simp [mul_div_cancel₀ _ hc.ne']⟩)
      (hs.transverse x hx ((mul_eq_zero.1 h0).resolve_left hc.ne'))
  crossing x hx h0 := by
    exact surjective_mfderiv_comp_clm
      ((P.isCompactSide.contMDiff.prodMk_space (hs.contMDiff.prodMk_space hI) x).mdifferentiableAt
        (by simp))
      (L := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((c • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
      (fun p => ⟨(p.1, p.2.1 / c, p.2.2), by simp [mul_div_cancel₀ _ hc.ne']⟩)
      (hs.crossing x hx ((mul_eq_zero.1 h0).resolve_left hc.ne'))

/-- A finger family that ends at a crossing sign goes on to the sign of a piece with the same side
and sheet, a positive multiple of that crossing sign. -/
theorem IsFingerFamily.exists_piece {S : ℝ → N → ℝ} (hS : P.IsFingerFamily φ S)
    (hend : P.IsCrossingSign φ (S 1)) (hφ : P.IsSheet φ) :
    ∃ (Q : Piece N) (c : ℝ), 0 < c ∧ Q.height = P.height ∧ Q.filled = ∅ ∧
      Q.sign = (fun x => c * S 1 x) ∧ Q.IsSheet φ ∧ Q.IsCrossingSign φ Q.sign ∧
      ∃ T, P.IsFingerFamily φ T ∧ T 0 = S 0 ∧ T 1 = Q.sign := by
  have hI : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  obtain ⟨Q, c, hc, hQh, hQs, hQf⟩ := exists_piece_of_transverse P.isCompactSide P.isConnected
    hend.contMDiff hend.transverse
  set a : ℝ → ℝ := fun t => 1 + Real.smoothTransition t * (c - 1) with ha
  have hapos : ∀ t, 0 < a t := fun t => by
    have h : a t = (1 - Real.smoothTransition t) * 1 + Real.smoothTransition t * c := by
      simp only [ha]; ring
    rw [h]
    rcases (Real.smoothTransition.nonneg t).eq_or_lt with h0 | h0
    · rw [← h0]; norm_num
    · nlinarith [Real.smoothTransition.le_one t]
  have hscale : P.IsFingerFamily φ fun t x => a t * S 1 x :=
    { contMDiff := (((contDiff_const (c := (1 : ℝ))).add (Real.smoothTransition.contDiff.mul
        contDiff_const)).contMDiff.comp contMDiff_fst).mul (hend.contMDiff.comp contMDiff_snd)
      eq_zero := fun t ht => by
        simp [ha, Real.smoothTransition.zero_of_nonpos ht]
      eq_one := fun t ht => by
        simp [ha, Real.smoothTransition.one_of_one_le ht]
      transverse := fun t => (hend.const_mul hI (hapos t)).transverse
      allowed := fun t x hx h0 => (hend.const_mul hI (hapos t)).exists_allowed hI hx h0 }
  obtain ⟨T, hT, hT0, hT1⟩ := hS.exists_trans hscale
    (funext fun x => by simp [ha])
  have hsign : Q.sign = fun x => c * S 1 x := hQs
  have hcross : P.IsCrossingSign φ Q.sign := hsign ▸ hend.const_mul hI hc
  refine ⟨Q, c, hc, hQh, hQf, hsign, ⟨hφ.contMDiff, ?_, ?_, ?_, ?_, ?_⟩, ⟨hcross.contMDiff, ?_, ?_⟩,
    T, hT, hT0, hT1.trans ?_⟩
  · rw [hQh]; exact hφ.norm_eq_one
  · rw [hQh]; exact hφ.regular
  · rw [hQh]; exact hφ.transverse
  · intro x hx hs h1
    rw [hQh] at hx ⊢
    exact hcross.crossing x ⟨hx, h1⟩ hs
  · simp [hQf]
  · rw [hQh]; exact hcross.transverse
  · intro x hx h0
    rw [hQh]
    exact hcross.crossing x ⟨hQh ▸ hx.1, hx.2⟩ h0
  · rw [hsign]
    funext x
    simp [ha]

end Canon.Sutured.Piece

end
