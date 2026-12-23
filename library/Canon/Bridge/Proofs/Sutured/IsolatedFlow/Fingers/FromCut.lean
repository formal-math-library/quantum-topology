/-
From the isolated flow of a cut to the piece with a finger sign, and back to the piece.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Fingers.Transfer

/-!
# The cut of a piece with fingers

As isolated flows pass along transverse families of sides and signs, the isolated flow of a cut
of a piece gives one of a thin cut of the piece with the sign at the end of a finger family,
and a flow of the latter piece gives one of the piece.  So a step backwards along a sheet may be
taken after the fingers are made.

## Main results

* `Canon.Sutured.Piece.IsFingerFamily.of_cut`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [PreconnectedSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {P : Piece N} {φ : N → ℂ} {ε : ℝ}

/-- Let a finger family lead from the sign of `P` to that of a piece `Q` with the same side and
sheet, and let `R` hold as soon as the thin cuts of `Q` have isolated flows.  If a cut of `P` of
admissible width has an isolated flow, `R` holds and isolated flows pass from `Q` to `P`. -/
theorem IsFingerFamily.of_cut {Q : Piece N} {R : Prop}
    {T : ℝ → N → ℝ} (hT : P.IsFingerFamily φ T) (h0 : T 0 = P.sign) (h1 : T 1 = Q.sign)
    (hQh : Q.height = P.height) (hφ : P.IsSheet φ) (hQφ : Q.IsSheet φ)
    (hε : P.IsAdmissibleWidth φ ε)
    (hR : ∃ e > 0, ∀ δ ∈ Ioc 0 e, Q.IsAdmissibleWidth φ δ →
      HasIsolatedFlow o (Q.cutHeight φ δ) (Q.cutSign φ) → R)
    (hflow : HasIsolatedFlow o (P.cutHeight φ ε) (P.cutSign φ)) :
    R ∧ (HasIsolatedFlow o Q.height Q.sign → HasIsolatedFlow o P.height P.sign) := by
  obtain ⟨e, he, hQe⟩ := hR
  obtain ⟨η, hη, hTη⟩ := hT.exists_width_hasIsolatedFlow hφ (o := o) 
  obtain ⟨δ, hd, hQd⟩ := hQφ.exists_isAdmissibleWidth (lt_min (lt_min he hη) hε.1)
  have hδe : δ ∈ Ioc 0 e := ⟨hQd.1, hd.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hδη : δ ∈ Ioc 0 η := ⟨hQd.1, hd.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hδε : δ ∈ Ioc 0 ε := ⟨hQd.1, hd.trans (min_le_right _ _)⟩
  have hheight : Q.cutHeight φ δ = P.cutHeight φ δ := by
    funext x
    simp [cutHeight, hQh]
  refine ⟨hQe δ hδe hQd ?_, fun hQflow => ?_⟩
  · have h := hTη δ hδη (hε.2 δ hδε).1
      (by rw [h0]; exact hε.hasIsolatedFlow_of_mem hφ.contMDiff  hδε hflow)
    rw [hheight, show Q.cutSign φ = fun x => cutGauge φ x * T 1 x - P.height x * (φ x).im by
      funext x; simp [cutSign, h1, hQh]]
    exact h
  · have h := HasIsolatedFlow.of_family (H := fun _ => P.height) (S := fun t => T (1 - t))
      (P.isCompactSide.contMDiff.comp contMDiff_snd)
      (hT.contMDiff.comp (((contMDiff_const (c := (1 : ℝ))).sub contMDiff_fst).prodMk contMDiff_snd))
      (fun _ _ => P.isCompactSide) (fun t _ => hT.transverse (1 - t))
      (by simpa [h1, hQh] using hQflow)
    simpa [h0] using h

end Canon.Sutured.Piece

end
