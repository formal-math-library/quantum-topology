/-
The standard pieces in round pieces with given bands.
-/
import Canon.Lemmas.Clasper.AtlasUnique.Coords
import Canon.Lemmas.Clasper.RoundPiece.Piece

/-!
# The standard pieces in round pieces with given bands

The constituents of a clasper are round discs and annuli to which bands are attached along arcs of
their outer edge.  Such a piece contains a copy of the standard piece with the same bands, which
fills it but for small notches at the ends of the arcs.

## Main definitions and results

* `Clasper.roundPiece`: the round pieces.
* `Clasper.IsPieceMap`: embeddings of the standard piece in the round piece.
* `Clasper.exists_isPieceMap_of_slit`: they exist, with three bands given in their order.
-/

open Set Function Filter Metric Manifold
open scoped ContDiff Topology

noncomputable section

namespace Clasper

variable {nl nd nn : ℕ}

/-- The round piece at a constituent: the annulus `1/2 ≤ |ζ| ≤ 1` for a leaf, the closed unit disc
for a disk-leaf and for a node. -/
def roundPiece : Fin nl ⊕ Fin nd ⊕ Fin nn → Set ℂ :=
  Sum.elim (fun _ => closedBall 0 1 \ ball 0 (1 / 2)) fun _ => closedBall 0 1

/-- The map `σ` is an orientation-preserving embedding of the standard piece at a constituent in the
round piece, and the points of the round piece which it misses lie in `V`. -/
structure IsPieceMap (c : Fin nl ⊕ Fin nd ⊕ Fin nn) (V : Set ℂ) (σ : ℂ → ℂ) : Prop where
  /-- The map is smooth. -/
  contDiffAt : ∀ z ∈ piecePlane c, ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ σ w
  /-- The map preserves orientation. -/
  det_pos : ∀ z ∈ piecePlane c, 0 < (fderiv ℝ σ z).det
  /-- The map is injective. -/
  injOn : InjOn σ (piecePlane c)
  /-- The map goes to the round piece. -/
  mapsTo : MapsTo σ (piecePlane c) (roundPiece c)
  /-- The missing points lie in `V`. -/
  exists_eq : ∀ ζ ∈ roundPiece c, ζ ∉ V →
    ∃ z ∈ piecePlane c, σ z = ζ ∧ (‖ζ‖ < 1 → z ∈ interior discPlane)

variable {β : Fin 3 → ℂ → ℂ} {V : Set ℂ}

/-- An embedding of the standard piece, for bands attached in a given order. -/
theorem exists_isPieceMap_of_slit (c : Fin nl ⊕ Fin nd ⊕ Fin nn)
    (hβ : ∀ k, IsBandGerm (β k))
    (hslit : ∀ k, ∀ z ∈ endChord, β k z ∈ Complex.slitPlane)
    (hord : ∀ z ∈ endChord, ∀ z' ∈ endChord,
      (β 2 z).arg < (β 0 z').arg ∧ (β 0 z).arg < (β 1 z').arg)
    (hV : IsOpen V) (hVc : ∀ k, ∀ z ∈ endChord, |z.im| = 21 / 10 → β k z ∈ V) :
    ∃ σ, IsPieceMap c V σ ∧
      ∀ k, ∀ z ∈ endChord, ∀ᶠ w in 𝓝 z, σ (slotDir k * w) = β k w := by
  rcases c with l | c
  · obtain ⟨σ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_pieceMap (a := 99 / 200) (b := 1 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hβ hslit hord hV hVc
    have hn : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 8 / 5 → ‖σ z‖ = 99 / 200 + 1 / 100 * ‖z‖ := fun z h0 hz => by
      rw [h3 z hz, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)]
    have hne : ∀ z ∈ piecePlane (nd := nd) (nn := nn) (Sum.inl l), z ≠ 0 := fun z hz h =>
      hz.2 (by simp [h])
    refine ⟨σ, ⟨fun z hz => ?_, fun z hz => (h1 z (hne z hz)).2, h2.mono hne, fun z hz => ?_,
      fun ζ hζ hζV => ?_⟩, h5⟩
    · filter_upwards [isOpen_compl_singleton.mem_nhds (hne z hz)] with w hw using (h1 w hw).1
    · have hz2 : 1 / 2 ≤ ‖z‖ := by simpa using hz.2
      refine ⟨mem_closedBall_zero_iff.2 (h6 z hz.1), fun h => ?_⟩
      rw [mem_ball_zero_iff] at h
      rcases hz2.eq_or_lt with h' | h'
      · rw [hn z (hne z hz) (by linarith), ← h'] at h
        norm_num at h
      · linarith [(h4 z (hne z hz) (1 / 2) ⟨by norm_num, by norm_num⟩).1 h']
    · have hζ2 : 1 / 2 ≤ ‖ζ‖ := by simpa using hζ.2
      obtain ⟨z, hz, h0, rfl, hzi⟩ := h7 ζ (by linarith) (mem_closedBall_zero_iff.1 hζ.1) hζV
      refine ⟨z, ⟨hz, fun h => ?_⟩, rfl, hzi⟩
      rw [mem_ball_zero_iff] at h
      rw [hn z h0 (by linarith)] at hζ2
      linarith
  · obtain ⟨σ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_pieceMap (a := 0) (b := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hβ hslit hord hV hVc
    have hlin : ∀ z : ℂ, ‖z‖ ≤ 8 / 5 → σ z = (1 / 3 : ℂ) * z := fun z hz => by
      rw [h3 z hz]
      rcases eq_or_ne z 0 with rfl | h0
      · simp
      · rw [zero_add, mul_div_assoc, div_self (norm_ne_zero_iff.2 h0), mul_one, Complex.real_smul]
        norm_num
    have hev : σ =ᶠ[𝓝 0] fun z => (1 / 3 : ℂ) * z := by
      filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 8 / 5 by norm_num)] with z hz
        using hlin z (mem_ball_zero_iff.1 hz).le
    have hl : HasDerivAt (fun z : ℂ => (1 / 3 : ℂ) * z) (1 / 3) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (1 / 3 : ℂ)
    have h00 : σ 0 = 0 := by simp [hlin 0 (by norm_num)]
    have hne : ∀ z, z ≠ 0 → σ z ≠ 0 := fun z hz h => by
      have h0 := norm_pos_iff.2 hz
      have := (h4 z hz (min (‖z‖ / 2) 1) ⟨lt_min (by linarith) one_pos,
        (min_le_right _ _).trans (by norm_num)⟩).1 ((min_le_left _ _).trans_lt (by linarith))
      rw [h, norm_zero] at this
      linarith [lt_min (half_pos h0) one_pos]
    refine ⟨σ, ⟨fun z _ => ?_, fun z _ => ?_, fun z _ w _ h => ?_, fun z hz =>
      mem_closedBall_zero_iff.2 (h6 z hz), fun ζ hζ hζV => ?_⟩, h5⟩
    · rcases eq_or_ne z 0 with rfl | h0
      · filter_upwards [hev.eventuallyEq_nhds] with w hw
          using (contDiff_const.mul contDiff_id).contDiffAt.congr_of_eventuallyEq hw
      · filter_upwards [isOpen_compl_singleton.mem_nhds h0] with w hw using (h1 w hw).1
    · rcases eq_or_ne z 0 with rfl | h0
      · rw [hev.fderiv_eq]
        exact det_fderiv_pos_of_hasDerivAt hl (by norm_num)
      · exact (h1 z h0).2
    · by_cases hz : z = 0
      · subst hz
        by_contra hw
        exact hne w (Ne.symm hw) (h.symm.trans h00)
      · by_cases hw : w = 0
        · subst hw
          exact absurd (h.trans h00) (hne z hz)
        · exact h2 hz hw h
    · rcases eq_or_ne ζ 0 with rfl | h0
      · have h : (0 : ℂ) ∈ interior discPlane := by
          rw [interior_discPlane]
          simp
        exact ⟨0, interior_subset h, h00, fun _ => h⟩
      · obtain ⟨z, hz, -, hzζ, hzi⟩ := h7 ζ (norm_pos_iff.2 h0) (mem_closedBall_zero_iff.1 hζ) hζV
        exact ⟨z, hz, hzζ, hzi⟩

end Clasper
