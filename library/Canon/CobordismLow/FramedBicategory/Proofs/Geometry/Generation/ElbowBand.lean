import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Elbows

/-!
# The seam at an evaluation is connected

The part of the evaluation after a given time, moved in time, is connected: it is made of two
graphs over an interval of times which meet where the elbow turns.

## Main results

* `CobordismLow.FramedModel.isPreconnected_ev_after`.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow.FramedModel

open Canon.Bord2 (IsRegularFunction sheet band elbowFn)

/-- The curve of the moved evaluation after a time before the turn of the elbow is connected. -/
theorem isPreconnected_ev_after (L : ℝ) {η : ℝ} (hη : 0 < η) :
    IsPreconnected {x : ℝ × Ambient |
      ((0 : ℝ), x) ∈ (ev.toSurface.translate 0 L).carrier ∧ x.1 ∈ Ioi (L - η)} := by
  set B := tangentialFraming isRegularFunction_elbowFn
  set I : Set ℝ := Ioc (-η) (1 / 2)
  have hpos : ∀ u ∈ I, 0 ≤ elbowFn u := fun u hu ↦ by
    rw [← Canon.Bord2.elbowFn_eq_zero_iff.2 (rfl : (1 / 2 : ℝ) = 1 / 2)]
    exact antitone_elbowFn hu.2
  have hle : ∀ u, 0 ≤ elbowFn u → u ≤ 1 / 2 := fun u hu ↦ by
    by_contra h
    have h0 : elbowFn u ≤ 0 := (antitone_elbowFn (not_le.1 h).le).trans_eq
      (Canon.Bord2.elbowFn_eq_zero_iff.2 rfl)
    exact (not_le.1 h).ne' (Canon.Bord2.elbowFn_eq_zero_iff.1 (le_antisymm h0 hu))
  let φ : ℝ → ℝ → ℝ × Ambient := fun ε u ↦
    (u + L, ((1 + ε * Real.sqrt (elbowFn u)) / 2) • Canon.firstAxis)
  have heq : {x : ℝ × Ambient |
      ((0 : ℝ), x) ∈ (ev.toSurface.translate 0 L).carrier ∧ x.1 ∈ Ioi (L - η)} =
      φ 1 '' I ∪ φ (-1) '' I := by
    ext x
    simp only [mem_ofPred_eq, mem_Ioi]
    constructor
    · rintro ⟨hx, hxt⟩
      simp only [FramedSurface.mem_translate, sub_zero] at hx
      obtain ⟨h0, he⟩ := B.mem_surface.1 hx
      simp only [bandCoords_apply, sheet, timeFn] at h0
      set y := Canon.firstCoord x.2 with hy
      set u := x.1 - L with hu'
      have hpos' : 0 ≤ elbowFn u := by nlinarith [sq_nonneg (2 * y - 1)]
      have hu : u ∈ I := ⟨by linarith, hle u hpos'⟩
      have hu2 : x.2 = y • Canon.firstAxis :=
        ((congrArg (fun p : SurfaceSpace ↦ p.2.2) he).symm.trans
          (by simp [bandEmbed_apply, bandCoords_apply, hy]))
      have hsq : (2 * y - 1) ^ 2 = elbowFn u := by linarith
      rcases le_total 0 (2 * y - 1) with h | h
      · refine Or.inl ⟨u, hu, Prod.ext (by simp [φ, hu']) ?_⟩
        change _ • Canon.firstAxis = x.2
        rw [hu2, ← hsq, Real.sqrt_sq h]
        ring_nf
      · refine Or.inr ⟨u, hu, Prod.ext (by simp [φ, hu']) ?_⟩
        change _ • Canon.firstAxis = x.2
        rw [hu2, ← hsq, Real.sqrt_sq_eq_abs, abs_of_nonpos h]
        ring_nf
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;>
        refine ⟨?_, show L - η < u + L by linarith [hu.1]⟩
      · have := B.bandEmbed_mem (q := ((0 : ℝ), (u, (1 + 1 * Real.sqrt (elbowFn u)) / 2))).2
          (by simp only [sheet, timeFn]; ring_nf; rw [Real.sq_sqrt (hpos u hu)]; ring)
        change ((0 : ℝ), (_ : ℝ × Ambient)) - (0, (L, 0)) ∈ bandCarrier _
        simpa [φ, bandEmbed_apply] using this
      · have := B.bandEmbed_mem (q := ((0 : ℝ), (u, (1 + -1 * Real.sqrt (elbowFn u)) / 2))).2
          (by simp only [sheet, timeFn]; ring_nf; rw [Real.sq_sqrt (hpos u hu)]; ring)
        change ((0 : ℝ), (_ : ℝ × Ambient)) - (0, (L, 0)) ∈ bandCarrier _
        simpa [φ, bandEmbed_apply] using this
  rw [heq]
  have hc : ∀ ε, IsPreconnected (φ ε '' I) := fun ε ↦ by
    refine isPreconnected_Ioc.image _ (Continuous.continuousOn ?_)
    have := Canon.Bord2.contDiff_elbowFn.continuous
    fun_prop
  have h12 : (1 / 2 : ℝ) ∈ I := ⟨by linarith, le_rfl⟩
  refine IsPreconnected.union (φ 1 (1 / 2)) ⟨_, h12, rfl⟩ ⟨_, h12, ?_⟩ (hc 1) (hc (-1))
  have h0 : elbowFn (1 / 2) = 0 := Canon.Bord2.elbowFn_eq_zero_iff.2 rfl
  simp [φ, show elbowFn 2⁻¹ = 0 by simpa using h0]

end CobordismLow.FramedModel
