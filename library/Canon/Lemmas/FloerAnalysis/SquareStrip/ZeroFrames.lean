/-
Frames of the strip in which the normal zero is one near the edges.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.CollarFrame
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.NormalZero

/-!
# Frames for a normal zero

The normal zero at `1 / 2` is one on the edges of the strip.  We join the frame of the strip to one
in which it is one near the edges.  The frames change near the edges only.

## Main definition

* `FloerAnalysis.Orientation.edgePhase`: the phase of the frames at the end.

## Main result

* `FloerAnalysis.Orientation.exists_zeroFrame`: **the path of frames.**
-/

open Set Filter HeegaardFloer
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- Paths of changes of frame and equal limits. -/
theorem IsFramePath.congr {W : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {l m l' m' : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : IsFramePath W l m)
    (hl : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, l' σ s = l σ s)
    (hm : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, m' σ s = m σ s) :
    IsFramePath W l' m' :=
  { h with
    left := fun σ hσ => (h.left σ hσ).congr_limit fun s hs => hl σ hσ s hs
    right := fun σ hσ => (h.right σ hσ).congr_limit fun s hs => hm σ hσ s hs
    isUnit_end := fun σ hσ s hs => by
      rw [hl σ hσ s hs, hm σ hσ s hs]
      exact h.isUnit_end σ hσ s hs }

private theorem endRotation_mul (a : Fin d → ℝ) (s t : ℝ) :
    TR.endRotation a s * TR.endRotation a t = TR.endRotation a (s + t) := by
  ext v k
  simp only [mul_apply_eq_comp, TR.endRotation_apply, ← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

private theorem inverse_endRotation (a : Fin d → ℝ) (s : ℝ) :
    Ring.inverse (TR.endRotation a s) = TR.endRotation a (-s) := by
  refine (isUnit_endRotation a s).mul_right_inj.1 ?_
  rw [Ring.mul_inverse_cancel _ (isUnit_endRotation a s), endRotation_mul, add_neg_cancel,
    TR.endRotation_zero]

/-- **A path of frames at an edge**, to a field which is one on the edge. -/
private theorem exists_framePath {N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a : Fin d → ℝ}
    {g : ℝ → ℝ} (hN : ContDiffOn ℝ ∞ N strip)
    (hNu : ∀ p ∈ strip, IsUnit (N p) ∧ Commute (N p) (Gauge.mulI d)) (h0 : ∀ t, N (0, t) = 1)
    (hl : EndLimit N (fun _ => 1) (-1)) (hr : EndLimit N (fun s => TR.endRotation a (g s)) 1)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : 2 * ℓ ≤ 1) :
    ∃ W : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), IsFramePath W (fun _ _ => 1)
        (fun σ s => TR.endRotation a (g s - g (edgeFactor ℓ (σ, s) * s))) ∧
      (∀ p ∈ strip, W 0 p = 1) ∧ (∀ σ, ∀ p ∈ strip, 2 * ℓ ≤ p.1 → W σ p = 1) ∧
      ∀ p ∈ strip, p.1 ≤ ℓ → W 1 p = N p := by
  obtain ⟨W, hW, hW0, hW1, hW2⟩ := exists_edgePath (U := fun p => Ring.inverse (N p))
    (V := fun _ => 1) (um := fun _ => 1) (up := fun s => TR.endRotation a (-g s)) (vm := fun _ => 1)
    (vp := fun _ => 1) (ℓ := ℓ) (fun p hp => by
      obtain ⟨u, hu⟩ := (hNu p hp).1
      exact (hu ▸ contDiffAt_ringInverse ℝ u (n := ∞)).comp_contDiffWithinAt p (hN p hp))
    (fun p hp => ⟨(hNu p hp).1.ringInverse, commute_inverse (hNu p hp).2 (hNu p hp).1⟩)
    ((hl.inverse fun _ _ => isUnit_one).congr_limit fun _ _ => Ring.inverse_one _ |>.symm)
    ((hr.inverse fun _ _ => isUnit_endRotation _ _).congr_limit fun _ _ =>
      (inverse_endRotation _ _).symm)
    (fun s hs => ⟨isUnit_one, isUnit_endRotation _ _⟩)
    { contDiffOn := contDiffOn_const
      isUnit := fun _ _ => isUnit_one
      commute := fun _ _ => Commute.one_left _
      mem_realVectors := fun _ _ v hv => by
        rw [Ring.inverse_one]
        exact ⟨hv, hv⟩
      left := EndLimit.const _ _
      right := EndLimit.const _ _
      isUnit_end := fun _ _ => ⟨isUnit_one, isUnit_one⟩
      zero := fun _ => rfl
      one := fun t => by rw [h0, Ring.inverse_one] } hℓ hℓ1
  refine ⟨W, hW.congr (fun σ _ s hs => ?_) fun σ _ s hs => ?_, hW0, hW1, fun p hp hpℓ => ?_⟩
  · simp [edgeEnd]
  · simp only [edgeEnd, inverse_endRotation, neg_neg, Ring.inverse_one, mul_one,
      endRotation_mul, sub_eq_add_neg]
  · rw [← one_mul (W 1 p), ← Ring.mul_inverse_cancel _ (hNu p hp).1, mul_assoc, hW2 p hp hpℓ,
      mul_one]

/-- The places of the page, of which those near the edges are moved there. -/
def edgePhase (ℓ σ s : ℝ) : ℝ :=
  edgeFactor ℓ (σ, s) * s - edgeFactor ℓ (σ, 1 - s) * (1 - s) + (1 - s)

private theorem edgeStep_sub {ℓ σ s : ℝ} (hℓ : 0 < ℓ) (hσ : σ ∈ Icc (0 : ℝ) 1) (hs : 0 ≤ s) :
    edgeStep (2 * ℓ) s - edgeStep (2 * ℓ) (edgeFactor ℓ (σ, s) * s) =
      s - edgeFactor ℓ (σ, s) * s := by
  rcases le_total s (2 * ℓ) with h | h
  · rw [edgeStep_of_le (by positivity) h, edgeStep_of_le (by positivity)
      ((mul_le_of_le_one_left hs (edgeFactor_mem hσ s).2).trans h)]
  · rw [edgeFactor_of_ge hℓ h, one_mul, sub_self, sub_self]

variable [NeZero d]

/-- The normal zero at places which are moved. -/
private theorem normalField_moved {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχI : ∀ s ∈ Icc (0 : ℝ) 1, χ s ∈ Icc (0 : ℝ) 1 ∧ χ s ≠ 1 / 2) :
    let N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p => normalField d (1 / 2, 0) (χ p.1, p.2)
    ContDiffOn ℝ ∞ N strip ∧ (∀ p ∈ strip, IsUnit (N p) ∧ Commute (N p) (Gauge.mulI d)) ∧
      EndLimit N (fun _ => 1) (-1) ∧
        EndLimit N (fun s => TR.endRotation (shiftEnd (-1) 0) (χ s)) 1 := by
  intro N
  have h1 : ((1 / 2, 0) : ℝ × ℝ).1 ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h2 := isInsertion_normal (0 : Fin d → ℝ) 0 h1
  have h3 (p : ℝ × ℝ) (hp : p ∈ strip) : (χ p.1, p.2) ∈ strip := ⟨(hχI _ hp.1).1, mem_univ _⟩
  refine ⟨h2.contDiffOn.comp ((hχ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn h3,
    fun p hp => ⟨ContinuousLinearMap.isUnit_iff_bijective.2 (h2.bijective _ (h3 p hp) ?_),
      commute_mulI_iff.2 (h2.map_smul_I _ (h3 p hp))⟩, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    exact (hχI _ hp.1).2 (congrArg Prod.fst hk).symm
  · refine (EndLimit.const 1 (-1)).congr (T₀ := 3) fun p _ hp => ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hp
    exact (normal_of_lt (0 : Fin d → ℝ) 0 (by simp only [sub_zero]; linarith)).1
  · refine (EndLimit.of_fst (l := fun s => TR.endRotation (shiftEnd (-1) 0) (χ s))
      ((TR.contDiff_endRotation _).comp hχ).contDiffOn 1).congr (T₀ := 3) fun p _ hp => ?_
    simp only [Units.val_one, Int.cast_one, one_mul] at hp
    exact (normal_of_gt (0 : Fin d → ℝ) 0 (by simp only [sub_zero]; linarith)).1

/-- **A path of frames** to one in which the normal zero is one near the edges. -/
theorem exists_zeroFrame {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : 8 * ℓ < 1) :
    ∃ W : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), IsFramePath W (fun _ _ => 1)
        (fun σ s => TR.endRotation (shiftEnd (-1) 0) (s - edgePhase ℓ σ s)) ∧
      (∀ p ∈ strip, W 0 p = 1) ∧
      (∀ σ, ∀ p ∈ strip, p.1 ∈ Icc (2 * ℓ) (1 - 2 * ℓ) → W σ p = 1) ∧
      ∀ p ∈ strip, p.1 ≤ ℓ ∨ 1 - ℓ ≤ p.1 → W 1 p = normalField d (1 / 2, 0) p := by
  have h0 : 0 < 2 * ℓ := by positivity
  have h1 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) := edgeStep_mem h0 hs.1
  obtain ⟨k1, k2, k3, k4⟩ := normalField_moved (d := d) (contDiff_edgeStep (2 * ℓ)) fun s hs =>
    ⟨⟨(h1 s hs).1, (h1 s hs).2.trans (by linarith)⟩, by linarith [(h1 s hs).2]⟩
  obtain ⟨k1', k2', k3', k4'⟩ := normalField_moved (d := d) (χ := fun s => 1 - edgeStep (2 * ℓ) s)
    (contDiff_const.sub (contDiff_edgeStep (2 * ℓ))) fun s hs =>
      ⟨⟨by linarith [(h1 s hs).2], by linarith [(h1 s hs).1]⟩, by linarith [(h1 s hs).2]⟩
  have h2 (t : ℝ) : normalField d (1 / 2, 0) (edgeStep (2 * ℓ) 0, t) = 1 :=
    normalField_edge (by norm_num) (.inl (edgeStep_of_le h0 h0.le))
  have h3 (t : ℝ) : normalField d (1 / 2, 0) (1 - edgeStep (2 * ℓ) 0, t) = 1 :=
    normalField_edge (by norm_num) (.inr (by rw [edgeStep_of_le h0 h0.le, sub_zero]))
  obtain ⟨W, hW, hW0, hW1, hW2⟩ := exists_framePath k1 k2 h2 k3 k4 hℓ (by linarith)
  obtain ⟨W', hW', hW0', hW1', hW2'⟩ := exists_framePath k1' k2' h3 k3' k4' hℓ (by linarith)
  have h4 (p : ℝ × ℝ) (hp : p ∈ strip) : (1 - p.1, p.2) ∈ strip :=
    ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, mem_univ _⟩
  refine ⟨_, (hW.mul hW'.reflect).congr (fun _ _ _ _ => (one_mul 1).symm)
    fun σ hσ s hs => ?_, fun p hp => ?_, fun σ p hp hpℓ => ?_, fun p hp hpℓ => ?_⟩
  · have h5 := edgeStep_sub hℓ hσ (sub_nonneg.2 hs.2)
    rw [endRotation_mul]
    refine congrArg _ ?_
    rw [edgePhase]
    linear_combination h5 - edgeStep_sub hℓ hσ hs.1
  · rw [hW0 p hp, hW0' _ (h4 p hp), one_mul]
  · rw [hW1 σ p hp hpℓ.1, hW1' σ _ (h4 p hp) (by linarith [hpℓ.2]), one_mul]
  · rcases hpℓ with h | h
    · rw [hW2 p hp h, hW1' _ _ (h4 p hp) (by linarith), mul_one, edgeStep_of_le h0 (by linarith)]
    · rw [hW1 _ p hp (by linarith), hW2' _ (h4 p hp) (by linarith), one_mul]
      change normalField d (1 / 2, 0) (1 - edgeStep (2 * ℓ) (1 - p.1), p.2) = _
      rw [edgeStep_of_le h0 (by linarith), sub_sub_cancel]

end FloerAnalysis.Orientation
