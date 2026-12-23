/-
Slices of windows of small energy lie near the common points of the boundary sets.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Chain
import Canon.Lemmas.FloerAnalysis.CPT.GradientBound
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Windows of small energy

Let maps of the strip `[0, 1] × ℝ` into a normed space have derivatives with one modulus of
continuity, and send the line `s = 0` into a compact set `A` and the line `s = 1` into a compact
set `B`.  When the Dirichlet integral over the window `[t - 1, t + 1]` of time is small enough,
the derivative is small on the slice at `t`, so the slice is short and hence lies near a point of
`A ∩ B`.

## Main results

* `FloerAnalysis.norm_fderivWithin_le_of_dirichletIntegral_le`: small energy, small derivative.
* `FloerAnalysis.exists_slice_near_inter`: the slice lemma.
* `FloerAnalysis.exists_slice_near_inter_of_norm_iteratedFDerivWithin_two_le`: the same from one
  bound on the second derivatives.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace FloerAnalysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- If `f` has a derivative within the strip with modulus `δ` for `η`, and a window of time
carries little Dirichlet integral, the derivative is at most `2 η` on the slice in its middle. -/
theorem norm_fderivWithin_le_of_dirichletIntegral_le {f : ℝ × ℝ → W} {η δ : ℝ} (hη : 0 < η)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hmod : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), dist z w ≤ δ →
      ‖fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ univ) z - fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ univ) w‖
        ≤ η)
    {t : ℝ}
    (hE : dirichletIntegral f (Icc (t - 1) (t + 1)) < ENNReal.ofReal (η ^ 2 * δ ^ 2))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ univ) (s, t)‖ ≤ 2 * η := by
  by_contra hbig
  push Not at hbig
  obtain ⟨a, ha0, ha1, has⟩ : ∃ a, 0 ≤ a ∧ a + δ ≤ 1 ∧ s ∈ Icc a (a + δ) := by
    rcases le_total s (1 / 2) with h | h
    · exact ⟨s, hs.1, by linarith, le_rfl, by linarith⟩
    · exact ⟨s - δ, by linarith, by linarith [hs.2], by linarith, by linarith⟩
  set A := Ioo a (a + δ) ×ˢ Ioo t (t + δ) with hAdef
  have hA : A ⊆ Ioo (0 : ℝ) 1 ×ˢ Icc (t - 1) (t + 1) := fun z hz =>
    ⟨⟨ha0.trans_lt hz.1.1, hz.1.2.trans_le ha1⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hlow : ∀ z ∈ A, ENNReal.ofReal (η ^ 2) ≤ ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) := by
    intro z hz
    have hzS : z.1 ∈ Ioo (0 : ℝ) 1 := (hA hz).1
    have hnhds : Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 z :=
      prod_mem_nhds (Icc_mem_nhds hzS.1 hzS.2) univ_mem
    have hdist : dist (s, t) z ≤ δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [has.1, has.2, hz.1.1, hz.1.2, hz.2.1, hz.2.2]
    have h := hmod (s, t) ⟨hs, mem_univ _⟩ z ⟨Ioo_subset_Icc_self hzS, mem_univ _⟩ hdist
    rw [← fderivWithin_of_mem_nhds hnhds]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hη.le ?_ 2)
    have := norm_sub_norm_le (fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ univ) (s, t))
      (fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ univ) z)
    linarith
  have hvol : volume A = ENNReal.ofReal (δ ^ 2) := by
    rw [hAdef, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      add_sub_cancel_left, add_sub_cancel_left, ← ENNReal.ofReal_mul hδ.le, sq]
  have key : ENNReal.ofReal (η ^ 2 * δ ^ 2) ≤ dirichletIntegral f (Icc (t - 1) (t + 1)) :=
    calc ENNReal.ofReal (η ^ 2 * δ ^ 2) = ENNReal.ofReal (η ^ 2) * volume A := by
          rw [hvol, ← ENNReal.ofReal_mul (sq_nonneg η)]
      _ = ∫⁻ _ in A, ENNReal.ofReal (η ^ 2) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in A, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) :=
          setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) hlow
      _ ≤ dirichletIntegral f (Icc (t - 1) (t + 1)) := lintegral_mono_set hA
  exact absurd hE (not_lt.2 key)

/-- **The slice lemma.** For maps of the strip with one modulus of continuity of the derivative
whose edges lie in the compact sets `A` and `B`, every slice in the middle of a window of small
enough Dirichlet integral lies within `ε` of one point of `A ∩ B`. -/
theorem exists_slice_near_inter {ι : Type*} {f : ι → ℝ × ℝ → W} {A B : Set W} (hA : IsCompact A)
    (hB : IsCompact B)
    (hdiff : ∀ i, DifferentiableOn ℝ (f i) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hmod : ∀ η > 0, ∃ δ > 0, ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ,
      ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), dist z w ≤ δ →
        ‖fderivWithin ℝ (f i) (Icc (0 : ℝ) 1 ×ˢ univ) z -
          fderivWithin ℝ (f i) (Icc (0 : ℝ) 1 ×ˢ univ) w‖ ≤ η)
    (h0 : ∀ i t, f i (0, t) ∈ A) (h1 : ∀ i t, f i (1, t) ∈ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ≥0∞, 0 < θ ∧ ∀ i t, dirichletIntegral (f i) (Icc (t - 1) (t + 1)) < θ →
      ∃ q ∈ A ∩ B, ∀ s ∈ Icc (0 : ℝ) 1, dist (f i (s, t)) q < ε := by
  obtain ⟨η', hη', hnear⟩ := exists_near_inter hA hB.isClosed (half_pos hε)
  set η := min η' (ε / 2) / 2 with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hmod'⟩ := hmod η hη
  set δ' := min δ (1 / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  refine ⟨ENNReal.ofReal (η ^ 2 * δ' ^ 2), ENNReal.ofReal_pos.2 (by positivity), fun i t hE => ?_⟩
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖fderivWithin ℝ (f i) (Icc (0 : ℝ) 1 ×ˢ univ) (s, t)‖ ≤ 2 * η :=
    fun s hs => norm_fderivWithin_le_of_dirichletIntegral_le hη hδ'0 (min_le_right _ _)
      (fun z hz w hw h => hmod' i z hz w hw (h.trans (min_le_left _ _))) hE hs
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, dist (f i (s, t)) (f i (0, t)) ≤ 2 * η := by
    intro s hs
    have hconv : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ ({t} : Set ℝ)) :=
      (convex_Icc 0 1).prod (convex_singleton t)
    have hsub : Icc (0 : ℝ) 1 ×ˢ ({t} : Set ℝ) ⊆ Icc (0 : ℝ) 1 ×ˢ univ :=
      prod_mono subset_rfl (subset_univ _)
    have h := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := fun z => fderivWithin ℝ (f i) (Icc (0 : ℝ) 1 ×ˢ univ) z) (C := 2 * η)
      (fun z hz => ((hdiff i z (hsub hz)).hasFDerivWithinAt).mono hsub)
      (fun z hz => by
        obtain ⟨r, t'⟩ := z
        obtain ⟨hr, rfl⟩ : r ∈ Icc (0 : ℝ) 1 ∧ t' = t := hz
        exact hbound r hr)
      (x := (0, t)) (y := (s, t)) ⟨left_mem_Icc.2 zero_le_one, rfl⟩ ⟨hs, rfl⟩
    rw [dist_eq_norm]
    refine h.trans ?_
    have hnorm : ‖((s, t) : ℝ × ℝ) - (0, t)‖ ≤ 1 := by
      simp [Prod.norm_def, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hs.1], hs.2⟩
    nlinarith [norm_nonneg (((s, t) : ℝ × ℝ) - (0, t))]
  have h2η : 2 * η = min η' (ε / 2) := by rw [hηdef]; ring
  have h10 := hd 1 (right_mem_Icc.2 zero_le_one)
  rw [h2η, dist_comm] at h10
  obtain ⟨q, hq, hq'⟩ := hnear {f i (0, t), f i (1, t)} _ (h0 i t) _ (h1 i t)
    (Or.inl rfl) (Or.inr rfl) (by
      rintro a (rfl | rfl) b (rfl | rfl)
      · simp [hη'.le]
      · exact h10.trans (min_le_left _ _)
      · rw [dist_comm]; exact h10.trans (min_le_left _ _)
      · simp [hη'.le])
  have hq0 := hq' _ (Or.inl rfl)
  refine ⟨q, hq, fun s hs => ?_⟩
  have hds := hd s hs
  rw [h2η] at hds
  linarith [dist_triangle (f i (s, t)) (f i (0, t)) q, min_le_right η' (ε / 2)]

/-- The slice lemma for maps that are twice continuously differentiable on the closed strip with
second derivatives bounded by one constant. -/
theorem exists_slice_near_inter_of_norm_iteratedFDerivWithin_two_le {ι : Type*}
    {f : ι → ℝ × ℝ → W} {A B : Set W} (hA : IsCompact A) (hB : IsCompact B)
    (hf : ∀ i, ContDiffOn ℝ 2 (f i) (Icc (0 : ℝ) 1 ×ˢ univ)) {C : ℝ}
    (hC : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ‖iteratedFDerivWithin ℝ 2 (f i) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C)
    (h0 : ∀ i t, f i (0, t) ∈ A) (h1 : ∀ i t, f i (1, t) ∈ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ≥0∞, 0 < θ ∧ ∀ i t, dirichletIntegral (f i) (Icc (t - 1) (t + 1)) < θ →
      ∃ q ∈ A ∩ B, ∀ s ∈ Icc (0 : ℝ) 1, dist (f i (s, t)) q < ε := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  refine exists_slice_near_inter hA hB (fun i => (hf i).differentiableOn (by norm_num))
    (fun η hη => ⟨η / (|C| + 1), by positivity, fun i z hz w hw hzw => ?_⟩) h0 h1 hε
  have hd : DifferentiableOn ℝ (fderivWithin ℝ (f i) S) S :=
    ((hf i).fderivWithin hu (m := 1) (by norm_num)).differentiableOn one_ne_zero
  have hbound : ∀ x ∈ S, ‖fderivWithin ℝ (fderivWithin ℝ (f i) S) S x‖ ≤ |C| + 1 := fun x hx => by
    rw [← norm_iteratedFDerivWithin_one (fderivWithin ℝ (f i) S) (hu x hx),
      norm_iteratedFDerivWithin_fderivWithin hu hx]
    linarith [hC i x hx, le_abs_self C]
  refine (((convex_Icc (0 : ℝ) 1).prod convex_univ).norm_image_sub_le_of_norm_fderivWithin_le
    hd hbound hw hz).trans ?_
  calc (|C| + 1) * ‖z - w‖ ≤ (|C| + 1) * (η / (|C| + 1)) :=
        mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) (by positivity)
    _ = η := by field_simp

end FloerAnalysis
