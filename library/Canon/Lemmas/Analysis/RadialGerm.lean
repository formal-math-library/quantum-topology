/-
An immersed germ at the origin, read by its distance from the origin.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Analysis.HalfPolar
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Immersed germs at the origin of a half plane

A curve `z` smooth up to the parameter `0`, starting at the origin with nonzero velocity, is
`τ • q τ` for a smooth `q` with `q 0` the velocity. On a short window its norm increases and the
slope of `HalfPolar.slope` is a continuous function of the norm.

## Main results

* `exists_contDiffOn_smul_eq`: the quotient by the parameter;
* `HalfPolar.exists_window`: the window.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section

/-- A smooth curve starting at `0` is the parameter times a smooth curve starting at the
velocity. -/
theorem exists_contDiffOn_smul_eq {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {z : ℝ → G} {w : ℝ} (hw : 0 < w) (hz : ContDiffOn ℝ ∞ z (Icc 0 w))
    (h0 : z 0 = 0) :
    ∃ q : ℝ → G, ContDiffOn ℝ ∞ q (Icc 0 w) ∧ q 0 = derivWithin z (Icc 0 w) 0 ∧
      ∀ τ ∈ Icc 0 w, z τ = τ • q τ := by
  have hu := uniqueDiffOn_Icc hw
  have hd : ContDiffOn ℝ ∞ (derivWithin z (Icc 0 w)) (Icc 0 w) := hz.derivWithin hu (by simp)
  have hmaps : ∀ p ∈ Icc (0 : ℝ) w ×ˢ Icc (0 : ℝ) 1, p.2 * p.1 ∈ Icc (0 : ℝ) w := fun p hp =>
    ⟨mul_nonneg hp.2.1 hp.1.1, (mul_le_of_le_one_left hp.1.1 hp.2.2).trans hp.1.2⟩
  refine ⟨fun τ => ∫ s in (0 : ℝ)..1, derivWithin z (Icc 0 w) (s * τ), ?_, by simp, fun τ hτ => ?_⟩
  · exact contDiffOn_intervalIntegral_of_convex (convex_Icc 0 w) hu
      (ψ := fun τ s => derivWithin z (Icc 0 w) (s * τ))
      (hd.comp (contDiff_snd.mul contDiff_fst).contDiffOn hmaps)
  · have hsub : ∀ s ∈ Icc (0 : ℝ) 1, s * τ ∈ Icc (0 : ℝ) w := fun s hs => hmaps (τ, s) ⟨hτ, hs⟩
    rcases hτ.1.eq_or_lt with rfl | hτ0
    · simp [h0]
    have hc : ContinuousOn (fun s => τ • derivWithin z (Icc 0 w) (s * τ)) (Icc (0 : ℝ) 1) :=
      continuousOn_const.smul (hd.continuousOn.comp (by fun_prop) hsub)
    have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => z (s * τ))
        (τ • derivWithin z (Icc 0 w) (s * τ)) s := fun s hs => by
      have hmem : Icc (0 : ℝ) w ∈ 𝓝 (s * τ) := Icc_mem_nhds (mul_pos hs.1 hτ0)
        ((mul_lt_of_lt_one_left hτ0 hs.2).trans_le hτ.2)
      exact ((hz.differentiableOn (by simp) _ (hsub s (Ioo_subset_Icc_self hs))
        ).hasDerivWithinAt.hasDerivAt hmem).scomp s
          (by simpa using (hasDerivAt_id s).mul_const τ)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (hz.continuousOn.comp (by fun_prop) hsub) hderiv
      (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one]))
    rw [intervalIntegral.integral_smul] at h
    simpa [h0] using h.symm

namespace HalfPolar

/-- A short window of an immersed germ at the origin of the half plane: the norm increases and
the slope is a continuous function of the norm. -/
theorem exists_window {z : ℝ → EuclideanSpace ℝ (Fin 2)} {w : ℝ} (hw : 0 < w)
    (hz : ContDiffOn ℝ ∞ z (Icc 0 w)) (h0 : z 0 = 0) (hpos : ∀ τ ∈ Icc 0 w, 0 ≤ z τ 0)
    (hv : derivWithin z (Icc 0 w) 0 ≠ 0) :
    ∃ (w' : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2)) (G : ℝ → ℝ), 0 < w' ∧ w' ≤ w ∧
      ContDiffOn ℝ ∞ q (Icc 0 w') ∧ q 0 = derivWithin z (Icc 0 w) 0 ∧
      (∀ τ ∈ Icc 0 w', z τ = τ • q τ ∧ q τ ∈ domain) ∧ 0 ≤ q 0 0 ∧
      StrictMonoOn (fun τ => ‖z τ‖) (Icc 0 w') ∧ ContinuousOn G (Ioc 0 ‖z w'‖) ∧
      (∀ τ ∈ Ioc 0 w', slope (z τ) = G ‖z τ‖) ∧
      ∀ r ∈ Ioc 0 ‖z w'‖, ∃ τ ∈ Ioc 0 w', ‖z τ‖ = r := by
  obtain ⟨q, hq, hq0, hzq⟩ := exists_contDiffOn_smul_eq hw hz h0
  have h00 : (0 : ℝ) ∈ Icc 0 w := ⟨le_rfl, hw.le⟩
  have hne : NeBot (𝓝[Ioc (0 : ℝ) w] 0) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hw.ne]
    exact h00
  have hq00 : 0 ≤ q 0 0 := by
    refine ge_of_tendsto (((PiLp.continuous_apply 2 _ 0).tendsto _).comp
      ((hq.continuousOn 0 h00).tendsto.mono_left (nhdsWithin_mono 0 Ioc_subset_Icc_self))) ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have h := hpos τ (Ioc_subset_Icc_self hτ)
    rw [hzq τ (Ioc_subset_Icc_self hτ), PiLp.smul_apply, smul_eq_mul] at h
    exact nonneg_of_mul_nonneg_right h hτ.1
  have hq0d : q 0 ∈ domain := mem_domain hq00 (hq0 ▸ hv)
  have hN : ContDiffOn ℝ 1 (fun τ => ‖q τ‖) (Icc 0 w ∩ q ⁻¹' domain) := fun τ hτ =>
    ((contDiffAt_norm ℝ (ne_zero hτ.2)).comp_contDiffWithinAt τ (hq τ hτ.1)).of_le (by simp)
      |>.mono inter_subset_left
  obtain ⟨w₁, hw₁, hsub⟩ : ∃ w₁ > 0, ∀ τ ∈ Icc (0 : ℝ) w₁, τ ∈ Icc 0 w ∧ q τ ∈ domain := by
    have hev : ∀ᶠ τ in 𝓝[≥] (0 : ℝ), τ ∈ Icc 0 w ∧ q τ ∈ domain := by
      rw [← nhdsWithin_Icc_eq_nhdsGE hw]
      exact (eventually_mem_nhdsWithin (α := ℝ)).and ((hq.continuousOn 0 h00) (isOpen_domain.mem_nhds hq0d))
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hev
    exact ⟨u, hu, hsub⟩
  have hN' : ContDiffOn ℝ 1 (fun τ => ‖q τ‖) (Icc 0 w₁) := hN.mono fun τ hτ => hsub τ hτ
  set D := derivWithin (fun τ => ‖q τ‖) (Icc 0 w₁)
  have hDc : ContinuousOn D (Icc 0 w₁) :=
    hN'.continuousOn_derivWithin (uniqueDiffOn_Icc hw₁) le_rfl
  obtain ⟨w', hw', hw'₁, hposd⟩ : ∃ w' > 0, w' ≤ w₁ ∧
      ∀ τ ∈ Icc (0 : ℝ) w', 0 < ‖q τ‖ + τ * D τ := by
    have hev : ∀ᶠ τ in 𝓝[≥] (0 : ℝ), 0 < ‖q τ‖ + τ * D τ := by
      rw [← nhdsWithin_Icc_eq_nhdsGE hw₁]
      refine ((hN'.continuousOn.add (continuousOn_id.mul hDc)) 0 ⟨le_rfl, hw₁.le⟩).eventually
        (lt_mem_nhds ?_)
      simp [norm_pos_iff, ne_zero hq0d]
    obtain ⟨u, hu, hsub'⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hev
    exact ⟨min u w₁, lt_min hu hw₁, min_le_right _ _,
      fun τ hτ => hsub' ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩⟩
  have hI : ∀ τ ∈ Icc (0 : ℝ) w', τ ∈ Icc 0 w₁ := fun τ hτ => ⟨hτ.1, hτ.2.trans hw'₁⟩
  have hnorm : EqOn (fun τ => ‖z τ‖) (fun τ => τ * ‖q τ‖) (Icc 0 w') := fun τ hτ => by
    show ‖z τ‖ = _
    rw [hzq τ (hsub τ (hI τ hτ)).1, norm_smul, Real.norm_of_nonneg hτ.1]
  have hmono : StrictMonoOn (fun τ => ‖z τ‖) (Icc 0 w') := by
    refine (strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 w')
      (f' := fun τ => ‖q τ‖ + τ * D τ) (f := fun τ => τ * ‖q τ‖)
      (continuousOn_id.mul (hN'.continuousOn.mono hI)) (fun τ hτ => ?_) fun τ hτ =>
        hposd τ (interior_subset hτ)).congr hnorm.symm
    have h := (hasDerivAt_id τ).hasDerivWithinAt.mul
      ((hN'.differentiableOn one_ne_zero τ (hI τ (interior_subset hτ))).hasDerivWithinAt.mono
        fun x hx => hI x (interior_subset hx))
    exact h.congr_deriv (by simp [D])
  have hcont : ContinuousOn (fun τ => ‖z τ‖) (Icc 0 w') :=
    (hz.continuousOn.mono fun τ hτ => (hsub τ (hI τ hτ)).1).norm
  have hn0 : ‖z 0‖ = 0 := by simp [h0]
  have himg : ∀ r ∈ Icc (0 : ℝ) ‖z w'‖, ∃ τ ∈ Icc 0 w', ‖z τ‖ = r := fun r hr =>
    intermediate_value_Icc hw'.le hcont (by simpa [h0] using hr)
  choose! g hg hgr using himg
  have hgc : ContinuousOn g (Icc 0 ‖z w'‖) := by
    have hgI : MapsTo g (Icc 0 ‖z w'‖) (Icc 0 w') := fun r hr => hg r hr
    have hemb := ((continuousOn_iff_continuous_domRestrict.1 hcont).isClosedEmbedding
      fun a b e => Subtype.ext (hmono.injOn a.2 b.2 e)).isEmbedding
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_subtype_val.comp (f := hgI.restrict g _ _) (hemb.continuous_iff.2 ?_)
    exact continuous_subtype_val.congr fun r => (hgr r r.2).symm
  have hgpos : ∀ r ∈ Ioc (0 : ℝ) ‖z w'‖, g r ∈ Ioc 0 w' := fun r hr => by
    have h := hg r (Ioc_subset_Icc_self hr)
    refine ⟨lt_of_le_of_ne h.1 fun e => hr.1.ne ?_, h.2⟩
    rw [← hgr r (Ioc_subset_Icc_self hr), ← e, hn0]
  have hzd : ∀ τ ∈ Ioc (0 : ℝ) w', z τ ∈ domain := fun τ hτ => by
    rw [hzq τ (hsub τ (hI τ (Ioc_subset_Icc_self hτ))).1]
    exact smul_mem_domain hτ.1 (hsub τ (hI τ (Ioc_subset_Icc_self hτ))).2
  refine ⟨w', q, fun r => slope (z (g r)), hw', hw'₁.trans (hsub w₁ ⟨hw₁.le, le_rfl⟩).1.2,
    hq.mono fun τ hτ => (hsub τ (hI τ hτ)).1, hq0,
    fun τ hτ => ⟨hzq τ (hsub τ (hI τ hτ)).1, (hsub τ (hI τ hτ)).2⟩, hq00, hmono, ?_,
    fun τ hτ => ?_, fun r hr => ⟨g r, hgpos r hr, hgr r (Ioc_subset_Icc_self hr)⟩⟩
  · refine contDiffOn_slope.continuousOn.comp ((hz.continuousOn.mono fun τ hτ =>
      (hsub τ (hI τ (Ioc_subset_Icc_self hτ))).1).comp (hgc.mono Ioc_subset_Icc_self) hgpos)
      fun r hr => hzd _ (hgpos r hr)
  · have hr : ‖z τ‖ ∈ Icc 0 ‖z w'‖ := ⟨norm_nonneg _,
      hmono.monotoneOn (Ioc_subset_Icc_self hτ) ⟨hw'.le, le_rfl⟩ hτ.2⟩
    show slope (z τ) = slope (z (g ‖z τ‖))
    rw [hmono.injOn (hg _ hr) (Ioc_subset_Icc_self hτ) (hgr _ hr)]

end HalfPolar
