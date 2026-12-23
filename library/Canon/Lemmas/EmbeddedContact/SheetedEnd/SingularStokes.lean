/-
Stokes' theorem on a cylinder whose boundary may contain singular points.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Stokes
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Stokes' theorem with singular points on the boundary

A one-form on a cylinder with isolated singular points, near which it is bounded by a power of the
distance greater than `-1`, has integrals over all slices, and they depend continuously on the
height. So Stokes' theorem holds for all slices.

## Main results

* `EmbeddedContact.Ends.continuousAt_integral_slice`: continuity.
* `EmbeddedContact.Ends.integral_le_sub_of_singular`: Stokes' theorem.
-/

open Filter Topology Function MeasureTheory Metric Set
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

theorem intervalIntegrable_abs_sub_rpow {b : ℝ} (hb : 0 < b) (c : ℝ) :
    IntervalIntegrable (fun t => |t - c| ^ (b - 1)) volume 0 1 := by
  have h1 : IntervalIntegrable (fun t : ℝ => |t| ^ (b - 1)) volume (0 - c) (1 - c) := by
    refine (intervalIntegral.intervalIntegrable_cpow' (r := ((b - 1 : ℝ) : ℂ)) ?_).norm.congr
      fun t _ => ?_
    · rw [Complex.ofReal_re]
      linarith
    · rw [Complex.norm_cpow_real, Complex.norm_real, Real.norm_eq_abs]
  simpa using h1.comp_sub_right c

/-- The integrals over the slices depend continuously on the height, also at singular points. -/
theorem continuousAt_integral_slice {β : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {b s : ℝ} (hb : 0 < b)
    (hb1 : b ≤ 1) (hβ : ∀ t, ∃ C, ∀ᶠ x in 𝓝[≠] (s, t),
      ContinuousAt β x ∧ ‖β x‖ ≤ C * ‖x - (s, t)‖ ^ (b - 1)) :
    IntervalIntegrable (fun t => β (s, t) (0, 1)) volume 0 1 ∧
      ContinuousAt (fun s => ∫ t in (0 : ℝ)..1, β (s, t) (0, 1)) s := by
  have h1 (t : ℝ) : ∃ C r, 0 < r ∧ ∀ x ∈ ball (s, t) r, x ≠ (s, t) →
      ContinuousAt β x ∧ ‖β x‖ ≤ C * ‖x - (s, t)‖ ^ (b - 1) := by
    obtain ⟨C, hC⟩ := hβ t
    obtain ⟨r, hr, h⟩ := eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hC)
    exact ⟨C, r, hr, h⟩
  choose C r hr h using h1
  obtain ⟨F, -, hF⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_nhds_subcover
    (fun t => ball t (r t)) fun t _ => ball_mem_nhds t (hr t)
  let B (t : ℝ) : ℝ := ∑ c ∈ F, |C c| * |t - c| ^ (b - 1)
  have hB : IntervalIntegrable B volume 0 1 := by
    have h2 := IntervalIntegrable.sum F (f := fun c t => |C c| * |t - c| ^ (b - 1))
      fun c _ => (intervalIntegrable_abs_sub_rpow hb c).const_mul _
    rwa [Finset.sum_fn] at h2
  have h2 : ∀ᶠ s' in 𝓝 s, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ F →
      ContinuousAt β (s', t) ∧ ‖β (s', t) (0, 1)‖ ≤ B t := by
    have h3 : ∀ᶠ s' in 𝓝 s, ∀ c ∈ F, s' ∈ ball s (r c) :=
      (eventually_all_finset F).2 fun c _ => ball_mem_nhds s (hr c)
    filter_upwards [h3] with s' h4 t ht htF
    obtain ⟨c, hc, htc⟩ := mem_iUnion₂.1 (hF ht)
    have h5 : t ≠ c := fun h => htF (h ▸ hc)
    obtain ⟨h6, h7⟩ := h c (s', t) (by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt (h4 c hc) htc) fun h => h5 (congrArg Prod.snd h)
    refine ⟨h6, ((β (s', t)).unit_le_opNorm _ (by simp [Prod.norm_def])).trans (h7.trans ?_)⟩
    have h8 : |t - c| ≤ ‖((s', t) : ℝ × ℝ) - (s, c)‖ := norm_snd_le (((s', t) : ℝ × ℝ) - (s, c))
    calc _ ≤ |C c| * |t - c| ^ (b - 1) := by
          refine mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_nonpos
            (abs_pos.2 (sub_ne_zero.2 h5)) h8 (sub_nonpos.2 hb1)) (by positivity) (abs_nonneg _)
      _ ≤ B t := Finset.single_le_sum (f := fun c => |C c| * |t - c| ^ (b - 1))
          (fun c _ => by positivity) hc
  have hc {s' t : ℝ} (h : ContinuousAt β (s', t)) :
      ContinuousAt (fun s => β (s, t) (0, 1)) s' ∧ ContinuousAt (fun t => β (s', t) (0, 1)) t :=
    ⟨(h.comp (f := fun s => (s, t)) (by fun_prop)).clm_apply continuousAt_const,
      (h.comp (f := fun t => (s', t)) (by fun_prop)).clm_apply continuousAt_const⟩
  have hF0 : ∀ᵐ t : ℝ, t ∉ F := F.countable_toSet.ae_notMem volume
  have h3 : ∀ᶠ s' in 𝓝 s, AEStronglyMeasurable (fun t => β (s', t) (0, 1))
      (volume.restrict (Set.uIoc 0 1)) := by
    filter_upwards [h2] with s' h4
    have h5 : AEStronglyMeasurable (fun t => β (s', t) (0, 1))
        (volume.restrict (Set.uIoc 0 1 \ (F : Set ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_)
        (measurableSet_uIoc.diff F.measurableSet)
      rw [uIoc_of_le zero_le_one] at ht
      exact (hc (h4 t (Ioc_subset_Icc_self ht.1) ht.2).1).2.continuousWithinAt
    rwa [Measure.restrict_congr_set
      (sdiff_null_ae_eq_self (F.countable_toSet.measure_zero volume))] at h5
  have h4 : ∀ᶠ s' in 𝓝 s, ∀ᵐ t : ℝ, t ∈ Set.uIoc 0 1 → ‖β (s', t) (0, 1)‖ ≤ B t := by
    filter_upwards [h2] with s' h5
    filter_upwards [hF0] with t ht ht'
    rw [uIoc_of_le zero_le_one] at ht'
    exact (h5 t (Ioc_subset_Icc_self ht') ht).2
  refine ⟨?_, intervalIntegral.continuousAt_of_dominated_interval h3 h4 hB ?_⟩
  · exact hB.mono_fun' h3.self_of_nhds ((ae_restrict_iff' measurableSet_uIoc).2 h4.self_of_nhds)
  · filter_upwards [hF0] with t ht ht'
    rw [uIoc_of_le zero_le_one] at ht'
    exact (hc (h2.self_of_nhds t (Ioc_subset_Icc_self ht') ht).1).1

/-- **Stokes' theorem on a cylinder** for forms with isolated singular points, also on the
boundary. -/
theorem integral_le_sub_of_singular {β : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {g : ℝ × ℝ → ℝ} {b s₁ s₂ : ℝ}
    (hb : 0 < b) (hb1 : b ≤ 1) (hs : s₁ ≤ s₂)
    (hp : ∀ s t, β (s, t + 1) = β (s, t) ∧ g (s, t + 1) = g (s, t))
    (hβ : ∀ x : ℝ × ℝ, x.1 ∈ Icc s₁ s₂ → ∃ C, ∀ᶠ x' in 𝓝[≠] x,
      ContDiffAt ℝ 1 β x' ∧ ‖β x'‖ ≤ C * ‖x' - x‖ ^ (b - 1))
    (hg : IntegrableOn g (Icc s₁ s₂ ×ˢ Icc 0 1))
    (h : ∀ x : ℝ × ℝ, x.1 ∈ Icc s₁ s₂ → ContDiffAt ℝ 1 β x →
      g x ≤ fderiv ℝ β x (1, 0) (0, 1) - fderiv ℝ β x (0, 1) (1, 0)) :
    ∫ x in Icc s₁ s₂ ×ˢ Icc 0 1, g x ≤
      (∫ t in (0 : ℝ)..1, β (s₂, t) (0, 1)) - ∫ t in (0 : ℝ)..1, β (s₁, t) (0, 1) := by
  obtain rfl | hlt := hs.eq_or_lt
  · rw [sub_self, setIntegral_measure_zero]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Icc_self, Real.volume_singleton, zero_mul]
  have hN : {x : ℝ × ℝ | x.1 ∈ Icc s₁ s₂ ∧ ¬ContDiffAt ℝ 1 β x}.Countable := by
    refine (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
      (isDiscrete_iff_nhdsNE.2 fun x hx => ?_)
    rw [inf_principal_eq_bot]
    obtain ⟨C, hC⟩ := hβ x hx.1
    filter_upwards [hC] with x' hx' h'
    exact h'.2 hx'.1
  have hD := (hN.image Prod.fst).dense_compl ℝ
  have hreg {s : ℝ} (h1 : s ∈ Icc s₁ s₂)
      (h2 : s ∈ (Prod.fst '' {x : ℝ × ℝ | x.1 ∈ Icc s₁ s₂ ∧ ¬ContDiffAt ℝ 1 β x})ᶜ) (t : ℝ) :
      ContDiffAt ℝ 1 β (s, t) := by
    by_contra h3
    exact h2 ⟨(s, t), ⟨h1, h3⟩, rfl⟩
  obtain ⟨m, hm1, hm2⟩ := exists_between hlt
  obtain ⟨a, ha, haD, hat⟩ := hD.exists_seq_strictAnti_tendsto_of_lt hm1
  obtain ⟨c, hc, hcD, hct⟩ := hD.exists_seq_strictMono_tendsto_of_lt hm2
  have ha' (k : ℕ) : a k ∈ Icc s₁ s₂ := ⟨(haD k).1.1.le, (haD k).1.2.le.trans hm2.le⟩
  have hc' (k : ℕ) : c k ∈ Icc s₁ s₂ := ⟨hm1.le.trans (hcD k).1.1.le, (hcD k).1.2.le⟩
  have hsub (k : ℕ) : Icc (a k) (c k) ⊆ Icc s₁ s₂ := Icc_subset_Icc (ha' k).1 (hc' k).2
  have h1 (k : ℕ) := integral_le_sub_of_extDeriv (g := g) (s₁ := a k) (s₂ := c k) hb
    ((haD k).1.2.le.trans (hcD k).1.1.le) hp (fun x hx => hβ x (hsub k hx))
    (fun t => ⟨hreg (ha' k) (haD k).2 t, hreg (hc' k) (hcD k).2 t⟩)
    (hg.mono_set (prod_mono_left (hsub k))) fun x hx => h x (hsub k hx)
  have h2 {s : ℝ} (h3 : s ∈ Icc s₁ s₂) := (continuousAt_integral_slice hb hb1 fun t => by
    obtain ⟨C, hC⟩ := hβ (s, t) h3
    exact ⟨C, hC.mono fun x hx => ⟨hx.1.continuousAt, hx.2⟩⟩).2
  have h3 : ⋃ k, Icc (a k) (c k) ×ˢ Icc (0 : ℝ) 1 = Ioo s₁ s₂ ×ˢ Icc 0 1 := by
    rw [← iUnion_prod_const]
    congr 1
    ext s
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h3
      exact ⟨(haD k).1.1.trans_le hk.1, hk.2.trans_lt (hcD k).1.2⟩
    · obtain ⟨k, hk⟩ := ((hat.eventually_lt_const h3.1).and (hct.eventually_const_lt h3.2)).exists
      exact mem_iUnion.2 ⟨k, hk.1.le, hk.2.le⟩
  have h4 : Tendsto (fun k => ∫ x in Icc (a k) (c k) ×ˢ Icc (0 : ℝ) 1, g x) atTop
      (𝓝 (∫ x in Icc s₁ s₂ ×ˢ Icc 0 1, g x)) := by
    have h4 := tendsto_setIntegral_of_monotone (f := g) (μ := volume)
      (s := fun k => Icc (a k) (c k) ×ˢ Icc (0 : ℝ) 1)
      (fun k => measurableSet_Icc.prod measurableSet_Icc) (fun k l hkl => prod_mono_left
        (Icc_subset_Icc (ha.antitone hkl) (hc.monotone hkl)))
      (h3 ▸ hg.mono_set (prod_mono_left Ioo_subset_Icc_self))
    have h5 : (Ioo s₁ s₂ ×ˢ Icc 0 1 : Set (ℝ × ℝ)) =ᵐ[volume] Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 1 :=
      Measure.set_prod_ae_eq Ioo_ae_eq_Icc (ae_eq_refl _)
    rwa [h3, setIntegral_congr_set h5] at h4
  exact le_of_tendsto_of_tendsto' h4 (((h2 (right_mem_Icc.2 hs)).tendsto.comp hct).sub
    ((h2 (left_mem_Icc.2 hs)).tendsto.comp hat)) h1

end EmbeddedContact.Ends
