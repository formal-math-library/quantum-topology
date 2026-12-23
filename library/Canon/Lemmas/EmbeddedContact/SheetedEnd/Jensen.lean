/-
Jensen's inequality for the distances between the values of a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Energy
import Canon.Lemmas.EmbeddedContact.SheetedEnd.JensenForm

/-!
# Jensen's inequality

Near a closed orbit a holomorphic curve is given by functions with several values.  The energy of
the logarithms of the distances between the values, cut off where the distances are very small, is
bounded, although the values may come together at many points.

## Main result

* `EmbeddedContact.Ends.IsSheeted.exists_integral_separationEnergy_le`: the inequality.
-/

open Complex Filter Topology Function MeasureTheory Metric Set
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {n : ℕ} {s₀ : ℝ} {y : ℝ × ℝ → Fin n → ℂ}
  {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}

/-- Functions that decay exponentially are integrable on a half-cylinder. -/
theorem integrableOn_of_exp {F : ℝ × ℝ → ℝ} (hF : ∀ x, 0 ≤ F x) {C κ s₁ : ℝ} (hκ : 0 < κ)
    (h : ∀ s, s₁ ≤ s → IntegrableOn F (Icc s (s + 1) ×ˢ Icc 0 1) ∧
      ∫ x in Icc s (s + 1) ×ˢ Icc 0 1, F x ≤ C * Real.exp (-κ * s)) :
    IntegrableOn F (Ici s₁ ×ˢ Icc 0 1) := by
  have h1 : Ici s₁ ×ˢ Icc (0 : ℝ) 1 ⊆ ⋃ k : ℕ, Icc (s₁ + k) (s₁ + k + 1) ×ˢ Icc (0 : ℝ) 1 := by
    intro x hx
    have h2 : 0 ≤ x.1 - s₁ := sub_nonneg.2 hx.1
    refine mem_iUnion.2 ⟨⌊x.1 - s₁⌋₊, ⟨?_, ?_⟩, hx.2⟩
    · linarith [Nat.floor_le h2]
    · linarith [Nat.lt_floor_add_one (x.1 - s₁)]
  refine (integrableOn_iUnion_of_summable_integral_norm
    (fun k : ℕ => (h (s₁ + k) (le_add_of_nonneg_right k.cast_nonneg)).1) ?_).mono_set h1
  have h3 : Summable fun k : ℕ => C * Real.exp (-κ * s₁) * Real.exp (-κ) ^ k :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _) (by simpa using hκ)).mul_left _
  refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun x => norm_nonneg _) (fun k => ?_) h3
  simp only [Real.norm_eq_abs, abs_of_nonneg (hF _)]
  refine (h _ (le_add_of_nonneg_right k.cast_nonneg)).2.trans_eq ?_
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  ring_nf

theorem IsSheeted.mono (h : IsSheeted K s₀ y y') {s₁ : ℝ} (hs : s₀ ≤ s₁) : IsSheeted K s₁ y y' where
  map_add_one := h.map_add_one
  eventually_injective x hx := h.eventually_injective x (hs.trans_lt hx)
  exists_sheets x hx := h.exists_sheets x (hs.trans_lt hx)
  isComplexSlope x i hx := h.isComplexSlope x i (hs.trans_lt hx)
  eventually_exists x ε hx := h.eventually_exists x ε (hs.trans_lt hx)
  exists_norm_le x hx := h.exists_norm_le x (hs.trans_lt hx)
  tendsto_zero := h.tendsto_zero

/-- The sizes of the values and their derivatives are integrable. -/
theorem IsSheeted.integrableOn_norm (h : IsSheeted K s₀ y y') {C κ s₁ : ℝ} (hκ : 0 < κ)
    (hs : s₀ < s₁) (hE : ∀ s, s₁ ≤ s →
      IntegrableOn (fun x => ∑ i, (‖y x i‖ ^ 2 + ‖y' x i‖ ^ 2)) (Icc s (s + 1) ×ˢ Icc 0 1) ∧
      ∫ x in Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1, ∑ i, (‖y x i‖ ^ 2 + ‖y' x i‖ ^ 2) ≤
        C * Real.exp (-κ * s)) :
    IntegrableOn (fun x => ∑ i, (‖y x i‖ + ‖y' x i‖)) (Ici s₁ ×ˢ Icc 0 1) := by
  refine integrableOn_of_exp (fun x => by positivity) (half_pos hκ) (C := 2 * n + C) fun s hs' => ?_
  obtain ⟨h1, h2⟩ := hE s hs'
  set r := Real.exp (-κ / 2 * s) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hrr : Real.exp (-κ * s) = r * r := by
    rw [hr, ← Real.exp_add]
    ring_nf
  have hm : AEStronglyMeasurable (fun x => ∑ i, (‖y x i‖ + ‖y' x i‖))
      (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) := by
    have h3 (x : ℝ × ℝ) (hx : s₀ < x.1) (hi : Injective (y x)) :
        ContinuousAt (fun x => ∑ i, (‖y x i‖ + ‖y' x i‖)) x := by
      obtain ⟨f, hf, -, -, hΦ⟩ := h.exists_localSheets hx hi
      refine ContinuousAt.congr ?_ (hΦ (fun u u' _ => ∑ i, (‖u i‖ + ‖u' i‖)) fun σ u u' =>
        funext fun _ => Equiv.sum_comp σ fun i => ‖u i‖ + ‖u' i‖).symm
      exact tendsto_finsetSum _ fun i _ => (hf i).continuousAt.norm.add
        ((hf i).continuousAt_fderiv (by simp)).norm
    have h4 : AEStronglyMeasurable (fun x => ∑ i, (‖y x i‖ + ‖y' x i‖)) (volume.restrict
        ((Icc s (s + 1) ×ˢ Icc 0 1) \ {x | x.1 ∈ Ioi s₀ ∧ ¬Injective (y x)})) := by
      refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_)
        ((measurableSet_Icc.prod measurableSet_Icc).diff h.countable_singular.measurableSet)
      have hx' := (hs.trans_le hs').trans_le hx.1.1.1
      exact (h3 x hx' (by_contra fun hi => hx.2 ⟨hx', hi⟩)).continuousWithinAt
    rwa [Measure.restrict_congr_set
      (sdiff_null_ae_eq_self (h.countable_singular.measure_zero volume))] at h4
  have hvol : volume.real (Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1) = 1 := by
    rw [volume_real_strip (by linarith), add_sub_cancel_left]
  have hfin : volume (Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1) ≠ ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hbound (x : ℝ × ℝ) : ∑ i, (‖y x i‖ + ‖y' x i‖) ≤
      2 * n * r + r⁻¹ * ∑ i, (‖y x i‖ ^ 2 + ‖y' x i‖ ^ 2) := by
    have h3 (a : ℝ) : a ≤ r + r⁻¹ * a ^ 2 := by
      have : r + r⁻¹ * a ^ 2 - a = r⁻¹ * ((a - r / 2) ^ 2 + 3 / 4 * r ^ 2) := by
        field_simp
        ring
      exact sub_nonneg.1 (this ▸ by positivity)
    calc _ ≤ ∑ i, ((r + r⁻¹ * ‖y x i‖ ^ 2) + (r + r⁻¹ * ‖y' x i‖ ^ 2)) :=
          Finset.sum_le_sum fun i _ => add_le_add (h3 _) (h3 _)
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
  have hc : IntegrableOn (fun _ : ℝ × ℝ => 2 * n * r) (Icc s (s + 1) ×ˢ Icc 0 1) :=
    integrableOn_const hfin
  have h4 : IntegrableOn (fun x => 2 * n * r + r⁻¹ * ∑ i, (‖y x i‖ ^ 2 + ‖y' x i‖ ^ 2))
      (Icc s (s + 1) ×ˢ Icc 0 1) := hc.add (h1.const_mul _)
  refine ⟨h4.mono' hm (.of_forall fun x => ?_), ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hbound x
  · refine (integral_mono_of_nonneg (.of_forall fun x => by positivity) h4
      (.of_forall hbound)).trans ?_
    rw [integral_add hc (h1.const_mul _), setIntegral_const, hvol,
      integral_const_mul, smul_eq_mul, one_mul]
    rw [hrr] at h2
    have h5 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hr0.le)
    have h6 : r⁻¹ * (C * (r * r)) = C * r := by field_simp
    rw [show -(κ / 2) * s = -κ / 2 * s by ring, ← hr]
    linarith

/-- On slices on which the values are different their distances are bounded below. -/
theorem IsSheeted.exists_exp_le (h : IsSheeted K s₀ y y') {s : ℝ} (hs : s₀ < s)
    (hi : ∀ t, Injective (y (s, t))) : ∃ R, 0 ≤ R ∧ ∀ t i j, i ≠ j →
      -R ≤ Real.log ‖y (s, t) i - y (s, t) j‖ := by
  let Φ (u : Fin n → ℂ) : ℝ := ∑ q ∈ Finset.univ.offDiag, |Real.log ‖u q.1 - u q.2‖|
  have h1 (t : ℝ) : ContinuousAt (fun x => Φ (y x)) (s, t) := by
    obtain ⟨f, hf, hfi, -, hΦ⟩ := h.exists_localSheets (x := (s, t)) hs (hi t)
    refine ContinuousAt.congr ?_ (hΦ (fun u _ _ => Φ u) fun σ u _ => funext fun _ =>
      Finset.sum_equiv (σ.prodCongr σ) (by simp) fun q _ => rfl).symm
    refine tendsto_finsetSum _ fun q hq => ContinuousAt.abs (ContinuousAt.log
      ((hf q.1).continuousAt.sub (hf q.2).continuousAt).norm (norm_ne_zero_iff.2 ?_))
    exact sub_ne_zero.2 (hfi.ne (by simpa using hq))
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun t => Φ (y (s, t)))
    fun t _ => (ContinuousAt.comp (f := fun t => (s, t)) (h1 t) (by fun_prop)).continuousWithinAt
  refine ⟨max R 0, le_max_right _ _, fun t i j hij => ?_⟩
  obtain ⟨t', ht', h2⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun t => y (s, t))
    (fun t => (h.map_add_one s t).1) one_pos t
  rw [show y (s, t) = y (s, t') from h2]
  have h3 := (le_abs_self _).trans (hR t' (Ico_subset_Icc_self ht'))
  have h4 : |Real.log ‖y (s, t') i - y (s, t') j‖| ≤ Φ (y (s, t')) :=
    Finset.single_le_sum (f := fun q : Fin n × Fin n => |Real.log ‖y (s, t') q.1 - y (s, t') q.2‖|)
      (fun q _ => abs_nonneg _) (a := (i, j)) (by simpa using hij)
  linarith [neg_abs_le (Real.log ‖y (s, t') i - y (s, t') j‖), le_max_left R 0]

/-- The inequality, if the values and their derivatives are integrable. -/
theorem IsSheeted.exists_integral_separationEnergy_le_of_integrableOn (hK : IsFibredTube K)
    (h : IsSheeted K s₀ y y') {s₁ : ℝ} (hs : s₀ < s₁)
    (hS : IntegrableOn (fun x => ∑ i, (‖y x i‖ ^ 2 + ‖y' x i‖ ^ 2)) (Ici s₁ ×ˢ Icc 0 1))
    (hV : IntegrableOn (fun x => ∑ i, (‖y x i‖ + ‖y' x i‖)) (Ici s₁ ×ˢ Icc 0 1)) :
    ∃ R C s₂ : ℝ, s₀ < s₂ ∧ ∀ T, 1 ≤ T →
      IntegrableOn (separationEnergy R T y y') (Icc s₂ T ×ˢ Icc 0 1) ∧
      ∫ x in Icc s₂ T ×ˢ Icc 0 1, separationEnergy R T y y' x ≤ C := by
  obtain ⟨C, c, hC, hc, hβ⟩ := h.exists_jensenForm hK
  obtain ⟨a, -, ha⟩ := h.exists_forall_norm_le one_half_pos
  set b := max s₁ (max a 0)
  have hb : s₁ ≤ b ∧ a ≤ b ∧ 0 ≤ b := by simp [b]
  replace h := h.mono (hs.le.trans hb.1)
  obtain ⟨s₂, ⟨hs₂, -⟩, hi⟩ := h.exists_slice le_rfl (lt_add_one b)
  obtain ⟨R, hR, hRi⟩ := h.exists_exp_le hs₂ hi
  let B := ∫ t in (0 : ℝ)..1, (∑ q ∈ Finset.univ.offDiag, imCLM.comp
    ((y (s₂, t) q.1 - y (s₂, t) q.2)⁻¹ • (y' (s₂, t) q.1 - y' (s₂, t) q.2))) (0, 1)
  let A := ∫ x in Ici s₁ ×ˢ Icc 0 1, ∑ i, (‖y x i‖ ^ 2 + ‖y' x i‖ ^ 2)
  let A' := ∫ x in Ici s₁ ×ˢ Icc 0 1, ∑ i, (‖y x i‖ + ‖y' x i‖)
  have hA : 0 ≤ A := integral_nonneg fun x => by positivity
  have hA' : 0 ≤ A' := integral_nonneg fun x => by positivity
  refine ⟨R, (|B| + C * (1 + R) * (3 + A + A')) / c, s₂, by linarith, fun T hT =>
    ⟨h.integrableOn_separationEnergy (isCompact_Icc.prod isCompact_Icc)
      (fun x hx => hs₂.trans_le hx.1.1) (by linarith), ?_⟩⟩
  obtain hTs | hTs := le_or_gt T s₂
  · have h1 : volume (Icc s₂ T ×ˢ Icc (0 : ℝ) 1) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        ENNReal.ofReal_of_nonpos (by linarith), zero_mul]
    rw [setIntegral_measure_zero _ h1]
    positivity
  have hT0 : 0 < T := by linarith
  let κ (x : ℝ × ℝ) : ℝ := 1 - Real.smoothTransition (x.1 / T - 1)
  let F (x : ℝ × ℝ) : ℝ := κ x * separationEnergy R T y y' x
  let G (x : ℝ × ℝ) : ℝ := T⁻¹ * (1 + ∑ i, (‖y x i‖ ^ 2 + ‖y' x i‖ ^ 2)) + ∑ i, (‖y x i‖ + ‖y' x i‖)
  set Q := Icc s₂ (2 * T) ×ˢ Icc (0 : ℝ) 1
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQs : Q ⊆ Ici s₁ ×ˢ Icc 0 1 := prod_mono_left fun s hs => hb.1.trans (hs₂.le.trans hs.1)
  have hF : IntegrableOn F Q := (h.integrableOn_separationEnergy hQ
    (fun x hx => hs₂.trans_le hx.1.1) hT0).continuousOn_mul
      (continuous_const.sub (Real.smoothTransition.continuous.comp (by fun_prop))).continuousOn hQ
  have h1 : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) Q := integrableOn_const hQ.measure_lt_top.ne
  have hS' : IntegrableOn (fun x => 1 + ∑ i, (‖y x i‖ ^ 2 + ‖y' x i‖ ^ 2)) Q :=
    h1.add (hS.mono_set hQs)
  have hG : IntegrableOn G Q := (hS'.const_mul _).add (hV.mono_set hQs)
  have h2 : ∫ x in Q, (c * F x - C * (1 + R) * G x) ≤ -B := by
    refine (h.integral_le_sub (β := fun x => jensenForm K R T x (y x) (y' x))
      (g := fun x => c * F x - C * (1 + R) * G x) hs₂ (by linarith) (fun s t => ?_)
      (fun x hx hi => ?_) (fun x hx => ?_)
      ((hF.const_mul c).sub (hG.const_mul _)) fun x hx hi => ?_).trans_eq ?_
    · have h3 (p : ℂ) : heightForm K (t + 1, p) = heightForm K (t, p) := by
        simp only [heightForm, hK.periodic]
      simp only [jensenForm, pairForm, h3, F, G, κ, separationEnergy, h.map_add_one s t, and_self]
    · exact (hβ (by linarith) hi (ha x (by linarith)) hR hT).1
    · obtain ⟨C', -, hC'⟩ := hK.toIsTubeStructure.exists_norm_jensenForm_le n hR hT
      refine ⟨C', nhdsWithin_le_nhds ?_⟩
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hx] with x' hx'
      exact hC' x' _ _ (ha x' (hb.2.1.trans (le_of_lt hx')))
    · refine le_trans ?_ (hβ (by linarith [hx.1]) hi (ha x (by linarith [hx.1])) hR hT).2
      dsimp only [F, G, κ]
      gcongr with i
      exact le_add_of_nonneg_left (sq_nonneg _)
    · have h3 (t : ℝ) := jensenForm_of_ge (K := K) (R := R) hT0 (x := (2 * T, t))
        le_rfl (y (2 * T, t)) (y' (2 * T, t))
      have h4 (t : ℝ) := jensenForm_of_le (K := K) hT0 (x := (s₂, t)) hTs.le
        (u' := y' (s₂, t)) (hRi t)
      simp only [h3, h4, B, zero_apply, intervalIntegral.integral_zero, zero_sub]
  rw [integral_sub (hF.const_mul c) (hG.const_mul _), integral_const_mul, integral_const_mul] at h2
  have h3 : ∫ x in Q, G x ≤ 3 + A + A' := by
    have h4 : ∫ x in Q, ∑ i, (‖y x i‖ ^ 2 + ‖y' x i‖ ^ 2) ≤ A :=
      setIntegral_mono_set hS (.of_forall fun x => by positivity) hQs.eventuallyLE
    have h5 : ∫ x in Q, ∑ i, (‖y x i‖ + ‖y' x i‖) ≤ A' :=
      setIntegral_mono_set hV (.of_forall fun x => by positivity) hQs.eventuallyLE
    have h6 : ∫ _ in Q, (1 : ℝ) = 2 * T - s₂ := by
      rw [setIntegral_const, volume_real_strip (by linarith), smul_eq_mul, mul_one]
    refine (integral_add (hS'.const_mul _) (hV.mono_set hQs)).trans_le (add_le_add ?_ h5)
    rw [integral_const_mul, integral_add h1 (hS.mono_set hQs), h6]
    rw [inv_mul_le_iff₀ hT0]
    nlinarith
  have h4 : ∫ x in Icc s₂ T ×ˢ Icc 0 1, separationEnergy R T y y' x ≤ ∫ x in Q, F x := by
    have h5 : ∫ x in Icc s₂ T ×ˢ Icc 0 1, separationEnergy R T y y' x =
        ∫ x in Icc s₂ T ×ˢ Icc 0 1, F x := by
      refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun x hx => ?_
      have : x.1 / T - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hT0]
        exact hx.1.2
      simp only [F, κ, Real.smoothTransition.zero_of_nonpos this, sub_zero, one_mul]
    rw [h5]
    refine setIntegral_mono_set hF (.of_forall fun x => ?_)
      (prod_mono_left (Icc_subset_Icc_right (by linarith))).eventuallyLE
    exact mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))
      (separationEnergy_nonneg hT0.le x)
  have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hC (by linarith : 0 ≤ 1 + R))
  rw [le_div_iff₀' hc]
  linarith [neg_le_abs B, mul_le_mul_of_nonneg_left h4 hc.le]

/-- **Jensen's inequality** for the distances between the values. -/
theorem IsSheeted.exists_integral_separationEnergy_le (hK : IsFibredTube K)
    (hn : IsNondegenerateTube n K) (h : IsSheeted K s₀ y y') : ∃ R C s₁ : ℝ, s₀ < s₁ ∧ ∀ T, 1 ≤ T →
      IntegrableOn (separationEnergy R T y y') (Icc s₁ T ×ˢ Icc 0 1) ∧
      ∫ x in Icc s₁ T ×ˢ Icc 0 1, separationEnergy R T y y' x ≤ C := by
  obtain ⟨C, κ, s₁, hκ, hs, hE⟩ := h.exists_integral_le hK hn
  exact h.exists_integral_separationEnergy_le_of_integrableOn hK hs
    (integrableOn_of_exp (fun x => by positivity) hκ hE) (h.integrableOn_norm hκ hs hE)

end EmbeddedContact.Ends
