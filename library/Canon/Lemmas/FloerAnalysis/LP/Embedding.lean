import Canon.FloerAnalysis.SobolevStrip
import Canon.Lemmas.FloerAnalysis.CR.Space
import Canon.Lemmas.FloerAnalysis.LP.Ehrling
import Canon.Lemmas.FloerAnalysis.LP.Mollify

/-!
# Morrey's embedding on the strip

A function on the strip that is, with its weak partial derivatives, in `Lᵖ` for a finite `p > 2`
has a representative that is continuous up to the two edges, bounded and Hölder continuous of
exponent `1 - 2 / p`, both by the `W^{1,p}` norm. It is obtained as the limit of mollifications on
the rectangles inside the strip, so no extension across the edges is needed. The supremum bound is
also given window by window, with Ehrling's inequality as a consequence.
-/

open MeasureTheory Filter Set Metric ContinuousLinearMap FloerAnalysis.CR
open scoped Topology ENNReal NNReal Convolution

noncomputable section

namespace FloerAnalysis.LP

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {p : ℝ≥0∞}

/-- The Lebesgue measure of the plane is a Haar measure. -/
theorem isAddHaarMeasure_volume_plane : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

attribute [local instance] isAddHaarMeasure_volume_plane

/-- The two edges of the strip are null. -/
theorem restrict_interior_strip :
    (volume : Measure (ℝ × ℝ)).restrict (interior (Icc (0 : ℝ) 1 ×ˢ univ)) =
        volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ) :=
  Measure.restrict_congr_set (interior_ae_eq_of_null_frontier
    (((convex_Icc 0 1).prod convex_univ : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ univ)).addHaar_frontier
        volume))

/-- Near a point whose closed ball of the radius of the bump lies in the interior of `U`, the
derivative of the mollification is the mollification of the weak partial derivative. -/
theorem fderiv_mollified_eq_of_hasWeakPartial {U : Set (ℝ × ℝ)} (hU : MeasurableSet U)
    {v : ℝ × ℝ} {f g : ℝ × ℝ → V} (h : HasWeakPartial U v f g)
    (hf : LocallyIntegrable (U.indicator f)) (φ : ContDiffBump (0 : ℝ × ℝ)) {x : ℝ × ℝ}
    (hx : closedBall x φ.rOut ⊆ interior U) :
    fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] U.indicator f) x v
      = (φ.normed volume ⋆[lsmul ℝ ℝ, volume] U.indicator g) x := by
  set k := φ.normed (volume : Measure (ℝ × ℝ))
  set F := U.indicator f
  have hk : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) k := φ.contDiff_normed
  have hck : HasCompactSupport k := φ.hasCompactSupport_normed
  set L : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] (ℝ × ℝ) →L[ℝ] V :=
    (lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).precompL (ℝ × ℝ) with hL
  have hk1 : ContDiff ℝ 1 k := hk.of_le (by exact_mod_cast le_top)
  have hd := hck.hasFDerivAt_convolution_left (lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V) hk1 hf x
  have hi : Integrable (fun t => L (fderiv ℝ k (x - t)) (F t)) :=
    ((hck.fderiv ℝ).convolutionExists_left L (hk1.continuous_fderiv one_ne_zero) hf
      x).integrable_swap
  have hcs : HasCompactSupport fun y => k (x - y) := hck.comp_homeomorph (Homeomorph.subLeft x)
  have hsupp : tsupport (fun y => k (x - y)) ⊆ interior U := by
    refine (closure_minimal (fun y hy => ?_) isClosed_closedBall).trans hx
    have : x - y ∈ tsupport k := subset_tsupport _ hy
    rw [φ.tsupport_normed_eq] at this
    simpa [mem_closedBall, dist_eq_norm, norm_sub_rev y x] using this
  have hw := (h _ (hk.comp (contDiff_const.sub contDiff_id)) hcs hsupp).2.2
  have hdy : ∀ y, fderiv ℝ (fun y => k (x - y)) y v = -fderiv ℝ k (x - y) v := fun y => by
    have h2 := ((hk1.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)
    rw [show (fun y => k (x - y)) = k ∘ fun y => x - y from rfl, h2.fderiv]
    simp
  rw [hd.fderiv, convolution_eq_swap, convolution_lsmul_swap,
    ContinuousLinearMap.integral_apply hi]
  calc ∫ y, L (fderiv ℝ k (x - y)) (F y) v
      = -∫ y in U, fderiv ℝ (fun y => k (x - y)) y v • f y := by
        rw [← integral_neg, ← integral_indicator hU]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ U <;> simp [F, hy, hdy, hL, precompL_apply]
    _ = ∫ y in U, k (x - y) • g y := hw.symm
    _ = ∫ y, k (x - y) • U.indicator g y := by
        rw [← integral_indicator hU]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ U <;> simp [hy]

/-- The rectangle of height one above `a` at distance `δ` from the edges of the strip. -/
private def innerBox (δ a : ℝ) : Set (ℝ × ℝ) := Icc δ (1 - δ) ×ˢ Icc a (a + 1)

private theorem innerBox_convex (δ a : ℝ) : Convex ℝ (innerBox δ a) :=
  (convex_Icc _ _).prod (convex_Icc _ _)

private theorem innerBox_measurable (δ a : ℝ) : MeasurableSet (innerBox δ a) :=
  measurableSet_Icc.prod measurableSet_Icc

private theorem innerBox_subset {δ a : ℝ} (hδ : 0 < δ) : innerBox δ a ⊆
    interior (Icc (0 : ℝ) 1 ×ˢ univ) := by
  rw [interior_strip]
  exact prod_mono (fun s hs => ⟨hδ.trans_le hs.1, by linarith [hs.2]⟩) (subset_univ _)

private theorem innerBox_dist {δ a : ℝ} (hδ : 0 < δ) :
    ∀ x ∈ innerBox δ a, ∀ y ∈ innerBox δ a, ‖y - x‖ ≤ 2 := by
  rintro ⟨s, t⟩ ⟨hs, ht⟩ ⟨s', t'⟩ ⟨hs', ht'⟩
  simp only [Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
  simp only [mem_Icc] at hs ht hs' ht'
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem half_le_volume_innerBox {δ a : ℝ} (hδ : δ ≤ 1 / 4) :
    ENNReal.ofReal (1 / 2) ≤ volume (innerBox δ a) := by
  rw [innerBox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- On the open strip the mollifications of a `W^{1,p}` function converge pointwise to a
representative with the supremum and Hölder bounds. -/
private theorem exists_rep_interior (hp : 2 < p) (hp' : p ≠ ∞) {f g₁ g₂ : ℝ × ℝ → V}
    (hf : MemLp f p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)))
        (hg₁ : MemLp g₁ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)))
    (hg₂ : MemLp g₂ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)))
        (h₁ : HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (1, 0) f g₁)
    (h₂ : HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (0, 1) f g₂) :
    ∃ u : ℝ × ℝ → V, f =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)] u ∧
      (∀ a : ℝ, ∀ x ∈ interior (Icc (0 : ℝ) 1 ×ˢ univ), x.2 ∈ Icc a (a + 1) → ‖u x‖ₑ
        ≤ 2 * (eLpNorm f p (volume.restrict (Icc 0 1 ×ˢ Icc a (a + 1)))
          + ENNReal.ofReal (2 * (p.toReal / (p.toReal - 2)))
            * (eLpNorm g₁ p (volume.restrict (Icc 0 1 ×ˢ Icc a (a + 1)))
              + eLpNorm g₂ p (volume.restrict (Icc 0 1 ×ˢ Icc a (a + 1)))))) ∧
      ∀ x ∈ interior (Icc (0 : ℝ) 1 ×ˢ univ), ∀ y ∈ interior (Icc (0 : ℝ) 1 ×ˢ univ),
          |y.2 - x.2| ≤ 1 →
        ‖u y - u x‖ₑ ≤ 2 * ENNReal.ofReal (4 * (p.toReal / (p.toReal - 2)) * 2 ^ (2 / p.toReal)
            * ‖y - x‖ ^ (1 - 2 / p.toReal))
          * (eLpNorm g₁ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) +
              eLpNorm g₂ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))) := by
  have hp1 : 1 < p := ((by norm_num : (1 : ℝ≥0∞) < 2)).trans hp
  have hq : 2 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp').2 hp
  have hrank : (Module.finrank ℝ (ℝ × ℝ) : ℝ) = 2 := by norm_num
  set σ := (volume : Measure (ℝ × ℝ)).restrict (Icc (0 : ℝ) 1 ×ˢ univ)
  have hind : ∀ {w : ℝ × ℝ → V}, MemLp w p σ →
      MemLp ((Icc (0 : ℝ) 1 ×ˢ univ).indicator w) p volume := fun hw =>
    (memLp_indicator_iff_restrict measurableSet_strip).2 hw
  set φ : ℕ → ContDiffBump (0 : ℝ × ℝ) := fun k =>
    ⟨1 / (2 * (k + 1)), 1 / (k + 1), by positivity, by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]⟩
  have hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set mol : (ℝ × ℝ → V) → ℕ → ℝ × ℝ → V := fun w k =>
    (φ k).normed volume ⋆[lsmul ℝ ℝ, volume] (Icc (0 : ℝ) 1 ×ˢ univ).indicator w
  have hmol : ∀ {w : ℝ × ℝ → V}, MemLp w p σ →
      Tendsto (fun k => eLpNorm (mol w k - (Icc (0 : ℝ) 1 ×ˢ univ).indicator w) p volume) atTop (𝓝
          0) := fun hw =>
    tendsto_eLpNorm_normed_convolution_sub hφ hp1.le hp' (hind hw)
  have hsmooth : ∀ k, ContDiff ℝ 1 (mol f k) := fun k =>
    ((φ k).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left (lsmul ℝ ℝ)
      ((φ k).contDiff_normed (n := 1)) ((hind hf).locallyIntegrable hp1.le)
  -- the differential as a function of the two partial derivatives
  set T : V × V →L[ℝ] (ℝ × ℝ) →L[ℝ] V :=
    (smulRightL ℝ (ℝ × ℝ) V (fst ℝ ℝ ℝ)).comp (fst ℝ V V)
      + (smulRightL ℝ (ℝ × ℝ) V (snd ℝ ℝ ℝ)).comp (snd ℝ V V)
  have hT : ∀ a b : V, ∀ x : ℝ × ℝ, T (a, b) x = x.1 • a + x.2 • b := fun a b x => by simp [T]
  have hTn : ∀ a b : V, ‖T (a, b)‖ ≤ ‖a‖ + ‖b‖ := fun a b => by
    refine opNorm_le_bound _ (by positivity) fun x => ?_
    rw [hT, add_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, mul_comm ‖x.1‖, mul_comm ‖x.2‖]
    gcongr
    · exact norm_fst_le x
    · exact norm_snd_le x
  set G : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] V := fun x => T (g₁ x, g₂ x)
  have hTle : ∀ (ν : Measure (ℝ × ℝ)) (a b : ℝ × ℝ → V), AEStronglyMeasurable a ν →
      AEStronglyMeasurable b ν →
      eLpNorm (fun x => T (a x, b x)) p ν ≤ eLpNorm a p ν + eLpNorm b p ν := fun ν a b ha hb =>
    (eLpNorm_mono_real (g := fun x => ‖a x‖ + ‖b x‖) fun x => hTn _ _).trans
      ((eLpNorm_add_le ha.norm hb.norm hp1.le).trans_eq (by rw [eLpNorm_norm, eLpNorm_norm]))
  have hGm : MemLp G p σ :=
    ⟨T.continuous.comp_aestronglyMeasurable (hg₁.1.prodMk hg₂.1),
      (hTle σ g₁ g₂ hg₁.1 hg₂.1).trans_lt (ENNReal.add_lt_top.2 ⟨hg₁.2, hg₂.2⟩)⟩
  -- the limit on each inner box
  have hbox : ∀ δ a : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ v : ℝ × ℝ → V,
      (∀ x ∈ innerBox δ a, Tendsto (fun k => mol f k x) atTop (𝓝 (v x))) ∧
      f =ᵐ[volume.restrict (innerBox δ a)] v ∧
      (∀ x ∈ innerBox δ a, ‖v x‖ₑ ≤ 2 * (eLpNorm f p (volume.restrict (innerBox δ a))
        + ENNReal.ofReal (2 * (p.toReal / (p.toReal - 2)))
          * eLpNorm G p (volume.restrict (innerBox δ a)))) ∧
      ∀ x ∈ innerBox δ a, ∀ y ∈ innerBox δ a, ‖v y - v x‖ₑ
        ≤ 2 * ENNReal.ofReal (4 * (p.toReal / (p.toReal - 2)) * 2 ^ (2 / p.toReal)
            * ‖y - x‖ ^ (1 - 2 / p.toReal)) * eLpNorm G p σ := by
    intro δ a hδ hδ'
    set D := innerBox δ a
    have hDs : D ⊆ (Icc (0 : ℝ) 1 ×ˢ univ) := (innerBox_subset hδ).trans interior_subset
    have hνσ : volume.restrict D ≤ σ := Measure.restrict_mono_set volume hDs
    have hrest : ∀ w : ℝ × ℝ → V, (Icc (0 : ℝ) 1 ×ˢ univ).indicator w =ᵐ[volume.restrict D] w :=
        fun w => by
      filter_upwards [ae_restrict_mem (innerBox_measurable δ a)] with x hx
      exact indicator_of_mem (hDs hx) w
    have hmol' : ∀ {w : ℝ × ℝ → V}, MemLp w p σ →
        Tendsto (fun k => eLpNorm (mol w k - w) p (volume.restrict D)) atTop (𝓝 0) := fun {w} hw =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hmol hw) (fun _ => zero_le)
        fun k => (eLpNorm_congr_ae (EventuallyEq.rfl.sub (hrest w).symm)).trans_le
          (eLpNorm_mono_measure _ Measure.restrict_le_self)
    have hev : ∀ᶠ k in atTop, ∀ x ∈ D,
        fderiv ℝ (mol f k) x = T (mol g₁ k x, mol g₂ k x) := by
      filter_upwards [hφ.eventually (eventually_lt_nhds hδ)] with k hk x hx
      have hball : closedBall x (φ k).rOut ⊆ interior (Icc (0 : ℝ) 1 ×ˢ univ) := by
        intro y hy
        rw [interior_strip]
        rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le] at hy
        obtain ⟨h1, h2⟩ := hx.1
        exact ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, mem_univ _⟩
      have d₁ := fderiv_mollified_eq_of_hasWeakPartial measurableSet_strip h₁
        ((hind hf).locallyIntegrable hp1.le) (φ k) hball
      have d₂ := fderiv_mollified_eq_of_hasWeakPartial measurableSet_strip h₂
        ((hind hf).locallyIntegrable hp1.le) (φ k) hball
      refine ContinuousLinearMap.ext fun z => ?_
      have hz : z = z.1 • ((1, 0) : ℝ × ℝ) + z.2 • ((0, 1) : ℝ × ℝ) := by simp
      conv_lhs => rw [hz, map_add, map_smul, map_smul, d₁, d₂]
      rw [hT]
    have hG : Tendsto (fun k => eLpNorm (fderiv ℝ (mol f k) - G) p (volume.restrict D)) atTop
        (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using (hmol' hg₁).add (hmol' hg₂)) (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [hev] with k hk
      have hmm : ∀ {w : ℝ × ℝ → V}, MemLp w p σ →
          AEStronglyMeasurable (mol w k - w) (volume.restrict D) := fun {w} hw =>
        (((φ k).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left (lsmul ℝ ℝ)
          ((φ k).contDiff_normed (n := 1))
          ((hind hw).locallyIntegrable hp1.le)).continuous.aestronglyMeasurable.sub
            (hw.1.mono_measure hνσ)
      refine le_of_eq_of_le (eLpNorm_congr_ae ?_) (hTle _ _ _ (hmm hg₁) (hmm hg₂))
      filter_upwards [ae_restrict_mem (innerBox_measurable δ a)] with x hx
      simp only [Pi.sub_apply, G, hk x hx, ← map_sub, Prod.mk_sub_mk]
    obtain ⟨v, -, hU, hae, hsup, hhol⟩ := exists_continuous_of_tendsto_eLpNorm
      (innerBox_convex δ a) (innerBox_measurable δ a) (innerBox_dist hδ) hp1 hp'
      (by rw [hrank]; exact hq)
      ((ENNReal.ofReal_pos.2 one_half_pos).trans_le (half_le_volume_innerBox hδ')).ne'
      (fun k x _ => (((hsmooth k).differentiable one_ne_zero) x).hasFDerivAt.hasFDerivWithinAt)
      (fun k => ((hsmooth k).continuous_fderiv one_ne_zero).continuousOn)
      (hf.mono_measure hνσ) (hGm.mono_measure hνσ) (hmol' hf) hG
    have hone : volume D ^ (-(1 / p.toReal)) ≤ 2 := by
      rw [ENNReal.rpow_neg, ENNReal.inv_le_iff_inv_le]
      calc (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
            rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
        _ ≤ ENNReal.ofReal ((1 / 2) ^ (1 / p.toReal)) := ENNReal.ofReal_le_ofReal
            (Real.self_le_rpow_of_le_one (by norm_num) (by norm_num)
              (by rw [div_le_one (by linarith)]; linarith))
        _ = ENNReal.ofReal (1 / 2) ^ (1 / p.toReal) :=
            (ENNReal.ofReal_rpow_of_pos (by norm_num)).symm
        _ ≤ _ := ENNReal.rpow_le_rpow (half_le_volume_innerBox hδ') (by positivity)
    refine ⟨v, fun x hx => hU.tendsto_at hx, hae, fun x hx => ?_, fun x hx y hy => ?_⟩
    · refine (hsup x hx).trans ?_
      rw [hrank]
      exact mul_le_mul_left hone _
    · refine (hhol x hx y hy).trans ?_
      rw [hrank, mul_comm 2 (ENNReal.ofReal _)]
      gcongr
  choose! v hv hvae hvsup hvhol using hbox
  set u : ℝ × ℝ → V := fun x => limUnder atTop fun k => mol f k x
  have huv : ∀ δ a : ℝ, 0 < δ → δ ≤ 1 / 4 → ∀ x ∈ innerBox δ a, u x = v δ a x :=
    fun δ a hδ hδ' x hx => (hv δ a hδ hδ' x hx).limUnder_eq
  have hGle : eLpNorm G p σ ≤ eLpNorm g₁ p σ + eLpNorm g₂ p σ := hTle σ g₁ g₂ hg₁.1 hg₂.1
  refine ⟨u, ?_, fun a x hx hxa => ?_, fun x hx y hy hxy => ?_⟩
  · rw [show σ =
      volume.restrict (interior (Icc (0 : ℝ) 1 ×ˢ univ)) from restrict_interior_strip.symm]
    have hcover : interior (Icc (0 : ℝ) 1 ×ˢ univ)
        ⊆ ⋃ i : ℕ × ℤ, innerBox (1 / ((i.1 : ℝ) + 4)) (i.2 : ℝ) := by
      rw [interior_strip]
      rintro ⟨s, t⟩ ⟨⟨h0, h1⟩, -⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min h0 (sub_pos.2 h1))
      refine mem_iUnion.2 ⟨(n, ⌊t⌋), ⟨?_, ?_⟩, Int.floor_le t,
        (Int.lt_floor_add_one t).le⟩
      all_goals
        have : (1 : ℝ) / (n + 4) ≤ 1 / (n + 1) := by gcongr; norm_num
        linarith [lt_min_iff.1 hn]
    refine ae_restrict_of_ae_restrict_of_subset hcover ((ae_restrict_iUnion_iff _ _).2 fun i => ?_)
    have hδ : (1 : ℝ) / ((i.1 : ℝ) + 4) ≤ 1 / 4 := by
      gcongr
      linarith [(i.1.cast_nonneg : (0 : ℝ) ≤ _)]
    filter_upwards [hvae _ (i.2 : ℝ) (by positivity) hδ,
      ae_restrict_mem (innerBox_measurable (1 / ((i.1 : ℝ) + 4)) (i.2 : ℝ))] with x hx hxD
    rw [hx, huv _ _ (by positivity) hδ x hxD]
  · rw [interior_strip] at hx
    obtain ⟨⟨h0, h1⟩, -⟩ := hx
    set δ := min (1 / 4) (min x.1 (1 - x.1))
    have hδ : 0 < δ := lt_min (by norm_num) (lt_min h0 (sub_pos.2 h1))
    have hxD : x ∈ innerBox δ a :=
      ⟨⟨(min_le_right _ _).trans (min_le_left _ _),
        by linarith [(min_le_right (1 / 4) _).trans (min_le_right x.1 (1 - x.1))]⟩, hxa⟩
    rw [huv δ a hδ (min_le_left _ _) x hxD]
    refine (hvsup δ a hδ (min_le_left _ _) x hxD).trans ?_
    set W : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc a (a + 1)
    have hDW : volume.restrict (innerBox δ a) ≤ volume.restrict W :=
      Measure.restrict_mono_set volume
        (prod_mono (Icc_subset_Icc hδ.le (by linarith)) subset_rfl)
    have hWσ : volume.restrict W ≤ σ :=
      Measure.restrict_mono_set volume (prod_mono subset_rfl (subset_univ _))
    gcongr
    exact (eLpNorm_mono_measure _ hDW).trans
      (hTle _ g₁ g₂ (hg₁.1.mono_measure hWσ) (hg₂.1.mono_measure hWσ))
  · rw [interior_strip] at hx hy
    obtain ⟨⟨x0, x1⟩, -⟩ := hx
    obtain ⟨⟨y0, y1⟩, -⟩ := hy
    set δ := min (1 / 4) (min (min x.1 (1 - x.1)) (min y.1 (1 - y.1)))
    have hδ : 0 < δ := lt_min (by norm_num)
      (lt_min (lt_min x0 (sub_pos.2 x1)) (lt_min y0 (sub_pos.2 y1)))
    have l1 : δ ≤ x.1 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    have l2 : δ ≤ 1 - x.1 :=
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    have l3 : δ ≤ y.1 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have l4 : δ ≤ 1 - y.1 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    rw [abs_le] at hxy
    set a := min x.2 y.2
    have hxD : x ∈ innerBox δ a := ⟨⟨l1, by linarith⟩, min_le_left _ _, by
      rcases min_choice x.2 y.2 with h | h <;> simp only [a, h] <;> linarith⟩
    have hyD : y ∈ innerBox δ a := ⟨⟨l3, by linarith⟩, min_le_right _ _, by
      rcases min_choice x.2 y.2 with h | h <;> simp only [a, h] <;> linarith⟩
    rw [huv δ a hδ (min_le_left _ _) x hxD, huv δ a hδ (min_le_left _ _) y hyD]
    refine (hvhol δ a hδ (min_le_left _ _) x hxD y hyD).trans ?_
    gcongr

/-- Morrey's embedding on the strip, with a local form of the supremum bound: a function in
`W^{1,p}`, `2 < p < ∞`, agrees almost everywhere with a map that is continuous on the closed strip,
bounded on each unit window by a constant times the `W^{1,p}` norm of that window, and Hölder
continuous of exponent `1 - 2 / p`. -/
theorem exists_continuous_rep_strip_window (hp : 2 < p) (hp' : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f g₁ g₂ : ℝ × ℝ → V, MemLp f p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) →
      MemLp g₁ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) →
          MemLp g₂ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) →
      HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (1, 0) f g₁ →
          HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (0, 1) f g₂ →
      ∃ u : ℝ × ℝ → V, ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ univ) ∧ f
          =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)] u ∧
        (∀ a : ℝ, ∀ x ∈ Icc 0 1 ×ˢ Icc a (a + 1),
          ‖u x‖ₑ ≤ C * (eLpNorm f p (volume.restrict (Icc 0 1 ×ˢ Icc a (a + 1)))
            + eLpNorm g₁ p (volume.restrict (Icc 0 1 ×ˢ Icc a (a + 1)))
            + eLpNorm g₂ p (volume.restrict (Icc 0 1 ×ˢ Icc a (a + 1))))) ∧
        ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ univ), ∀ y ∈ (Icc (0 : ℝ) 1 ×ˢ univ), ‖u y - u x‖ₑ ≤
            C * ENNReal.ofReal (‖y - x‖ ^ (1 - 2 / p.toReal))
          * (eLpNorm f p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) +
              eLpNorm g₁ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))
            + eLpNorm g₂ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))) := by
  have hq : 2 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp').2 hp
  set α := 1 - 2 / p.toReal
  have hα : 0 < α := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hq
  set c₀ := Real.toNNReal (2 * (p.toReal / (p.toReal - 2)))
  set c₁ := Real.toNNReal (4 * (p.toReal / (p.toReal - 2)) * 2 ^ (2 / p.toReal))
  refine ⟨2 * c₁ + 4 * (1 + c₀), fun f g₁ g₂ hf hg₁ hg₂ h₁ h₂ => ?_⟩
  obtain ⟨u, hu, hsup, hhol⟩ := exists_rep_interior hp hp' hf hg₁ hg₂ h₁ h₂
  set σ := (volume : Measure (ℝ × ℝ)).restrict (Icc (0 : ℝ) 1 ×ˢ univ)
  set N := eLpNorm f p σ + eLpNorm g₁ p σ + eLpNorm g₂ p σ
  have hN : N ≠ ∞ := (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨hf.2, hg₁.2⟩, hg₂.2⟩).ne
  set C : ℝ≥0 := 2 * c₁ + 4 * (1 + c₀)
  have hB : ∀ a : ℝ, ∀ x ∈ interior (Icc (0 : ℝ) 1 ×ˢ univ), x.2 ∈ Icc a (a + 1) → ‖u x‖ₑ
      ≤ ((2 * (1 + c₀) : ℝ≥0) : ℝ≥0∞) * (eLpNorm f p (volume.restrict (Icc 0 1 ×ˢ Icc a (a + 1)))
        + eLpNorm g₁ p (volume.restrict (Icc 0 1 ×ˢ Icc a (a + 1)))
        + eLpNorm g₂ p (volume.restrict (Icc 0 1 ×ˢ Icc a (a + 1)))) := fun a x hx hxa => by
    refine (hsup a x hx hxa).trans ?_
    change 2 * (_ + (c₀ : ℝ≥0∞) * _) ≤ _
    rw [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_assoc, ENNReal.coe_add, ENNReal.coe_one,
      add_mul, one_mul]
    refine mul_le_mul_right (add_le_add ?_ (mul_le_mul_right ?_ _)) _
    · rw [add_assoc]
      exact le_self_add
    · rw [add_assoc]
      exact le_add_self
  have hB' : ∀ x ∈ interior (Icc (0 : ℝ) 1 ×ˢ univ), ‖u x‖ₑ ≤ ((2 * (1 +
      c₀) : ℝ≥0) : ℝ≥0∞) * N := fun x hx => by
    refine (hB x.2 x hx ⟨le_rfl, by linarith⟩).trans ?_
    have : volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc x.2 (x.2 + 1)) ≤ σ :=
      Measure.restrict_mono_set volume (prod_mono subset_rfl (subset_univ _))
    simp only [N]
    gcongr
  have hC : ∀ x ∈ interior (Icc (0 : ℝ) 1 ×ˢ univ), ∀ y ∈ interior (Icc (0 : ℝ) 1 ×ˢ univ),
      ‖u y - u x‖ₑ ≤ C * ENNReal.ofReal (‖y - x‖ ^ α) * N := fun x hx y hy => by
    rcases le_or_gt |y.2 - x.2| 1 with h | h
    · refine (hhol x hx y hy h).trans ?_
      rw [ENNReal.ofReal_mul' (Real.rpow_nonneg (norm_nonneg _) _), ← mul_assoc (2 : ℝ≥0∞)]
      gcongr
      · change 2 * (c₁ : ℝ≥0∞) ≤ C
        rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul]
        exact ENNReal.coe_le_coe.2 le_self_add
      · simp only [N, add_assoc]; exact le_add_self
    · have h1 : 1 ≤ ENNReal.ofReal (‖y - x‖ ^ α) :=
        ENNReal.one_le_ofReal.2 (Real.one_le_rpow ((by
          have := norm_snd_le (y - x)
          simp only [Prod.snd_sub, Real.norm_eq_abs] at this
          linarith)) hα.le)
      calc ‖u y - u x‖ₑ ≤ ‖u y‖ₑ + ‖u x‖ₑ := enorm_sub_le
        _ ≤ ((4 * (1 + c₀) : ℝ≥0) : ℝ≥0∞) * N := by
            refine (add_le_add (hB' y hy) (hB' x hx)).trans_eq ?_
            rw [← add_mul, ← ENNReal.coe_add, ← two_mul, ← mul_assoc]
            norm_num
        _ = ((4 * (1 + c₀) : ℝ≥0) : ℝ≥0∞) * 1 * N := by rw [mul_one]
        _ ≤ _ := by gcongr; exact le_add_self
  have hclosure : ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ univ),
      (𝓝[interior (Icc (0 : ℝ) 1 ×ˢ univ)] x).NeBot := fun x hx =>
    mem_closure_iff_nhdsWithin_neBot.1 (closure_interior_strip.ge hx)
  -- the extension to the two edges
  have hunif : UniformContinuousOn u (interior (Icc (0 : ℝ) 1 ×ˢ univ)) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    have ht : Tendsto (fun r : ℝ => C * ENNReal.ofReal (r ^ α) * N) (𝓝 0) (𝓝 0) := by
      have h0 : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ α)) (𝓝 0) (𝓝 0) := by
        have := (ENNReal.continuous_ofReal.comp (Real.continuous_rpow_const hα.le)).tendsto (0 : ℝ)
        simpa [Function.comp_def, Real.zero_rpow hα.ne'] using this
      simpa using ENNReal.Tendsto.mul_const
        (ENNReal.Tendsto.const_mul h0 (Or.inr ENNReal.coe_ne_top)) (Or.inr hN)
    obtain ⟨η, hη, hlt⟩ := Metric.eventually_nhds_iff.1
      (ht.eventually_lt_const (ENNReal.ofReal_pos.2 hε))
    refine ⟨η, hη, fun a ha b hb hab => ?_⟩
    rw [dist_eq_norm, norm_sub_rev] at hab
    have := (hC a ha b hb).trans_lt (hlt (y := ‖b - a‖) (by simpa using hab))
    rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hε, norm_sub_rev] at this
    rwa [dist_eq_norm]
  have hlim : ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ univ), ∃ y,
      Tendsto u (𝓝[interior (Icc (0 : ℝ) 1 ×ˢ univ)] x) (𝓝 y) := fun x hx => by
    have := hclosure x hx
    refine cauchy_map_iff_exists_tendsto.1 ?_
    have hc : Cauchy (𝓝[interior (Icc (0 : ℝ) 1 ×ˢ univ)] x) := cauchy_nhds.mono nhdsWithin_le_nhds
    exact ⟨this.map u, by
      rw [prod_map_map_eq]
      refine hunif.mono_left (le_inf hc.2 ?_)
      exact le_principal_iff.2 (prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin)⟩
  have hcu : ContinuousOn (extendFrom (interior (Icc (0 : ℝ) 1 ×ˢ univ)) u)
      (Icc (0 : ℝ) 1 ×ˢ univ) :=
    continuousOn_extendFrom closure_interior_strip.ge hlim
  have heq : EqOn (extendFrom (interior (Icc (0 : ℝ) 1 ×ˢ univ)) u) u (interior (Icc (0 : ℝ) 1 ×ˢ
      univ)) := fun x hx => by
    have : (𝓝[interior (Icc (0 : ℝ) 1 ×ˢ univ)] x).NeBot := hclosure x (interior_subset hx)
    exact extendFrom_extends hunif.continuousOn x hx
  refine ⟨extendFrom (interior (Icc (0 : ℝ) 1 ×ˢ univ)) u, hcu, ?_, fun a x hx => ?_,
      fun x hx y hy => ?_⟩
  · refine hu.trans ?_
    rw [show σ =
        volume.restrict (interior (Icc (0 : ℝ) 1 ×ˢ univ)) from restrict_interior_strip.symm]
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
    exact (heq hx).symm
  · set W : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc a (a + 1)
    have hWs : W ⊆ (Icc (0 : ℝ) 1 ×ˢ univ) := prod_mono subset_rfl (subset_univ _)
    obtain ⟨l, hl⟩ := hlim x (hWs hx)
    have := hclosure x (hWs hx)
    rw [extendFrom_eq (closure_interior_strip.ge (hWs hx)) hl]
    have hW : x ∈ closure (interior W) := by
      rwa [interior_prod_eq, interior_Icc, interior_Icc, closure_prod_eq, closure_Ioo zero_ne_one,
        closure_Ioo (by linarith)]
    have : (𝓝[interior W] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hW
    refine le_of_tendsto (hl.mono_left (nhdsWithin_mono _ (interior_mono hWs))).enorm
      (eventually_nhdsWithin_of_forall fun z hz =>
        (hB a z (interior_mono hWs hz) (interior_subset hz).2).trans ?_)
    refine mul_le_mul_left (ENNReal.coe_le_coe.2 ?_) _
    exact le_trans (mul_le_mul_left (by norm_num : (2 : ℝ≥0) ≤ 4) _) le_add_self
  · obtain ⟨l, hl⟩ := hlim x hx
    obtain ⟨m, hm⟩ := hlim y hy
    have := hclosure x hx
    have := hclosure y hy
    rw [extendFrom_eq (closure_interior_strip.ge hx) hl,
      extendFrom_eq (closure_interior_strip.ge hy) hm]
    have hr : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => C * ENNReal.ofReal (‖z.2 - z.1‖ ^ α) * N)
        (𝓝[interior (Icc (0 : ℝ) 1 ×ˢ univ)] x ×ˢ 𝓝[interior (Icc (0 : ℝ) 1 ×ˢ univ)] y)
        (𝓝 (C * ENNReal.ofReal (‖y - x‖ ^ α) * N)) := by
      have hc : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => ENNReal.ofReal (‖z.2 - z.1‖ ^ α) :=
        ENNReal.continuous_ofReal.comp
          ((Real.continuous_rpow_const hα.le).comp (continuous_snd.sub continuous_fst).norm)
      refine ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul ((hc.tendsto (x, y)).mono_left ?_)
        (Or.inr ENNReal.coe_ne_top)) (Or.inr hN)
      rw [nhds_prod_eq]
      exact prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto
      (((hm.comp tendsto_snd).sub (hl.comp tendsto_fst)).enorm) hr ?_
    filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with z hz
    exact hC z.1 hz.1 z.2 hz.2

/-- Morrey's embedding on the strip: a function in `W^{1,p}`, `2 < p < ∞`, agrees almost
everywhere with a map that is continuous on the closed strip, and that is bounded and Hölder
continuous of exponent `1 - 2 / p` there, by a constant times the `W^{1,p}` norm. -/
theorem exists_continuous_rep_strip (hp : 2 < p) (hp' : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f g₁ g₂ : ℝ × ℝ → V, MemLp f p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) →
      MemLp g₁ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) →
          MemLp g₂ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) →
      HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (1, 0) f g₁ →
          HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (0, 1) f g₂ →
      ∃ u : ℝ × ℝ → V, ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ univ) ∧ f
          =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)] u ∧
        (∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ univ), ‖u x‖ₑ ≤
            C * (eLpNorm f p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))
          + eLpNorm g₁ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) +
              eLpNorm g₂ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)))) ∧
        ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ univ), ∀ y ∈ (Icc (0 : ℝ) 1 ×ˢ univ), ‖u y - u x‖ₑ ≤
            C * ENNReal.ofReal (‖y - x‖ ^ (1 - 2 / p.toReal))
          * (eLpNorm f p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) +
              eLpNorm g₁ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))
            + eLpNorm g₂ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))) := by
  obtain ⟨C, hC⟩ := exists_continuous_rep_strip_window (V := V) hp hp'
  refine ⟨C, fun f g₁ g₂ hf hg₁ hg₂ h₁ h₂ => ?_⟩
  obtain ⟨u, hu, hae, hsup, hhol⟩ := hC f g₁ g₂ hf hg₁ hg₂ h₁ h₂
  refine ⟨u, hu, hae, fun x hx => (hsup x.2 x ⟨hx.1, le_rfl, by linarith⟩).trans ?_, hhol⟩
  have : volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc x.2 (x.2 + 1)) ≤
      volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ) :=
    Measure.restrict_mono_set volume (prod_mono subset_rfl (subset_univ _))
  gcongr

/-- The local supremum bound holds for every representative that is continuous on the closed
strip. -/
theorem exists_bound_window_of_continuousOn_strip (hp : 2 < p) (hp' : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ u g₁ g₂ : ℝ × ℝ → V, ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ univ) →
      MemLp u p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) →
          MemLp g₁ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) →
      MemLp g₂ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) →
          HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (1, 0) u g₁ →
      HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (0, 1) u g₂ → ∀ a : ℝ, ∀ x ∈ Icc 0 1 ×ˢ Icc a (a + 1),
      ‖u x‖ₑ ≤ C * (eLpNorm u p (volume.restrict (Icc 0 1 ×ˢ Icc a (a + 1)))
        + eLpNorm g₁ p (volume.restrict (Icc 0 1 ×ˢ Icc a (a + 1)))
        + eLpNorm g₂ p (volume.restrict (Icc 0 1 ×ˢ Icc a (a + 1)))) := by
  obtain ⟨C, hC⟩ := exists_continuous_rep_strip_window (V := V) hp hp'
  refine ⟨C, fun u g₁ g₂ hu hm hm₁ hm₂ h₁ h₂ a x hx => ?_⟩
  obtain ⟨w, hw, hae, hsup, -⟩ := hC u g₁ g₂ hm hm₁ hm₂ h₁ h₂
  rw [eqOn_strip hae hu hw ⟨hx.1, mem_univ _⟩]
  exact hsup a x hx

/-- Ehrling's inequality on the unit windows of the strip, uniformly in the window. -/
theorem exists_eLpNorm_window_le_ehrling (hp : 2 < p) (hp' : p ≠ ∞) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ u g₁ g₂ : ℝ × ℝ → V, ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ univ) →
      MemLp u p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) →
          MemLp g₁ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) →
      MemLp g₂ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) →
          HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (1, 0) u g₁ →
      HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (0, 1) u g₂ → ∀ a : ℝ,
      eLpNorm u p (volume.restrict (Icc 0 1 ×ˢ Icc a (a + 1)))
        ≤ ε * (eLpNorm g₁ p (volume.restrict (Icc 0 1 ×ˢ Icc a (a + 1)))
            + eLpNorm g₂ p (volume.restrict (Icc 0 1 ×ˢ Icc a (a + 1))))
          + C * eLpNorm u 2 (volume.restrict (Icc 0 1 ×ˢ Icc a (a + 1))) := by
  obtain ⟨K, hK⟩ := exists_bound_window_of_continuousOn_strip (V := V) hp hp'
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_ae_le (α := ℝ × ℝ) (F := V) hp hp' K hε
  refine ⟨C, fun u g₁ g₂ hu hm hm₁ hm₂ h₁ h₂ a => ?_⟩
  have hW : volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc a (a + 1)) ≤
      volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ) :=
    Measure.restrict_mono_set volume (prod_mono subset_rfl (subset_univ _))
  refine hC _ u _ (hm.mono_measure hW).2.ne ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with x hx
  rw [← add_assoc]
  exact hK u g₁ g₂ hu hm hm₁ hm₂ h₁ h₂ a x hx

/-- The bounds hold for every representative that is continuous on the closed strip. -/
theorem exists_bound_of_continuousOn_strip (hp : 2 < p) (hp' : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ u g₁ g₂ : ℝ × ℝ → V, ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ univ) →
      MemLp u p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) →
          MemLp g₁ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) →
      MemLp g₂ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) →
          HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (1, 0) u g₁ →
      HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (0, 1) u g₂ →
      (∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ univ), ‖u x‖ₑ ≤
          C * (eLpNorm u p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))
        + eLpNorm g₁ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) +
            eLpNorm g₂ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)))) ∧
      ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ univ), ∀ y ∈ (Icc (0 : ℝ) 1 ×ˢ univ), ‖u y - u x‖ₑ ≤
          C * ENNReal.ofReal (‖y - x‖ ^ (1 - 2 / p.toReal))
        * (eLpNorm u p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) +
            eLpNorm g₁ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))
          + eLpNorm g₂ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))) := by
  obtain ⟨C, hC⟩ := exists_continuous_rep_strip (V := V) hp hp'
  refine ⟨C, fun u g₁ g₂ hu hm hm₁ hm₂ h₁ h₂ => ?_⟩
  obtain ⟨w, hw, hae, hsup, hhol⟩ := hC u g₁ g₂ hm hm₁ hm₂ h₁ h₂
  have he := eqOn_strip hae hu hw
  exact ⟨fun x hx => he hx ▸ hsup x hx, fun x hx y hy => by rw [he hx, he hy]; exact hhol x hx y hy⟩

/-- The bounds for the members of the Sobolev space of the strip, by their norm. -/
theorem exists_bound_of_mem_sobolevSpace [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Lp (V × V × V) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)),
      ξ ∈ sobolevSpace V (Icc (0 : ℝ) 1 ×ˢ univ) p → ∀ u : ℝ × ℝ → V,
          ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ univ) →
        (fun x => (ξ x).1) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)] u →
        (∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ univ), ‖u x‖ ≤ C * ‖ξ‖) ∧
        ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ univ), ∀ y ∈ (Icc (0 : ℝ) 1 ×ˢ univ), ‖u y - u x‖ ≤
            C * ‖y - x‖ ^ (1 - 2 / p.toReal) * ‖ξ‖ := by
  obtain ⟨C, hC⟩ := exists_continuous_rep_strip (V := V) hp hp'
  refine ⟨C * 3, by positivity, fun ξ hξ u hu he => ?_⟩
  have hm := Lp.memLp ξ
  have comp : ∀ L : V × V × V →L[ℝ] V, (∀ z, ‖L z‖ ≤ ‖z‖) →
      MemLp (fun x => L (ξ x)) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) ∧
        eLpNorm (fun x => L (ξ x)) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) ≤
            ENNReal.ofReal ‖ξ‖ :=
    fun L hL => by
      refine ⟨L.comp_memLp' hm, ?_⟩
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top ξ)]
      exact eLpNorm_mono fun x => hL (ξ x)
  have c₀ := comp (fst ℝ V (V × V)) _root_.norm_fst_le
  have c₁ := comp ((fst ℝ V V).comp (snd ℝ V (V × V)))
    fun z => (_root_.norm_fst_le _).trans (_root_.norm_snd_le z)
  have c₂ := comp ((snd ℝ V V).comp (snd ℝ V (V × V)))
    fun z => (_root_.norm_snd_le _).trans (_root_.norm_snd_le z)
  obtain ⟨w, hw, hae, hsup, hhol⟩ := hC _ _ _ c₀.1 c₁.1 c₂.1 hξ.1 hξ.2
  have hwu : EqOn u w (Icc (0 : ℝ) 1 ×ˢ univ) := eqOn_strip (he.symm.trans hae) hu hw
  set n := ENNReal.ofReal ‖ξ‖
  have hsum : ∀ {a b c : ℝ≥0∞}, a ≤ n → b ≤ n → c ≤ n → a + b + c ≤ ENNReal.ofReal (3 * ‖ξ‖) :=
    fun ha hb hc => by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      refine (add_le_add (add_le_add ha hb) hc).trans_eq ?_
      ring
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [hwu hx, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm, mul_assoc,
      ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal]
    exact (hsup x hx).trans (by gcongr; exact hsum c₀.2 c₁.2 c₂.2)
  · rw [hwu hx, hwu hy, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm,
      show (C : ℝ) * 3 * ‖y - x‖ ^ (1 - 2 / p.toReal) * ‖ξ‖
        = C * ‖y - x‖ ^ (1 - 2 / p.toReal) * (3 * ‖ξ‖) by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (NNReal.coe_nonneg C),
      ENNReal.ofReal_coe_nnreal]
    exact (hhol x hx y hy).trans (by gcongr; exact hsum c₀.2 c₁.2 c₂.2)

end FloerAnalysis.LP
