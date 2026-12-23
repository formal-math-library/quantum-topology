/-
Windings of the values of a holomorphic curve near a closed orbit grow with the height.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Jensen
import Canon.Lemmas.EmbeddedContact.SheetedEnd.SingularEnergy
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Winding
import Canon.Lemmas.EmbeddedContact.SheetedEnd.WindingStokes

/-!
# Windings grow with the height

Near a closed orbit a holomorphic curve is a function with several values. The values turn round
each other and round the orbit. Because intersections are positive, these windings grow with the
height. Where the winding of the differences does not change, the values stay different.

## Main results

* `EmbeddedContact.Ends.IsSheetedOn.winding_prod_le`: the winding round the orbit.
* `EmbeddedContact.Ends.IsSheeted.winding_le`: the winding of the differences.
-/

open Complex Filter Topology Function MeasureTheory Metric Set
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {S : Set ℝ} {s₀ s₁ s₂ : ℝ} {n : ℕ}
  {y : ℝ × ℝ → Fin n → ℂ} {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}

/-- The values are bounded at heights in a compact interval. -/
theorem IsSheetedOn.exists_norm_le_of_mem_Icc (h : IsSheetedOn K S y y') (hs : Icc s₁ s₂ ⊆ S) :
    ∃ r, 0 ≤ r ∧ ∀ x : ℝ × ℝ, x.1 ∈ Icc s₁ s₂ → ∀ i, ‖y x i‖ ≤ r := by
  obtain ⟨r, hr⟩ : ∃ r, ∀ x ∈ Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 1, ∀ i, ‖y x i‖ ≤ r := by
    refine (isCompact_Icc.prod isCompact_Icc).induction_on
      (p := fun A => ∃ r, ∀ x ∈ A, ∀ i, ‖y x i‖ ≤ r) ⟨0, by simp⟩
      (fun A B hAB ⟨r, hr⟩ => ⟨r, fun x hx => hr x (hAB hx)⟩) (fun A B ⟨r, hr⟩ ⟨r', hr'⟩ =>
        ⟨max r r', fun x hx i => hx.elim (fun hx => (hr x hx i).trans (le_max_left _ _))
          fun hx => (hr' x hx i).trans (le_max_right _ _)⟩) fun x hx => ?_
    refine ⟨_, nhdsWithin_le_nhds (h.eventually_exists x 1 (hs hx.1) one_pos),
      1 + ∑ j, ‖y x j‖, fun x' hx' i => ?_⟩
    obtain ⟨j, hj⟩ := hx' i
    have h1 := Finset.single_le_sum (f := fun j => ‖y x j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)
    linarith [norm_le_norm_add_norm_sub' (y x' i) (y x j)]
  refine ⟨max r 0, le_max_right _ _, fun x hx i => le_max_of_le_left ?_⟩
  obtain ⟨t, ht, h1⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun t => y (x.1, t))
    (fun t => (h.map_add_one x.1 t).1) one_pos x.2
  rw [show y x = y (x.1, t) from h1]
  exact hr (x.1, t) ⟨hx, Ico_subset_Icc_self ht⟩ i

/-- The values on a slice are bounded below if they do not vanish. -/
theorem IsSheetedOn.exists_le_log_norm (h : IsSheetedOn K S y y') {s : ℝ} (hs : s ∈ S)
    (h0 : ∀ t i, y (s, t) i ≠ 0) : ∃ R, ∀ t i, -R ≤ Real.log ‖y (s, t) i‖ := by
  obtain ⟨R, hR⟩ : ∃ R, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, -R ≤ Real.log ‖y (s, t) i‖ := by
    refine isCompact_Icc.induction_on
      (p := fun A => ∃ R, ∀ t ∈ A, ∀ i, -R ≤ Real.log ‖y (s, t) i‖) ⟨0, by simp⟩
      (fun A B hAB ⟨r, hr⟩ => ⟨r, fun x hx => hr x (hAB hx)⟩) (fun A B ⟨r, hr⟩ ⟨r', hr'⟩ =>
        ⟨max r r', fun x hx i => hx.elim
          (fun hx => (neg_le_neg (le_max_left _ _)).trans (hr x hx i))
          fun hx => (neg_le_neg (le_max_right _ _)).trans (hr' x hx i)⟩) fun t _ => ?_
    obtain ⟨d, hd', hd⟩ : ∃ d, (∀ i, d ≤ ‖y (s, t) i‖) ∧ 0 < d := by
      have h1 : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i, d ≤ ‖y (s, t) i‖ := eventually_all.2 fun i =>
        nhdsWithin_le_nhds (eventually_le_nhds (norm_pos_iff.2 (h0 t i)))
      exact (h1.and self_mem_nhdsWithin).exists
    refine ⟨_, nhdsWithin_le_nhds ((Continuous.prodMk_right s).continuousAt.eventually
      (h.eventually_exists (s, t) (d / 2) hs (half_pos hd))), -Real.log (d / 2),
        fun t' ht' i => ?_⟩
    obtain ⟨j, hj⟩ := ht' i
    rw [neg_neg]
    refine Real.log_le_log (half_pos hd) ?_
    linarith [hd' j, norm_le_norm_add_norm_sub (y (s, t') i) (y (s, t) j)]
  refine ⟨R, fun t i => ?_⟩
  obtain ⟨t', ht, h1⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun t => y (s, t))
    (fun t => (h.map_add_one s t).1) one_pos t
  rw [show y (s, t) = y (s, t') from h1]
  exact hR t' (Ico_subset_Icc_self ht) i

/-- **The values turn round the orbit** more often as the height grows. -/
theorem IsSheetedOn.winding_prod_le (hK : IsFibredTube K) (h : IsSheetedOn K S y y')
    (hS : IsOpen S) (hs : Icc s₁ s₂ ⊆ S) (h12 : s₁ ≤ s₂) {W₁ W₂ : ℤ}
    (h₁ : HasWinding (fun t => ∏ i, y (s₁, t) i) 1 W₁)
    (h₂ : HasWinding (fun t => ∏ i, y (s₂, t) i) 1 W₂) : W₁ ≤ W₂ := by
  obtain ⟨r, hr0, hr⟩ := h.exists_norm_le_of_mem_Icc hs
  obtain ⟨R₁, hR₁⟩ := h.exists_le_log_norm (hs (left_mem_Icc.2 h12)) fun t i =>
    Finset.prod_ne_zero_iff.1 (h₁.1 t) i (Finset.mem_univ i)
  obtain ⟨R₂, hR₂⟩ := h.exists_le_log_norm (hs (right_mem_Icc.2 h12)) fun t i =>
    Finset.prod_ne_zero_iff.1 (h₂.1 t) i (Finset.mem_univ i)
  obtain ⟨C, c, hC, hc, hW⟩ := hK.exists_integral_le_winding hr0
  obtain ⟨M, hM, hM'⟩ := exists_deriv_smoothTransition_le
  let P : Finset (Option (Fin n) × Option (Fin n)) :=
    (Finset.univ.map Embedding.some) ×ˢ {none}
  have h1 (T : ℝ) (hT : 0 < T) : -(n * (M * C) * (s₂ - s₁)) / T ≤ 2 * Real.pi * (W₂ - W₁) := by
    have h2 := hW h hS hs h12 hr (P := P) (fun σ q => ?_) (R := max R₁ R₂) (fun t q hq => ?_)
      (W₁ := W₁) (W₂ := W₂) (by simpa [P] using h₁) (by simpa [P] using h₂) hT
      (g := fun _ => -(n * (M * C)) / T) (fun _ _ => rfl)
      (continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
        fun x hx hi => ?_
    · rw [setIntegral_const, volume_real_strip h12, smul_eq_mul] at h2
      refine le_trans (le_of_eq ?_) h2
      ring
    · obtain ⟨_ | i, _ | j⟩ := q <;> simp [P]
    · obtain ⟨_ | i, _ | j⟩ := q <;> simp [P] at hq
      simpa using ⟨(neg_le_neg (le_max_left _ _)).trans (hR₁ t i),
        (neg_le_neg (le_max_right _ _)).trans (hR₂ t i)⟩
    · rw [Finset.sum_product, Finset.sum_map,
        show -(n * (M * C)) / T = ∑ _i : Fin n, T⁻¹ * M * -C by simp [div_eq_inv_mul]; ring]
      refine Finset.sum_le_sum fun i _ => ?_
      have h3 := deriv_smoothTransition_nonneg (1 + (Real.log ‖y x i‖ + max R₁ R₂) / T)
      have h4 := hM' (1 + (Real.log ‖y x i‖ + max R₁ R₂) / T)
      simp only [Embedding.some_apply, Finset.sum_singleton, Option.elim_some, Option.elim_none,
        sub_zero, norm_zero, add_zero, one_pow, mul_one]
      rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hT.le)
      have h5 : 0 ≤ c * (‖y' x i‖ / ‖y x i‖) ^ 2 := by positivity
      nlinarith [mul_nonneg h3 h5, mul_le_mul_of_nonneg_right h4 hC]
  have h2 : 0 ≤ 2 * Real.pi * (W₂ - W₁) :=
    le_of_tendsto (tendsto_const_nhds.div_atTop tendsto_id) ((eventually_gt_atTop 0).mono h1)
  exact_mod_cast sub_nonneg.1 (nonneg_of_mul_nonneg_right h2 Real.two_pi_pos)

theorem injective_of_pairProduct_ne_zero {u : Fin n → ℂ} (h : pairProduct u ≠ 0) : Injective u := by
  intro i j hij
  by_contra hne
  exact Finset.prod_ne_zero_iff.1 h (i, j) (by simpa using hne) (sub_eq_zero.2 hij)

/-- The energy of the distances between the values is bounded by the change of the winding. -/
theorem IsSheeted.exists_integral_separationEnergy_le_winding (hK : IsFibredTube K)
    (h : IsSheeted K s₀ y y') (hs : s₀ < s₁) (h12 : s₁ ≤ s₂) {W₁ W₂ : ℤ}
    (h₁ : HasWinding (fun t => pairProduct (y (s₁, t))) 1 W₁)
    (h₂ : HasWinding (fun t => pairProduct (y (s₂, t))) 1 W₂) : ∃ R C c : ℝ, 0 < c ∧ ∀ T, 0 < T →
      c * ∫ x in Icc s₁ s₂ ×ˢ Icc 0 1, separationEnergy R T y y' x ≤
        2 * Real.pi * (W₂ - W₁) + C / T := by
  have hS : Icc s₁ s₂ ⊆ Ioi s₀ := fun s hs' => hs.trans_le hs'.1
  obtain ⟨r, hr0, hr⟩ := h.toIsSheetedOn.exists_norm_le_of_mem_Icc hS
  obtain ⟨R₁, -, hR₁⟩ := h.exists_exp_le hs fun t => injective_of_pairProduct_ne_zero (h₁.1 t)
  obtain ⟨R₂, -, hR₂⟩ := h.exists_exp_le (hs.trans_le h12) fun t =>
    injective_of_pairProduct_ne_zero (h₂.1 t)
  obtain ⟨C, c, hC, hc, hW⟩ := hK.exists_integral_le_winding hr0
  obtain ⟨M, hM, hM'⟩ := exists_deriv_smoothTransition_le
  let P : Finset (Option (Fin n) × Option (Fin n)) :=
    Finset.univ.offDiag.map (Embedding.some.prodMap Embedding.some)
  have hP (u : Fin n → ℂ) : ∏ q ∈ P, (q.1.elim 0 u - q.2.elim 0 u) = pairProduct u := by
    rw [Finset.prod_map]
    exact Finset.prod_congr (by ext; simp) fun q _ => rfl
  let Q := Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 1
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  let G (x : ℝ × ℝ) : ℝ := 2 * (M * C * n) * (n + ∑ i, ‖y' x i‖ ^ 2)
  have hG : IntegrableOn G Q := by
    refine ((continuousOn_const.integrableOn_compact hQ).add (h.integrableOn_sum
      (F := fun _ _ L => ‖L‖ ^ 2) (by fun_prop) (C := 1) (fun _ z L => ?_) hQ
      fun x hx => hS hx.1)).const_mul _
    rw [abs_of_nonneg (by positivity), one_mul]
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨max R₁ R₂, ∫ x in Q, G x, c, hc, fun T hT => ?_⟩
  have hE := h.integrableOn_separationEnergy (R := max R₁ R₂) hQ (fun x hx => hS hx.1) hT
  have h3 := hW h.toIsSheetedOn isOpen_Ioi hS h12 hr (P := P) (fun σ q => ?_) (R := max R₁ R₂)
    (fun t q hq => ?_) (W₁ := W₁) (W₂ := W₂) (by simpa only [hP] using h₁)
      (by simpa only [hP] using h₂) hT
    (g := fun x => c * separationEnergy (max R₁ R₂) T y y' x - T⁻¹ * G x) (fun s t => ?_)
      ((hE.const_mul c).sub (hG.const_mul _)) fun x hx hi => ?_
  · rw [integral_sub (hE.const_mul c) (hG.const_mul _), integral_const_mul, integral_const_mul,
      inv_mul_eq_div] at h3
    linarith
  · obtain ⟨_ | i, _ | j⟩ := q <;> simp [P]
  · obtain ⟨_ | i, _ | j⟩ := q <;> simp [P] at hq
    simpa using ⟨(neg_le_neg (le_max_left _ _)).trans (hR₁ t i j hq),
      (neg_le_neg (le_max_right _ _)).trans (hR₂ t i j hq)⟩
  · simp only [separationEnergy, h.map_add_one s t, G]
  · have h4 : ∑ q ∈ Finset.univ.offDiag, T⁻¹ * (M * (C * (2 * (1 + ‖y' x q.2‖ ^ 2)))) ≤
        T⁻¹ * G x := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ =>
        by positivity).trans_eq ?_
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, G]
      ring
    rw [separationEnergy_eq, Finset.mul_sum, Finset.sum_map]
    refine (sub_le_sub_left h4 _).trans ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    have h5 := deriv_smoothTransition_nonneg (1 + (Real.log ‖y x q.1 - y x q.2‖ + max R₁ R₂) / T)
    have h6 := mul_le_mul_of_nonneg_left (mul_le_mul
      (hM' (1 + (Real.log ‖y x q.1 - y x q.2‖ + max R₁ R₂) / T)) (mul_le_mul_of_nonneg_left
        (by linarith [sq_nonneg (1 - ‖y' x q.2‖)] :
          (1 + ‖y' x q.2‖) ^ 2 ≤ 2 * (1 + ‖y' x q.2‖ ^ 2)) hC) (by positivity) hM.le)
      (inv_nonneg.2 hT.le)
    simp only [Embedding.coe_prodMap, Prod.map_fst, Prod.map_snd, Embedding.some_apply,
      Option.elim_some]
    linarith

/-- The integral of a nonnegative function of period one over a set that meets two periods. -/
theorem setIntegral_le_two_mul {F : ℝ × ℝ → ℝ} (hF : ∀ s t, F (s, t + 1) = F (s, t))
    (h0 : ∀ x, 0 ≤ F x) (hi : IntegrableOn F (Icc s₁ s₂ ×ˢ Icc (-1) 1)) {B : Set (ℝ × ℝ)}
    (hB : B ⊆ Icc s₁ s₂ ×ˢ Ico (-1) 1) :
    ∫ x in B, F x ≤ 2 * ∫ x in Icc s₁ s₂ ×ˢ Icc 0 1, F x := by
  have h1 : Icc s₁ s₂ ×ˢ Ico (-1 : ℝ) 1 = Icc s₁ s₂ ×ˢ Ico (-1) 0 ∪ Icc s₁ s₂ ×ˢ Ico 0 1 := by
    rw [← prod_union, Ico_union_Ico_eq_Ico (by norm_num) zero_le_one]
  have h2 : ∫ x in Icc s₁ s₂ ×ˢ Ico (-1) 0, F x = ∫ x in Icc s₁ s₂ ×ˢ Ico 0 1, F x := by
    have h3 : (· + ((0, 1) : ℝ × ℝ)) ⁻¹' Icc s₁ s₂ ×ˢ Ico 0 1 = Icc s₁ s₂ ×ˢ Ico (-1) 0 := by
      ext x
      simp [neg_le_iff_add_nonneg]
    rw [← (measurePreserving_add_right volume ((0, 1) : ℝ × ℝ)).setIntegral_preimage_emb
      (measurableEmbedding_addRight _) F (Icc s₁ s₂ ×ˢ Ico 0 1), h3]
    exact integral_congr_ae (.of_forall fun x => by simp [Prod.add_def, hF])
  have h4 : IntegrableOn F (Icc s₁ s₂ ×ˢ Ico (-1) 1) :=
    hi.mono_set (prod_mono_right Ico_subset_Icc_self)
  calc ∫ x in B, F x ≤ ∫ x in Icc s₁ s₂ ×ˢ Ico (-1) 1, F x :=
        setIntegral_mono_set h4 (.of_forall h0) hB.eventuallyLE
    _ = 2 * ∫ x in Icc s₁ s₂ ×ˢ Ico 0 1, F x := by
        rw [h1] at h4 ⊢
        rw [setIntegral_union ?_ (measurableSet_Icc.prod measurableSet_Ico)
          (h4.mono_set subset_union_left) (h4.mono_set subset_union_right), h2, two_mul]
        exact Set.disjoint_left.2 fun x hx hx' => hx.2.2.not_ge hx'.2.1
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_set (hi.mono_set (prod_mono_right ?_))
          (.of_forall h0) (prod_mono_right Ico_subset_Icc_self).eventuallyLE) zero_le_two
        exact Icc_subset_Icc_left (by norm_num)

/-- **The values turn round each other** more often as the height grows, and only as often if they
are always different. -/
theorem IsSheeted.winding_le (hK : IsFibredTube K) (h : IsSheeted K s₀ y y') (hs : s₀ < s₁)
    (h12 : s₁ ≤ s₂) {W₁ W₂ : ℤ} (h₁ : HasWinding (fun t => pairProduct (y (s₁, t))) 1 W₁)
    (h₂ : HasWinding (fun t => pairProduct (y (s₂, t))) 1 W₂) :
    W₁ ≤ W₂ ∧ (W₁ = W₂ → ∀ x : ℝ × ℝ, x.1 ∈ Icc s₁ s₂ → Injective (y x)) := by
  obtain ⟨R, C, c, hc, hE⟩ := h.exists_integral_separationEnergy_le_winding hK hs h12 h₁ h₂
  have h3 : Tendsto (fun T => 2 * Real.pi * (W₂ - W₁) + C / T) atTop
      (𝓝 (2 * Real.pi * (W₂ - W₁) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  constructor
  · have h4 : 0 ≤ 2 * Real.pi * (W₂ - W₁) + 0 := by
      refine ge_of_tendsto h3 ((eventually_gt_atTop 0).mono fun T hT => le_trans ?_ (hE T hT))
      exact mul_nonneg hc.le (integral_nonneg fun x => separationEnergy_nonneg hT.le x)
    rw [add_zero] at h4
    exact_mod_cast sub_nonneg.1 (nonneg_of_mul_nonneg_right h4 Real.two_pi_pos)
  · rintro rfl ⟨s, t⟩ ⟨hs₁ : s₁ ≤ s, hs₂ : s ≤ s₂⟩
    by_contra hi
    obtain ⟨t', ht, h4⟩ := Function.Periodic.exists_mem_Ico (f := fun t => y (s, t))
      (fun t => (h.map_add_one s t).1) one_pos t (-(1 / 2))
    rw [show y (s, t) = y (s, t') from h4] at hi
    have h5 : s₁ < s := hs₁.lt_of_ne fun h => hi (h ▸ injective_of_pairProduct_ne_zero (h₁.1 t'))
    have h6 : s < s₂ := hs₂.lt_of_ne fun h => hi (h ▸ injective_of_pairProduct_ne_zero (h₂.1 t'))
    obtain ⟨d, hd, hd'⟩ := exists_pos_le_integral_separationEnergy n
    obtain ⟨r, hr, hr0, hr1⟩ := ((hd' K s₀ y y' h (s, t') (hs.trans h5) hi R).and (Ioo_mem_nhdsGT
      (lt_min one_half_pos (lt_min (sub_pos.2 h5) (sub_pos.2 h6))))).exists
    simp only [lt_min_iff] at hr1
    have h7 : ball (s, t') r ⊆ Icc s₁ s₂ ×ˢ Ico (-1) 1 := by
      rw [← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo]
      refine prod_mono (fun a ha => ⟨?_, ?_⟩) fun a ha => ⟨?_, ?_⟩ <;>
        linarith [ha.1, ha.2, ht.1, ht.2]
    have h8 : c * d ≤ 2 * (2 * Real.pi * (W₁ - W₁) + 0) := by
      refine ge_of_tendsto (h3.const_mul 2) ((hr.and (eventually_gt_atTop 0)).mono fun T hT => ?_)
      have h9 := setIntegral_le_two_mul (s₁ := s₁) (s₂ := s₂) (F := separationEnergy R T y y')
        (fun s t => by simp only [separationEnergy, h.map_add_one s t])
        (separationEnergy_nonneg hT.2.le) (h.integrableOn_separationEnergy
          (isCompact_Icc.prod isCompact_Icc) (fun x hx => hs.trans_le hx.1.1) hT.2) h7
      have h10 := mul_le_mul_of_nonneg_left (hT.1.trans h9) hc.le
      linarith [hE T hT.2]
    have h11 := mul_pos hc hd
    simp at h8
    linarith

end EmbeddedContact.Ends
