/-
The energy of the distances near a singular point.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.GlobalSheets
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Rays

/-!
# The energy of singular points

At a singular point of a holomorphic curve near a closed orbit some of its values come together.
Near it the energy of the distances between the values is at least a constant that depends only on
the number of values.

## Main results

* `EmbeddedContact.Ends.exists_pos_le_integral_separationEnergy`: the lower bound.
-/

open Filter Topology Function Set Metric
open scoped ContDiff

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {s₀ : ℝ} {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ}
  {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}

/-- **Two values** on a ray from a singular point come together there. -/
theorem IsSheeted.exists_ray (h : IsSheeted K s₀ y y') {x : ℝ × ℝ} {r C : ℝ} (hr : 0 < r)
    (hC : 0 ≤ C) (hx : s₀ < x.1) (hi : ¬Injective (y x))
    (hb : ∀ x' ∈ ball x r, x' ≠ x → s₀ < x'.1 ∧ Injective (y x') ∧
      ∀ i, ‖y' x' i‖ ≤ C * ‖x' - x‖ ^ ((n : ℝ)⁻¹ - 1)) (θ : ℝ) :
    ∃ δ δ' : ℝ → ℂ, ∀ t ∈ Ioo 0 r, HasDerivAt δ (δ' t) t ∧ ‖δ t‖ ≤ 4 * C * n * t ^ (n : ℝ)⁻¹ ∧
      ∃ i j, i ≠ j ∧ δ t = y (x + polarCoord.symm (t, θ)) i - y (x + polarCoord.symm (t, θ)) j ∧
        ‖δ' t‖ ≤ ‖y' (x + polarCoord.symm (t, θ)) i - y' (x + polarCoord.symm (t, θ)) j‖ := by
  have hn : 0 < n := by
    obtain rfl | hn := Nat.eq_zero_or_pos n
    exacts [absurd (injective_of_subsingleton _) hi, hn]
  have hn' : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  have hn1 : (n : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one n
  set u : ℝ × ℝ := (Real.cos θ, Real.sin θ) with hu
  have hut (t : ℝ) : polarCoord.symm (t, θ) = t • u := by simp [u]
  have hu1 : ‖u‖ ≤ 1 := max_le (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)
  have hu2 : 1 / 2 ≤ ‖u‖ := by
    have h1 : |Real.cos θ| ≤ ‖u‖ := le_max_left _ _
    have h2 : |Real.sin θ| ≤ ‖u‖ := le_max_right _ _
    nlinarith [Real.cos_sq_add_sin_sq θ, sq_abs (Real.cos θ), sq_abs (Real.sin θ),
      abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ)]
  have hU : IsOpen (ball x r ∩ {x' | x.1 * Real.cos θ + x.2 * Real.sin θ <
      x'.1 * Real.cos θ + x'.2 * Real.sin θ}) :=
    isOpen_ball.inter (isOpen_lt (by fun_prop) (by fun_prop))
  obtain ⟨f, hf, hσ⟩ := h.exists_sheets_of_convex hU ((convex_ball x r).inter
    (convex_halfSpace_gt ⟨fun a b => by simp; ring, fun c a => by simp; ring⟩ _)) fun x' hx' => by
      have := hb x' hx'.1 fun h => by simpa [h] using hx'.2
      exact ⟨this.1, this.2.1⟩
  have hxU (t : ℝ) (ht : t ∈ Ioo 0 r) : x + t • u ∈ ball x r ∩ {x' | x.1 * Real.cos θ +
      x.2 * Real.sin θ < x'.1 * Real.cos θ + x'.2 * Real.sin θ} := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_right ht.1.le hu1).trans_lt ht.2
    · simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, hu,
        smul_eq_mul]
      nlinarith [Real.cos_sq_add_sin_sq θ, ht.1]
  have hd (i : Fin n) (t : ℝ) (ht : t ∈ Ioo 0 r) :
      HasDerivAt (fun t => f i (x + t • u)) (fderiv ℝ (f i) (x + t • u) u) t := by
    have h1 := ((hf i).contDiffAt (hU.mem_nhds (hxU t ht))).differentiableAt (by simp)
    have h2 : HasDerivAt (fun t : ℝ => x + t • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add x
    exact h1.hasFDerivAt.comp_hasDerivAt t h2
  have hdb (i : Fin n) (t : ℝ) (ht : t ∈ Ioo 0 r) :
      ‖fderiv ℝ (f i) (x + t • u) u‖ ≤ 2 * C * t ^ ((n : ℝ)⁻¹ - 1) := by
    obtain ⟨σ, hσ⟩ := hσ _ (hxU t ht)
    have hu0 : u ≠ 0 := fun h => by norm_num [h] at hu2
    have h1 := (hb _ (hxU t ht).1 (by simp [ht.1.ne', hu0])).2.2 (σ i)
    rw [(hσ i).2, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le,
      Real.mul_rpow ht.1.le (norm_nonneg u)] at h1
    have h2 : ‖u‖ ^ ((n : ℝ)⁻¹ - 1) ≤ 2 := by
      calc ‖u‖ ^ ((n : ℝ)⁻¹ - 1) ≤ (1 / 2) ^ ((n : ℝ)⁻¹ - 1) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hu2 (by linarith)
        _ ≤ (1 / 2) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        _ = 2 := by norm_num
    calc _ ≤ C * (t ^ ((n : ℝ)⁻¹ - 1) * ‖u‖ ^ ((n : ℝ)⁻¹ - 1)) * ‖u‖ :=
          ContinuousLinearMap.le_of_opNorm_le _ h1 u
      _ ≤ C * (t ^ ((n : ℝ)⁻¹ - 1) * 2) * 1 := by
          have := Real.rpow_nonneg ht.1.le ((n : ℝ)⁻¹ - 1)
          gcongr
      _ = _ := by ring
  choose L hL using fun i => exists_norm_sub_le_rpow hr (by positivity) hn' fun t ht =>
    ⟨hd i t ht, hdb i t ht⟩
  have hLr (i : Fin n) : ∃ k, L i = y x k := by
    have h1 : L i ∈ closure (range (y x)) := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      have h2 : Tendsto (fun t : ℝ => x + t • u) (𝓝[>] 0) (𝓝 x) := by
        refine (Continuous.tendsto' ?_ 0 x (by simp)).mono_left nhdsWithin_le_nhds
        fun_prop
      have h3 : Tendsto (fun t : ℝ => 2 * C / (n : ℝ)⁻¹ * t ^ (n : ℝ)⁻¹) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuous_rpow_const hn'.le).tendsto' 0 0 (Real.zero_rpow hn'.ne')
        simpa using (this.mono_left nhdsWithin_le_nhds).const_mul (2 * C / (n : ℝ)⁻¹)
      obtain ⟨t, h2, h3, ht⟩ := ((h2.eventually (h.eventually_exists x (ε / 2) hx
        (half_pos hε))).and ((h3.eventually_lt_const (half_pos hε)).and (Ioo_mem_nhdsGT hr))).exists
      obtain ⟨σ, hσ⟩ := hσ _ (hxU t ht)
      obtain ⟨k, hk⟩ := h2 (σ i)
      refine ⟨_, mem_range_self k, ?_⟩
      have h4 := (hL i t ht).trans_lt h3
      rw [(hσ i).1] at hk
      rw [dist_eq_norm, ← sub_add_sub_cancel _ (f i (x + t • u))]
      rw [norm_sub_rev] at h4
      linarith [norm_add_le (L i - f i (x + t • u)) (f i (x + t • u) - y x k)]
    rw [(finite_range _).isClosed.closure_eq] at h1
    exact h1.imp fun _ h => h.symm
  obtain ⟨i, j, hij, hLij⟩ : ∃ i j, i ≠ j ∧ L i = L j := by
    by_contra! hc
    choose k hk using hLr
    have hk1 : Injective k := fun i j hij => by_contra fun hne => hc i j hne (by rw [hk, hk, hij])
    refine hi fun a b hab => ?_
    obtain ⟨i, rfl⟩ := Finite.injective_iff_surjective.1 hk1 a
    obtain ⟨j, rfl⟩ := Finite.injective_iff_surjective.1 hk1 b
    rw [← hk, ← hk] at hab
    exact congr_arg k (by_contra fun hne => hc i j hne hab)
  refine ⟨fun t => f i (x + t • u) - f j (x + t • u), fun t => fderiv ℝ (f i) (x + t • u) u -
    fderiv ℝ (f j) (x + t • u) u, fun t ht => ⟨(hd i t ht).sub (hd j t ht), ?_, ?_⟩⟩
  · have h1 := hL i t ht
    have h2 := hL j t ht
    rw [← hLij] at h2
    calc ‖f i (x + t • u) - f j (x + t • u)‖
        ≤ ‖f i (x + t • u) - L i‖ + ‖f j (x + t • u) - L i‖ := by
          rw [← sub_sub_sub_cancel_right _ _ (L i)]
          exact norm_sub_le _ _
      _ ≤ 2 * C / (n : ℝ)⁻¹ * t ^ (n : ℝ)⁻¹ + 2 * C / (n : ℝ)⁻¹ * t ^ (n : ℝ)⁻¹ := add_le_add h1 h2
      _ = _ := by rw [div_inv_eq_mul]; ring
  · obtain ⟨σ, hσ⟩ := hσ _ (hxU t ht)
    refine ⟨σ i, σ j, σ.injective.ne hij, by rw [hut, (hσ i).1, (hσ j).1], ?_⟩
    rw [hut, (hσ i).2, (hσ j).2]
    exact (fderiv ℝ (f i) (x + t • u) - fderiv ℝ (f j) (x + t • u)).unit_le_opNorm u hu1

/-- The values on a circle without singular points have a positive distance. -/
theorem IsSheeted.exists_pos_le_norm_sub (h : IsSheeted K s₀ y y') {x : ℝ × ℝ} {r : ℝ}
    (hr : ∀ θ, s₀ < (x + polarCoord.symm (r, θ)).1 ∧ Injective (y (x + polarCoord.symm (r, θ)))) :
    ∃ d > 0, ∀ θ ∈ Icc (-Real.pi) Real.pi, ∀ i j, i ≠ j →
      d ≤ ‖y (x + polarCoord.symm (r, θ)) i - y (x + polarCoord.symm (r, θ)) j‖ := by
  let ψ (x : ℝ × ℝ) : ℝ := ∑ i, ∑ j, ‖y x i - y x j‖⁻¹
  have hc : Continuous fun θ => ψ (x + polarCoord.symm (r, θ)) := by
    refine continuous_iff_continuousAt.2 fun θ => ContinuousAt.comp (g := ψ)
      (f := fun θ => x + polarCoord.symm (r, θ)) ?_ (continuous_const.add
        (continuous_polarCoord_symm.comp (by fun_prop))).continuousAt
    obtain ⟨f, hf, hfi, -, hΦ⟩ := h.exists_localSheets (hr θ).1 (hr θ).2
    refine ContinuousAt.congr ?_ (hΦ (fun v _ _ => ∑ i, ∑ j, ‖v i - v j‖⁻¹) fun σ v _ =>
      funext fun _ => (Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ fun j =>
        ‖v (σ i) - v j‖⁻¹).trans (Equiv.sum_comp σ fun i => ∑ j, ‖v i - v j‖⁻¹)).symm
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    obtain rfl | hij := eq_or_ne i j
    · simp
    · exact ((hf i).continuousAt.sub (hf j).continuousAt).norm.inv₀
        (norm_ne_zero_iff.2 (sub_ne_zero.2 (hfi.ne hij)))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc (-Real.pi) Real.pi))
  refine ⟨(max M 1)⁻¹, by positivity, fun θ hθ i j hij => ?_⟩
  rw [inv_le_comm₀ (by positivity) (norm_pos_iff.2 (sub_ne_zero.2 ((hr θ).2.ne hij)))]
  refine (Finset.single_le_sum (f := fun j => ‖y (x + polarCoord.symm (r, θ)) i -
    y (x + polarCoord.symm (r, θ)) j‖⁻¹) (fun _ _ => by positivity) (Finset.mem_univ j)).trans ?_
  refine (Finset.single_le_sum (f := fun i => ∑ j, ‖y (x + polarCoord.symm (r, θ)) i -
    y (x + polarCoord.symm (r, θ)) j‖⁻¹) (fun _ _ => by positivity) (Finset.mem_univ i)).trans ?_
  exact (le_abs_self _).trans ((hM θ hθ).trans (le_max_left _ _))

/-- **Each singular point has energy** at least `c`. -/
theorem exists_pos_le_integral_separationEnergy (n : ℕ) : ∃ c > 0, ∀
    (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (s₀ : ℝ) (y : ℝ × ℝ → Fin n → ℂ)
    (y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ), IsSheeted K s₀ y y' → ∀ x, s₀ < x.1 → ¬Injective (y x) →
      ∀ R, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ T in atTop,
        c ≤ ∫ x' in ball x r, separationEnergy R T y y' x' := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · exact ⟨1, one_pos, fun _ _ _ _ _ _ _ hi => absurd (injective_of_subsingleton _) hi⟩
  obtain ⟨c, hc, hray⟩ := exists_pos_le_integral (a := (n : ℝ)⁻¹) (by positivity)
  refine ⟨2 * Real.pi * c, by positivity, fun K s₀ y y' h x hx hi R => ?_⟩
  obtain ⟨C, hC⟩ := h.exists_norm_le x hx
  have hb : ∀ᶠ x' in 𝓝[≠] x, s₀ < x'.1 ∧ Injective (y x') ∧
      ∀ i, ‖y' x' i‖ ≤ |C| * ‖x' - x‖ ^ ((n : ℝ)⁻¹ - 1) := by
    filter_upwards [h.eventually_injective x hx, hC, nhdsWithin_le_nhds
      ((isOpen_lt continuous_const continuous_fst).mem_nhds hx)] with x' h1 h2 h3
    exact ⟨h3, h1, fun i => (h2 i).trans (by gcongr; exact le_abs_self C)⟩
  obtain ⟨r₀, hr₀, hb⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hb)
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  have hQ (x' : ℝ × ℝ) (hx' : x' ∈ closedBall x r) : s₀ < x'.1 := by
    obtain rfl | h := eq_or_ne x' x
    exacts [hx, (hb x' (closedBall_subset_ball hr.2 hx') h).1]
  replace hb (x' : ℝ × ℝ) (hx' : x' ∈ ball x r) := hb x' (ball_subset_ball hr.2.le hx')
  have hθ (θ : ℝ) := add_polarCoord_symm_mem (x := x) (θ := θ)
    (show r / 2 ∈ Ioo 0 r from ⟨half_pos hr.1, half_lt_self hr.1⟩)
  obtain ⟨d, hd, hd'⟩ := h.exists_pos_le_norm_sub (x := x) (r := r / 2) fun θ =>
    ⟨(hb _ (hθ θ).1 (hθ θ).2).1, (hb _ (hθ θ).1 (hθ θ).2).2.1⟩
  filter_upwards [hray (4 * |C| * n + 1) (r / 2) R d (by positivity) (half_pos hr.1) hd,
    eventually_gt_atTop 0] with T ⟨t₀, ht₀, hT⟩ hT0
  refine le_integral_ball_of_polarCoord (separationEnergy_nonneg hT0.le)
    ((h.integrableOn_separationEnergy (isCompact_closedBall x r) hQ hT0).mono_set
      ball_subset_closedBall) (fun x' hx' hne => h.continuousAt_separationEnergy
        (hb x' hx' hne).1 (hb x' hx' hne).2.1) (half_lt_self hr.1) fun θ hθ => ⟨t₀, ht₀, ?_⟩
  obtain ⟨δ, δ', hδ⟩ := h.exists_ray hr.1 (abs_nonneg C) hx hi hb θ
  have ht' {t : ℝ} (ht : t ∈ Icc t₀ (r / 2)) : t ∈ Ioo 0 r :=
    ⟨ht₀.1.trans_le ht.1, ht.2.trans_lt (half_lt_self hr.1)⟩
  have hbt {t : ℝ} (ht : t ∈ Icc t₀ (r / 2)) :=
    hb _ (add_polarCoord_symm_mem (θ := θ) (ht' ht)).1 (add_polarCoord_symm_mem (ht' ht)).2
  refine hT δ δ' _ (fun t ht => ?_) ?_ (fun t ht => ?_) fun t ht => ?_
  · obtain ⟨h1, h2, i, j, hij, h3, -⟩ := hδ t (ht' ht)
    refine ⟨h1, h2.trans ?_, h3 ▸ sub_ne_zero.2 ((hbt ht).2.1.ne hij)⟩
    have := Real.rpow_nonneg (ht' ht).1.le (n : ℝ)⁻¹
    gcongr
    linarith
  · obtain ⟨-, -, i, j, hij, h3, -⟩ := hδ (r / 2) (ht' ⟨ht₀.2.le, le_rfl⟩)
    exact h3 ▸ hd' θ (Ioo_subset_Icc_self hθ) i j hij
  · exact (continuousAt_id.mul (ContinuousAt.comp (g := separationEnergy R T y y')
      (f := fun t => x + polarCoord.symm (t, θ)) (h.continuousAt_separationEnergy (hbt ht).1
        (hbt ht).2.1) (continuous_const.add
          (continuous_polarCoord_symm.comp (by fun_prop))).continuousAt)).continuousWithinAt
  · obtain ⟨-, -, i, j, -, h3, h4⟩ := hδ t (ht' ht)
    have h5 (v w : ℝ) : 0 ≤ T⁻¹ * deriv Real.smoothTransition v * w ^ 2 :=
      mul_nonneg (mul_nonneg (inv_nonneg.2 hT0.le) (deriv_smoothTransition_nonneg v)) (sq_nonneg w)
    refine mul_le_mul_of_nonneg_left (le_trans ?_ ((Finset.single_le_sum (fun j _ => h5 _ _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ =>
        h5 _ _) (Finset.mem_univ i)))) (ht' ht).1.le
    rw [← h3]
    have := deriv_smoothTransition_nonneg (1 + (Real.log ‖δ t‖ + R) / T)
    gcongr

end EmbeddedContact.Ends
