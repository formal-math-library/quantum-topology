/-
Smooth levels next to the levels of functions that are only continuous.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-!
# Smooth levels

Let finitely many continuous functions on a finite-dimensional space be coordinates along straight
directions, near each point of their levels: this is so for piecewise-linear functions and general
levels.  The directions are patched to a field.  Averages of the functions over small balls are
smooth, and they are coordinates in the same directions.  So the levels of the averages are regular,
and the points slide along the field from the old levels to the new ones.

## Main results

* `KirbySiebenmann.exists_smooth_levels`.
-/

open Set Metric Filter Topology MeasureTheory
open scoped NNReal ContDiff Convolution

namespace KirbySiebenmann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]

/-- Near each point `x`, the functions `g i` with `x ∈ O i` are coordinates in the directions of the
field `V` at `x`. -/
def IsCoordinateField (g : E → ι → ℝ) (V : E → (ι → ℝ) →L[ℝ] E) (O : ι → Set E) (ρ : ℝ) : Prop :=
  ∀ x z t, ‖z - x‖ < ρ → ‖t‖ < ρ → (∀ j, t j ≠ 0 → x ∈ O j) → ∀ i, x ∈ O i →
    g (z + V x t) i = g z i + t i

variable [FiniteDimensional ℝ E]

/-- A continuous injective map of a finite-dimensional space which moves the points of a compact set
only is a homeomorphism. -/
theorem exists_homeomorph_of_eq_off {f : E → E} (hf : Continuous f) (hinj : Function.Injective f)
    {K : Set E} (hK : IsCompact K) (h : ∀ x ∉ K, f x = x) : ∃ H : E ≃ₜ E, ⇑H = f := by
  have hopen : IsOpenMap f := fun U hU =>
    Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hU hf.continuousOn hinj.injOn
  have hclosed : IsClosed (range f) := by
    have : range f = f '' K ∪ closure Kᶜ := by
      refine Subset.antisymm ?_ (union_subset (image_subset_range _ _) ?_)
      · rintro _ ⟨x, rfl⟩
        by_cases hx : x ∈ K
        · exact .inl (mem_image_of_mem f hx)
        · exact .inr (subset_closure (by rwa [h x hx]))
      · intro x hx
        refine ⟨x, ?_⟩
        exact (isClosed_eq hf continuous_id).closure_subset_iff.2 (fun y hy => h y hy) hx
    rw [this]
    exact (hK.image hf).isClosed.union isClosed_closure
  have hsurj : Function.Surjective f := range_eq_univ.1 <|
    (IsClopen.eq_univ ⟨hclosed, hopen.isOpen_range⟩ (range_nonempty f))
  exact ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hf hopen, rfl⟩

/-- **Sliding along the field.**  If two families of functions are coordinates along the same field
and near to each other, a homeomorphism carries the first ones to the second ones near given compact
sets. -/
theorem IsCoordinateField.exists_homeomorph {g g' : E → ι → ℝ} {V : E → (ι → ℝ) →L[ℝ] E}
    {O : ι → Set E} {ρ : ℝ} (h : IsCoordinateField g V O ρ) (h' : IsCoordinateField g' V O ρ)
    (hg : Continuous g) (hg' : Continuous g') {K : ℝ≥0} (hK : LipschitzWith K V) {B : ℝ}
    (hB : ∀ x, ‖V x‖ ≤ B) {N : ι → Set E} (hN : ∀ i, IsCompact (N i)) {s η : ℝ} (hs : 0 < s)
    (hO : ∀ i, thickening (3 * s) (N i) ⊆ O i) (hη : ∀ x, ‖g x - g' x‖ ≤ η) (hηρ : η < ρ)
    (hηs : 2 * B * η < s) (hsmall : (K + s⁻¹ * B) * η < 1) :
    ∃ H : E ≃ₜ E, (∀ x, ‖H x - x‖ ≤ B * η) ∧ ∀ i, ∀ x ∈ thickening s (N i), g' (H x) i = g x i := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let μ : ι → E → ℝ := fun i x => thickenedIndicator hs (thickening s (N i)) x
  have hμL : ∀ i x y, |μ i x - μ i y| ≤ s⁻¹ * ‖x - y‖ := fun i x y => by
    have := (lipschitzWith_thickenedIndicator hs (thickening s (N i))).dist_le_mul x y
    rwa [NNReal.dist_eq, NNReal.coe_inv, Real.coe_toNNReal _ hs.le, dist_eq_norm] at this
  have hμN : ∀ i x, μ i x ≠ 0 → x ∈ thickening (2 * s) (N i) := fun i x hx => by
    have h1 : x ∈ thickening s (thickening s (N i)) := by_contra fun h => hx <| by
      simp only [μ, thickenedIndicator_zero hs _ h, NNReal.coe_zero]
    have := thickening_thickening_subset s s (N i) h1
    rwa [← two_mul] at this
  have hμO : ∀ i x, μ i x ≠ 0 → ball x s ⊆ O i := fun i x hx y hy => hO i <| by
    have := thickening_thickening_subset s (2 * s) (N i)
      (mem_thickening_iff.2 ⟨x, hμN i x hx, hy⟩)
    rwa [show s + 2 * s = 3 * s by ring] at this
  let a : E → ι → ℝ := fun x i => μ i x * (g x i - g' x i)
  have ha : ∀ x, ‖a x‖ ≤ η := fun x => (pi_norm_le_iff_of_nonneg hη0).2 fun i => by
    rw [norm_mul, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (thickenedIndicator_le_one hs _ x)).trans
      ((norm_le_pi_norm (g x - g' x) i).trans (hη x))
  have haO : ∀ x j, a x j ≠ 0 → x ∈ O j := fun x j hj =>
    hμO j x (left_ne_zero_of_mul hj) (mem_ball_self hs)
  have hρ : 0 < ρ := hη0.trans_lt hηρ
  have hx0 : ∀ x : E, ‖x - x‖ < ρ := fun x => by rwa [sub_self, norm_zero]
  have hVa : ∀ x, ‖V x (a x)‖ ≤ B * η := fun x => (V x).le_of_opNorm_le_of_le (hB x) (ha x)
  have hinj : Function.Injective fun x => x + V x (a x) := by
    intro x y hxy
    replace hxy : x + V x (a x) = y + V y (a y) := hxy
    have hd : x - y = V y (a y) - V x (a x) :=
      sub_eq_sub_iff_add_eq_add.2 (hxy.trans (add_comm _ _))
    have hdist : ‖x - y‖ < s := by
      rw [hd]
      linarith [norm_sub_le (V y (a y)) (V x (a x)), hVa x, hVa y]
    have hτ : ‖a y - a x‖ ≤ s⁻¹ * η * ‖x - y‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      rw [Pi.sub_apply]
      by_cases hi : μ i x = 0 ∧ μ i y = 0
      · simp only [a, hi.1, hi.2, zero_mul, sub_zero, norm_zero]
        positivity
      have hxy' : x ∈ O i ∧ y ∈ O i := by
        rcases not_and_or.1 hi with hi | hi
        · exact ⟨hμO i x hi (mem_ball_self hs), hμO i x hi (by rwa [mem_ball', dist_eq_norm])⟩
        · exact ⟨hμO i y hi (by rwa [mem_ball, dist_eq_norm]), hμO i y hi (mem_ball_self hs)⟩
      -- the difference of the functions does not change along the field
      have h1 := h x x (a x) (hx0 x) ((ha x).trans_lt hηρ) (haO x) i hxy'.1
      have h2 := h' x x (a x) (hx0 x) ((ha x).trans_lt hηρ) (haO x) i hxy'.1
      have h3 := h y y (a y) (hx0 y) ((ha y).trans_lt hηρ) (haO y) i hxy'.2
      have h4 := h' y y (a y) (hx0 y) ((ha y).trans_lt hηρ) (haO y) i hxy'.2
      have h5 : g y i - g' y i = g x i - g' x i := by
        rw [hxy, h3] at h1
        rw [hxy, h4] at h2
        linarith
      have h6 : a y i - a x i = (μ i y - μ i x) * (g x i - g' x i) := by
        simp only [a, h5]
        ring
      rw [h6, norm_mul]
      calc _ ≤ (s⁻¹ * ‖y - x‖) * η :=
            mul_le_mul (hμL i y x) ((norm_le_pi_norm (g x - g' x) i).trans (hη x))
              (norm_nonneg _) (by positivity)
        _ = s⁻¹ * η * ‖x - y‖ := by rw [norm_sub_rev]; ring
    have hle : ‖x - y‖ ≤ (K + s⁻¹ * B) * η * ‖x - y‖ := by
      calc ‖x - y‖ = ‖(V y - V x) (a y) + V x (a y - a x)‖ := by
            rw [hd, sub_apply, map_sub, sub_add_sub_cancel]
        _ ≤ (K * ‖y - x‖) * η + B * (s⁻¹ * η * ‖x - y‖) := norm_add_le_of_le
            ((V y - V x).le_of_opNorm_le_of_le (hK.norm_sub_le y x) (ha y))
            ((V x).le_of_opNorm_le_of_le (hB x) hτ)
        _ = _ := by rw [norm_sub_rev]; ring
    by_contra hne
    nlinarith [norm_pos_iff.2 (sub_ne_zero.2 hne)]
  have hcont : Continuous fun x => x + V x (a x) := by
    have : Continuous a := continuous_pi fun i =>
      (NNReal.continuous_coe.comp (thickenedIndicator hs (thickening s (N i))).continuous).mul
        ((continuous_pi_iff.1 hg i).sub (continuous_pi_iff.1 hg' i))
    exact continuous_id.add (hK.continuous.clm_apply this)
  obtain ⟨H, hH⟩ := exists_homeomorph_of_eq_off hcont hinj
    (isCompact_iUnion fun i => (hN i).cthickening (r := 2 * s)) fun x hx => by
      have : a x = 0 := funext fun i => by
        have : μ i x = 0 := by_contra fun h =>
          hx (mem_iUnion.2 ⟨i, thickening_subset_cthickening _ _ (hμN i x h)⟩)
        simp [a, this]
      simp [this]
  refine ⟨H, fun x => by rw [hH, add_sub_cancel_left]; exact hVa x, fun i x hx => ?_⟩
  have h1 : μ i x = 1 := by simp only [μ, thickenedIndicator_one hs _ hx, NNReal.coe_one]
  rw [hH, h' x x (a x) (hx0 x) ((ha x).trans_lt hηρ) (haO x) i
    (hO i (thickening_mono (by linarith) _ hx))]
  simp only [a, h1, one_mul, add_sub_cancel]

/-- A continuous function has smooth averages over balls of any radius: they are as near to the
function as its values nearby, and they have the same increments. -/
theorem exists_contDiff_average {g : E → ℝ} (hg : Continuous g) {r : ℝ} (hr : 0 < r) :
    ∃ g' : E → ℝ, ContDiff ℝ ∞ g' ∧
      (∀ x C, (∀ z ∈ ball x r, dist (g z) (g x) ≤ C) → dist (g' x) (g x) ≤ C) ∧
      ∀ x w c, (∀ z ∈ ball x r, g (z + w) = g z + c) → g' (x + w) = g' x + c := by
  borelize E
  let φ : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let μ : Measure E := Measure.addHaar
  have hψ : HasCompactSupport (φ.normed μ) := φ.hasCompactSupport_normed
  refine ⟨φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g,
    hψ.contDiff_convolution_left _ φ.contDiff_normed (hg.locallyIntegrable (μ := μ)),
    fun x C h => φ.dist_normed_convolution_le hg.aestronglyMeasurable h, fun x w c h => ?_⟩
  have hint : Integrable (fun t => φ.normed μ t * g (x - t)) μ :=
    (φ.continuous_normed.mul (hg.comp (continuous_const.sub continuous_id))
      ).integrable_of_hasCompactSupport hψ.mul_right
  have heq : ∀ t, φ.normed μ t * g (x + w - t) = φ.normed μ t * g (x - t) + φ.normed μ t * c := by
    intro t
    by_cases ht : t ∈ ball (0 : E) r
    · rw [← mul_add, ← h (x - t) (by simpa [mem_ball, dist_eq_norm] using ht), sub_add_eq_add_sub]
    · have : φ.normed μ t = 0 := by
        rw [← Function.notMem_support, φ.support_normed_eq]
        exact ht
      simp [this]
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [integral_congr_ae (.of_forall heq), integral_add hint (φ.integrable_normed.mul_const c),
    integral_mul_const, φ.integral_normed, one_mul]


/-- Local fields of coordinates near compact sets are patched together. -/
theorem exists_isCoordinateField {g : E → ι → ℝ} {N : ι → Set E} (hN : ∀ i, IsCompact (N i))
    (hloc : ∀ x, ∃ v : (ι → ℝ) →L[ℝ] E, ∀ᶠ z in 𝓝 (x, (0 : ι → ℝ)),
      (∀ j, z.2 j ≠ 0 → x ∈ N j) → ∀ i, x ∈ N i → g (z.1 + v z.2) i = g z.1 i + z.2 i) :
    ∃ (V : E → (ι → ℝ) →L[ℝ] E) (O : ι → Set E) (ρ : ℝ), 0 < ρ ∧
      (∀ i, IsOpen (O i) ∧ N i ⊆ O i) ∧ IsCoordinateField g V O ρ ∧
      (∃ K : ℝ≥0, LipschitzWith K V) ∧ ∃ B, ∀ x, ‖V x‖ ≤ B := by
  classical
  choose v hv using hloc
  have hρ : ∀ x, ∃ ρ > 0, (∀ z s, ‖z - x‖ < ρ → ‖s‖ < ρ → (∀ j, s j ≠ 0 → x ∈ N j) →
      ∀ i, x ∈ N i → g (z + v x s) i = g z i + s i) ∧ ∀ j, x ∉ N j → Disjoint (ball x ρ) (N j) := by
    intro x
    obtain ⟨ρ₁, hρ₁, h₁⟩ := Metric.eventually_nhds_iff.1 (hv x)
    have h₂ : ∀ᶠ y in 𝓝 x, ∀ j, x ∉ N j → y ∉ N j := by
      rw [eventually_all]
      intro j
      by_cases hj : x ∈ N j
      · exact .of_forall fun y h => absurd hj h
      · exact ((hN j).isClosed.isOpen_compl.eventually_mem hj).mono fun y hy _ => hy
    obtain ⟨ρ₂, hρ₂, h₂⟩ := Metric.eventually_nhds_iff.1 h₂
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun z s hz hs hsN i hi => ?_, fun j hj => ?_⟩
    · refine h₁ (y := (z, s)) ?_ hsN i hi
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_zero_right]
      exact ⟨hz.trans_le (min_le_left _ _), hs.trans_le (min_le_left _ _)⟩
    · rw [Set.disjoint_left]
      exact fun y hy => h₂ ((mem_ball.1 hy).trans_le (min_le_right _ _)) j hj
  choose ρ hρ0 hρ hdisj using hρ
  obtain ⟨t, ht⟩ := (isCompact_iUnion hN).elim_finite_subcover (fun x => ball x (ρ x / 4))
    (fun _ => isOpen_ball) fun x _ => mem_iUnion.2 ⟨x, mem_ball_self (by linarith [hρ0 x])⟩
  let b : ∀ x : E, ContDiffBump x := fun x =>
    ⟨ρ x / 4, ρ x / 2, by linarith [hρ0 x], by linarith [hρ0 x]⟩
  let D : E → ℝ := fun y => ∑ x ∈ t, b x y + ∏ x ∈ t, (1 - b x y)
  have hD : ∀ y, 0 < D y := fun y => by
    have h1 : ∀ x ∈ t, 0 ≤ b x y := fun x _ => (b x).nonneg
    have h2 : 0 ≤ ∏ x ∈ t, (1 - b x y) := Finset.prod_nonneg fun x _ => sub_nonneg.2 (b x).le_one
    rcases (Finset.sum_nonneg h1).lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg h h2
    · have h3 := (Finset.sum_eq_zero_iff_of_nonneg h1).1 h.symm
      have h4 : ∏ x ∈ t, (1 - b x y) = 1 := Finset.prod_eq_one fun x hx => by rw [h3 x hx, sub_zero]
      simp only [D]
      rw [← h, h4]
      norm_num
  let c : E → E → ℝ := fun x y => b x y / D y
  have hc0 : ∀ x y, 0 ≤ c x y := fun x y => div_nonneg (b x).nonneg (hD y).le
  have hcsupp : ∀ x y, c x y ≠ 0 → ‖y - x‖ < ρ x / 2 := fun x y h => by
    have : y ∈ Function.support (b x) := fun h0 => h (by simp [c, h0])
    rwa [(b x).support_eq, mem_ball, dist_eq_norm] at this
  have hDΩ : ∀ y ∈ ⋃ x ∈ t, ball x (ρ x / 4), ∑ x ∈ t, c x y = 1 := fun y hy => by
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
    have h1 : ∏ x ∈ t, (1 - b x y) = 0 := Finset.prod_eq_zero hx <| by
      rw [(b x).one_of_mem_closedBall (ball_subset_closedBall hyx), sub_self]
    have h2 : D y = ∑ x ∈ t, b x y := by simp only [D, h1, add_zero]
    rw [← Finset.sum_div, ← h2, div_self (hD y).ne']
  let V : E → (ι → ℝ) →L[ℝ] E := fun y => ∑ x ∈ t, c x y • v x
  let O : ι → Set E := fun i => (⋃ x ∈ t, ball x (ρ x / 4)) ∩
    ⋂ x ∈ t.filter fun x => x ∉ N i, (closedBall x (ρ x / 2))ᶜ
  have hOt : ∀ i, ∀ y ∈ O i, ∀ x ∈ t, c x y ≠ 0 → x ∈ N i := fun i y hy x hx hxy => by
    by_contra hxi
    refine mem_iInter₂.1 hy.2 x (Finset.mem_filter.2 ⟨hx, hxi⟩) ?_
    rw [mem_closedBall, dist_eq_norm]
    exact (hcsupp x y hxy).le
  obtain ⟨r, hr0, hr⟩ : ∃ r > 0, ∀ x ∈ t, r ≤ ρ x := by
    have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ t, r ≤ ρ x :=
      (Finset.eventually_all t).2 fun x _ => by
        filter_upwards [Ioc_mem_nhdsGT (hρ0 x)] with r hr using hr.2
    obtain ⟨r, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨r, h2, h1⟩
  set M : ℝ := ∑ x ∈ t, ‖v x‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun x _ => norm_nonneg _
  have hr4 : r / (4 * (M + 1)) ≤ r / 4 := by
    gcongr
    linarith
  refine ⟨V, O, r / (4 * (M + 1)), by positivity, fun i => ⟨?_, fun y hy => ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · exact (isOpen_biUnion fun _ _ => isOpen_ball).inter
      (isOpen_biInter_finset fun _ _ => isClosed_closedBall.isOpen_compl)
  · exact ht (mem_iUnion.2 ⟨i, hy⟩)
  · refine mem_iInter₂.2 fun x hx hyx => ?_
    refine Set.disjoint_left.1 (hdisj x i (Finset.mem_filter.1 hx).2) ?_ hy
    exact closedBall_subset_ball (by linarith [hρ0 x]) hyx
  · intro y z s hz hs hsO i hi
    have hMs : M * ‖s‖ < r / 4 := by
      calc M * ‖s‖ ≤ (M + 1) * ‖s‖ := by gcongr; linarith
        _ < (M + 1) * (r / (4 * (M + 1))) := by gcongr
        _ = r / 4 := by field_simp
    have hcle : ∀ x ∈ t, c x y ≤ 1 := fun x hx => by
      rw [← hDΩ y hi.1]
      exact Finset.single_le_sum (fun x _ => hc0 x y) hx
    have key : ∀ u ⊆ t, g (z + ∑ x ∈ u, v x (c x y • s)) i = g z i + (∑ x ∈ u, c x y) * s i := by
      intro u
      induction u using Finset.induction_on with
      | empty => simp
      | insert x u hxu ih =>
        intro hut
        have hx := hut (Finset.mem_insert_self x u)
        have hu := (Finset.subset_insert x u).trans hut
        rw [Finset.sum_insert hxu, Finset.sum_insert hxu]
        by_cases hcx : c x y = 0
        · simpa [hcx] using ih hu
        rw [add_comm (v x _), ← add_assoc, hρ x _ _ ?_ ?_ ?_ i (hOt i y hi x hx hcx), ih hu]
        · simp only [Pi.smul_apply, smul_eq_mul]
          ring
        · have h1 : ‖∑ x ∈ u, v x (c x y • s)‖ ≤ M * ‖s‖ := by
            calc ‖∑ x ∈ u, v x (c x y • s)‖ ≤ ∑ x ∈ u, ‖v x‖ * ‖s‖ :=
                  norm_sum_le_of_le _ fun x hx => (v x).le_opNorm_of_le <| by
                    rw [norm_smul, Real.norm_of_nonneg (hc0 x y)]
                    exact mul_le_of_le_one_left (norm_nonneg _) (hcle x (hu hx))
              _ ≤ ∑ x ∈ t, ‖v x‖ * ‖s‖ :=
                  Finset.sum_le_sum_of_subset_of_nonneg hu fun _ _ _ => by positivity
              _ = M * ‖s‖ := (Finset.sum_mul ..).symm
          calc ‖z + ∑ x ∈ u, v x (c x y • s) - x‖
              = ‖(z - y) + (y - x) + ∑ x ∈ u, v x (c x y • s)‖ := by congr 1; abel
            _ ≤ ‖z - y‖ + ‖y - x‖ + ‖∑ x ∈ u, v x (c x y • s)‖ := norm_add₃_le
            _ < ρ x := by linarith [hcsupp x y hcx, hr x hx]
        · rw [norm_smul, Real.norm_of_nonneg (hc0 x y)]
          linarith [mul_le_of_le_one_left (norm_nonneg s) (hcle x hx), hr x hx]
        · exact fun j hj => hOt j y (hsO j fun h0 => hj (by simp [h0])) x hx hcx
    have hV : V y s = ∑ x ∈ t, v x (c x y • s) := by
      simp only [V, sum_apply, map_smul, smul_apply]
    rw [hV, key t subset_rfl, hDΩ y hi.1, one_mul]
  · have hcomp : HasCompactSupport V := by
      refine HasCompactSupport.intro
        (t.isCompact_biUnion fun x _ => isCompact_closedBall x (ρ x / 2)) fun y hy => ?_
      refine Finset.sum_eq_zero fun x hx => ?_
      have : c x y = 0 := by_contra fun h => hy <| mem_iUnion₂.2 ⟨x, hx, by
        rw [mem_closedBall, dist_eq_norm]; exact (hcsupp x y h).le⟩
      rw [this, zero_smul]
    have hsmooth : ContDiff ℝ 1 V := by
      refine ContDiff.sum fun x _ => ContDiff.smul (ContDiff.div (b x).contDiff ?_ fun y => (hD y).ne')
        contDiff_const
      exact (ContDiff.sum fun x _ => (b x).contDiff).add
        (contDiff_prod fun x _ => contDiff_const.sub (b x).contDiff)
    exact ⟨hsmooth.lipschitzWith_of_hasCompactSupport hcomp one_ne_zero,
      hcomp.exists_bound_of_continuous hsmooth.continuous⟩

/-- Uniformly continuous functions with local fields of coordinates near compact sets: they are
carried to smooth functions nearby, with independent derivatives, by a homeomorphism. -/
theorem exists_smooth_coordinates {g : E → ι → ℝ} (hg : UniformContinuous g) {N : ι → Set E}
    (hN : ∀ i, IsCompact (N i))
    (hloc : ∀ x, ∃ v : (ι → ℝ) →L[ℝ] E, ∀ᶠ z in 𝓝 (x, (0 : ι → ℝ)),
      (∀ j, z.2 j ≠ 0 → x ∈ N j) → ∀ i, x ∈ N i → g (z.1 + v z.2) i = g z.1 i + z.2 i) :
    ∃ O : ι → Set E, (∀ i, IsOpen (O i) ∧ N i ⊆ O i) ∧ ∀ ε > 0, ∃ (g' : E → ι → ℝ) (H : E ≃ₜ E),
      ContDiff ℝ ∞ g' ∧ (∀ x, ‖g' (H x) - g x‖ ≤ ε) ∧ (∀ i, ∀ x ∈ O i, g' (H x) i = g x i) ∧
      ∀ x, LinearIndependent ℝ fun i : {i // x ∈ O i} => fderiv ℝ (fun y => g' y i) (H x) := by
  classical
  obtain ⟨V, O, ρ, hρ, hO, hV, ⟨K, hK⟩, B, hB⟩ := exists_isCoordinateField hN hloc
  obtain ⟨s, hs0, hs⟩ : ∃ s > 0, ∀ i, thickening (3 * s) (N i) ⊆ O i := by
    have h : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i, thickening (3 * s) (N i) ⊆ O i := by
      refine eventually_all.2 fun i => ?_
      obtain ⟨s, hs, hsO⟩ := (hN i).exists_thickening_subset_open (hO i).1 (hO i).2
      filter_upwards [Ioc_mem_nhdsGT (show 0 < s / 3 by positivity)] with r hr
      exact (thickening_mono (by linarith [hr.2]) _).trans hsO
    obtain ⟨s, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨s, h2, h1⟩
  refine ⟨fun i => thickening s (N i), fun i => ⟨isOpen_thickening, self_subset_thickening hs0 _⟩,
    fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuous_iff.1 hg (ε / 2) (half_pos hε)
  have hsmall : ∀ C c : ℝ, 0 < c → ∀ᶠ η in 𝓝[>] (0 : ℝ), C * η < c := fun C c hc =>
    ((((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).mono_left
      nhdsWithin_le_nhds).eventually_lt_const hc)
  obtain ⟨η, hη0, hη1, hη2, hη3, hη4, hη5, hη6⟩ : ∃ η > 0, 1 * η < ρ / 2 ∧ 2 * B * η < s ∧
      (K + s⁻¹ * B) * η < 1 ∧ B * η < ρ / 2 ∧ B * η < δ ∧ 1 * η < ε / 2 := by
    obtain ⟨η, h1, h2⟩ := (((hsmall 1 (ρ / 2) (half_pos hρ)).and <| (hsmall (2 * B) s hs0).and <|
      (hsmall (K + s⁻¹ * B) 1 one_pos).and <| (hsmall B (ρ / 2) (half_pos hρ)).and <|
      (hsmall B δ hδ).and (hsmall 1 (ε / 2) (half_pos hε))).and self_mem_nhdsWithin).exists
    exact ⟨η, h2, h1⟩
  rw [one_mul] at hη1 hη6
  obtain ⟨r, hr, hgr⟩ := Metric.uniformContinuous_iff.1 hg η hη0
  -- the averages
  choose g' hg'c hg'v hg'i using fun i => exists_contDiff_average
    (continuous_pi_iff.1 hg.continuous i) (lt_min hr (half_pos hρ))
  have hd : ∀ x, ‖g x - fun i => g' i x‖ ≤ η := fun x =>
    (pi_norm_le_iff_of_nonneg hη0.le).2 fun i => by
      rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
      refine hg'v i x η fun z hz => (dist_le_pi_dist (g z) (g x) i).trans (hgr ?_).le
      exact (mem_ball.1 hz).trans_le (min_le_left _ _)
  have hV' : IsCoordinateField (fun x i => g' i x) V O (ρ / 2) := fun x z t hz ht htO i hi =>
    hg'i i z _ _ fun y hy => by
      refine hV x y t ?_ (ht.trans (half_lt_self hρ)) htO i hi
      have h1 : ‖y - z‖ < ρ / 2 := by
        rw [← dist_eq_norm]
        exact (mem_ball.1 hy).trans_le (min_le_right _ _)
      calc ‖y - x‖ = ‖(y - z) + (z - x)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖y - z‖ + ‖z - x‖ := norm_add_le _ _
        _ < ρ := by linarith
  obtain ⟨H, hH, hHg⟩ := IsCoordinateField.exists_homeomorph
    (fun x z t hz ht => hV x z t (hz.trans (half_lt_self hρ)) (ht.trans (half_lt_self hρ))) hV'
    hg.continuous (continuous_pi fun i => (hg'c i).continuous) hK hB hN hs0 hs hd hη1 hη2 hη3
  refine ⟨fun x i => g' i x, H, contDiff_pi.2 hg'c, fun x => ?_, hHg, fun x => ?_⟩
  · have h1 := hd (H x)
    have h2 := hgδ (show dist (H x) x < δ by
      rw [dist_eq_norm]
      exact (hH x).trans_lt hη5)
    rw [norm_sub_rev] at h1
    rw [dist_eq_norm] at h2
    calc _ = ‖((fun i => g' i (H x)) - g (H x)) + (g (H x) - g x)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ ε := by linarith
  · -- the derivatives along the field
    have hder : ∀ i j : {i // x ∈ thickening s (N i)},
        fderiv ℝ (g' i) (H x) (V x (Pi.single j 1)) = if i = j then 1 else 0 := by
      intro i j
      have h0 : HasFDerivAt (g' i) (fderiv ℝ (g' i) (H x))
          (H x + (0 : ℝ) • V x (Pi.single j 1)) := by
        simpa using ((hg'c i).differentiable (by simp)).differentiableAt.hasFDerivAt
      have hl : HasDerivAt (fun τ : ℝ => H x + τ • V x (Pi.single j 1)) (V x (Pi.single j 1)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (V x (Pi.single j 1))).const_add (H x)
      have h1 := h0.comp_hasDerivAt 0 hl
      have h2 : HasDerivAt (fun τ : ℝ => g' i (H x) + τ * if i = j then 1 else 0)
          (if i = j then 1 else 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if i = j then 1 else 0)).const_add
          (g' i (H x))
      refine h1.unique (h2.congr_of_eventuallyEq ?_)
      have hc : Continuous fun τ : ℝ => (Pi.single j.1 τ : ι → ℝ) :=
        continuous_single (A := fun _ => ℝ) j.1
      have h3 : ∀ᶠ τ : ℝ in 𝓝 0, ‖(Pi.single j.1 τ : ι → ℝ)‖ < ρ / 2 :=
        (hc.norm.tendsto' (0 : ℝ) 0 (by simp)).eventually_lt_const (half_pos hρ)
      have hsO : ∀ k, thickening s (N k) ⊆ O k := fun k =>
        (thickening_mono (by linarith) _).trans (hs k)
      filter_upwards [h3] with τ hτ
      have h4 : g' i (H x + V x (Pi.single j.1 τ)) = g' i (H x) + (Pi.single j.1 τ : ι → ℝ) i :=
        hV' x (H x) (Pi.single j.1 τ) ((hH x).trans_lt hη4) hτ (fun k hk => by
        have : k = j := by_contra fun h => hk (Pi.single_eq_of_ne h _)
        exact this ▸ hsO _ j.2) i (hsO _ i.2)
      rw [Function.comp_apply, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one, h4,
        Pi.single_apply, mul_ite, mul_one, mul_zero]
      simp only [Subtype.ext_iff]
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    simpa [sum_apply, hder] using congr($hc (V x (Pi.single j 1)))

/-- **Smooth levels.**  Let `g` and `q` be continuous functions, `g` a coordinate along a straight
direction near each point of the part `q < 0` of the level `g = 0`, and both coordinates along the
directions of a plane near each point of the level `g = q = 0`.  If the part `q ≤ 0` of the level
`g = 0` is compact, it is homeomorphic to such a part for smooth functions, for which these levels
are regular. -/
theorem exists_smooth_levels {g q : E → ℝ} (hg : Continuous g) (hq : Continuous q)
    (hc : IsCompact {x | g x = 0 ∧ q x ≤ 0})
    (h1 : ∀ x, g x = 0 → q x < 0 →
      ∃ v : E, ∀ᶠ y in 𝓝 (x, (0 : ℝ)), g (y.1 + y.2 • v) = g y.1 + y.2)
    (h2 : ∀ x, g x = 0 → q x = 0 → ∃ v w : E, ∀ᶠ y in 𝓝 (x, (0 : ℝ), (0 : ℝ)),
      g (y.1 + y.2.1 • v + y.2.2 • w) = g y.1 + y.2.1 ∧
        q (y.1 + y.2.1 • v + y.2.2 • w) = q y.1 + y.2.2) :
    ∃ g' q' : E → ℝ, ContDiff ℝ ∞ g' ∧ ContDiff ℝ ∞ q' ∧
      IsCompact {x | g' x = 0 ∧ q' x ≤ 0} ∧
      (∀ x, g' x = 0 → q' x ≤ 0 → fderiv ℝ g' x ≠ 0) ∧
      (∀ x, g' x = 0 → q' x = 0 → LinearIndependent ℝ ![fderiv ℝ g' x, fderiv ℝ q' x]) ∧
      ∃ e : {x // g x = 0 ∧ q x ≤ 0} ≃ₜ {x // g' x = 0 ∧ q' x ≤ 0},
        ∀ x, q' (e x).1 = 0 ↔ q x.1 = 0 := by
  let N : Fin 2 → Set E := ![{x | g x = 0 ∧ q x ≤ 0}, {x | g x = 0 ∧ q x = 0}]
  have hN : ∀ i, IsCompact (N i) := Fin.forall_fin_two.2 ⟨hc, hc.of_isClosed_subset
    ((isClosed_eq hg continuous_const).inter (isClosed_eq hq continuous_const))
    fun x hx => ⟨hx.1, hx.2.le⟩⟩
  -- the functions are cut off far away
  let β : E → ℝ := fun x => thickenedIndicator one_pos (thickening 1 (N 0)) x
  have hβ : Continuous β := NNReal.continuous_coe.comp (thickenedIndicator one_pos _).continuous
  have hβ0 : ∀ x, 0 ≤ β x := fun x => NNReal.coe_nonneg _
  have hβ1 : ∀ x, β x ≤ 1 := fun x => thickenedIndicator_le_one one_pos _ x
  have hβN : ∀ x ∈ thickening 1 (N 0), β x = 1 := fun x hx => by
    simp only [β, thickenedIndicator_one one_pos _ hx, NNReal.coe_one]
  have hβC : ∀ x ∉ cthickening 2 (N 0), β x = 0 := fun x hx => by
    have h : x ∉ thickening 1 (thickening 1 (N 0)) := fun h => hx <| by
      have := thickening_thickening_subset 1 1 (N 0) h
      rw [one_add_one_eq_two] at this
      exact thickening_subset_cthickening _ _ this
    simp only [β, thickenedIndicator_zero one_pos _ h, NNReal.coe_zero]
  let G : E → Fin 2 → ℝ := fun x => ![β x * g x, β x * q x + (1 - β x)]
  have hG : Continuous G := continuous_pi <| Fin.forall_fin_two.2
    ⟨hβ.mul hg, (hβ.mul hq).add (continuous_const.sub hβ)⟩
  have hGC : ∀ x ∉ cthickening 2 (N 0), G x = ![0, 1] := fun x hx => by simp [G, hβC x hx]
  have hGu : UniformContinuous G := hG.uniformContinuous_of_tendsto_cocompact (x := ![0, 1]) <|
    tendsto_const_nhds.congr' <| by
      filter_upwards [((hN 0).cthickening (r := 2)).compl_mem_cocompact] with x hx
      exact (hGC x hx).symm
  have hG0 : ∀ x, G x 0 = 0 ∧ G x 1 ≤ 0 ↔ x ∈ N 0 := fun x => by
    refine ⟨fun ⟨h0, h1⟩ => ?_, fun hx => ?_⟩
    · replace h0 : β x * g x = 0 := h0
      replace h1 : β x * q x + (1 - β x) ≤ 0 := h1
      have hβx : β x ≠ 0 := fun h => by norm_num [h] at h1
      have hβx' : 0 < β x := (hβ0 x).lt_of_ne' hβx
      exact ⟨(mul_eq_zero.1 h0).resolve_left hβx, by nlinarith [hβ1 x]⟩
    · have h := hβN x (self_subset_thickening one_pos _ hx)
      exact ⟨by simp [G, hx.1], by simpa [G, h] using hx.2⟩
  have hGN : ∀ x ∈ thickening 1 (N 0), G x = ![g x, q x] := fun x hx => by simp [G, hβN x hx]
  have hN01 : N 1 ⊆ N 0 := fun x hx => ⟨hx.1, hx.2.le⟩
  have hG1 : ∀ x, G x = 0 ↔ x ∈ N 1 := fun x => by
    refine ⟨fun h => ?_, fun hx => ?_⟩
    · have hx := (hG0 x).1 ⟨congrFun h 0, (congrFun h 1).le⟩
      rw [hGN x (self_subset_thickening one_pos _ hx)] at h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · rw [hGN x (self_subset_thickening one_pos _ (hN01 hx))]
      exact funext (Fin.forall_fin_two.2 hx)
  have hnear : ∀ x ∈ N 0, ∀ v : (Fin 2 → ℝ) →L[ℝ] E, ∀ᶠ z in 𝓝 (x, (0 : Fin 2 → ℝ)),
      G z.1 = ![g z.1, q z.1] ∧ G (z.1 + v z.2) = ![g (z.1 + v z.2), q (z.1 + v z.2)] := by
    intro x hx v
    have hU := isOpen_thickening.mem_nhds (self_subset_thickening one_pos _ hx)
    have h1 : Tendsto (fun z : E × (Fin 2 → ℝ) => z.1) (𝓝 (x, 0)) (𝓝 x) :=
      continuous_fst.tendsto' _ _ rfl
    have h2 : Tendsto (fun z : E × (Fin 2 → ℝ) => z.1 + v z.2) (𝓝 (x, 0)) (𝓝 x) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [h1.eventually_mem hU, h2.eventually_mem hU] with z hz hz'
      using ⟨hGN _ hz, hGN _ hz'⟩
  have hloc : ∀ x, ∃ v : (Fin 2 → ℝ) →L[ℝ] E, ∀ᶠ z in 𝓝 (x, (0 : Fin 2 → ℝ)),
      (∀ j, z.2 j ≠ 0 → x ∈ N j) → ∀ i, x ∈ N i → G (z.1 + v z.2) i = G z.1 i + z.2 i := by
    intro x
    by_cases hx : x ∈ N 0
    swap
    · exact ⟨0, .of_forall fun z _ => Fin.forall_fin_two.2
        ⟨fun h => absurd h hx, fun h => absurd (hN01 h) hx⟩⟩
    rcases hx.2.lt_or_eq with hq0 | hq0
    · obtain ⟨v, hv⟩ := h1 x hx.1 hq0
      let V : (Fin 2 → ℝ) →L[ℝ] E := (ContinuousLinearMap.proj 0).smulRight v
      have hp : Tendsto (fun z : E × (Fin 2 → ℝ) => (z.1, z.2 0)) (𝓝 (x, 0)) (𝓝 (x, 0)) :=
        Continuous.tendsto' (by fun_prop) _ _ rfl
      refine ⟨V, ?_⟩
      filter_upwards [hp.eventually hv, hnear x hx V] with z hz hz' _
      exact Fin.forall_fin_two.2 ⟨fun _ => by rw [hz'.1, hz'.2]; simpa [V] using hz,
        fun h => absurd h.2 hq0.ne⟩
    · obtain ⟨v, w, hv⟩ := h2 x hx.1 hq0
      let V : (Fin 2 → ℝ) →L[ℝ] E :=
        (ContinuousLinearMap.proj 0).smulRight v + (ContinuousLinearMap.proj 1).smulRight w
      have hp : Tendsto (fun z : E × (Fin 2 → ℝ) => (z.1, z.2 0, z.2 1)) (𝓝 (x, 0)) (𝓝 (x, 0, 0)) :=
        Continuous.tendsto' (by fun_prop) _ _ rfl
      refine ⟨V, ?_⟩
      filter_upwards [hp.eventually hv, hnear x hx V] with z hz hz' _
      exact Fin.forall_fin_two.2 ⟨fun _ => by
        rw [hz'.1, hz'.2]; simpa [V, add_assoc] using hz.1, fun _ => by
        rw [hz'.1, hz'.2]; simpa [V, add_assoc] using hz.2⟩
  obtain ⟨O, hO, H⟩ := exists_smooth_coordinates hGu hN hloc
  -- away from the levels the functions are not small
  have hpos : ∀ (U : Set E) (f : E → ℝ), IsOpen U → Continuous f → (∀ x ∉ U, 0 < f x) →
      (∀ x ∉ cthickening 2 (N 0), 1 ≤ f x) → ∃ m > 0, ∀ x ∉ U, m ≤ f x := by
    intro U f hU hf h0 h1
    obtain ⟨m, hm, hmf⟩ := (((hN 0).cthickening (r := 2)).diff hU).exists_forall_le'
      hf.continuousOn fun x hx => h0 x hx.2
    refine ⟨min m 1, lt_min hm one_pos, fun x hx => ?_⟩
    by_cases hxC : x ∈ cthickening 2 (N 0)
    · exact (min_le_left _ _).trans (hmf x ⟨hxC, hx⟩)
    · exact (min_le_right _ _).trans (h1 x hxC)
  obtain ⟨a, ha, haG⟩ := hpos (O 0) (fun x => max |G x 0| (G x 1)) (hO 0).1 (by fun_prop)
    (fun x hx => by
      by_contra! h
      exact hx ((hO 0).2 ((hG0 x).1 ⟨abs_nonpos_iff.1 ((le_max_left _ _).trans h),
        (le_max_right _ _).trans h⟩)))
    fun x hx => le_max_of_le_right (by simp [hGC x hx])
  obtain ⟨b, hb, hbG⟩ := hpos (O 1) (fun x => max |G x 0| |G x 1|) (hO 1).1 (by fun_prop)
    (fun x hx => by
      by_contra! h
      exact hx ((hO 1).2 ((hG1 x).1 (funext (Fin.forall_fin_two.2
        ⟨abs_nonpos_iff.1 ((le_max_left _ _).trans h),
          abs_nonpos_iff.1 ((le_max_right _ _).trans h)⟩)))))
    fun x hx => le_max_of_le_right (by simp [hGC x hx])
  obtain ⟨g', H, hg', hH, hHO, hind⟩ := H (min a b / 2) (half_pos (lt_min ha hb))
  have hd : ∀ x i, |g' (H x) i - G x i| ≤ min a b / 2 := fun x i =>
    (norm_le_pi_norm (g' (H x) - G x) i).trans (hH x)
  have hab : min a b / 2 < a ∧ min a b / 2 < b := by
    have := lt_min ha hb
    exact ⟨by linarith [min_le_left a b], by linarith [min_le_right a b]⟩
  have hiff : ∀ x, g x = 0 ∧ q x ≤ 0 ↔ g' (H x) 0 = 0 ∧ g' (H x) 1 ≤ 0 := fun x => by
    change x ∈ N 0 ↔ _
    have hd0 := abs_le.1 (hd x 0)
    have hd1 := abs_le.1 (hd x 1)
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨h0, h1⟩ := (hG0 x).2 hx
      refine ⟨(hHO 0 x ((hO 0).2 hx)).trans h0, ?_⟩
      by_cases hx1 : x ∈ O 1
      · exact (hHO 1 x hx1).trans_le h1
      · have := hbG x hx1
        rw [h0, abs_zero, abs_of_nonpos h1, max_eq_right (by linarith)] at this
        linarith
    · have hx0 : x ∈ O 0 := by
        by_contra h
        refine absurd (haG x h) (not_le.2 (max_lt (abs_lt.2 ?_) ?_)) <;>
        first | constructor <;> linarith | linarith
      have h0 : G x 0 = 0 := (hHO 0 x hx0).symm.trans hx.1
      refine (hG0 x).1 ⟨h0, ?_⟩
      by_cases hx1 : x ∈ O 1
      · exact (hHO 1 x hx1).symm.trans_le hx.2
      · by_contra! h
        have := hbG x hx1
        rw [h0, abs_zero, abs_of_pos h, max_eq_right h.le] at this
        linarith
  have hiff' : ∀ x, g x = 0 → q x ≤ 0 → (g' (H x) 1 = 0 ↔ q x = 0) := fun x h0 h1 => by
    have hG' := hGN x (self_subset_thickening one_pos _ ⟨h0, h1⟩)
    by_cases hx1 : x ∈ O 1
    · rw [hHO 1 x hx1, hG']
      rfl
    · have hb' := hbG x hx1
      have hd1 := abs_le.1 (hd x 1)
      simp only [hG', h0, Matrix.cons_val_zero, Matrix.cons_val_one, abs_zero, abs_of_nonpos h1,
        max_eq_right (neg_nonneg.2 h1)] at hb' hd1
      constructor <;> intro h <;> linarith
  refine ⟨fun x => g' x 0, fun x => g' x 1, contDiff_pi.1 hg' 0, contDiff_pi.1 hg' 1, ?_,
    fun y h0 h1 => ?_, fun y h0 h1 => ?_, H.subtype hiff, fun x => hiff' x x.2.1 x.2.2⟩
  · refine H.isCompact_preimage.1 ?_
    rwa [show H ⁻¹' {x | g' x 0 = 0 ∧ g' x 1 ≤ 0} = {x | g x = 0 ∧ q x ≤ 0} from
      Set.ext fun x => (hiff x).symm]
  · obtain ⟨x, rfl⟩ := H.surjective y
    exact (hind x).ne_zero ⟨0, (hO 0).2 ((hiff x).2 ⟨h0, h1⟩)⟩
  · obtain ⟨x, rfl⟩ := H.surjective y
    have hx := (hiff x).2 ⟨h0, h1.le⟩
    have hxO : ∀ i, x ∈ O i := Fin.forall_fin_two.2
      ⟨(hO 0).2 hx, (hO 1).2 ⟨hx.1, (hiff' x hx.1 hx.2).1 h1⟩⟩
    convert (hind x).comp (fun i => ⟨i, hxO i⟩) fun i j h => congrArg Subtype.val h using 1
    exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

end KirbySiebenmann
