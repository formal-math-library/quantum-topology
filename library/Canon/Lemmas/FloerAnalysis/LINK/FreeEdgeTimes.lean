/-
The times at which the quotient of a free stabilisation is near the lens.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreePair
import Canon.Lemmas.FloerAnalysis.LINK.FreeQuotient

/-!
# The quotient meets the lens on the edges only

Let `τ ≠ 0` and let `e = N (-z) / N z` be a free function with `N (-z)` free of zeros on the
closed quadrant.  On the open quadrant it takes no value in the closed lens of the two circles:
the values in the open lens form an open and closed part of it without the centre.  So a point of
the closed lens other than `1` is approached only near the two axes, uniformly in the weight and
the coefficients near given ones; the centre is not approached at all.  For small `τ` this holds
for the quotient with prescribed poles, uniformly in the poles.

## Main definitions

* `FloerAnalysis.Link.freeLens`: the open lens of the two circles.

## Main results

* `FloerAnalysis.Link.freeQuotient_ne_of_mem_closedLens`: no values in the closed lens.
* `FloerAnalysis.Link.exists_eventually_le_dist_sector`: values in the lens only near the axes.
* `FloerAnalysis.Link.exists_eventually_le_dist_marks`: the case of the marks.
* `FloerAnalysis.Link.exists_freeQuotient_edgeTimes`: the case of prescribed poles.
-/

open Complex Filter Topology Set Metric Bornology

noncomputable section

namespace FloerAnalysis.Link

variable {τ : ℝ} {m : ℕ}

/-- The open lens of the two circles of parameter `τ`. -/
def freeLens (τ : ℝ) : Set ℂ :=
  ball (-I / τ) (lowerRadius τ) ∩ ball (τ * I) (upperRadius τ)

/-- The centre lies in the lens. -/
theorem zero_mem_freeLens (hτ : τ ≠ 0) : (0 : ℂ) ∈ freeLens τ := by
  have h1 : (1 : ℝ) < Real.sqrt (1 + τ ^ 2) := by
    rw [Real.lt_sqrt zero_le_one]
    nlinarith [sq_pos_of_ne_zero hτ]
  have h2 : |τ| < Real.sqrt (1 + τ ^ 2) := by
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
    linarith
  refine ⟨?_, ?_⟩
  · rw [mem_ball, dist_zero_left, lowerRadius, norm_div, norm_neg, norm_I, norm_real,
      Real.norm_eq_abs]
    exact div_lt_div_of_pos_right h1 (abs_pos.2 hτ)
  · rw [mem_ball, dist_zero_left, upperRadius, norm_mul, norm_I, norm_real, Real.norm_eq_abs,
      mul_one]
    exact h2

/-- The lens is convex, hence connected. -/
theorem isPreconnected_freeLens (τ : ℝ) : IsPreconnected (freeLens τ) :=
  ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected

/-- A point of the closed lens is a limit of points of the lens. -/
theorem mem_closure_freeLens (hτ : τ ≠ 0) {w : ℂ}
    (hw : w ∈ closedBall (-I / (τ : ℂ)) (lowerRadius τ) ∩ closedBall ((τ : ℂ) * I) (upperRadius τ)) :
    w ∈ closure (freeLens τ) := by
  obtain ⟨h1, h2⟩ := zero_mem_freeLens hτ
  have hmem : ∀ {k : ℂ} {r : ℝ}, (0 : ℂ) ∈ ball k r → w ∈ closedBall k r → ∀ s ∈ Ioo (0 : ℝ) 1,
      (s : ℂ) * w ∈ ball k r := by
    intro k r h0 hw' s hs
    rw [mem_ball, dist_zero_left] at h0
    rw [mem_closedBall, dist_eq_norm] at hw'
    rw [mem_ball, dist_eq_norm,
      show (s : ℂ) * w - k = (s : ℂ) * (w - k) - ((1 - s : ℝ) : ℂ) * k by push_cast; ring]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg hs.1.le,
      Real.norm_of_nonneg (by linarith [hs.2])]
    nlinarith [hs.1, hs.2]
  have hlim : Tendsto (fun s : ℝ => (s : ℂ) * w) (𝓝[<] 1) (𝓝 w) := by
    have : Continuous fun s : ℝ => (s : ℂ) * w := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (this.tendsto' 1 w (by simp))
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
  exact ⟨hmem h1 hw.1 s hs, hmem h2 hw.2 s hs⟩

/-- **No values in the lens.**  A free function of the form `N (-z) / N z` without zeros takes on
the open quadrant no value in the closed lens. -/
theorem freeQuotient_ne_of_mem_closedLens (hτ : τ ≠ 0) {γ : ℂ} {x : Fin m → ℝ} {F : Finset ℂ}
    (h : IsFreeFunction τ F (freeQuotient γ x))
    (hzero : ∀ z ∈ closedQuadrant, freePoly γ x z = 0 ↔ z ∈ F)
    (hneg : ∀ z ∈ closedQuadrant, freePoly γ x (-z) ≠ 0) {z w : ℂ} (hz : z ∈ quadrant \ ↑F)
    (hw : w ∈ closedBall (-I / (τ : ℂ)) (lowerRadius τ) ∩ closedBall ((τ : ℂ) * I) (upperRadius τ))
    (hw1 : w ≠ 1) : freeQuotient γ x z ≠ w := by
  set e := freeQuotient γ x with he
  set U : Set ℂ := quadrant \ ↑F with hU
  have hUo : IsOpen U := isOpen_quadrant.sdiff F.finite_toSet.isClosed
  have hne : ∀ z ∈ closedQuadrant \ ↑F, freePoly γ x z ≠ 0 := fun z hz h0 =>
    hz.2 ((hzero z hz.1).1 h0)
  have hUc : U ⊆ closedQuadrant \ ↑F := fun z hz => ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2⟩
  have hreal : ∀ s : ℝ, 0 ≤ s → (s : ℂ) ∈ closedQuadrant \ ↑F := fun s hs =>
    ⟨⟨by simpa using hs, by simp⟩, fun hF => by simpa using (h.subset hF).2⟩
  have hdiff : Differentiable ℂ (freePoly γ x) := by
    unfold freePoly
    fun_prop
  -- the quotient is open at the points with a value different from one
  have hopen : ∀ z ∈ U, e z ≠ 1 → 𝓝 (e z) ≤ map e (𝓝 z) := by
    intro z hz hz1
    refine ((h.differentiableOn.analyticAt
      (hUo.mem_nhds hz)).eventually_constant_or_nhds_le_map_nhds).resolve_left fun hcon => hz1 ?_
    set a := e z with ha
    let g : ℂ → ℂ := fun u => freePoly γ x (-u) - a * freePoly γ x u
    have hg : AnalyticOnNhd ℂ g univ := fun u _ => by
      refine Differentiable.analyticAt ?_ u
      exact (hdiff.comp differentiable_neg).sub (hdiff.const_mul a)
    have hgz : g =ᶠ[𝓝 z] 0 := by
      filter_upwards [hcon, hUo.mem_nhds hz] with u hu hu'
      have : freePoly γ x (-u) / freePoly γ x u = a := hu
      rw [div_eq_iff (hne u (hUc hu'))] at this
      simp [g, this]
    have hg0 : ∀ u, g u = 0 := fun u =>
      hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z) hgz
        (mem_univ u)
    have hat : Tendsto (fun s : ℝ => (s : ℂ)) atTop (cocompact ℂ ⊓ 𝓟 closedQuadrant) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
      · rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        exact (tendsto_abs_atTop_atTop).congr fun s => by simp
      · filter_upwards [eventually_ge_atTop 0] with s hs using (hreal s hs).1
    refine (tendsto_nhds_unique ((h.tendsto_one.comp hat).congr' ?_) tendsto_const_nhds).symm
    filter_upwards [eventually_ge_atTop 0] with s hs
    have := sub_eq_zero.1 (hg0 (s : ℂ))
    show freePoly γ x (-(s : ℂ)) / freePoly γ x (s : ℂ) = a
    rw [this, mul_div_assoc, div_self (hne _ (hreal s hs)), mul_one]
  have hone : (1 : ℂ) ∉ freeLens τ := fun h1 => by
    have := ((mem_both_iff hτ (e := 1)).2 (Or.inl rfl)).1
    rw [mem_sphere] at this
    exact (mem_ball.1 h1.1).ne this
  -- the values in the lens form an open and closed part without the centre
  have himage : ∀ w ∈ freeLens τ, w ∉ e '' U := by
    intro w₀ hw₀ hmem
    have hA : IsOpen (freeLens τ ∩ e '' U) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨hl, u, hu, rfl⟩
      refine Filter.inter_mem ((isOpen_ball.inter isOpen_ball).mem_nhds hl) ?_
      exact hopen u hu (fun h1 => hone (h1 ▸ hl)) (image_mem_map (hUo.mem_nhds hu))
    have hsub : freeLens τ ⊆ freeLens τ ∩ e '' U := by
      refine (isPreconnected_freeLens τ).subset_of_closure_inter_subset hA
        ⟨w₀, hw₀, hw₀, hmem⟩ ?_
      rintro v ⟨hv, hvl⟩
      refine ⟨hvl, ?_⟩
      obtain ⟨b, hb, hbv⟩ := mem_closure_iff_seq_limit.1 hv
      choose u hu hub using fun n => (hb n).2
      have hev : Tendsto (fun n => e (u n)) atTop (𝓝 v) := by simpa only [hub] using hbv
      -- the arguments stay bounded
      obtain ⟨R, hR⟩ : ∃ R, ∀ᶠ n in atTop, ‖u n‖ ≤ R := by
        have hv1 : v ≠ 1 := fun h1 => hone (h1 ▸ hvl)
        have hpos : 0 < dist v 1 / 2 := half_pos (dist_pos.2 hv1)
        have hone' := h.tendsto_one.eventually (ball_mem_nhds 1 hpos)
        rw [eventually_inf_principal, ← Metric.cobounded_eq_cocompact,
          (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff] at hone'
        obtain ⟨R, -, hR⟩ := hone'
        refine ⟨R, ?_⟩
        filter_upwards [hev.eventually (ball_mem_nhds v hpos)] with n hn
        by_contra hlt
        have h1 := hR (x := u n) (by simpa using hlt) (hUc (hu n)).1
        linarith [dist_triangle_left v 1 (e (u n))]
      obtain ⟨a, ha, φ, hφ, hφa⟩ := ((isCompact_closedBall (0 : ℂ) R).inter_right
        isClosed_closedQuadrant).tendsto_subseq' (x := u) (hR.frequently.mono fun n hn =>
          ⟨mem_closedBall_zero_iff.2 hn, (hUc (hu n)).1⟩)
      have hev' : Tendsto (fun n => e (u (φ n))) atTop (𝓝 v) := hev.comp hφ.tendsto_atTop
      have hwithin : Tendsto (u ∘ φ) atTop (𝓝[closedQuadrant \ ↑F] a) :=
        tendsto_nhdsWithin_iff.2 ⟨hφa, Eventually.of_forall fun n => hUc (hu (φ n))⟩
      have haF : a ∉ F := fun haF => by
        have hp : Tendsto (u ∘ φ) atTop (𝓝[≠] a) := tendsto_nhdsWithin_iff.2
          ⟨hφa, Eventually.of_forall fun n hn => (hu (φ n)).2 (by
            rw [show u (φ n) = a from hn]; exact haF)⟩
        exact not_tendsto_nhds_of_tendsto_atTop
          (tendsto_norm_atTop_iff_cobounded.2 ((h.pole a haF).comp hp)) ‖v‖ hev'.norm
      have hva : e a = v := tendsto_nhds_unique
        ((h.continuousOn a ⟨ha.2, haF⟩).tendsto.comp hwithin) hev'
      rcases ha.2.1.eq_or_lt with hre | hre
      · have hai : a = (a.im : ℂ) * I := Complex.ext (by simp [← hre]) (by simp)
        have := (mem_sphere_upper_iff τ).2 (h.edge_imag a.im ha.2.2)
        rw [← hai, hva, mem_sphere] at this
        exact absurd this (mem_ball.1 hvl.2).ne
      rcases ha.2.2.eq_or_lt with him | him
      · have har : a = (a.re : ℂ) := Complex.ext (by simp) (by simp [← him])
        have := (mem_sphere_lower_iff hτ).2 (h.edge_real a.re hre.le)
        rw [← har, hva, mem_sphere] at this
        exact absurd this (mem_ball.1 hvl.1).ne
      exact ⟨a, ⟨⟨hre, him⟩, haF⟩, hva⟩
    obtain ⟨-, u, hu, hu0⟩ := hsub (zero_mem_freeLens hτ)
    rcases div_eq_zero_iff.1 hu0 with h0 | h0
    exacts [hneg u (hUc hu).1 h0, hne u (hUc hu) h0]
  intro hzw
  have hnhds : e '' U ∈ 𝓝 w :=
    hzw ▸ hopen z hz (hzw ▸ hw1) (image_mem_map (hUo.mem_nhds hz))
  obtain ⟨v, hv, hv'⟩ := mem_closure_iff_nhds.1 (mem_closure_freeLens hτ hw) _ hnhds
  exact himage v hv' hv

/-- **Uniform distance.**  If `N (-z)` differs from `w` times `N z` on a closed set and `w ≠ 1`,
the quotient stays away from `w` on it, uniformly near the given weight and coefficients. -/
theorem exists_eventually_le_dist (hm : Even m) (y : ℂ × (Fin m → ℝ)) {K : Set ℂ}
    (hK : IsClosed K) {w : ℂ} (hw : w ≠ 1)
    (h : ∀ z ∈ K, freePoly y.1 y.2 (-z) ≠ w * freePoly y.1 y.2 z) :
    ∃ ρ > 0, ∀ᶠ y' in 𝓝 y, ∀ z ∈ K, freePoly y'.1 y'.2 z ≠ 0 →
      ρ ≤ dist (freeQuotient y'.1 y'.2 z) w := by
  -- the reversed polynomial
  let Q : (ℂ × (Fin m → ℝ)) × ℂ → ℂ := fun q =>
    1 + ∑ j : Fin m, (q.1.2 j : ℂ) * freeWeight q.1.1 m j * q.2 ^ (m - (j : ℕ))
  have hQc : Continuous Q := by
    refine continuous_const.add (continuous_finsetSum _ fun j _ => Continuous.mul
      (Continuous.mul (by fun_prop) ?_) (by fun_prop))
    unfold freeWeight
    split_ifs <;> fun_prop
  have hQ0 : ∀ y', Q (y', 0) = 1 := fun y' => by
    simp only [Q]
    rw [Finset.sum_eq_zero (fun j _ => by rw [zero_pow (by have := j.isLt; omega), mul_zero]),
      add_zero]
  have hQe : ∀ y' (z : ℂ), z ≠ 0 → z ^ m * Q (y', z⁻¹) = freePoly y'.1 y'.2 z := fun y' z hz => by
    simp only [Q, freePoly, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inv_pow, show z ^ m = z ^ (j : ℕ) * z ^ (m - (j : ℕ)) by
      rw [← pow_add, Nat.add_sub_cancel' j.isLt.le]]
    field_simp
  let P : (ℂ × (Fin m → ℝ)) × ℂ → ℂ := fun q => freePoly q.1.1 q.1.2 q.2
  have hPc : Continuous P := continuous_freePoly
  let f : ((ℂ × (Fin m → ℝ)) × ℂ → ℂ) → ((ℂ × (Fin m → ℝ)) × ℝ) × ℂ → ℝ := fun G q =>
    ‖G (q.1.1, -q.2) - w * G (q.1.1, q.2)‖ - q.1.2 * ‖G (q.1.1, q.2)‖
  have hfc : ∀ G, Continuous G → Continuous (f G) := fun G hG => by
    simp only [f]
    fun_prop
  have hfar : ∀ᶠ q in 𝓝 ((y, (0 : ℝ)), (0 : ℂ)), 0 < f Q q :=
    (hfc Q hQc).continuousAt.eventually (lt_mem_nhds (by
      simp only [f, neg_zero, hQ0, mul_one, zero_mul, sub_zero, norm_pos_iff, sub_ne_zero]
      exact hw.symm))
  rw [nhds_prod_eq, eventually_prod_iff] at hfar
  obtain ⟨pa, hpa, pb, hpb, hfar⟩ := hfar
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hpb
  have hnear := ((isCompact_closedBall (0 : ℂ) (2 / ε)).inter_right
    hK).eventually_forall_of_forall_eventually (x₀ := (y, (0 : ℝ)))
    (P := fun q z => 0 < f P (q, z)) fun z hz =>
      ((hfc P hPc).continuousAt (x := ((y, (0 : ℝ)), z))).eventually (lt_mem_nhds (by
        simp only [f, P, zero_mul, sub_zero, norm_pos_iff, sub_ne_zero]
        exact h z hz.2))
  have hboth := hpa.and hnear
  rw [nhds_prod_eq, eventually_prod_iff] at hboth
  obtain ⟨qa, hqa, qb, hqb, hboth⟩ := hboth
  obtain ⟨ρ, hρ, hρb⟩ := (((hqb.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ)).exists)
  refine ⟨ρ, hρb, ?_⟩
  filter_upwards [hqa] with y' hy' z hz hne
  obtain ⟨hy1, hy2⟩ := hboth hy' hρ
  have key : ρ * ‖freePoly y'.1 y'.2 z‖ < ‖freePoly y'.1 y'.2 (-z) - w * freePoly y'.1 y'.2 z‖ := by
    rcases le_or_gt ‖z‖ (2 / ε) with hzR | hzR
    · have := hy2 z ⟨mem_closedBall_zero_iff.2 hzR, hz⟩
      simp only [f, P] at this
      linarith
    · have hz0 : z ≠ 0 := fun h0 => by
        rw [h0, norm_zero] at hzR
        exact absurd hzR (not_lt.2 (by positivity))
      have hu : z⁻¹ ∈ ball (0 : ℂ) ε := by
        rw [mem_ball_zero_iff, norm_inv, inv_lt_comm₀ (norm_pos_iff.2 hz0) hε]
        refine lt_trans ?_ hzR
        rw [inv_eq_one_div]
        gcongr
        norm_num
      have hQ := hfar hy1 (hball _ hu)
      simp only [f] at hQ
      have hpos : 0 < ‖z‖ ^ m := pow_pos (norm_pos_iff.2 hz0) m
      rw [← hQe y' (-z) (neg_ne_zero.2 hz0), ← hQe y' z hz0, hm.neg_pow, inv_neg,
        mul_left_comm w, ← mul_sub, norm_mul, norm_mul, norm_pow]
      nlinarith [mul_lt_mul_of_pos_left (sub_pos.1 hQ) hpos]
  rw [dist_eq_norm, freeQuotient, div_sub' hne, norm_div, le_div_iff₀ (norm_pos_iff.2 hne),
    mul_comm _ w]
  exact key.le

/-- **Values in the lens only near the axes.**  Away from the axes the quotient stays away from
a point of the closed lens other than `1`, uniformly near given weight and coefficients. -/
theorem exists_eventually_le_dist_sector (hm : Even m) (hτ : τ ≠ 0) {y : ℂ × (Fin m → ℝ)}
    {F : Finset ℂ} (hfree : IsFreeFunction τ F (freeQuotient y.1 y.2))
    (hzero : ∀ z ∈ closedQuadrant, freePoly y.1 y.2 z = 0 ↔ z ∈ F)
    (hneg : ∀ z ∈ closedQuadrant, freePoly y.1 y.2 (-z) ≠ 0) {δ : ℝ} (hδ : 0 < δ) {w : ℂ}
    (hw : w ∈ closedBall (-I / (τ : ℂ)) (lowerRadius τ) ∩ closedBall ((τ : ℂ) * I) (upperRadius τ))
    (hw1 : w ≠ 1) :
    ∃ ρ > 0, ∀ᶠ y' in 𝓝 y, ∀ z, δ * ‖z‖ ≤ z.re → δ * ‖z‖ ≤ z.im →
      freePoly y'.1 y'.2 z ≠ 0 → ρ ≤ dist (freeQuotient y'.1 y'.2 z) w := by
  obtain ⟨ρ, hρ, h⟩ := exists_eventually_le_dist hm y
    (K := {z | δ * ‖z‖ ≤ z.re} ∩ {z | δ * ‖z‖ ≤ z.im})
    ((isClosed_le (by fun_prop) continuous_re).inter (isClosed_le (by fun_prop) continuous_im))
    hw1 fun z hz heq => by
      obtain ⟨h1, h2⟩ : δ * ‖z‖ ≤ z.re ∧ δ * ‖z‖ ≤ z.im := hz
      rcases eq_or_ne z 0 with rfl | hz0
      · rw [neg_zero] at heq
        have h0 : freePoly y.1 y.2 0 ≠ 0 := by
          simpa using hneg 0 ⟨le_refl (0 : ℝ), le_refl (0 : ℝ)⟩
        exact hw1 (mul_right_cancel₀ h0 ((one_mul _).trans heq)).symm
      have hq : z ∈ quadrant := ⟨(mul_pos hδ (norm_pos_iff.2 hz0)).trans_le h1,
        (mul_pos hδ (norm_pos_iff.2 hz0)).trans_le h2⟩
      have hcq : z ∈ closedQuadrant := ⟨hq.1.le, hq.2.le⟩
      have hne : freePoly y.1 y.2 z ≠ 0 := fun h0 => hneg z hcq (by rw [heq, h0, mul_zero])
      refine freeQuotient_ne_of_mem_closedLens hτ hfree hzero hneg
        ⟨hq, fun hF => hne ((hzero z hcq).2 hF)⟩ hw hw1 ?_
      rw [freeQuotient, heq, mul_div_assoc, div_self hne, mul_one]
  exact ⟨ρ, hρ, h.mono fun y' hy' z h1 h2 => hy' z ⟨h1, h2⟩⟩

/-- Negation exchanges the closed lenses of `τ` and `-τ`. -/
theorem neg_mem_closedLens_iff (τ : ℝ) (w : ℂ) :
    -w ∈ closedBall (-I / ((-τ : ℝ) : ℂ)) (lowerRadius (-τ)) ∩
        closedBall (((-τ : ℝ) : ℂ) * I) (upperRadius (-τ)) ↔
      w ∈ closedBall (-I / (τ : ℂ)) (lowerRadius τ) ∩ closedBall ((τ : ℂ) * I) (upperRadius τ) := by
  have h1 : -I / ((-τ : ℝ) : ℂ) = -(-I / (τ : ℂ)) := by push_cast; ring
  have h2 : ((-τ : ℝ) : ℂ) * I = -((τ : ℂ) * I) := by push_cast; ring
  simp only [mem_inter_iff, mem_closedBall, h1, h2, dist_neg_neg, lowerRadius, upperRadius,
    abs_neg, neg_sq]

/-- The middle points of the two edges of the lens lie in it. -/
theorem edgePoints_mem_closedLens (hτ : 0 < τ) :
    ∀ w ∈ ({-((Real.sqrt (1 + τ ^ 2) - τ : ℝ) * I),
        ((Real.sqrt (1 + τ ^ 2) - 1) / τ : ℝ) * I} : Set ℂ),
      w ∈ closedBall (-I / (τ : ℂ)) (lowerRadius τ) ∩ closedBall ((τ : ℂ) * I) (upperRadius τ) ∧
        w ≠ 1 := by
  set s := Real.sqrt (1 + τ ^ 2) with hs
  have hs2 : s ^ 2 = 1 + τ ^ 2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 1 ≤ s := by nlinarith [sq_nonneg τ]
  have hsτ : τ ≤ s := by nlinarith
  have hs' : s ≤ 1 + τ := by nlinarith
  have hsb : s ≤ 1 + τ ^ 2 := by nlinarith [mul_nonneg hs0 (sub_nonneg.2 hs1)]
  have hne : ∀ y : ℝ, (y : ℂ) * I ≠ 1 := fun y h => by simpa using congrArg re h
  have hdist : ∀ a b : ℝ, dist ((a : ℂ) * I) ((b : ℂ) * I) = |a - b| := fun a b => by
    rw [dist_eq_norm, ← sub_mul, ← ofReal_sub, norm_mul, norm_I, norm_real, Real.norm_eq_abs,
      mul_one]
  have hA : -I / (τ : ℂ) = ((-(1 / τ) : ℝ) : ℂ) * I := by push_cast; ring
  rintro w (rfl | rfl)
  · rw [← neg_mul, ← ofReal_neg]
    refine ⟨⟨?_, ?_⟩, hne _⟩
    · rw [mem_closedBall, hA, hdist, lowerRadius, ← hs, abs_of_pos hτ,
        show -(s - τ) - -(1 / τ) = (1 + τ ^ 2 - τ * s) / τ by field_simp; ring, abs_div,
        abs_of_pos hτ]
      refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hτ.le <;> nlinarith
    · rw [mem_closedBall, hdist, upperRadius, ← hs, show -(s - τ) - τ = -s by ring, abs_neg,
        abs_of_nonneg hs0]
  · refine ⟨⟨?_, ?_⟩, hne _⟩
    · rw [mem_closedBall, hA, hdist, lowerRadius, ← hs, abs_of_pos hτ,
        show (s - 1) / τ - -(1 / τ) = s / τ by ring, abs_of_nonneg (by positivity)]
    · rw [mem_closedBall, hdist, upperRadius, ← hs,
        show (s - 1) / τ - τ = (s - 1 - τ ^ 2) / τ by field_simp, abs_div, abs_of_pos hτ,
        div_le_iff₀ hτ, abs_le]
      constructor <;> nlinarith

/-- **Near the marks only near the axes.**  For `0 < τ` let `-e` be a free function of parameter
`-τ` as above, so that `e` runs from `-1` on the circles of parameter `τ`.  Away from the axes it
stays away from the middle points of the edges of the lens of `τ` and from the points a small
height beyond them, uniformly near given weight and coefficients. -/
theorem exists_eventually_le_dist_marks (hm : Even m) (hτ : 0 < τ) {y : ℂ × (Fin m → ℝ)}
    {F : Finset ℂ} (hfree : IsFreeFunction (-τ) F (freeQuotient y.1 y.2))
    (hzero : ∀ z ∈ closedQuadrant, freePoly y.1 y.2 z = 0 ↔ z ∈ F)
    (hneg : ∀ z ∈ closedQuadrant, freePoly y.1 y.2 (-z) ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η₀ > 0, ∃ ρ > 0, ∀ᶠ y' in 𝓝 y, ∀ z, δ * ‖z‖ ≤ z.re → δ * ‖z‖ ≤ z.im →
      freePoly y'.1 y'.2 z ≠ 0 → ∀ η ∈ Icc 0 η₀,
        ρ ≤ dist (-freeQuotient y'.1 y'.2 z) (-((Real.sqrt (1 + τ ^ 2) - τ + η : ℝ) * I)) ∧
        ρ ≤ dist (-freeQuotient y'.1 y'.2 z)
          (((Real.sqrt (1 + τ ^ 2) - 1) / τ + η : ℝ) * I) := by
  have key : ∀ w ∈ ({-((Real.sqrt (1 + τ ^ 2) - τ : ℝ) * I),
      ((Real.sqrt (1 + τ ^ 2) - 1) / τ : ℝ) * I} : Set ℂ),
      ∃ ρ > 0, ∀ᶠ y' in 𝓝 y, ∀ z, δ * ‖z‖ ≤ z.re → δ * ‖z‖ ≤ z.im →
        freePoly y'.1 y'.2 z ≠ 0 → ρ ≤ dist (-freeQuotient y'.1 y'.2 z) w := fun w hw => by
    obtain ⟨hwm, -⟩ := edgePoints_mem_closedLens hτ w hw
    obtain ⟨ρ, hρ, h⟩ := exists_eventually_le_dist_sector hm (neg_ne_zero.2 hτ.ne') hfree hzero
      hneg hδ ((neg_mem_closedLens_iff τ w).2 hwm) fun h1 => by
        have hre := congrArg re h1
        rcases hw with rfl | rfl <;> simp at hre
    refine ⟨ρ, hρ, h.mono fun y' hy' z h1 h2 hne => ?_⟩
    rw [← dist_neg_neg, neg_neg]
    exact hy' z h1 h2 hne
  obtain ⟨ρ₁, hρ₁, h1⟩ := key _ (mem_insert _ _)
  obtain ⟨ρ₂, hρ₂, h2⟩ := key _ (mem_insert_of_mem _ rfl)
  refine ⟨min ρ₁ ρ₂ / 2, by positivity, min ρ₁ ρ₂ / 2, by positivity, ?_⟩
  filter_upwards [h1, h2] with y' hy1 hy2 z hre him hne η hη
  have htri : ∀ a b q : ℂ, ∀ r : ℝ, r ≤ dist q a → dist b a ≤ min ρ₁ ρ₂ / 2 →
      min ρ₁ ρ₂ ≤ r → min ρ₁ ρ₂ / 2 ≤ dist q b := fun a b q r h1 h2 h3 => by
    linarith [dist_triangle q b a]
  refine ⟨htri _ _ _ _ (hy1 z hre him hne) ?_ (min_le_left _ _),
    htri _ _ _ _ (hy2 z hre him hne) ?_ (min_le_right _ _)⟩
  · rw [dist_neg_neg, dist_eq_norm, ← sub_mul, ← ofReal_sub, norm_mul, norm_I, mul_one,
      norm_real, add_sub_cancel_left, Real.norm_of_nonneg hη.1]
    exact hη.2
  · rw [dist_eq_norm, ← sub_mul, ← ofReal_sub, norm_mul, norm_I, mul_one, norm_real,
      add_sub_cancel_left, Real.norm_of_nonneg hη.1]
    exact hη.2

/-- A solution that is the only one nearby depends continuously on the weight and the points. -/
theorem continuousAt_of_eventually_iff {c : ℕ} {X : ℂ × (Fin c → ℂ) → Fin (2 * c) → ℝ}
    {q : ℂ × (Fin c → ℂ)}
    (h : ∀ᶠ q' in 𝓝 q, ∀ x : Fin (2 * c) → ℝ,
      (∀ i, freePoly q'.1 x (q'.2 i) = 0) ↔ x = X q') :
    ContinuousAt X q := by
  set L : ℂ × (Fin c → ℂ) → (Fin (2 * c) → ℝ) →L[ℝ] (Fin c → ℂ) := fun q => freeEval q.1 q.2
  have hL : Continuous L := continuous_freeEval
  have hinj : Function.Injective (L q) := fun v v' hv => by
    have hq := h.self_of_nhds
    have h0 : L q (X q + (v - v')) = fun i => -q.2 i ^ (2 * c) := by
      rw [map_add, map_sub, hv, sub_self, add_zero]
      exact (freePoly_eq_zero_iff _ _ _).1 ((hq _).2 rfl)
    have := (hq _).1 ((freePoly_eq_zero_iff _ _ _).2 h0)
    exact sub_eq_zero.1 (by simpa using this)
  have hsurj : Function.Surjective (L q) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (L q).toLinearMap)
      (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm])).1 hinj
  let g : (Fin (2 * c) → ℝ) ≃L[ℝ] (Fin c → ℂ) :=
    (LinearEquiv.ofBijective (L q).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hg : (g : (Fin (2 * c) → ℝ) →L[ℝ] (Fin c → ℂ)) = L q :=
    ContinuousLinearMap.ext fun x => rfl
  have hinv : ContinuousAt ContinuousLinearMap.inverse (L q) :=
    hg ▸ (contDiffAt_map_inverse (n := 0) g).continuousAt
  have hmem : ∀ᶠ q' in 𝓝 q, L q' ∈ range ((↑) :
      ((Fin (2 * c) → ℝ) ≃L[ℝ] (Fin c → ℂ)) → (Fin (2 * c) → ℝ) →L[ℝ] (Fin c → ℂ)) :=
    hL.continuousAt.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds ⟨g, hg⟩)
  refine ((hinv.comp hL.continuousAt).clm_apply (g := fun q' : ℂ × (Fin c → ℂ) =>
    fun i => -q'.2 i ^ (2 * c)) (by fun_prop)).congr ?_
  filter_upwards [h, hmem] with q' hq' ⟨g', hg'⟩
  refine (hq' _).1 ((freePoly_eq_zero_iff _ _ _).2 ?_)
  show L q' ((L q').inverse _) = _
  rw [← hg', ContinuousLinearMap.inverse_equiv]
  exact g'.apply_symm_apply _

/-- **The times near the marks.**  For small `τ ≠ 0` of either sign the quotient with prescribed
poles is a free function depending continuously on the poles; uniformly in them it stays away
from the centre, and away from a point of the closed lens other than `1` off the axes. -/
theorem exists_freeQuotient_edgeTimes {c : ℕ} {p : Fin c → ℂ} (hp : Function.Injective p)
    (hq : ∀ i, p i ∈ quadrant) :
    ∃ X : ℂ × (Fin c → ℂ) → Fin (2 * c) → ℝ, ContinuousAt X (1, p) ∧
      ∀ᶠ τ : ℝ in 𝓝[≠] 0, let γ : ℂ := 1 - (τ : ℂ) * I
        ContinuousAt X (γ, p) ∧
        (∀ᶠ q in 𝓝 p, ∀ x : Fin (2 * c) → ℝ, (∀ i, freePoly γ x (q i) = 0) ↔ x = X (γ, q)) ∧
        (∀ᶠ q in 𝓝 p, IsFreeFunction τ (Finset.univ.image q) (freeQuotient γ (X (γ, q))) ∧
          ∀ z ∈ closedQuadrant, freePoly γ (X (γ, q)) z = 0 ↔ z ∈ Finset.univ.image q) ∧
        (∃ ρ > 0, ∀ᶠ q in 𝓝 p, ∀ z ∈ closedQuadrant, freePoly γ (X (γ, q)) z ≠ 0 →
          ρ ≤ ‖freeQuotient γ (X (γ, q)) z‖) ∧
        ∀ δ > 0, ∀ w ∈ closedBall (-I / (τ : ℂ)) (lowerRadius τ) ∩
            closedBall ((τ : ℂ) * I) (upperRadius τ), w ≠ 1 →
          ∃ ρ > 0, ∀ᶠ q in 𝓝 p, ∀ z, δ * ‖z‖ ≤ z.re → δ * ‖z‖ ≤ z.im →
            freePoly γ (X (γ, q)) z ≠ 0 → ρ ≤ dist (freeQuotient γ (X (γ, q)) z) w := by
  classical
  obtain ⟨X, hX, hXe⟩ := exists_continuousAt_freePoly hp fun i => (hq i).2
  have hx0 : ∀ i, freePoly 1 (X (1, p)) (p i) = 0 := (hXe.self_of_nhds _).2 rfl
  obtain ⟨X', -, -, hX'e⟩ := exists_freeQuotient hp hq
  refine ⟨X, hX, ?_⟩
  let G : ℝ × (Fin c → ℂ) → ℂ × (Fin c → ℂ) := fun q => (1 - q.1 * I, q.2)
  have hG : Tendsto G (𝓝 ((0 : ℝ), p)) (𝓝 (1, p)) := by
    have : Continuous G := by fun_prop
    simpa [G] using this.tendsto (0, p)
  have hY : Tendsto (fun q => ((G q).1, X (G q))) (𝓝 ((0 : ℝ), p)) (𝓝 (1, X (1, p))) :=
    ((continuous_fst.tendsto _).comp hG).prodMk_nhds (hX.tendsto.comp hG)
  have hall : ∀ᶠ q in 𝓝 ((0 : ℝ), p),
      (∀ᶠ q' in 𝓝 (G q), ∀ x : Fin (2 * c) → ℝ,
        (∀ i, freePoly q'.1 x (q'.2 i) = 0) ↔ x = X q') ∧
      (∀ z ∈ closedQuadrant, freePoly (G q).1 (X (G q)) (-z) ≠ 0) ∧
      IsFreeFunction q.1 (Finset.univ.image q.2) (freeQuotient (G q).1 (X (G q))) ∧
      ∀ z ∈ closedQuadrant, freePoly (G q).1 (X (G q)) z = 0 ↔ z ∈ Finset.univ.image q.2 := by
    filter_upwards [hG.eventually hXe.eventually_nhds, hX'e,
      hY.eventually (eventually_norm_freePoly_lt hp hq hx0),
      (continuous_snd.tendsto ((0 : ℝ), p)).eventually (eventually_all.2 fun i =>
        (continuous_apply i).continuousAt.eventually (isOpen_quadrant.mem_nhds (hq i)))]
      with q hiff hfacts hlt hquad
    obtain ⟨hfree, -, hzero, -⟩ := hfacts
    have hXX : X' (G q) = X (G q) := (hiff.self_of_nhds _).1 fun i =>
      (hzero _ ⟨(hquad i).1.le, (hquad i).2.le⟩).2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [show (1 - (q.1 : ℂ) * I, q.2) = G q from rfl, hXX] at hfree hzero
    refine ⟨hiff, fun z hz h0 => ?_, hfree, hzero⟩
    have := hlt z hz
    change ‖freePoly (G q).1 (X (G q)) z‖ < 2 * ‖freePoly (G q).1 (X (G q)) (-z)‖ at this
    rw [h0, norm_zero, mul_zero] at this
    exact absurd this (not_lt.2 (norm_nonneg _))
  rw [nhds_prod_eq, eventually_prod_iff] at hall
  obtain ⟨pa, hpa, pb, hpb, hall⟩ := hall
  filter_upwards [hpa.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with τ hτa hτ
  intro γ
  obtain ⟨hiff, hneg, hfree, hzero⟩ := hall hτa hpb.self_of_nhds
  have hcont : ContinuousAt X (γ, p) := continuousAt_of_eventually_iff hiff
  have hYc : Tendsto (fun q => (γ, X (γ, q))) (𝓝 p) (𝓝 (γ, X (γ, p))) :=
    tendsto_const_nhds.prodMk_nhds
      (hcont.tendsto.comp ((Continuous.prodMk_right γ).tendsto p))
  have hm : Even (2 * c) := even_two_mul c
  refine ⟨hcont, hpb.mono fun q hqb => ?_, hpb.mono fun q hqb => ?_, ?_, fun δ hδ w hw hw1 => ?_⟩
  · exact (hall hτa hqb).1.self_of_nhds
  · exact ⟨(hall hτa hqb).2.2.1, (hall hτa hqb).2.2.2⟩
  · obtain ⟨ρ, hρ, h⟩ := exists_eventually_le_dist hm (γ, X (γ, p)) isClosed_closedQuadrant
      (zero_ne_one) fun z hz => by rw [zero_mul]; exact hneg z hz
    exact ⟨ρ, hρ, (hYc.eventually h).mono fun q hq' z hz hne =>
      (dist_zero_right (freeQuotient γ (X (γ, q)) z)) ▸ hq' z hz hne⟩
  · obtain ⟨ρ, hρ, h⟩ := exists_eventually_le_dist_sector (y := (γ, X (γ, p))) hm hτ hfree hzero
      hneg hδ hw hw1
    exact ⟨ρ, hρ, hYc.eventually h⟩

end FloerAnalysis.Link

end
