/-
Limits of the derivatives of a convergent family of maps.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.DerivativeLimits
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# Families with equicontinuous derivatives

If maps converge at every point, and their derivatives are equicontinuous at a point, then the
derivatives tend to that of the limit. Here the members of a family near a point `p` are considered
along `l ×ˢ 𝓝 p`, where `l` is a filter on the indices.

## Main results

* `tendsto_sub_of_norm_fderiv_le`: maps with bounded derivatives are equicontinuous.
* `tendsto_fderiv_of_tendsto_sub`: limits of derivatives.
* `eventually_norm_sub_sub_le`: families with convergent derivatives are nearly linear.
* `eventually_exists_apply_eq`: maps near the identity take all nearby values.
-/

open Filter Metric Topology

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {l : Filter ι} {f : ι → E → F} {p : E}

/-- What holds near a point for a family holds near all points near it. -/
theorem eventually_prod_eventually_nhds {X : Type*} [TopologicalSpace X] {p : X} {P : ι × X → Prop}
    (h : ∀ᶠ x in l ×ˢ 𝓝 p, P x) : ∀ᶠ x in l ×ˢ 𝓝 p, ∀ᶠ q in 𝓝 x.2, P (x.1, q) := by
  obtain ⟨Q, hQ, R, hR, h1⟩ := eventually_prod_iff.1 h
  filter_upwards [hQ.prod_mk (eventually_eventually_nhds.2 hR)] with x hx
  exact hx.2.mono fun q => h1 hx.1

/-- Maps with bounded derivatives are equicontinuous. -/
theorem tendsto_sub_of_norm_fderiv_le {s : Set E} (hs : Convex ℝ s) (hp : s ∈ 𝓝 p) {C : ℝ}
    (hf : ∀ᶠ i in l, ∀ x ∈ s, DifferentiableAt ℝ (f i) x ∧ ‖fderiv ℝ (f i) x‖ ≤ C) :
    Tendsto (fun x : ι × E => f x.1 x.2 - f x.1 p) (l ×ˢ 𝓝 p) (𝓝 0) := by
  have h1 : Tendsto (fun x : ι × E => C * ‖x.2 - p‖) (l ×ˢ 𝓝 p) (𝓝 0) := by
    have h2 : Tendsto (fun x : E => C * ‖x - p‖) (𝓝 p) (𝓝 (C * ‖p - p‖)) :=
      ((continuous_id.sub continuous_const).norm.const_mul C).tendsto p
    rw [sub_self, norm_zero, mul_zero] at h2
    exact h2.comp tendsto_snd
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [hf.prod_mk hp] with x hx
  exact hs.norm_image_sub_le_of_norm_fderiv_le (fun y hy => (hx.1 y hy).1)
    (fun y hy => (hx.1 y hy).2) (mem_of_mem_nhds hp) hx.2

/-- The compositions of a convergent family of operators with a bounded one. -/
theorem tendsto_comp_sub_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a a' : ι → F →L[ℝ] G} {b b' : ι → E →L[ℝ] F} {a₀ : F →L[ℝ] G} (ha : Tendsto a l (𝓝 a₀))
    (ha' : Tendsto a' l (𝓝 a₀)) {K : ℝ} (hb : ∀ᶠ i in l, ‖b i‖ ≤ K)
    (hbb : Tendsto (fun i => b i - b' i) l (𝓝 0)) :
    Tendsto (fun i => a i ∘L b i - a' i ∘L b' i) l (𝓝 0) := by
  have h1 := ((ha.sub ha').norm.mul_const K).add (ha'.norm.mul hbb.norm)
  rw [sub_self, norm_zero, norm_zero, zero_mul, mul_zero, add_zero] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [hb] with i hi
  have h2 : a i ∘L b i - a' i ∘L b' i = (a i - a' i) ∘L b i + a' i ∘L (b i - b' i) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  rw [h2]
  exact (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left hi (norm_nonneg _))) (ContinuousLinearMap.opNorm_comp_le _ _))

/-- **Limits of derivatives** that are equicontinuous at the point `p`. -/
theorem tendsto_fderiv_of_tendsto_sub [FiniteDimensional ℝ E] {g : E → F}
    (hf : ∀ᶠ x : ι × E in l ×ˢ 𝓝 p, DifferentiableAt ℝ (f x.1) x.2)
    (h : Tendsto (fun x : ι × E => fderiv ℝ (f x.1) x.2 - fderiv ℝ (f x.1) p) (l ×ˢ 𝓝 p) (𝓝 0))
    (hg : DifferentiableAt ℝ g p) (hlim : ∀ᶠ x in 𝓝 p, Tendsto (fun i => f i x) l (𝓝 (g x))) :
    Tendsto (fun x : ι × E => fderiv ℝ (f x.1) x.2) (l ×ˢ 𝓝 p) (𝓝 (fderiv ℝ g p)) := by
  suffices h1 : Tendsto (fun i => fderiv ℝ (f i) p) l (𝓝 (fderiv ℝ g p)) by
    simpa using h.add (h1.comp tendsto_fst)
  refine FloerAnalysis.tendsto_of_forall_tendsto_apply fun u => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨η, hη, hηu⟩ : ∃ η > 0, η * ‖u‖ < ε / 4 :=
    ⟨ε / 4 / (‖u‖ + 1), by positivity, by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg u]⟩
  -- all maps are nearly linear near `p`
  have h1 : ∀ᶠ x : ι × E in l ×ˢ 𝓝 p, DifferentiableAt ℝ (f x.1) x.2 ∧
      ‖fderiv ℝ (f x.1) x.2 - fderiv ℝ (f x.1) p‖ ≤ η :=
    hf.and ((tendsto_zero_iff_norm_tendsto_zero.1 h).eventually_le_const hη)
  obtain ⟨P, hP, Q, hQ, h2⟩ := eventually_prod_iff.1 h1
  obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff_ball.1
    (hQ.and (hlim.and (hg.hasFDerivAt.isLittleO.def hη)))
  obtain ⟨t, ht, htu⟩ : ∃ t > 0, t * ‖u‖ < ρ := ⟨ρ / 2 / (‖u‖ + 1), by positivity, by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg u]⟩
  have hq : p + t • u ∈ ball p ρ := by
    rwa [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
  have hp : p ∈ ball p ρ := mem_ball_self hρ
  have h4 := (tendsto_iff_norm_sub_tendsto_zero.1 (h3 _ hq).2.1).eventually_lt_const
    (show 0 < t * (ε / 8) by positivity)
  have h5 := (tendsto_iff_norm_sub_tendsto_zero.1 (h3 _ hp).2.1).eventually_lt_const
    (show 0 < t * (ε / 8) by positivity)
  filter_upwards [hP, h4, h5] with i hi h4 h5
  have h6 := (convex_ball p ρ).norm_image_sub_le_of_norm_fderiv_le' (f := f i)
    (φ := fderiv ℝ (f i) p) (C := η) (fun x hx => (h2 hi (h3 x hx).1).1)
    (fun x hx => (h2 hi (h3 x hx).1).2) hp hq
  have h7 := (h3 _ hq).2.2
  rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg ht.le] at h6 h7
  have h8 : t • (fderiv ℝ (f i) p u - fderiv ℝ g p u) =
      (g (p + t • u) - g p - t • fderiv ℝ g p u) -
        (f i (p + t • u) - f i p - t • fderiv ℝ (f i) p u) +
        ((f i (p + t • u) - g (p + t • u)) - (f i p - g p)) := by
    module
  have h9 := congrArg norm h8
  rw [norm_smul, Real.norm_of_nonneg ht.le] at h9
  have h10 := h9.trans_le ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _)
    (norm_sub_le _ _)))
  rw [dist_eq_norm]
  refine lt_of_mul_lt_mul_left (a := t) (h10.trans_lt ?_) ht.le
  nlinarith [mul_lt_mul_of_pos_left hηu ht]

/-- Families whose derivatives converge are **nearly linear**. -/
theorem eventually_norm_sub_sub_le {L : E →L[ℝ] F}
    (hf : ∀ᶠ x : ι × E in l ×ˢ 𝓝 p, DifferentiableAt ℝ (f x.1) x.2)
    (h : Tendsto (fun x : ι × E => fderiv ℝ (f x.1) x.2) (l ×ˢ 𝓝 p) (𝓝 L)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ι × E × E in l ×ˢ 𝓝 (p, p),
      ‖f w.1 w.2.1 - f w.1 w.2.2 - L (w.2.1 - w.2.2)‖ ≤ ε * ‖w.2.1 - w.2.2‖ := by
  obtain ⟨P, hP, Q, hQ, h1⟩ := eventually_prod_iff.1
    (hf.and ((tendsto_iff_norm_sub_tendsto_zero.1 h).eventually_le_const hε))
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  have h3 := ball_mem_nhds p hρ
  filter_upwards [hP.prod_mk (prod_mem_nhds h3 h3)] with w hw
  exact (convex_ball p ρ).norm_image_sub_le_of_norm_fderiv_le' (fun x hx => (h1 hw.1 (h2 x hx)).1)
    (fun x hx => (h1 hw.1 (h2 x hx)).2) hw.2.2 hw.2.1

/-- Maps that tend to the identity with their derivatives **take all nearby values**. -/
theorem eventually_exists_apply_eq [CompleteSpace E] {f : ι → E → E}
    (hf : ∀ᶠ x : ι × E in l ×ˢ 𝓝 p, DifferentiableAt ℝ (f x.1) x.2)
    (h : Tendsto (fun x : ι × E => fderiv ℝ (f x.1) x.2) (l ×ˢ 𝓝 p) (𝓝 (.id ℝ E)))
    (h0 : Tendsto (fun i => f i p) l (𝓝 p)) {U : Set E} (hU : U ∈ 𝓝 p) :
    ∀ᶠ y : ι × E in l ×ˢ 𝓝 p, ∃ x ∈ U, f y.1 x = y.2 := by
  obtain ⟨P, hP, Q, hQ, h1⟩ := eventually_prod_iff.1
    (eventually_norm_sub_sub_le hf h (show (0 : ℝ) < (2 : NNReal)⁻¹ by simp))
  obtain ⟨V, hV, W, hW, h2⟩ := mem_nhds_prod_iff.1 hQ
  obtain ⟨ρ, hρ, h3⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hU (inter_mem hV hW))
  let R : (ContinuousLinearMap.id ℝ E).NonlinearRightInverse := ⟨id, 1, by simp, by simp⟩
  filter_upwards [(hP.and (h0 (ball_mem_nhds p (show 0 < ρ / 4 by positivity)))).prod_mk
    (ball_mem_nhds p (show 0 < ρ / 4 by positivity))] with y hy
  have h4 : ApproximatesLinearOn (f y.1) (.id ℝ E) (closedBall p ρ) 2⁻¹ :=
    fun u hu v hv => h1 hy.1.1 (h2 (show (u, v) ∈ V ×ˢ W from ⟨(h3 hu).2.1, (h3 hv).2.2⟩))
  have h5 : y.2 ∈ closedBall (f y.1 p) (((R.nnnorm : ℝ)⁻¹ - (2⁻¹ : NNReal)) * ρ) := by
    have h6 := dist_triangle_right y.2 (f y.1 p) p
    have h7 : dist (f y.1 p) p < ρ / 4 := hy.1.2
    have h8 : dist y.2 p < ρ / 4 := hy.2
    rw [mem_closedBall]
    norm_num [R]
    linarith
  obtain ⟨x, hx, hxy⟩ := h4.surjOn_closedBall_of_nonlinearRightInverse R hρ.le subset_rfl h5
  exact ⟨x, (h3 hx).1, hxy⟩
