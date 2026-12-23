/-
Functions of a tuple of complex numbers that are real at an edge.
-/
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Tori

/-!
# Functions that are real at an edge

Let `G ((r, t), z)` be a tuple of complex numbers that depends smoothly on two real numbers `r`, `t`
and a tuple `z`, and is real for `r = 0` and real `z`. If `z` moves by `m`, then the imaginary part
of `G` changes by a multiple of the imaginary part of `m`, up to an error of the order `r ‖m‖`.

## Main result

* `FloerAnalysis.NearbyStrips.exists_norm_coordIm_sub_le`
-/

open Filter FloerAnalysis.TorusChart Metric Set Topology
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.NearbyStrips

/-- The second differences of a function. -/
private theorem exists_norm_second_difference_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    ∃ K : ℝ, ∀ᶠ q : E × E × E in 𝓝 (x, 0, 0),
      ‖f (q.1 + q.2.1 + q.2.2) - f (q.1 + q.2.1) - (f (q.1 + q.2.2) - f q.1)‖ ≤
        K * ‖q.2.1‖ * ‖q.2.2‖ := by
  obtain ⟨K, t, ht, hK⟩ := (hf.fderiv_right (m := 1) le_rfl).exists_lipschitzOnWith
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 (inter_mem ht
    (show {y | DifferentiableAt ℝ f y} ∈ 𝓝 x from
      (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)))
  refine ⟨K, ?_⟩
  have h1 : ∀ᶠ q : E × E × E in 𝓝 (x, 0, 0), q.1 ∈ ball x r ∧ q.1 + q.2.1 ∈ ball x r ∧
      q.1 + q.2.2 ∈ ball x r ∧ q.1 + q.2.1 + q.2.2 ∈ ball x r := by
    have h2 {g : E × E × E → E} (hg : Continuous g) (hgx : g (x, 0, 0) = x) :
        ∀ᶠ q in 𝓝 (x, 0, 0), g q ∈ ball x r :=
      hg.continuousAt.eventually_mem (by rw [hgx]; exact ball_mem_nhds x hr)
    exact (h2 (by fun_prop) rfl).and ((h2 (by fun_prop) (by simp)).and
      ((h2 (by fun_prop) (by simp)).and (h2 (by fun_prop) (by simp))))
  filter_upwards [h1] with ⟨y, a, b⟩ ⟨h1, h2, h3, h4⟩
  have hs : Convex ℝ (ball x r ∩ (fun y => y + a) ⁻¹' ball x r) :=
    (convex_ball x r).inter ((convex_ball x r).translate_preimage_left a)
  have h5 := hs.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun y => f (y + a) - f y)
    (C := K * ‖a‖) (x := y) (y := y + b) ?_ ?_ ⟨h1, h2⟩ ⟨h3, by simpa [add_right_comm] using h4⟩
  · simpa [add_right_comm, sub_sub_sub_comm] using h5
  · exact fun z hz => ((differentiableAt_comp_add_right a).2 (hrt hz.2).2).sub (hrt hz.1).2
  · intro z hz
    rw [fderiv_fun_sub ((differentiableAt_comp_add_right a).2 (hrt hz.2).2) (hrt hz.1).2,
      fderiv_comp_add_right]
    simpa [dist_eq_norm] using hK.dist_le_mul (z + a) (hrt hz.2).1 z (hrt hz.1).1

variable {g : ℕ}

/-- The imaginary part of a tuple is not longer than the tuple. -/
theorem norm_coordIm_le (v : Fin g → ℂ) : ‖coordIm g v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    (Complex.abs_im_le_norm _).trans (norm_le_pi_norm v i)

/-- The difference of a tuple and its real part. -/
private theorem norm_sub_re (v : Fin g → ℂ) : ‖v - fun i => ((v i).re : ℂ)‖ = ‖coordIm g v‖ := by
  have h (i : Fin g) : ‖(v - fun i => ((v i).re : ℂ)) i‖ = ‖coordIm g v i‖ := by
    have h1 : (v - fun i => ((v i).re : ℂ)) i = (v i).im * Complex.I := by
      rw [Pi.sub_apply, sub_eq_iff_eq_add', Complex.re_add_im]
    rw [h1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    rfl
  exact le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => h i ▸ norm_le_pi_norm _ i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => h i ▸ norm_le_pi_norm _ i)

/-- **Functions that are real at an edge.** -/
theorem exists_norm_coordIm_sub_le {G : (ℝ × ℝ) × (Fin g → ℂ) → Fin g → ℂ} {t₀ : ℝ} {z₀ : Fin g → ℂ}
    (hG : ContDiffAt ℝ ∞ G ((0, t₀), z₀)) (hz₀ : coordIm g z₀ = 0)
    (h0 : ∀ᶠ x : ℝ × (Fin g → ℂ) in 𝓝 (t₀, z₀), coordIm g x.2 = 0 →
      coordIm g (G ((0, x.1), x.2)) = 0) (C : ℝ) :
    ∃ K : ℝ, ∀ᶠ q : ((ℝ × ℝ) × (Fin g → ℂ)) × (Fin g → ℂ) in 𝓝 (((0, t₀), z₀), 0),
      ‖coordIm g q.1.2‖ ≤ C * |q.1.1.1| →
        ‖G (q.1.1, q.1.2 + q.2) - G q.1‖ ≤ K * ‖q.2‖ ∧
        ‖coordIm g (G (q.1.1, q.1.2 + q.2) - G q.1)‖ ≤
          K * (‖coordIm g q.2‖ + |q.1.1.1| * ‖q.2‖) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (Fin g → ℂ) → Fin g → ℂ, ρ = fun v i => ((v i).re : ℂ) := ⟨_, rfl⟩
  have hρc : Continuous ρ := by
    rw [hρ]
    fun_prop
  have hρI (v : Fin g → ℂ) : ‖v - ρ v‖ = ‖coordIm g v‖ := hρ ▸ norm_sub_re v
  have hρi (v : Fin g → ℂ) : coordIm g (ρ v) = 0 := by
    rw [coordIm_eq_zero_iff, hρ]
    simp
  have hρ0 : ρ 0 = 0 := by
    rw [hρ]
    ext i
    simp
  have hρz : ρ z₀ = z₀ := (sub_eq_zero.1 (norm_eq_zero.1 (by rw [hρI, hz₀, norm_zero]))).symm
  obtain ⟨K₁, t, ht, hK₁⟩ := (hG.of_le (m := 1) (by simp)).exists_lipschitzOnWith
  obtain ⟨K₂, hK₂⟩ := exists_norm_second_difference_le (f := fun x => coordIm g (G x))
    ((coordIm g).contDiff.contDiffAt.comp _ (hG.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)))
  have h1 {f : ((ℝ × ℝ) × (Fin g → ℂ)) × (Fin g → ℂ) → (ℝ × ℝ) × (Fin g → ℂ)} (hf : Continuous f)
      (h : f (((0, t₀), z₀), 0) = ((0, t₀), z₀)) : ∀ᶠ q in 𝓝 (((0, t₀), z₀), 0), f q ∈ t :=
    hf.continuousAt.eventually_mem (by rwa [h])
  refine ⟨K₁ + |K₂| * max 1 |C|, ?_⟩
  have h6 : Continuous fun q : ((ℝ × ℝ) × (Fin g → ℂ)) × (Fin g → ℂ) =>
      ((((0 : ℝ), q.1.1.2), ρ q.1.2), ((q.1.1.1, (0 : ℝ)), q.1.2 - ρ q.1.2),
        (((0 : ℝ), (0 : ℝ)), ρ q.2)) := by fun_prop
  have h7 : ∀ᶠ q : ((ℝ × ℝ) × (Fin g → ℂ)) × (Fin g → ℂ) in 𝓝 (((0, t₀), z₀), 0),
      coordIm g (G ((0, q.1.1.2), ρ q.1.2)) = 0 ∧
        coordIm g (G ((0, q.1.1.2), ρ q.1.2 + ρ q.2)) = 0 := by
    have h8 {f : ((ℝ × ℝ) × (Fin g → ℂ)) × (Fin g → ℂ) → ℝ × (Fin g → ℂ)} (hf : Continuous f)
        (h : f (((0, t₀), z₀), 0) = (t₀, z₀)) :
        ∀ᶠ q in 𝓝 (((0, t₀), z₀), 0), coordIm g (f q).2 = 0 →
          coordIm g (G ((0, (f q).1), (f q).2)) = 0 :=
      hf.continuousAt.eventually (by rwa [h])
    filter_upwards [h8 (f := fun q => (q.1.1.2, ρ q.1.2)) (by fun_prop) (by simp [hρz]),
      h8 (f := fun q => (q.1.1.2, ρ q.1.2 + ρ q.2)) (by fun_prop) (by simp [hρz, hρ0])]
      with q h9 h10 using ⟨h9 (hρi _), h10 (by rw [map_add, hρi, hρi, add_zero])⟩
  filter_upwards [h1 (f := fun q => (q.1.1, q.1.2 + q.2)) (by fun_prop) (by simp),
    h1 (f := fun q => q.1) (by fun_prop) rfl,
    h1 (f := fun q => (q.1.1, q.1.2 + ρ q.2)) (by fun_prop) (by simp [hρ0]),
    (h6.tendsto' _ ((((0, t₀), z₀), 0, 0)) (by simp [hρz, hρ0])).eventually hK₂, h7]
    with ⟨⟨⟨r, s⟩, z⟩, m⟩ h2 h3 h4 h5 h7 hz
  dsimp only at h2 h3 h4 h5 h7 hz ⊢
  have e1 : 0 ≤ |K₂| * max 1 |C| := by positivity
  have e2 : ‖ρ m‖ ≤ ‖m‖ := by
    rw [hρ]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      (Complex.norm_real _).trans_le ((Complex.abs_re_le_norm _).trans (norm_le_pi_norm m i))
  refine ⟨?_, ?_⟩
  · have e3 := hK₁.dist_le_mul _ h2 _ h3
    rw [dist_eq_norm, dist_eq_norm] at e3
    refine e3.trans ?_
    have e4 : ‖((r, s), z + m) - ((r, s), z)‖ = ‖m‖ := by simp [Prod.norm_def]
    rw [e4]
    nlinarith [norm_nonneg m]
  · have e3 := hK₁.dist_le_mul _ h2 _ h4
    rw [dist_eq_norm, dist_eq_norm] at e3
    have e4 : ‖((r, s), z + m) - ((r, s), z + ρ m)‖ = ‖coordIm g m‖ := by
      rw [← hρI]
      simp [Prod.norm_def]
    rw [e4] at e3
    simp only [Prod.mk_add_mk, zero_add, add_zero, add_sub_cancel, h7.1, h7.2, sub_zero] at h5
    have e5 : ‖((r, (0 : ℝ)), z - ρ z)‖ ≤ max 1 |C| * |r| := by
      have e6 : |r| ≤ max 1 |C| * |r| :=
        le_mul_of_one_le_left (abs_nonneg r) (le_max_left 1 |C|)
      rw [Prod.norm_def, Prod.norm_def, hρI, norm_zero]
      refine max_le (max_le e6 ((abs_nonneg r).trans e6)) (hz.trans ?_)
      exact mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_max_right 1 |C|)) (abs_nonneg r)
    have e6 : ‖(((0 : ℝ), (0 : ℝ)), ρ m)‖ ≤ ‖m‖ := by simpa [Prod.norm_def] using e2
    have e7 := h5.trans (mul_le_mul (mul_le_mul (le_abs_self K₂) e5 (norm_nonneg _) (abs_nonneg _))
      e6 (norm_nonneg _) (by positivity))
    rw [show G ((r, s), z + m) - G ((r, s), z) = (G ((r, s), z + m) - G ((r, s), z + ρ m)) +
      (G ((r, s), z + ρ m) - G ((r, s), z)) by abel, map_add, map_sub _ (G ((r, s), z + ρ m))]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_coordIm_le _).trans e3) e7).trans ?_)
    have e8 : 0 ≤ |r| * ‖m‖ := by positivity
    nlinarith [norm_nonneg (coordIm g m), K₁.coe_nonneg]

end FloerAnalysis.NearbyStrips
