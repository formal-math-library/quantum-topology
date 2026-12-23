/-
The gradient bound at the edge on squares of every size at most one.
-/
import Canon.Lemmas.FloerAnalysis.REG.Laplacian.QuadraticGradient

/-!
# Gradient bounds on squares at the edge

The rescaling of the plane, and the gradient bound at the edge, with one smallness threshold for
all squares of size at most one.
-/

open Set

namespace FloerAnalysis

/-- The derivative of a map of the plane in rescaled coordinates. -/
theorem dirDeriv_comp_scale {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e c : ℝ × ℝ) (r : ℝ) (y : ℝ × ℝ → W) (ζ : ℝ × ℝ) :
    dirDeriv e (fun x => y (c + r • x)) ζ = r • dirDeriv e y (c + r • ζ) := by
  simp only [dirDeriv]
  rw [fderiv_comp_smul (f := fun w => y (c + w)) (c := r), fderiv_comp_add_left]
  rfl

/-- The gradient of a map of the plane in rescaled coordinates. -/
theorem norm_fderiv_comp_scale {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (c : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) (y : ℝ × ℝ → W) (ζ : ℝ × ℝ) :
    ‖fderiv ℝ (fun x => y (c + r • x)) ζ‖ = r * ‖fderiv ℝ y (c + r • ζ)‖ := by
  rw [fderiv_comp_smul (f := fun w => y (c + w)) (c := r), fderiv_comp_add_left, norm_smul,
    Real.norm_of_nonneg hr]

/-- The Laplacian of a map of the plane in rescaled coordinates. -/
theorem planeLaplacian_comp_scale {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (c : ℝ × ℝ) (r : ℝ) {y : ℝ × ℝ → W} {ζ : ℝ × ℝ} (hy : ContDiffAt ℝ 2 y (c + r • ζ)) :
    planeLaplacian (fun x => y (c + r • x)) ζ = (r * r) • planeLaplacian y (c + r • ζ) := by
  have h (e : ℝ × ℝ) : dirDeriv e (dirDeriv e fun x => y (c + r • x)) ζ =
      (r * r) • dirDeriv e (dirDeriv e y) (c + r • ζ) := by
    have hd : DifferentiableAt ℝ (dirDeriv e y) (c + r • ζ) :=
      (contDiffAt_dirDeriv (m := 1) hy (by norm_num)).differentiableAt (by norm_num)
    have hd' : DifferentiableAt ℝ (fun x => dirDeriv e y (c + r • x)) ζ :=
      hd.comp ζ ((differentiableAt_id.const_smul r).const_add c)
    rw [funext (dirDeriv_comp_scale e c r y)]
    calc dirDeriv e (fun x => r • dirDeriv e y (c + r • x)) ζ
        = r • dirDeriv e (fun x => dirDeriv e y (c + r • x)) ζ := by
          change fderiv ℝ (fun x => r • dirDeriv e y (c + r • x)) ζ e = _
          rw [fderiv_fun_const_smul hd' r]
          rfl
      _ = _ := by rw [dirDeriv_comp_scale, smul_smul]
  rw [planeLaplacian, planeLaplacian, h, h, smul_add]

/-- A map into a finite-dimensional space that vanishes on the edge, is small, and whose
Laplacian is bounded quadratically by its gradient, has gradient at most `K / r` on half of a
square of size `r ≤ 1` at the edge and vanishes linearly there. -/
theorem exists_gradient_bound_square (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (C : ℝ) :
    ∃ η > 0, ∃ K ≥ 0, ∀ (y : ℝ × ℝ → W) (t₀ r : ℝ), 0 < r → r ≤ 1 →
      ContinuousOn y (Icc 0 r ×ˢ Icc (t₀ - r) (t₀ + r)) →
      ContDiffOn ℝ 2 y (Ioo 0 r ×ˢ Ioo (t₀ - r) (t₀ + r)) →
      (∀ t ∈ Icc (t₀ - r) (t₀ + r), y (0, t) = 0) →
      (∀ z ∈ Ioo 0 r ×ˢ Ioo (t₀ - r) (t₀ + r),
        ‖planeLaplacian y z‖ ≤ C * (1 + ‖fderiv ℝ y z‖ ^ 2)) →
      (∀ z ∈ Icc 0 r ×ˢ Icc (t₀ - r) (t₀ + r), ‖y z‖ ≤ η) →
      ∀ z ∈ Ioo 0 (r / 2) ×ˢ Ioo (t₀ - r / 2) (t₀ + r / 2),
        ‖fderiv ℝ y z‖ ≤ K / r ∧ ‖y z‖ ≤ K / r * z.1 := by
  obtain ⟨η₁, hη₁, K₁, hK₁, hedge⟩ :=
    exists_norm_fderiv_le_of_planeLaplacian_le_quadratic_edge W (max C 0) (1 / 4) (by norm_num)
  obtain ⟨η₂, hη₂, K₂, hK₂, hint⟩ :=
    exists_norm_fderiv_le_of_planeLaplacian_le_quadratic (F := W) (R := 1) (le_max_right C 0)
  set η := min η₁ η₂ with hη
  refine ⟨η, lt_min hη₁ hη₂, max (2 * K₁) (max (K₂ * (16 * η + 1)) (8 * η)),
    le_max_of_le_left (by positivity), fun y t₀ r hr hr₁ hc hd hbd hlap hsmall z hz => ?_⟩
  obtain ⟨⟨hzs₀, hzs₁⟩, hzt₀, hzt₁⟩ := hz
  have hlap' (x : ℝ × ℝ) (hx : x ∈ Ioo 0 r ×ˢ Ioo (t₀ - r) (t₀ + r)) :
      ‖planeLaplacian y x‖ ≤ max C 0 * (1 + ‖fderiv ℝ y x‖ ^ 2) :=
    (hlap x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  by_cases hnear : z.1 ≤ r / 8
  · set c : ℝ × ℝ := (0, z.2) with hcdef
    set ρ := r / 2 with hρdef
    have hρ : 0 < ρ := by positivity
    have hmap (x : ℝ × ℝ) : c + ρ • x = (ρ * x.1, z.2 + ρ * x.2) := by
      ext <;> simp [hcdef]
    have hclosed : MapsTo (fun x : ℝ × ℝ => c + ρ • x)
        (Icc 0 (4 * (1 / 4)) ×ˢ Icc ((0 : ℝ) - 4 * (1 / 4)) (0 + 4 * (1 / 4)))
        (Icc 0 r ×ˢ Icc (t₀ - r) (t₀ + r)) := by
      rintro ⟨s, t⟩ ⟨⟨hs₀, hs₁⟩, ht₀, ht₁⟩
      simp only [hmap]
      exact ⟨⟨by simp only; nlinarith, by simp only; nlinarith⟩,
        by simp only at *; nlinarith, by simp only at *; nlinarith⟩
    have hopen : MapsTo (fun x : ℝ × ℝ => c + ρ • x)
        (Ioo 0 (4 * (1 / 4)) ×ˢ Ioo ((0 : ℝ) - 4 * (1 / 4)) (0 + 4 * (1 / 4)))
        (Ioo 0 r ×ˢ Ioo (t₀ - r) (t₀ + r)) := by
      rintro ⟨s, t⟩ ⟨⟨hs₀, hs₁⟩, ht₀, ht₁⟩
      simp only [hmap]
      exact ⟨⟨by simp only; nlinarith, by simp only; nlinarith⟩,
        by simp only at *; nlinarith, by simp only at *; nlinarith⟩
    have hx : (z.1 / ρ, (0 : ℝ)) ∈ Ioc 0 (1 / 4 : ℝ) ×ˢ Icc ((0 : ℝ) - 1 / 4) (0 + 1 / 4) :=
      ⟨⟨div_pos hzs₀ hρ, by simp only; rw [div_le_iff₀ hρ]; linarith⟩, by norm_num, by norm_num⟩
    have hcz : c + ρ • ((z.1 / ρ, 0) : ℝ × ℝ) = z := by
      rw [hmap]
      ext <;> simp [mul_div_cancel₀ _ hρ.ne']
    obtain ⟨hK, hY⟩ := hedge (fun x => y (c + ρ • x)) 0
      (hc.comp (by fun_prop) hclosed) (hd.comp (by fun_prop) hopen)
      (fun t ht => by
        have h0 : c + ρ • ((0, t) : ℝ × ℝ) = (0, z.2 + ρ * t) := by rw [hmap]; simp
        simp only [h0]
        refine hbd _ ⟨?_, ?_⟩ <;> nlinarith [ht.1, ht.2])
      (fun x hx => by
        have hxo := hopen hx
        rw [planeLaplacian_comp_scale c ρ (hd.contDiffAt
            ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hxo)), norm_fderiv_comp_scale c hρ.le,
          norm_smul, Real.norm_of_nonneg (mul_self_nonneg ρ)]
        have hρ₁ : ρ * ρ ≤ 1 := by nlinarith
        calc ρ * ρ * ‖planeLaplacian y (c + ρ • x)‖
            ≤ ρ * ρ * (max C 0 * (1 + ‖fderiv ℝ y (c + ρ • x)‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left (hlap' _ hxo) (mul_self_nonneg ρ)
          _ = max C 0 * (ρ * ρ + (ρ * ‖fderiv ℝ y (c + ρ • x)‖) ^ 2) := by ring
          _ ≤ max C 0 * (1 + (ρ * ‖fderiv ℝ y (c + ρ • x)‖) ^ 2) := by gcongr)
      (fun x hx => (hsmall _ (hclosed hx)).trans (min_le_left _ _))
      (z.1 / ρ, 0) hx
    rw [norm_fderiv_comp_scale c hρ.le, hcz] at hK
    simp only [hcz] at hY
    have hK' : ‖fderiv ℝ y z‖ ≤ K₁ / ρ := by
      rw [le_div_iff₀ hρ]
      linarith
    have h2 : K₁ / ρ = 2 * K₁ / r := by rw [hρdef]; field_simp
    have hmax : 2 * K₁ / r ≤ max (2 * K₁) (max (K₂ * (16 * η + 1)) (8 * η)) / r :=
      (div_le_div_iff_of_pos_right hr).2 (le_max_left _ _)
    refine ⟨hK'.trans (h2.trans_le hmax), hY.trans ?_⟩
    calc K₁ * (z.1 / ρ) = 2 * K₁ / r * z.1 := by rw [← h2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmax hzs₀.le
  · have hfar : r / 8 ≤ z.1 := (not_le.1 hnear).le
    have hr16 : 0 < r / 16 := by positivity
    have hball : Metric.closedBall z (r / 16) ⊆ Ioo 0 r ×ˢ Ioo (t₀ - r) (t₀ + r) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff] at hx
      simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, abs_le] at hx
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have hgrad := hint (y := y) (Y := η) hr16 (by linarith) (isOpen_Ioo.prod isOpen_Ioo) hball hd
      (fun x hx => hlap' x (hball hx))
      (fun x hx => hsmall x (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hball hx)))
      (min_le_right _ _)
    have hη₀ : 0 < η := lt_min hη₁ hη₂
    refine ⟨hgrad.trans ?_, (hsmall z ?_).trans ?_⟩
    · have h16 : r / 16 ≤ 1 / r := by
        rw [le_div_iff₀ hr]
        nlinarith
      calc K₂ * (η / (r / 16) + r / 16) ≤ K₂ * (η / (r / 16) + 1 / r) := by gcongr
        _ = K₂ * (16 * η + 1) / r := by field_simp
        _ ≤ _ := by
            gcongr
            exact le_max_of_le_right (le_max_left _ _)
    · exact ⟨⟨hzs₀.le, by linarith⟩, by linarith, by linarith⟩
    · calc η = 8 * η / r * (r / 8) := by field_simp
        _ ≤ _ := by
            gcongr
            exact le_max_of_le_right (le_max_right _ _)

end FloerAnalysis
