/-
Tests for the reparametrisations of a cylinder glued to a collar.
-/
import Canon.Lemmas.Bordism.CylinderReparam

/-!
# Tests for `Canon.Lemmas.Bordism.CylinderReparam`

Cylinder reparametrisations exist; each is a bijection of the line with smooth inverse, fixes the
two ends of `[0, 1]`, maps the segment onto itself and has derivative `1` at both ends.  It turns
both collars of the cylinder into the coordinate of the collar it is glued to, also on the outer
side of the two ends, while between the collars its values are free.  The identity and the inverse
profile itself are none.
-/

namespace BordismB.CylinderReparamSanity

open scoped ContDiff Topology Manifold
open Set

/-- A cylinder reparametrisation exists. -/
theorem exists_reparam : ∃ β : ℝ → ℝ, IsCylinderReparam β := exists_isCylinderReparam

/-- A cylinder reparametrisation is a bijection of the line. -/
theorem bijective {β : ℝ → ℝ} (h : IsCylinderReparam β) : Function.Bijective β :=
  ⟨h.strictMono.injective, h.surjective⟩

/-- A cylinder reparametrisation fixes both ends of the segment. -/
theorem apply_ends {β : ℝ → ℝ} (h : IsCylinderReparam β) : β 0 = 0 ∧ β 1 = 1 :=
  ⟨h.apply_zero, h.apply_one⟩

/-- The inverse of a cylinder reparametrisation is smooth on the whole line. -/
theorem contDiff_invFun {β : ℝ → ℝ} (h : IsCylinderReparam β) :
    ContDiff ℝ ∞ (Function.invFun β) := by
  have h1 := MonotoneInterpolation.contDiffOn_invFun h.contDiff h.deriv_pos
  rwa [h.surjective.range_eq, contDiffOn_univ] at h1

/-- A cylinder reparametrisation is a diffeomorphism of the line. -/
theorem exists_diffeomorph {β : ℝ → ℝ} (h : IsCylinderReparam β) :
    ∃ e : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, ⇑e = β :=
  ⟨SmoothReparam.diffeomorph β h.contDiff h.deriv_pos
    (Filter.tendsto_atTop_atTop_of_monotone h.strictMono.monotone
      fun s => (h.surjective s).imp fun _ => ge_of_eq)
    (Filter.tendsto_atBot_atBot_of_monotone h.strictMono.monotone
      fun s => (h.surjective s).imp fun _ => le_of_eq), rfl⟩

/-- A cylinder reparametrisation maps the segment `[0, 1]` onto itself. -/
theorem image_segment {β : ℝ → ℝ} (h : IsCylinderReparam β) :
    β '' Icc 0 1 = Icc 0 1 := by
  refine subset_antisymm ?_ fun s hs => ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨h.nonneg hu.1, h.le_one hu.2⟩
  · obtain ⟨u, hu, rfl⟩ := h.exists_eq hs
    exact ⟨u, hu, rfl⟩

/-- Near `0` it takes the lower collar of the cylinder back to the collar coordinate, and near
`1` it takes the upper collar back to it, mirrored. -/
theorem apply_collars {β : ℝ → ℝ} (h : IsCylinderReparam β) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 14 →
      β (collarProfile t) = t ∧ β (1 - collarProfile t) = 1 - t :=
  fun _ ht ht' => ⟨h.apply_collarProfile ht ht', h.apply_one_sub_collarProfile ht ht'⟩

/-- At `0` and at `1` the derivative is `1`, that of the collar profile at `0`. -/
theorem deriv_ends {β : ℝ → ℝ} (h : IsCylinderReparam β) : deriv β 0 = 1 ∧ deriv β 1 = 1 := by
  constructor
  · have he : β =ᶠ[𝓝 (0 : ℝ)] collarProfileInv := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 16 by norm_num)] with u hu
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
      exact h.eq_left u hu.le
    rw [he.deriv_eq, (hasDerivAt_collarProfileInv (by norm_num)).deriv]
    norm_num
  · have he : β =ᶠ[𝓝 (1 : ℝ)] fun u => 1 - collarProfileInv (1 - u) := by
      filter_upwards [Metric.ball_mem_nhds (1 : ℝ) (show (0 : ℝ) < 1 / 16 by norm_num)] with u hu
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hu
      exact h.eq_right u hu.le
    have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) 1 := by
      simpa using (hasDerivAt_id' (1 : ℝ)).const_sub 1
    have h2 : HasDerivAt (fun u : ℝ => 1 - collarProfileInv (1 - u)) 1 1 := by
      have h3 : HasDerivAt collarProfileInv 1 (1 - 1 : ℝ) := by
        simpa using hasDerivAt_collarProfileInv (s := 0) (by norm_num)
      simpa [Function.comp_def] using (h3.comp 1 h1).const_sub 1
    rw [he.deriv_eq, h2.deriv]

/-- It undoes the profile on both sides of the ends, so also left of `0` and right of `1`. -/
theorem apply_outside {β : ℝ → ℝ} (h : IsCylinderReparam β) :
    β (-(1 / 16)) = -(1 / 18) ∧ β (17 / 16) = 19 / 18 := by
  constructor
  · rw [h.eq_left _ (by norm_num [abs_le])]
    norm_num [collarProfileInv]
  · rw [h.eq_right _ (by norm_num [abs_le])]
    norm_num [collarProfileInv]

/-- Between the two collars the values are free: a diffeomorphism of the line which fixes the
collars may be applied first. -/
theorem exists_ne_inside : ∃ β β' : ℝ → ℝ, IsCylinderReparam β ∧ IsCylinderReparam β' ∧
    β (1 / 8) ≠ β' (1 / 8) ∧ β (7 / 8) ≠ β' (7 / 8) := by
  obtain ⟨β, h⟩ := exists_isCylinderReparam
  obtain ⟨g, hg, hdg, hg₀, hg₁⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine (a := 1 / 16)
    (b := 1 / 8) (α₀ := 1) (β₀ := 0) (α₁ := 1 / 2) (β₁ := 1 / 4) (by norm_num) one_pos
    (by norm_num) (by norm_num)
  obtain ⟨k, hk, hdk, hk₀, hk₁⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine (a := 11 / 16)
    (b := 23 / 32) (α₀ := 1) (β₀ := 0) (α₁ := 2) (β₁ := -(1 / 2)) (by norm_num) one_pos
    (by norm_num) (by norm_num)
  have hl : ∀ u, u ≤ 1 / 16 → k (g u) = u := fun u hu => by
    rw [hg₀ u hu, one_mul, add_zero, hk₀ u (by linarith), one_mul, add_zero]
  have hr : ∀ u, 15 / 16 ≤ u → k (g u) = u := fun u hu => by
    rw [hg₁ u (by linarith), hk₁ _ (by linarith)]
    ring
  have hm : ∀ u, 1 / 8 ≤ u → u ≤ 7 / 8 → k (g u) = 1 / 2 * u + 1 / 4 := fun u hu hu' => by
    rw [hg₁ u hu, hk₀ _ (by linarith), one_mul, add_zero]
  refine ⟨β, β ∘ k ∘ g, h, ⟨h.contDiff.comp (hk.comp hg), fun t => ?_, fun u hu => ?_,
    fun u hu => ?_, h.surjective.comp ?_⟩, ?_, ?_⟩
  · have hkg := ((hdk (g t)).ne' |> differentiableAt_of_deriv_ne_zero).hasDerivAt.comp t
      ((hdg t).ne' |> differentiableAt_of_deriv_ne_zero).hasDerivAt
    rw [((h.deriv_pos (k (g t))).ne' |> differentiableAt_of_deriv_ne_zero).hasDerivAt.comp t hkg
      |>.deriv]
    exact mul_pos (h.deriv_pos _) (mul_pos (hdk _) (hdg t))
  · rw [Function.comp_apply, Function.comp_apply, hl u (abs_le.1 hu).2, h.eq_left u hu]
  · rw [Function.comp_apply, Function.comp_apply, hr u (by linarith [(abs_le.1 hu).2]),
      h.eq_right u hu]
  · exact (hk.comp hg).continuous.surjective
      (SmoothReparam.tendsto_atTop_of_eq_affine (b := 15 / 16) (α := 1) (β := 0) one_pos
        fun t ht => by rw [Function.comp_apply, hr t ht]; ring)
      (SmoothReparam.tendsto_atBot_of_eq_affine (a := 1 / 16) (α := 1) (β := 0) one_pos
        fun t ht => by rw [Function.comp_apply, hl t ht]; ring)
  · rw [Function.comp_apply, Function.comp_apply, hm _ le_rfl (by norm_num)]
    exact h.strictMono.injective.ne (by norm_num)
  · rw [Function.comp_apply, Function.comp_apply, hm _ (by norm_num) le_rfl]
    exact h.strictMono.injective.ne (by norm_num)

/-- The identity is not a cylinder reparametrisation: it does not undo the profile. -/
theorem not_isCylinderReparam_id : ¬ IsCylinderReparam (fun u : ℝ => u) := fun h => by
  have h1 := h.eq_left (1 / 16) (by norm_num)
  norm_num [collarProfileInv] at h1

/-- The inverse profile alone is not a cylinder reparametrisation: it does not fix `1`. -/
theorem not_isCylinderReparam_collarProfileInv : ¬ IsCylinderReparam collarProfileInv := fun h => by
  have h1 := h.apply_one
  norm_num [collarProfileInv] at h1

end BordismB.CylinderReparamSanity
