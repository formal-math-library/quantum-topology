/-
Flow lines near a given one, up to rotations which depend on the time.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Rotation
import Canon.Lemmas.Analysis.SemilinearFlow.ScalarEquation

/-!
# Nearby flow lines

The circle acts on a semilinear equation, so its flow lines are not isolated.  A path `y₁` near a
flow line `y` can be rotated by angles which depend on the time, such that the difference from `y`
gives the velocity of the angles.  This fixes the angles, and the linearised equation stays onto.

## Main results

* `SemilinearFlow.exists_isCompact_subset_of_tendsto`: paths with limits lie in compact sets.
* `SemilinearFlow.IsCircleAction.exists_forall_exists_angle`: paths near a given one, rotated.
* `SemilinearFlow.exists_isLinearSolution_of_rotated`: the linearised equation after a rotation.
-/

open Filter Set Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open scoped BoundedContinuousFunction RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {J : H →L[ℝ] H} {N : H → H} {U : Set H}

/-- **Paths with limits lie in compact sets**, together with their limits. -/
theorem exists_isCompact_subset_of_tendsto {X : Type*} [TopologicalSpace X] {U : Set X} {x x' : X}
    {y : ℝ → X} (hy : Continuous y) (h : Tendsto y atBot (𝓝 x)) (h' : Tendsto y atTop (𝓝 x'))
    (hyU : ∀ t, y t ∈ U) (hx : x ∈ U) (hx' : x' ∈ U) :
    ∃ K ⊆ U, IsCompact K ∧ ∀ t, y t ∈ K := by
  have h1 : IsCompact (insert x' (range fun t => y |t|)) :=
    Tendsto.isCompact_insert_range_of_cocompact (h'.comp tendsto_norm_cocompact_atTop)
      (hy.comp continuous_abs)
  have h2 : IsCompact (insert x (range fun t => y (-|t|))) :=
    Tendsto.isCompact_insert_range_of_cocompact
      (h.comp (tendsto_neg_atTop_atBot.comp tendsto_norm_cocompact_atTop))
      (hy.comp continuous_abs.neg)
  refine ⟨_, ?_, h1.union h2, fun t => ?_⟩
  · rintro z ((rfl | ⟨t, rfl⟩) | (rfl | ⟨t, rfl⟩))
    exacts [hx', hyU _, hx, hyU _]
  · rcases le_total 0 t with h | h
    · exact .inl (.inr ⟨t, by simp [abs_of_nonneg h]⟩)
    · exact .inr (.inr ⟨t, by simp [abs_of_nonpos h]⟩)

/-- Flow lines lie in compact sets. -/
theorem IsFlowLine.exists_isCompact {x x' : H} {y : ℝ → H} (hy : IsFlowLine b lam N x x' y)
    (hyU : ∀ t, y t ∈ U) (hx : x ∈ U) (hx' : x' ∈ U) : ∃ K ⊆ U, IsCompact K ∧ ∀ t, y t ∈ K :=
  exists_isCompact_subset_of_tendsto hy.continuous hy.tendsto_atBot hy.tendsto_atTop hyU hx hx'

/-- The circles through the points of a compact set do not shrink. -/
theorem exists_le_norm_apply {K : Set H} (hK : IsCompact K) (hJ : ∀ x ∈ K, J x ≠ 0) :
    ∃ c > 0, ∀ x ∈ K, c ≤ ‖J x‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => hx.elim⟩
  · obtain ⟨x, hx, h⟩ := hK.exists_isMinOn hne J.continuous.norm.continuousOn
    exact ⟨‖J x‖, norm_pos_iff.2 (hJ x hx), fun z hz => h hz⟩

/-- Small rotations move points little. -/
theorem IsCircleAction.norm_rotate_sub_le (hJ : IsCircleAction b lam J) (θ : ℝ) (x : H) :
    ‖rotate J θ x - x‖ ≤ ‖J‖ * ‖x‖ * |θ| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (x := 0) (y := θ)
    (fun s _ => (hJ.hasDerivAt_rotate x s).hasDerivWithinAt)
    (fun s _ => (J.le_opNorm _).trans_eq (by rw [hJ.norm_rotate])) (mem_univ _) (mem_univ _)
  simpa using h

/-- **Nearby paths, rotated.**  Each path near `y` has a small rotation, by an angle which depends
on the time, whose difference `v` from `y` gives the velocity of the angle, up to a small function
which can be prescribed. -/
theorem IsCircleAction.exists_forall_exists_angle (hJ : IsCircleAction b lam J) {y : ℝ →ᵇ H}
    {c : ℝ} (hc : 0 < c) (hy : ∀ t, c ≤ ‖J (y t)‖) {W : Set (ℝ →ᵇ H)} (hW : W ∈ 𝓝 0) :
    ∃ δ > 0, ∀ (y₁ : ℝ →ᵇ H) (β : ℝ → ℝ), Continuous β → (∀ t, ‖y₁ t - y t‖ ≤ δ ∧ |β t| ≤ δ) →
      ∃ v ∈ W, ∃ θ : ℝ → ℝ, (∀ t, rotate J (θ t) (y₁ t) = y t + v t) ∧
        ∀ t, HasDerivAt θ (β t - ⟪J (y t), v t⟫) t := by
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW
  set M := ‖J‖ with hM
  set Y := ‖y‖ with hY
  have hM0 : 0 ≤ M := norm_nonneg J
  have hY0 : 0 ≤ Y := norm_nonneg y
  set a := c ^ 2 / 4
  have ha : 0 < a := by positivity
  set η := min 1 (r / 4 / (M * (Y + 1) + 1))
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηr : M * (Y + 1) * η ≤ r / 4 := by
    have h1 := (le_div_iff₀ (by positivity)).1 (min_le_right 1 (r / 4 / (M * (Y + 1) + 1)))
    nlinarith
  set δ := min (min 1 (r / 4)) (min (a / (M ^ 2 * Y + 1)) (a * η / (M * Y + 1)))
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδr : δ ≤ r / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδa : M ^ 2 * Y * δ ≤ a := by
    have h1 := (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _) :
      δ ≤ a / (M ^ 2 * Y + 1))
    nlinarith
  have hδη : δ + M * Y * δ ≤ a * η := by
    have h1 := (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _) :
      δ ≤ a * η / (M * Y + 1))
    linarith
  refine ⟨δ, hδ, fun y₁ β hβ hβ' => ?_⟩
  have h1 (t : ℝ) : ‖y₁ t - y t‖ ≤ δ := (hβ' t).1
  have h2 (t : ℝ) : ‖y₁ t‖ ≤ Y + 1 := by
    have := norm_le_norm_add_norm_sub' (y₁ t) (y t)
    linarith [h1 t, y.norm_coe_le_norm t]
  have h3 (t : ℝ) : ‖J (y t)‖ ≤ M * Y := (J.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (y.norm_coe_le_norm t) hM0)
  -- the velocity of the angle
  set φ : ℝ → ℝ → ℝ := fun t s => ⟪J (y t), rotate J s (y₁ t)⟫
  have hφ (t s : ℝ) : HasDerivAt (φ t) ⟪J (y t), J (rotate J s (y₁ t))⟫ s := by
    simpa using (hasDerivAt_const s (J (y t))).inner ℝ (hJ.hasDerivAt_rotate (y₁ t) s)
  set k := M * Y * (M * (Y + 1)) + a
  have hφ' (t s : ℝ) (hs : s ∈ Icc (-η) η) :
      ⟪J (y t), J (rotate J s (y₁ t))⟫ ∈ Icc a k := by
    have h4 : ⟪J (y t), J (rotate J s (y t))⟫ = Real.cos s * ‖J (y t)‖ ^ 2 := by
      have h5 : ⟪J (y t), J (J (y t))⟫ = 0 := by rw [real_inner_comm, hJ.inner_self]
      rw [hJ.apply_rotate, inner_add_right, real_inner_smul_right, real_inner_smul_right, h5,
        real_inner_self_eq_norm_sq, mul_zero, add_zero]
    have h5 (z : H) : |⟪J (y t), J (rotate J s z)⟫| ≤ M * Y * (M * ‖z‖) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (h3 t)
        ((J.le_opNorm _).trans_eq (by rw [hJ.norm_rotate])) (norm_nonneg _) (by positivity))
    have h6 : 1 / 2 ≤ Real.cos s := by
      have := Real.one_sub_sq_div_two_le_cos (x := s)
      have : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      linarith
    have h7 : c ^ 2 ≤ ‖J (y t)‖ ^ 2 := pow_le_pow_left₀ hc.le (hy t) 2
    refine ⟨?_, (le_of_abs_le (h5 _)).trans ?_⟩
    · have h8 := neg_le_of_abs_le (h5 (y₁ t - y t))
      rw [map_sub, map_sub, inner_sub_right, h4] at h8
      have h9 : M * Y * (M * ‖y₁ t - y t‖) ≤ a := by
        refine le_trans ?_ hδa
        rw [show M ^ 2 * Y * δ = M * Y * (M * δ) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1 t) hM0) (by positivity)
      have h10 : 2 * a ≤ Real.cos s * ‖J (y t)‖ ^ 2 := by
        rw [show 2 * a = 1 / 2 * c ^ 2 by ring]
        exact mul_le_mul h6 h7 (by positivity) (by linarith)
      linarith
    · have h8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h2 t) hM0)
        (mul_nonneg hM0 hY0)
      linarith
  obtain ⟨θ, hθ, hθ'⟩ := exists_hasDerivAt_scalar (ψ := fun t s => k * s - φ t s + β t) (a := a) (c := k)
    (η := η) (by simp only [φ, rotate_apply]; fun_prop) ha
    (le_add_of_nonneg_left (by positivity)) hη.le (fun t s hs s' hs' =>
      (convex_Icc (-η) η).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u _ => ((((hasDerivAt_id u).const_mul k).sub (hφ t u)).add_const _).hasDerivWithinAt)
        (fun u hu => by
          have h4 := hφ' t u hu
          rw [mul_one, Real.norm_of_nonneg (sub_nonneg.2 h4.2)]
          linarith [h4.1]) hs' hs) fun t => by
      have h4 : φ t 0 = ⟪J (y t), y₁ t - y t⟫ := by
        simp [φ, inner_sub_right, hJ.inner_self]
      rw [mul_zero, zero_sub, h4]
      refine (abs_add_le _ _).trans (le_trans ?_ hδη)
      rw [abs_neg, add_comm δ]
      exact add_le_add ((abs_real_inner_le_norm _ _).trans (mul_le_mul (h3 t) (h1 t)
        (norm_nonneg _) (by positivity))) (hβ' t).2
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun t => (hθ' t).continuousAt
  have h4 (t : ℝ) : ‖rotate J (θ t) (y₁ t) - y t‖ ≤ r / 2 := by
    have h5 : ‖J‖ * ‖y₁ t‖ * |θ t| ≤ M * (Y + 1) * η := mul_le_mul
      (mul_le_mul_of_nonneg_left (h2 t) hM0) (hθ t) (abs_nonneg _) (by positivity)
    linarith [norm_sub_le_norm_sub_add_norm_sub (rotate J (θ t) (y₁ t)) (y₁ t) (y t), h1 t,
      hJ.norm_rotate_sub_le (θ t) (y₁ t)]
  refine ⟨.ofNormedAddCommGroup (fun t => rotate J (θ t) (y₁ t) - y t) (by
    simp only [rotate_apply]
    fun_prop) _ h4, hrW ?_, θ, fun t => (add_sub_cancel _ _).symm, fun t => ?_⟩
  · rw [mem_ball_zero_iff]
    exact (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) h4).trans_lt
      (half_lt_self hr)
  · refine (hθ' t).congr_deriv ?_
    simp only [φ, BoundedContinuousFunction.coe_ofNormedAddCommGroup, inner_sub_right,
      hJ.inner_self]
    ring

/-- Nearby paths, rotated such that the difference from `y` gives the velocity of the angle. -/
theorem IsCircleAction.eventually_exists_angle (hJ : IsCircleAction b lam J) {y : ℝ →ᵇ H} {c : ℝ}
    (hc : 0 < c) (hy : ∀ t, c ≤ ‖J (y t)‖) {W : Set (ℝ →ᵇ H)} (hW : W ∈ 𝓝 0) :
    ∀ᶠ y₁ in 𝓝 y, ∃ v ∈ W, ∃ θ : ℝ → ℝ, (∀ t, rotate J (θ t) (y₁ t) = y t + v t) ∧
      ∀ t, HasDerivAt θ (-⟪J (y t), v t⟫) t := by
  obtain ⟨δ, hδ, h⟩ := hJ.exists_forall_exists_angle hc hy hW
  filter_upwards [Metric.closedBall_mem_nhds y hδ] with y₁ hy₁
  simpa only [zero_sub] using h y₁ (fun _ => 0) continuous_const fun t =>
    ⟨((y₁ - y).norm_coe_le_norm t).trans (mem_closedBall_iff_norm.1 hy₁), by simpa using hδ.le⟩

/-- A bounded path, rotated by angles which depend on the time. -/
theorem IsCircleAction.exists_rotatePath (hJ : IsCircleAction b lam J) {θ : ℝ → ℝ}
    (hθ : Continuous θ) (u : ℝ →ᵇ H) : ∃ w : ℝ →ᵇ H, ∀ t, w t = rotate J (θ t) (u t) :=
  ⟨.ofNormedAddCommGroup (fun t => rotate J (θ t) (u t)) (by simp only [rotate_apply]; fun_prop) ‖u‖
    fun t => (hJ.norm_rotate _ _).trans_le (u.norm_coe_le_norm t), fun _ => rfl⟩

/-- **The linearised equation after a rotation.**  Let `z = y + v` be the solution `y₁`, rotated by
angles whose velocity is given by `v`.  If the equation of the paths near `y` is onto at `z`, so is
the linearised equation along `y₁`.  The equation may have a right hand side which is fixed by the
rotations. -/
theorem exists_isLinearSolution_of_rotated (hJ : IsCircleAction b lam J)
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) (hU : IsOpen U)
    (hN : DifferentiableOn ℝ N U)
    (hNJ : ∀ θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N (rotate J θ x) = rotate J θ (N x))
    {f₀ : ℝ → H} (hf₀ : ∀ t, J (f₀ t) = 0) {y₁ : ℝ →ᵇ H}
    (hy₁ : IsSolution b lam (fun t => f₀ t - N (y₁ t)) y₁) (hyU : ∀ t, y₁ t ∈ U) {c : ℝ}
    (hc : 0 < c) (hyc : ∀ t, c ≤ ‖J (y₁ t)‖) {y v : ℝ →ᵇ H} {θ : ℝ → ℝ}
    (hv : ∀ t, rotate J (θ t) (y₁ t) = y t + v t) (hθ : ∀ t, HasDerivAt θ (-⟪J (y t), v t⟫) t)
    (h : ∀ f : ℝ →ᵇ H, ∃ u : ℝ →ᵇ H, IsSolution b lam (fun t => f t -
      (fderiv ℝ N (y t + v t) (u t) + ⟪J (y t), u t⟫ • J (y t + v t) +
        ⟪J (y t), v t⟫ • J (u t))) u) (f : ℝ →ᵇ H) :
    ∃ u : ℝ →ᵇ H, IsLinearSolution b lam J N y₁ f u := by
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun t => (hθ t).continuousAt
  obtain ⟨g, hg⟩ := hJ.exists_rotatePath hθc f
  obtain ⟨u, hu⟩ := h g
  obtain ⟨w, hw⟩ := hJ.exists_rotatePath (θ := fun t => -θ t) hθc.neg u
  -- the solution, rotated back
  have h1 : IsSolution b lam (fun t => f t - fderiv ℝ N (y₁ t) (w t) -
      ⟪J (y t), u t⟫ • J (y₁ t)) w := by
    have h2 := hJ.isSolution_rotate hfin hu fun t => (hθ t).fun_neg
    convert h2 using 2 with t
    · have h3 : u t = rotate J (θ t) (w t) := by rw [hw, hJ.rotate_rotate_neg]
      have h4 : J (y t + v t) = rotate J (θ t) (J (y₁ t)) := by rw [← hv, hJ.rotate_comm]
      rw [← hw, map_sub, map_add, map_add, map_smul, map_smul, hg, hJ.rotate_neg_rotate, h4,
        hJ.rotate_neg_rotate, ← hv, hJ.rotate_comm, ← hw, neg_neg]
      rw [h3, fderiv_rotate hU hN hNJ (hyU t), hJ.rotate_neg_rotate]
      module
    · exact hw _
  have hle (z : ℝ →ᵇ H) (t : ℝ) : ‖J (z t)‖ ≤ ‖J‖ * ‖z‖ := (J.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (z.norm_coe_le_norm t) (norm_nonneg J))
  -- the velocity of the rotations solves the linearised equation
  have h2 : IsSolution b lam (fun t => -fderiv ℝ N (y₁ t) (J (y₁ t))) fun t => J (y₁ t) := by
    convert hJ.isSolution_apply hfin hy₁ using 2 with t
    rw [map_sub, hf₀, zero_sub, hJ.fderiv_apply hU hN hNJ (hyU t)]
  obtain ⟨τ, hτ, hτ'⟩ := exists_hasDerivAt_linear (A := fun t => ‖J (y₁ t)‖ ^ 2)
    (r := fun t => ⟪J (y t), u t⟫ - ⟪J (y₁ t), w t⟫) (a := c ^ 2) (c := (‖J‖ * ‖y₁‖) ^ 2)
    (C := ‖J‖ * ‖y‖ * ‖u‖ + ‖J‖ * ‖y₁‖ * ‖w‖) (by fun_prop) (by fun_prop) (by positivity)
    (fun t => pow_le_pow_left₀ hc.le (hyc t) 2)
    (fun t => pow_le_pow_left₀ (norm_nonneg _) (hle y₁ t) 2) fun t => (abs_sub _ _).trans
      (add_le_add ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hle y t) (u.norm_coe_le_norm t)
        (norm_nonneg _) (by positivity))) ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hle y₁ t) (w.norm_coe_le_norm t) (norm_nonneg _) (by positivity))))
  have hτc : Continuous τ := continuous_iff_continuousAt.2 fun t => (hτ' t).continuousAt
  refine ⟨.ofNormedAddCommGroup (fun t => w t + τ t • J (y₁ t)) (by fun_prop) _ fun t =>
    (norm_add_le _ _).trans (add_le_add (w.norm_coe_le_norm t) ((norm_smul_le _ _).trans
      (mul_le_mul (hτ t) (hle y₁ t) (norm_nonneg _) ((abs_nonneg _).trans (hτ t))))), ?_⟩
  rw [IsLinearSolution]
  convert h1.add (isSolution_smul h2 hτ') using 2 with t
  · simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, linearTerm, add_apply, map_add,
      map_smul, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Pi.add_apply,
      real_inner_self_eq_norm_sq]
    module
  · rfl

end SemilinearFlow
