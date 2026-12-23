/-
Piecewise-linear moves of the cube which fix its boundary.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CollarStep
import Canon.Other.Proofs.Lemmas.Manifold.PL.PLBall
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Moves of the cube

A piecewise-affine displacement which contracts and vanishes outside the cube gives a
piecewise-affine bijection of the cube fixing its boundary.  With these a small cube about the
centre is carried onto the image of a small cube under any affine bijection, about any interior
point: transvections and diagonal maps are powers of maps near the identity, and reflections of
the coordinates do not move small cubes.

## Main results

* `Canon.Ends.exists_cube_placement`: the placement of a small cube.
-/

noncomputable section

open Set Filter Topology Metric Matrix
open scoped NNReal

namespace Canon.Ends

variable {m : ℕ}

/-- Norms of coordinate vectors are piecewise affine. -/
theorem isPiecewiseAffineOn_norm (s : Set (Fin m → ℝ)) :
    IsPiecewiseAffineOn (fun x : Fin m → ℝ ↦ ‖x‖) s := by
  obtain ⟨A, hA, hAu⟩ := exists_finite_selection_norm m
  exact isPiecewiseAffineOn_of_selection continuous_norm.continuousOn A hA fun u _ ↦ hAu u

/-- An affine image of a piecewise-affine map is piecewise affine. -/
theorem isPiecewiseAffineOn_affine_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a : F →ᴬ[ℝ] G) {f : E → F} {s : Set E} (hf : IsPiecewiseAffineOn f s) :
    IsPiecewiseAffineOn (a ∘ f) s :=
  (isPiecewiseAffineOn_continuousAffineMap a univ).comp hf (mapsTo_univ _ _)

/-- A contracting displacement vanishing outside the cube moves the cube onto itself and fixes
its boundary. -/
theorem isPiecewiseAffineBijOn_add {ψ : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ}
    (hpl : IsPiecewiseAffineOn ψ univ) {k : ℝ≥0} (hk : k < 1) (hlip : LipschitzWith k ψ)
    (h0 : ∀ x, 1 ≤ ‖x‖ → ψ x = 0) :
    IsPiecewiseAffineBijOn (fun x ↦ x + ψ x) (plBall (m + 1)) (plBall (m + 1)) ∧
      EqOn (fun x ↦ x + ψ x) id (plSphere m) := by
  have hinj : ∀ x y, x + ψ x = y + ψ y → x = y := fun x y he ↦ by
    by_contra hne
    have h1 := hlip.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm,
      show ψ x - ψ y = -(x - y) by rw [eq_sub_of_add_eq' he]; abel, norm_neg] at h1
    exact absurd h1 (not_le.2 (mul_lt_of_lt_one_left (norm_pos_iff.2 (sub_ne_zero.2 hne))
      (by exact_mod_cast hk)))
  have hfst : IsPiecewiseAffineOn (fun x : Fin (m + 1) → ℝ ↦ (x, ψ x)) univ :=
    ((isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) univ).congr
      fun _ _ ↦ rfl).prodMk hpl
  refine ⟨⟨((isPiecewiseAffineOn_affine_comp
    ((ContinuousLinearMap.fst ℝ (Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ) +
      ContinuousLinearMap.snd ℝ _ _).toContinuousAffineMap)
    hfst).congr fun x _ ↦ by simp).mono (subset_univ _), fun x hx ↦ ?_, fun x _ y _ ↦ hinj x y,
    fun y hy ↦ ?_⟩, fun x hx ↦ ?_⟩
  · simp only [plBall_eq_closedBall, mem_closedBall_zero_iff] at hx ⊢
    by_contra! hlt
    have := hinj (x + ψ x) x (by rw [h0 _ hlt.le, add_zero])
    rw [this] at hlt
    linarith
  · have hc : ContractingWith k fun x ↦ y - ψ x :=
      ⟨hk, LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [dist_sub_left]; exact hlip.dist_le_mul a b⟩
    set x := ContractingWith.fixedPoint _ hc
    have hx : y - ψ x = x := hc.fixedPoint_isFixedPt
    refine ⟨x, ?_, show x + ψ x = y by rw [← eq_sub_iff_add_eq]; exact hx.symm⟩
    simp only [plBall_eq_closedBall, mem_closedBall_zero_iff] at hy ⊢
    by_contra! hlt
    rw [h0 x hlt.le, sub_zero] at hx
    rw [← hx] at hlt
    linarith
  · show x + ψ x = x
    rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm] at hx
    rw [h0 x hx.ge, add_zero]

/-- Cutting off between zero and a bound does not increase distances. -/
theorem abs_max_min_sub_le (a x y : ℝ) : |max 0 (min a x) - max 0 (min a y)| ≤ |x - y| :=
  (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp)
    ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)))

/-- A vector shorter than one less the radius is added near the centre by a move of the cube. -/
theorem exists_translate {q : Fin (m + 1) → ℝ} (hq : ‖q‖ < 1) :
    ∃ τ : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ,
      IsPiecewiseAffineBijOn τ (plBall (m + 1)) (plBall (m + 1)) ∧ EqOn τ id (plSphere m) ∧
      ∀ᶠ x in 𝓝 0, τ x = q + x := by
  set c : ℝ := 2 / (1 + ‖q‖)
  have hc : 0 < c := by positivity
  let φ : ℝ → ℝ := fun t ↦ max 0 (min 1 (c * (1 - t)))
  let ψ : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun x ↦ φ ‖x‖ • q
  have hφ : ∀ s t, |φ s - φ t| ≤ c * |s - t| := fun s t ↦ by
    refine (abs_max_min_sub_le _ _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos hc, sub_sub_sub_cancel_left, abs_sub_comm]
  have hk : ‖q‖ * c < 1 := by
    simp only [c]
    rw [← mul_div_assoc, div_lt_one (by positivity)]
    linarith
  have hlip : LipschitzWith (‖q‖ * c).toNNReal ψ :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, show ψ x - ψ y = (φ ‖x‖ - φ ‖y‖) • q from (sub_smul ..).symm,
        norm_smul, Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity), mul_comm, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((hφ _ _).trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) hc.le))
        (norm_nonneg q)
  have hpl : IsPiecewiseAffineOn ψ univ := by
    have hc' : ∀ a : ℝ, IsPiecewiseAffineOn (fun _ : Fin (m + 1) → ℝ ↦ a) univ := fun a ↦
      (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ a) _).congr
        fun _ _ ↦ rfl
    have hs : IsPiecewiseAffineOn (fun x : Fin (m + 1) → ℝ ↦ φ ‖x‖) univ := by
      refine (hc' 0).max ((hc' 1).min ?_)
      exact (isPiecewiseAffineOn_affine_comp
        (c • (ContinuousAffineMap.const ℝ ℝ 1 - ContinuousAffineMap.id ℝ ℝ))
        (isPiecewiseAffineOn_norm univ)).congr fun x _ ↦ by simp
    exact (isPiecewiseAffineOn_affine_comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight q).toContinuousAffineMap hs).congr
        fun x _ ↦ by simp [ψ]
  obtain ⟨hb, he⟩ := isPiecewiseAffineBijOn_add hpl
    (Real.toNNReal_lt_one.2 hk) hlip fun x hx ↦ by
      simp only [ψ, φ]
      rw [max_eq_left, zero_smul]
      exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith))
  refine ⟨_, hb, he, ?_⟩
  have hlt : ‖(0 : Fin (m + 1) → ℝ)‖ < 1 - 1 / c := by
    rw [norm_zero, one_div_div, sub_pos, div_lt_one two_pos]
    linarith
  filter_upwards [(continuous_norm.tendsto _).eventually_lt_const hlt] with x hx
  have h1 : 1 ≤ c * (1 - ‖x‖) := by
    have := mul_le_mul_of_nonneg_left (show 1 / c ≤ 1 - ‖x‖ by linarith) hc.le
    rwa [mul_one_div_cancel hc.ne'] at this
  simp only [ψ, φ]
  rw [min_eq_left h1, max_eq_right zero_le_one, one_smul]
  exact add_comm x q

/-- A matrix which, after an isometry, is the derivative at the centre of a move of the cube. -/
def IsPlaceable (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Prop :=
  ∃ (S : (Fin (m + 1) → ℝ) ≃ₗᵢ[ℝ] (Fin (m + 1) → ℝ))
    (Φ : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ),
    IsPiecewiseAffineBijOn Φ (plBall (m + 1)) (plBall (m + 1)) ∧ EqOn Φ id (plSphere m) ∧
      ∀ᶠ x in 𝓝 0, Φ x = M *ᵥ S x

/-- An isometry is an affine bijection of the cube and of its boundary. -/
theorem isometry_bijOn (S : (Fin (m + 1) → ℝ) ≃ₗᵢ[ℝ] (Fin (m + 1) → ℝ)) :
    IsPiecewiseAffineBijOn S (plBall (m + 1)) (plBall (m + 1)) ∧
      MapsTo S (plSphere m) (plSphere m) := by
  refine ⟨IsPiecewiseAffineBijOn.of_affine
    S.toContinuousLinearEquiv.toContinuousLinearMap.toContinuousAffineMap
    ⟨fun x hx ↦ ?_, S.injective.injOn, fun y hy ↦ ⟨S.symm y, ?_, S.apply_symm_apply y⟩⟩,
    fun x hx ↦ ?_⟩
  all_goals simp only [plBall_eq_closedBall, plSphere_eq_sphere, mem_closedBall_zero_iff,
    mem_sphere_zero_iff_norm] at *
  · exact (S.norm_map x).trans_le hx
  · exact (S.symm.norm_map y).trans_le hy
  · exact (S.norm_map x).trans hx

/-- Products of placeable matrices are placeable. -/
theorem IsPlaceable.mul {M N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hM : IsPlaceable M)
    (hN : IsPlaceable N) : IsPlaceable (M * N) := by
  obtain ⟨S, Φ, hΦ, hΦs, hΦ0⟩ := hM
  obtain ⟨T, Ψ, hΨ, hΨs, hΨ0⟩ := hN
  refine ⟨S.trans T, Φ ∘ S.symm ∘ Ψ ∘ S,
    hΦ.comp ((isometry_bijOn S.symm).1.comp (hΨ.comp (isometry_bijOn S).1)), fun x hx ↦ ?_, ?_⟩
  · simp only [Function.comp_apply, hΨs ((isometry_bijOn S).2 hx), id,
      LinearIsometryEquiv.symm_apply_apply]
    exact hΦs hx
  · have h1 : Tendsto (fun x ↦ S.symm (N *ᵥ T (S x))) (𝓝 0) (𝓝 0) := by
      have := (S.symm.continuous.comp (((Matrix.mulVecLin N).continuous_of_finiteDimensional).comp
        (T.continuous.comp S.continuous))).tendsto 0
      simpa [Function.comp_def] using this
    have h2 : Tendsto (S : _ → Fin (m + 1) → ℝ) (𝓝 0) (𝓝 0) := by
      simpa using S.continuous.tendsto 0
    filter_upwards [h2.eventually hΨ0, h1.eventually hΦ0] with x hx hx'
    simp only [Function.comp_apply, hx, hx', LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.trans_apply, mulVec_mulVec]

/-- The unit matrix is placeable. -/
theorem IsPlaceable.one : IsPlaceable (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :=
  ⟨.refl ℝ _, id,
    .of_affine (ContinuousAffineMap.id ℝ _) (bijOn_id _), fun _ _ ↦ rfl, .of_forall fun x ↦ by
      simp⟩

/-- Powers of placeable matrices are placeable. -/
theorem IsPlaceable.pow {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hM : IsPlaceable M) :
    ∀ k : ℕ, IsPlaceable (M ^ k)
  | 0 => by simpa using IsPlaceable.one
  | k + 1 => by rw [pow_succ]; exact (IsPlaceable.pow hM k).mul hM

/-- A matrix near the unit matrix is placeable. -/
theorem isPlaceable_of_norm_sub_le (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hM : ∀ x, ‖M *ᵥ x - x‖ ≤ ‖x‖ / 2) : IsPlaceable M := by
  let N : (Fin (m + 1) → ℝ) →ₗ[ℝ] Fin (m + 1) → ℝ := M.mulVecLin - LinearMap.id
  have hN : ∀ x, N x = M *ᵥ x - x := fun x ↦ rfl
  let ρ : (Fin (m + 1) → ℝ) → ℝ := fun x ↦ max 0 (min (1 / 4) ((1 - ‖x‖) / 2))
  let ψ : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun x i ↦ max (-ρ x) (min (ρ x) (N x i))
  have hρ : ∀ x y, |ρ x - ρ y| ≤ ‖x - y‖ / 2 := fun x y ↦ by
    refine (abs_max_min_sub_le _ _ _).trans ?_
    rw [← sub_div, abs_div, abs_two, sub_sub_sub_cancel_left, abs_sub_comm]
    exact (div_le_div_iff_of_pos_right two_pos).2 (abs_norm_sub_norm_le x y)
  have hNl : ∀ x y i, |N x i - N y i| ≤ ‖x - y‖ / 2 := fun x y i ↦ by
    rw [← Pi.sub_apply, ← map_sub, hN, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans (hM _)
  have hlip : LipschitzWith (1 / 2) ψ := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_two,
      pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs, show 1 / 2 * ‖x - y‖ = ‖x - y‖ / 2 by ring, Pi.sub_apply]
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le
      (by rw [neg_sub_neg, abs_sub_comm]; exact hρ x y)
      ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (hρ x y) (hNl x y i))))
  have hpl : IsPiecewiseAffineOn ψ univ := by
    have hc : ∀ a : ℝ, IsPiecewiseAffineOn (fun _ : Fin (m + 1) → ℝ ↦ a) univ := fun a ↦
      (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ a) _).congr
        fun _ _ ↦ rfl
    have hr : IsPiecewiseAffineOn ρ univ := (hc 0).max ((hc _).min
      ((isPiecewiseAffineOn_affine_comp
        ((2 : ℝ)⁻¹ • (ContinuousAffineMap.const ℝ ℝ 1 - ContinuousAffineMap.id ℝ ℝ))
        (isPiecewiseAffineOn_norm univ)).congr fun x _ ↦ by simp; ring))
    refine isPiecewiseAffineOn_pi fun i ↦ ?_
    exact ((isPiecewiseAffineOn_affine_comp (-ContinuousAffineMap.id ℝ ℝ) hr).congr
      fun x _ ↦ by simp).max (hr.min ((isPiecewiseAffineOn_continuousAffineMap
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) i).comp
          N.toContinuousLinearMap).toContinuousAffineMap univ).congr fun x _ ↦ by simp))
  obtain ⟨hb, he⟩ := isPiecewiseAffineBijOn_add hpl
    one_half_lt_one hlip fun x hx ↦ by
      have h0 : ρ x = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      funext i
      simp [ψ, h0]
  refine ⟨.refl ℝ _, _, hb, he, ?_⟩
  filter_upwards [(continuous_norm.tendsto (0 : Fin (m + 1) → ℝ)).eventually_lt_const
    (show ‖(0 : Fin (m + 1) → ℝ)‖ < 1 / 2 by simp)] with x hx
  have h0 : ρ x = 1 / 4 := by
    simp only [ρ]
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  funext i
  have hi : |N x i| ≤ 1 / 4 := by
    rw [← Real.norm_eq_abs, hN]
    exact ((norm_le_pi_norm _ i).trans (hM x)).trans (by linarith)
  simp only [Pi.add_apply, ψ, h0, min_eq_right (abs_le.1 hi).2, max_eq_right (abs_le.1 hi).1,
    LinearIsometryEquiv.coe_refl, id]
  simp [hN]

/-- A matrix of signs is placeable, as an isometry of the cube. -/
theorem isPlaceable_signs {e : Fin (m + 1) → ℝ} (he : ∀ i, |e i| = 1) :
    IsPlaceable (Matrix.diagonal e) := by
  have h2 : ∀ i, e i * e i = 1 := fun i ↦ by rw [← abs_mul_abs_self (e i), he i, one_mul]
  let S : (Fin (m + 1) → ℝ) ≃ₗᵢ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun x i ↦ e i * x i
      invFun := fun x i ↦ e i * x i
      map_add' := fun x y ↦ funext fun i ↦ mul_add _ _ _
      map_smul' := fun c x ↦ funext fun i ↦ mul_left_comm _ _ _
      left_inv := fun x ↦ funext fun i ↦ by simp only [← mul_assoc, h2, one_mul]
      right_inv := fun x ↦ funext fun i ↦ by simp only [← mul_assoc, h2, one_mul]
      norm_map' := fun x ↦ by
        refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i ↦ ?_)
          ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_)
        · show ‖e i * x i‖ ≤ _
          rw [norm_mul, Real.norm_eq_abs (e i), he, one_mul]
          exact norm_le_pi_norm x i
        · refine le_of_eq_of_le ?_ (norm_le_pi_norm _ i)
          show ‖x i‖ = ‖e i * x i‖
          rw [norm_mul, Real.norm_eq_abs (e i), he, one_mul] }
  refine ⟨S, id, .of_affine (ContinuousAffineMap.id ℝ _) (bijOn_id _), fun _ _ ↦ rfl,
    .of_forall fun x ↦ funext fun i ↦ ?_⟩
  rw [mulVec_diagonal]
  show x i = e i * (e i * x i)
  rw [← mul_assoc, h2, one_mul]

/-- An invertible diagonal matrix is placeable. -/
theorem isPlaceable_diagonal {d : Fin (m + 1) → ℝ} (hd : ∀ i, d i ≠ 0) :
    IsPlaceable (Matrix.diagonal d) := by
  set l : Fin (m + 1) → ℝ := fun i ↦ Real.log |d i|
  obtain ⟨k, hk⟩ := exists_nat_ge (4 * ‖l‖ + 1)
  have hk0 : (0 : ℝ) < k := by linarith [norm_nonneg l]
  let root : Fin (m + 1) → ℝ := fun i ↦ Real.exp (l i / k)
  have hroot : IsPlaceable (Matrix.diagonal root) := isPlaceable_of_norm_sub_le _ fun x ↦ by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    rw [Pi.sub_apply, mulVec_diagonal, show root i * x i - x i = (root i - 1) * x i by ring,
      norm_mul, Real.norm_eq_abs]
    have hsmall : |l i / k| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos hk0, div_le_iff₀ hk0]
      have := norm_le_pi_norm l i
      rw [Real.norm_eq_abs] at this
      linarith
    have := Real.abs_exp_sub_one_le (hsmall.trans (by norm_num))
    calc |root i - 1| * ‖x i‖ ≤ 1 / 2 * ‖x‖ :=
          mul_le_mul (by linarith) (norm_le_pi_norm x i) (norm_nonneg _) (by norm_num)
      _ = ‖x‖ / 2 := by ring
  let e : Fin (m + 1) → ℝ := fun i ↦ if 0 < d i then 1 else -1
  have he : ∀ i, |e i| = 1 := fun i ↦ by simp only [e]; split_ifs <;> simp
  have heq : Matrix.diagonal d = Matrix.diagonal e * Matrix.diagonal root ^ k := by
    rw [Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    rw [Pi.pow_apply, ← Real.exp_nat_mul, mul_div_cancel₀ _ hk0.ne',
      Real.exp_log (abs_pos.2 (hd i))]
    simp only [e]
    split_ifs with h
    · rw [abs_of_pos h, one_mul]
    · rw [abs_of_nonpos (not_lt.1 h), neg_one_mul, neg_neg]
  rw [heq]
  exact (isPlaceable_signs he).mul (hroot.pow k)

/-- A transvection is placeable. -/
theorem isPlaceable_transvection {i j : Fin (m + 1)} (hij : i ≠ j) (c : ℝ) :
    IsPlaceable (Matrix.transvection i j c) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * |c| + 1)
  have hk0 : (0 : ℝ) < k := by linarith [abs_nonneg c]
  have hpow : ∀ l : ℕ, Matrix.transvection i j (c / k) ^ l =
      Matrix.transvection i j (l * (c / k)) := fun l ↦ by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ, ih, transvection_mul_transvection_same _ _ hij]
      push_cast
      ring_nf
  have hroot : IsPlaceable (Matrix.transvection i j (c / k)) :=
    isPlaceable_of_norm_sub_le _ fun x ↦ by
      rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, add_sub_cancel_left]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_
      rw [Matrix.single_mulVec]
      by_cases hl : l = i
      · subst hl
        rw [Function.update_self, norm_mul, Real.norm_eq_abs, abs_div, abs_of_pos hk0]
        calc |c| / k * ‖x j‖ ≤ 1 / 2 * ‖x‖ := mul_le_mul
              (by rw [div_le_iff₀ hk0]; linarith) (norm_le_pi_norm x j) (norm_nonneg _)
              (by norm_num)
          _ = ‖x‖ / 2 := by ring
      · rw [Function.update_of_ne hl]
        simp only [Pi.zero_apply, norm_zero]
        positivity
  have := hroot.pow k
  rwa [hpow, mul_div_cancel₀ _ hk0.ne'] at this

/-- An affine bijection carrying a small cube about the centre onto a small cube about an interior
point is realised by a move of the cube, up to an isometry of the small cube. -/
theorem exists_cube_placement {q : Fin (m + 1) → ℝ} (hq : ‖q‖ < 1)
    (L : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ)) :
    ∃ (S : (Fin (m + 1) → ℝ) ≃ₗᵢ[ℝ] (Fin (m + 1) → ℝ))
      (Φ : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ),
      IsPiecewiseAffineBijOn Φ (plBall (m + 1)) (plBall (m + 1)) ∧ EqOn Φ id (plSphere m) ∧
        ∀ᶠ x in 𝓝 0, Φ x = q + L (S x) := by
  have hdet : (LinearMap.toMatrix' (L : (Fin (m + 1) → ℝ) →ₗ[ℝ] _)).det ≠ 0 := by
    rw [LinearMap.det_toMatrix']
    exact L.isUnit_det'.ne_zero
  obtain ⟨S, Φ, hΦ, hΦs, hΦ0⟩ := Matrix.diagonal_transvection_induction_of_det_ne_zero
    IsPlaceable _ hdet
    (fun d hd ↦ isPlaceable_diagonal fun i ↦ Finset.prod_ne_zero_iff.1
      (by rwa [← Matrix.det_diagonal]) i (Finset.mem_univ i))
    (fun t ↦ by
      obtain ⟨i, j, hij, c⟩ := t
      exact isPlaceable_transvection hij c)
    fun A B _ _ hA hB ↦ hA.mul hB
  obtain ⟨τ, hτ, hτs, hτ0⟩ := exists_translate hq
  refine ⟨S, τ ∘ Φ, hτ.comp hΦ, fun x hx ↦ ?_, ?_⟩
  · rw [Function.comp_apply, hΦs hx]
    exact hτs hx
  · have h1 : Tendsto (fun x ↦ L (S x)) (𝓝 0) (𝓝 0) := by
      have := ((L : (Fin (m + 1) → ℝ) →ₗ[ℝ] Fin (m + 1) → ℝ).continuous_of_finiteDimensional.comp
        S.continuous).tendsto 0
      simpa [Function.comp_def] using this
    filter_upwards [hΦ0, h1.eventually hτ0] with x hx hx'
    rw [Function.comp_apply, hx, LinearMap.toMatrix'_mulVec]
    exact hx'

end Canon.Ends
