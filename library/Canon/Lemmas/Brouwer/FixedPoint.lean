import Mathlib

/-!
# The no-retraction theorem and Brouwer's fixed point theorem

For a finite-dimensional real inner product space `E` (for instance `EuclideanSpace ℝ (Fin n)`):

* `Brouwer.not_exists_retraction`: no continuous map sends the closed unit ball into the unit
  sphere and fixes the sphere pointwise;
* `Brouwer.exists_fixedPoint_closedBall`: every continuous self-map of the closed unit ball has a
  fixed point.

The proof is the analytic one of Milnor and Rogers. For a `C¹` retraction `x ↦ x + g x` the maps
`x ↦ x + t g x` are, for small `t ≥ 0`, bijections of the open unit ball with positive Jacobian
determinant, so the integral of `det (1 + t Dg)` over the ball is the volume of the ball. That
integral is a polynomial in `t` of degree at most `dim E`, hence (Lagrange interpolation at nodes
near `0`) it is still the volume at `t = 1`, where the integrand vanishes because the map takes
values in the sphere. A continuous retraction is first replaced by a `C¹` one by smooth
approximation, and a fixed-point-free self-map of the ball gives a retraction by following the ray
from `f x` through `x` to the sphere.
-/

open Set Metric MeasureTheory Filter Topology Polynomial Module
open scoped RealInnerProductSpace

namespace Brouwer

section Determinant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a matrix `M`, the function `t ↦ det (1 + t • M)` is the evaluation of a polynomial of
degree at most the size of `M`. -/
theorem exists_poly_det_one_add_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ q : ℝ[X], q.natDegree ≤ n ∧ ∀ t : ℝ, q.eval t = (1 + t • M).det := by
  refine ⟨((X : ℝ[X]) • M.map C + (1 : Matrix (Fin n) (Fin n) ℝ).map C).det, ?_, fun t => ?_⟩
  · simpa using Polynomial.natDegree_det_X_add_C_le M (1 : Matrix (Fin n) (Fin n) ℝ)
  · rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [h, add_comm] <;> ring

/-- Lagrange interpolation for the polynomial `t ↦ det (1 + t L)`: its value at `t = 1` is a fixed
affine combination of its values at any `finrank ℝ E + 1` distinct nodes. -/
theorem exists_det_one_add_eq_sum (v : Fin (finrank ℝ E + 1) → ℝ) (hv : Function.Injective v) :
    ∃ c : Fin (finrank ℝ E + 1) → ℝ, ∑ i, c i = 1 ∧
      ∀ L : E →L[ℝ] E, (1 + L).det = ∑ i, c i * (1 + v i • L).det := by
  classical
  have hvs : Set.InjOn v (Finset.univ : Finset (Fin (finrank ℝ E + 1))) := hv.injOn
  refine ⟨fun i => (Lagrange.basis Finset.univ v i).eval 1, ?_, fun L => ?_⟩
  · have h := Lagrange.sum_basis hvs Finset.univ_nonempty
    have h2 := congrArg (Polynomial.eval (1 : ℝ)) h
    simpa [Polynomial.eval_finsetSum] using h2
  · let b : Basis (Fin (finrank ℝ E)) ℝ E := Module.finBasis ℝ E
    obtain ⟨q, hqdeg, hq⟩ := exists_poly_det_one_add_smul (LinearMap.toMatrix b b (L : E →ₗ[ℝ] E))
    have key : ∀ t : ℝ, (1 + t • L).det = q.eval t := by
      intro t
      rw [hq t, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
      congr 1
      simp [LinearMap.toMatrix_one]
    have hdeg : q.degree < (Finset.univ : Finset (Fin (finrank ℝ E + 1))).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt (Polynomial.degree_le_natDegree)
        (by exact_mod_cast Nat.lt_succ_of_le hqdeg)
    have h := Lagrange.eq_interpolate (f := q) hvs hdeg
    have h2 := congrArg (Polynomial.eval (1 : ℝ)) h
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at h2
    have h1 : (1 + L).det = q.eval 1 := by simpa using key 1
    rw [h1, h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [key (v i)]
    simp [mul_comm]

end Determinant

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A linear map of the form `1 + t L` with `t ‖L‖ < 1` is injective. -/
theorem injective_one_add_smul {L : E →L[ℝ] E} {C t : ℝ} (hL : ‖L‖ ≤ C) (ht : 0 ≤ t)
    (htC : t * C < 1) : Function.Injective ((1 + t • L : E →L[ℝ] E)) := by
  rw [← ContinuousLinearMap.coe_coe, injective_iff_map_eq_zero]
  intro v hv
  have h1 : v = -(t • L v) := by
    have : v + t • L v = 0 := by simpa using hv
    exact eq_neg_of_add_eq_zero_left this
  have h2 : ‖v‖ ≤ t * C * ‖v‖ := by
    calc ‖v‖ = ‖t • L v‖ := by rw [congrArg norm h1, norm_neg]
      _ = t * ‖L v‖ := by rw [norm_smul, Real.norm_of_nonneg ht]
      _ ≤ t * (C * ‖v‖) := by
          gcongr
          exact (L.le_opNorm v).trans (by gcongr)
      _ = t * C * ‖v‖ := by ring
  have h3 : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v]
  exact norm_le_zero_iff.mp h3

/-- The Jacobian determinant `det (1 + t Dg)` depends continuously on the point. -/
theorem continuous_det_one_add_smul_fderiv {g : E → E} (hgc : ContDiff ℝ 1 g) (t : ℝ) :
    Continuous fun x => (1 + t • fderiv ℝ g x : E →L[ℝ] E).det :=
  ContinuousLinearMap.continuous_det.comp
    (continuous_const.add ((hgc.continuous_fderiv one_ne_zero).const_smul t))

variable [FiniteDimensional ℝ E]

/-- Where a differentiable map takes its values in the unit sphere, its derivative is singular. -/
theorem det_fderiv_eq_zero_of_norm_eq_one {f : E → E} {x : E} (hf : DifferentiableAt ℝ f x)
    (h : ∀ᶠ y in 𝓝 x, ‖f y‖ = 1) : (fderiv ℝ f x).det = 0 := by
  by_contra hdet
  have h1 : HasFDerivAt (fun y => ‖f y‖ ^ 2) (0 : E →L[ℝ] ℝ) x := by
    have h' : (fun y => ‖f y‖ ^ 2) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [h] with y hy
      simp [hy]
    exact (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq h'
  have h3 := h1.unique hf.hasFDerivAt.norm_sq
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ f x v = f x :=
    (LinearMap.equivOfDetNeZero _ hdet).surjective (f x)
  have h4 := congrArg (fun L : E →L[ℝ] ℝ => L v) h3
  have h5 : ⟪f x, f x⟫ = 0 := by
    simpa [hv] using h4.symm
  have h6 : ‖f x‖ = 1 := h.self_of_nhds
  rw [inner_self_eq_zero] at h5
  rw [h5, norm_zero] at h6
  exact zero_ne_one h6

/-- A linear map of the form `1 + t L` with `t ‖L‖ < 1` has nonzero determinant. -/
theorem det_one_add_smul_ne_zero {L : E →L[ℝ] E} {C t : ℝ} (hL : ‖L‖ ≤ C) (ht : 0 ≤ t)
    (htC : t * C < 1) : (1 + t • L : E →L[ℝ] E).det ≠ 0 := by
  intro h
  have h1 := LinearMap.bot_lt_ker_of_det_eq_zero (f := ((1 + t • L : E →L[ℝ] E) : E →ₗ[ℝ] E)) h
  have h2 : LinearMap.ker ((1 + t • L : E →L[ℝ] E) : E →ₗ[ℝ] E) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (injective_one_add_smul hL ht htC)
  rw [h2] at h1
  exact lt_irrefl _ h1

/-- A linear map of the form `1 + t L` with `t ≥ 0` and `t ‖L‖ < 1` has positive determinant. -/
theorem det_one_add_smul_pos {L : E →L[ℝ] E} {C t : ℝ} (hL : ‖L‖ ≤ C) (ht : 0 ≤ t)
    (htC : t * C < 1) : 0 < (1 + t • L : E →L[ℝ] E).det := by
  by_contra hneg
  push Not at hneg
  have hcont : Continuous fun s : ℝ => (1 + s • L : E →L[ℝ] E).det :=
    ContinuousLinearMap.continuous_det.comp (by fun_prop)
  have h0 : (1 + (0 : ℝ) • L : E →L[ℝ] E).det = 1 := by
    rw [zero_smul, add_zero]
    exact LinearMap.det_id
  have hmem : (0 : ℝ) ∈ Icc ((1 + t • L : E →L[ℝ] E).det) ((1 + (0 : ℝ) • L : E →L[ℝ] E).det) := by
    rw [h0]
    exact ⟨hneg, zero_le_one⟩
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht hcont.continuousOn hmem
  have hC : 0 ≤ C := (norm_nonneg L).trans hL
  exact det_one_add_smul_ne_zero hL hs.1
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs.2 hC) htC) hs0

/-- Let `x ↦ x + g x` be a `C¹` map that sends the closed unit ball into itself and fixes the unit
sphere pointwise. For small `t ≥ 0` the straight-line deformation `x ↦ x + t g x` maps the open
unit ball bijectively onto itself. -/
theorem deformation_props {g : E → E} (hgc : ContDiff ℝ 1 g)
    (hball : ∀ x, ‖x‖ ≤ 1 → ‖x + g x‖ ≤ 1) (hsph : ∀ x, ‖x‖ = 1 → g x = 0)
    {C : ℝ} (hC1 : 1 ≤ C) (hC : ∀ x ∈ closedBall (0 : E) 1, ‖fderiv ℝ g x‖ ≤ C)
    {t : ℝ} (ht : 0 ≤ t) (htC : t * C < 1) :
    InjOn (fun x => x + t • g x) (ball (0 : E) 1) ∧
      (fun x => x + t • g x) '' ball (0 : E) 1 = ball (0 : E) 1 := by
  have ht1 : t < 1 := lt_of_le_of_lt (by nlinarith) htC
  have hlip : ∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1,
      ‖g y - g x‖ ≤ C * ‖y - x‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hgc.differentiable one_ne_zero).differentiableAt) hC (convex_closedBall 0 1)
      hx hy
  have hinj : InjOn (fun x => x + t • g x) (closedBall (0 : E) 1) := by
    intro x hx y hy hxy
    have h0 : x + t • g x = y + t • g y := hxy
    have h1 : y - x = -(t • (g y - g x)) := by
      calc y - x = (y + t • g y) - (x + t • g x) - (t • g y - t • g x) := by abel
        _ = -(t • (g y - g x)) := by rw [h0, sub_self, zero_sub, smul_sub]
    have h2 : ‖y - x‖ ≤ t * C * ‖y - x‖ := by
      calc ‖y - x‖ = ‖t • (g y - g x)‖ := by rw [congrArg norm h1, norm_neg]
        _ = t * ‖g y - g x‖ := by rw [norm_smul, Real.norm_of_nonneg ht]
        _ ≤ t * (C * ‖y - x‖) := by gcongr; exact hlip x hx y hy
        _ = t * C * ‖y - x‖ := by ring
    have h3 : ‖y - x‖ ≤ 0 := by nlinarith [norm_nonneg (y - x)]
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp h3)).symm
  have hsub : MapsTo (fun x => x + t • g x) (ball (0 : E) 1) (ball (0 : E) 1) := by
    intro x hx
    rw [mem_ball_zero_iff] at hx ⊢
    have h1 : x + t • g x = (1 - t) • x + t • (x + g x) := by
      simp only [smul_add, sub_smul, one_smul]; abel
    change ‖x + t • g x‖ < 1
    rw [h1]
    calc ‖(1 - t) • x + t • (x + g x)‖ ≤ ‖(1 - t) • x‖ + ‖t • (x + g x)‖ := norm_add_le _ _
      _ = (1 - t) * ‖x‖ + t * ‖x + g x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht, Real.norm_of_nonneg (by linarith)]
      _ ≤ (1 - t) * ‖x‖ + t * 1 := by gcongr; exact hball x hx.le
      _ < 1 := by nlinarith
  refine ⟨hinj.mono ball_subset_closedBall, Subset.antisymm hsub.image_subset ?_⟩
  -- the image of the open ball is open
  have hopen : IsOpen ((fun x => x + t • g x) '' ball (0 : E) 1) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    have hstrict : HasStrictFDerivAt (fun x => x + t • g x) (1 + t • fderiv ℝ g x : E →L[ℝ] E) x :=
      (hasStrictFDerivAt_id x).add ((hgc.hasStrictFDerivAt one_ne_zero).const_smul t)
    have hsurj : LinearMap.range ((1 + t • fderiv ℝ g x : E →L[ℝ] E) : E →ₗ[ℝ] E) = ⊤ := by
      rw [LinearMap.range_eq_top]
      exact LinearMap.injective_iff_surjective.mp
        (injective_one_add_smul (hC x (ball_subset_closedBall hx)) ht htC)
    rw [← hstrict.map_nhds_eq_of_surj hsurj]
    exact image_mem_map (isOpen_ball.mem_nhds hx)
  have hclosed : IsClosed ((fun x => x + t • g x) '' closedBall (0 : E) 1) := by
    refine ((isCompact_closedBall (0 : E) 1).image ?_).isClosed
    exact continuous_id.add (continuous_const.smul hgc.continuous)
  have hpre : IsPreconnected (ball (0 : E) 1) := (convex_ball 0 1).isPreconnected
  refine hpre.subset_left_of_subset_union hopen hclosed.isOpen_compl ?_ ?_ ?_
  · rw [Set.disjoint_left]
    rintro y hy hy'
    exact hy' (image_mono ball_subset_closedBall hy)
  · intro y hy
    by_cases hyK : y ∈ (fun x => x + t • g x) '' closedBall (0 : E) 1
    · left
      obtain ⟨x, hx, rfl⟩ := hyK
      refine ⟨x, ?_, rfl⟩
      rw [mem_closedBall_zero_iff] at hx
      rcases hx.lt_or_eq with hlt | heq
      · exact mem_ball_zero_iff.mpr hlt
      · exfalso
        have : x + t • g x = x := by simp [hsph x heq]
        change x + t • g x ∈ ball (0 : E) 1 at hy
        rw [this, mem_ball_zero_iff, heq] at hy
        exact lt_irrefl _ hy
    · right
      exact hyK
  · exact ⟨_, hsub (mem_ball_self one_pos), ⟨0, mem_ball_self one_pos, rfl⟩⟩

/-- Change of variables: the Jacobian determinant of the deformation `x ↦ x + t g x` integrates
to the volume of the unit ball, for small `t ≥ 0`. -/
theorem integral_det_deformation [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {g : E → E} (hgc : ContDiff ℝ 1 g)
    (hball : ∀ x, ‖x‖ ≤ 1 → ‖x + g x‖ ≤ 1) (hsph : ∀ x, ‖x‖ = 1 → g x = 0)
    {C : ℝ} (hC1 : 1 ≤ C) (hC : ∀ x ∈ closedBall (0 : E) 1, ‖fderiv ℝ g x‖ ≤ C)
    {t : ℝ} (ht : 0 ≤ t) (htC : t * C < 1) :
    ∫ x in ball (0 : E) 1, (1 + t • fderiv ℝ g x : E →L[ℝ] E).det ∂μ =
      (μ (ball (0 : E) 1)).toReal := by
  obtain ⟨hinj, himg⟩ := deformation_props hgc hball hsph hC1 hC ht htC
  have hderiv : ∀ x ∈ ball (0 : E) 1, HasFDerivWithinAt (fun x => x + t • g x)
      (1 + t • fderiv ℝ g x : E →L[ℝ] E) (ball (0 : E) 1) x := fun x _ =>
    ((hasFDerivAt_id x).add
      ((hgc.differentiable one_ne_zero x).hasFDerivAt.const_smul t)).hasFDerivWithinAt
  have h1 := lintegral_abs_det_fderiv_eq_addHaar_image μ measurableSet_ball hderiv hinj
  rw [himg] at h1
  have hpos : ∀ x ∈ ball (0 : E) 1, 0 < (1 + t • fderiv ℝ g x : E →L[ℝ] E).det := fun x hx =>
    det_one_add_smul_pos (hC x (ball_subset_closedBall hx)) ht htC
  have hint : IntegrableOn (fun x => (1 + t • fderiv ℝ g x : E →L[ℝ] E).det) (ball (0 : E) 1) μ :=
    ((continuous_det_one_add_smul_fderiv hgc t).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E) 1)).mono_set ball_subset_closedBall
  have h2 : ENNReal.ofReal (∫ x in ball (0 : E) 1, (1 + t • fderiv ℝ g x : E →L[ℝ] E).det ∂μ)
      = μ (ball (0 : E) 1) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx => (hpos x hx).le), ← h1]
    exact setLIntegral_congr_fun measurableSet_ball fun x hx => by
      simp only [abs_of_pos (hpos x hx)]
  rw [← h2, ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_ball fun x hx => (hpos x hx).le

/-- For a `C¹` map `x ↦ x + g x` of a finite-dimensional real inner product space that sends the
closed unit ball into itself and fixes the unit sphere pointwise, the Jacobian determinant
integrates over the unit ball to the volume of the ball: the map has degree one. -/
theorem integral_det_one_add_fderiv_eq [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {g : E → E} (hgc : ContDiff ℝ 1 g)
    (hball : ∀ x, ‖x‖ ≤ 1 → ‖x + g x‖ ≤ 1) (hsph : ∀ x, ‖x‖ = 1 → g x = 0) :
    ∫ x in ball (0 : E) 1, (1 + fderiv ℝ g x : E →L[ℝ] E).det ∂μ = (μ (ball (0 : E) 1)).toReal := by
  obtain ⟨C, hC1, hC⟩ : ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ closedBall (0 : E) 1, ‖fderiv ℝ g x‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
      (hgc.continuous_fderiv one_ne_zero).continuousOn
    exact ⟨max C 1, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩
  have hCpos : 0 < C := lt_of_lt_of_le one_pos hC1
  have hden : (0 : ℝ) < ((finrank ℝ E : ℝ) + 1) * C := by positivity
  let v : Fin (finrank ℝ E + 1) → ℝ := fun i => (i : ℝ) / (((finrank ℝ E : ℝ) + 1) * C)
  have hv : Function.Injective v := by
    intro i j hij
    have h1 : (i : ℝ) = (j : ℝ) := by
      have := congrArg (fun z => z * (((finrank ℝ E : ℝ) + 1) * C)) hij
      simpa [v, div_mul_cancel₀ _ hden.ne'] using this
    exact Fin.ext (by exact_mod_cast h1)
  have hv0 : ∀ i, 0 ≤ v i := fun i => by positivity
  have hvC : ∀ i, v i * C < 1 := by
    intro i
    have hi : (i : ℝ) < (finrank ℝ E : ℝ) + 1 := by exact_mod_cast i.isLt
    have : v i * C = (i : ℝ) / ((finrank ℝ E : ℝ) + 1) := by
      simp only [v]; field_simp
    rw [this, div_lt_one (by positivity)]
    exact hi
  obtain ⟨c, hc1, hc⟩ := exists_det_one_add_eq_sum (E := E) v hv
  have hI : ∀ i, ∫ x in ball (0 : E) 1, (1 + v i • fderiv ℝ g x : E →L[ℝ] E).det ∂μ
      = (μ (ball (0 : E) 1)).toReal := fun i =>
    integral_det_deformation μ hgc hball hsph hC1 hC (hv0 i) (hvC i)
  have hint : ∀ i, IntegrableOn (fun x => (1 + v i • fderiv ℝ g x : E →L[ℝ] E).det)
      (ball (0 : E) 1) μ := fun i =>
    ((continuous_det_one_add_smul_fderiv hgc (v i)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E) 1)).mono_set ball_subset_closedBall
  have hfun : (fun x => (1 + fderiv ℝ g x : E →L[ℝ] E).det)
      = fun x => ∑ i, c i * (1 + v i • fderiv ℝ g x : E →L[ℝ] E).det := funext fun x => hc _
  rw [hfun, integral_finsetSum _ fun i _ => (hint i).const_mul (c i)]
  simp_rw [integral_const_mul, hI, ← Finset.sum_mul, hc1, one_mul]

/-- There is no `C¹` map `x ↦ x + g x` of a finite-dimensional real inner product space that sends
the closed unit ball into the unit sphere and fixes the unit sphere pointwise. -/
theorem not_contDiff_retraction_aux {g : E → E} (hgc : ContDiff ℝ 1 g)
    (hball : ∀ x, ‖x‖ ≤ 1 → ‖x + g x‖ = 1) (hsph : ∀ x, ‖x‖ = 1 → g x = 0) : False := by
  borelize E
  let μ : Measure E := volume
  have h1 : ∫ x in ball (0 : E) 1, (1 + fderiv ℝ g x : E →L[ℝ] E).det ∂μ
      = (μ (ball (0 : E) 1)).toReal :=
    integral_det_one_add_fderiv_eq μ hgc (fun x hx => (hball x hx).le) hsph
  have h2 : ∫ x in ball (0 : E) 1, (1 + fderiv ℝ g x : E →L[ℝ] E).det ∂μ = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hd : HasFDerivAt (fun x => x + g x) (1 + fderiv ℝ g x : E →L[ℝ] E) x :=
      (hasFDerivAt_id x).add (hgc.differentiable one_ne_zero x).hasFDerivAt
    rw [← hd.fderiv]
    apply det_fderiv_eq_zero_of_norm_eq_one hd.differentiableAt
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hball y (mem_ball_zero_iff.mp hy).le
  have hpos : 0 < (μ (ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  linarith

/-- **No-retraction theorem.** No continuous map sends the closed unit ball of a
finite-dimensional real inner product space into the unit sphere while fixing every point of the
sphere. -/
theorem not_exists_retraction {r : E → E} (hr : ContinuousOn r (closedBall (0 : E) 1))
    (hball : ∀ x, ‖x‖ ≤ 1 → ‖r x‖ = 1) (hsph : ∀ x, ‖x‖ = 1 → r x = x) : False := by
  -- radial projection onto the closed unit ball
  have hmaxpos : ∀ x : E, 0 < max 1 ‖x‖ := fun x => lt_of_lt_of_le one_pos (le_max_left _ _)
  have hprojc : Continuous fun x : E => (max 1 ‖x‖)⁻¹ • x :=
    ((continuous_const.max continuous_norm).inv₀ fun x => (hmaxpos x).ne').smul continuous_id
  have hprojmem : ∀ x : E, (max 1 ‖x‖)⁻¹ • x ∈ closedBall (0 : E) 1 := by
    intro x
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hmaxpos x).le,
      inv_mul_le_iff₀ (hmaxpos x), mul_one]
    exact le_max_right _ _
  -- the retraction, extended radially and rescaled by the factor two
  have hRc : Continuous fun x : E => r ((max 1 ‖(2 : ℝ) • x‖)⁻¹ • ((2 : ℝ) • x)) :=
    hr.comp_continuous (hprojc.comp (continuous_const.smul continuous_id)) fun x => hprojmem _
  have hRnorm : ∀ x : E, ‖r ((max 1 ‖(2 : ℝ) • x‖)⁻¹ • ((2 : ℝ) • x))‖ = 1 := fun x =>
    hball _ (mem_closedBall_zero_iff.mp (hprojmem _))
  have hRout : ∀ x : E, 1 / 2 ≤ ‖x‖ →
      r ((max 1 ‖(2 : ℝ) • x‖)⁻¹ • ((2 : ℝ) • x)) = ‖x‖⁻¹ • x := by
    intro x hx
    have hx0 : ‖x‖ ≠ 0 := by linarith
    have h2 : 1 ≤ ‖(2 : ℝ) • x‖ := by
      rw [norm_smul, Real.norm_ofNat]; linarith
    have hp : (max 1 ‖(2 : ℝ) • x‖)⁻¹ • ((2 : ℝ) • x) = ‖x‖⁻¹ • x := by
      rw [max_eq_right h2, norm_smul, Real.norm_ofNat, smul_smul]
      congr 1
      field_simp
    rw [hp]
    apply hsph
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0]
  -- smooth approximation, equal to the radial projection near the unit sphere
  have hsmooth : ContDiffOn ℝ (1 : ℕ∞) (fun x : E => r ((max 1 ‖(2 : ℝ) • x‖)⁻¹ • ((2 : ℝ) • x)))
      {x : E | 1 / 2 < ‖x‖} := by
    have h1 : ContDiffOn ℝ (1 : ℕ∞) (fun x : E => ‖x‖⁻¹ • x) {x : E | 1 / 2 < ‖x‖} := by
      intro x hx
      have hx0 : x ≠ 0 := by
        rintro rfl
        simp only [mem_ofPred_eq, norm_zero] at hx
        linarith
      exact (((contDiffAt_norm ℝ hx0).inv (norm_ne_zero_iff.mpr hx0)).smul
        contDiffAt_id).contDiffWithinAt
    exact h1.congr fun x hx => hRout x (le_of_lt hx)
  obtain ⟨h, hhc, hhd, hheq, -⟩ := hRc.exists_contDiff_approx_and_eqOn (1 : ℕ∞)
    (ε := fun _ => (1 / 2 : ℝ)) continuous_const (fun _ => by norm_num)
    (S := {x : E | 3 / 4 ≤ ‖x‖}) (U := {x : E | 1 / 2 < ‖x‖})
    (isClosed_le continuous_const continuous_norm)
    ((isOpen_lt continuous_const continuous_norm).mem_nhdsSet.mpr fun x hx => by
      simp only [mem_ofPred_eq] at hx ⊢
      linarith) hsmooth
  have hh0 : ∀ x, h x ≠ 0 := by
    intro x hx0
    have h1 := hhd x
    rw [hx0, dist_zero_left, hRnorm] at h1
    norm_num at h1
  have hhc1 : ContDiff ℝ 1 h := by exact_mod_cast hhc
  have hfc : ContDiff ℝ 1 fun x => ‖h x‖⁻¹ • h x :=
    ((hhc1.norm ℝ hh0).inv fun x => norm_ne_zero_iff.mpr (hh0 x)).smul hhc1
  refine not_contDiff_retraction_aux (g := fun x => ‖h x‖⁻¹ • h x - x) (hfc.sub contDiff_id) ?_ ?_
  · intro x _
    rw [add_sub_cancel, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hh0 x))]
  · intro x hx
    have h1 : h x = x := by
      have h2 : h x = r ((max 1 ‖(2 : ℝ) • x‖)⁻¹ • ((2 : ℝ) • x)) :=
        hheq (by simp only [mem_ofPred_eq, hx]; norm_num)
      rw [h2, hRout x (by rw [hx]; norm_num), hx, inv_one, one_smul]
    rw [h1, hx, inv_one, one_smul, sub_self]

/-- **Brouwer's fixed point theorem** for the closed unit ball of a finite-dimensional real inner
product space. -/
theorem exists_fixedPoint_closedBall {f : E → E} (hf : ContinuousOn f (closedBall (0 : E) 1))
    (hmaps : MapsTo f (closedBall (0 : E) 1) (closedBall (0 : E) 1)) :
    ∃ x ∈ closedBall (0 : E) 1, f x = x := by
  by_contra hne
  push Not at hne
  -- the ray from `f x` through `x` leaves the ball at `x + lam x • (x - f x)`
  have hu : ∀ x ∈ closedBall (0 : E) 1, ‖x - f x‖ ^ 2 ≠ 0 := fun x hx =>
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne x hx).symm))
  have hdisc : ∀ x ∈ closedBall (0 : E) 1,
      0 ≤ ⟪x, x - f x⟫ ^ 2 + ‖x - f x‖ ^ 2 * (1 - ‖x‖ ^ 2) := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    have : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    positivity
  set lam : E → ℝ := fun x =>
    (-⟪x, x - f x⟫ + Real.sqrt (⟪x, x - f x⟫ ^ 2 + ‖x - f x‖ ^ 2 * (1 - ‖x‖ ^ 2))) / ‖x - f x‖ ^ 2
    with hlam
  have hucont : ContinuousOn (fun x => x - f x) (closedBall (0 : E) 1) := continuousOn_id.sub hf
  have hacont : ContinuousOn (fun x => ⟪x, x - f x⟫) (closedBall (0 : E) 1) :=
    continuousOn_id.inner hucont
  have hlamcont : ContinuousOn lam (closedBall (0 : E) 1) := by
    refine ContinuousOn.div ?_ (hucont.norm.pow 2) hu
    refine hacont.neg.add (Real.continuous_sqrt.comp_continuousOn ?_)
    exact (hacont.pow 2).add
      ((hucont.norm.pow 2).mul (continuousOn_const.sub (continuousOn_id.norm.pow 2)))
  refine not_exists_retraction (r := fun x => x + lam x • (x - f x))
    (continuousOn_id.add (hlamcont.smul hucont)) ?_ ?_
  · intro x hx
    have hx' : x ∈ closedBall (0 : E) 1 := mem_closedBall_zero_iff.mpr hx
    have hD := hdisc x hx'
    have hU := hu x hx'
    have hsq : Real.sqrt (⟪x, x - f x⟫ ^ 2 + ‖x - f x‖ ^ 2 * (1 - ‖x‖ ^ 2)) ^ 2
        = ⟪x, x - f x⟫ ^ 2 + ‖x - f x‖ ^ 2 * (1 - ‖x‖ ^ 2) := Real.sq_sqrt hD
    have halg : ∀ a U N s : ℝ, U ≠ 0 → s ^ 2 = a ^ 2 + U * (1 - N) →
        N + 2 * ((-a + s) / U * a) + ((-a + s) / U) ^ 2 * U = 1 := by
      intro a U N s hU0 hs
      field_simp
      linear_combination hs
    have key : ‖x + lam x • (x - f x)‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      exact halg _ _ _ _ hU hsq
    have hnn : 0 ≤ ‖x + lam x • (x - f x)‖ := norm_nonneg _
    nlinarith
  · intro x hx
    have hx' : x ∈ closedBall (0 : E) 1 := mem_closedBall_zero_iff.mpr (le_of_eq hx)
    have hfx : ‖f x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmaps hx')
    have ha : 0 ≤ ⟪x, x - f x⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hx]
      have := real_inner_le_norm x (f x)
      rw [hx] at this
      nlinarith
    have hl : lam x = 0 := by
      simp only [hlam, hx]
      rw [show (1 : ℝ) - 1 ^ 2 = 0 by norm_num, mul_zero, add_zero, Real.sqrt_sq ha, neg_add_cancel,
        zero_div]
    simp [hl]

end InnerProduct

end Brouwer
