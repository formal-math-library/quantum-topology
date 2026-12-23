/-
Two Morse functions on the closed ball.
-/
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Slicing.Witnesses.Derivatives
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Slicing

/-!
# Two Morse functions on the closed ball

The height and the squared distance from the centre are Morse functions on the closed unit ball
of `ℝ³`, a manifold with boundary.

## Main results

* `ComplementaryLemmas.TetrahedronBall.isBoundaryMorseOn_height`: the height is a Morse function. Its
  critical points are the two poles, the lower one of type bottom 0 and the upper one of type top 2.
* `ComplementaryLemmas.TetrahedronBall.isBoundaryMorseOn_radius`: half of one plus the squared distance
  from the centre is a Morse function with the centre as only critical point, of type interior 0.
-/

noncomputable section

open Set Manifold EuclideanGeometry
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace ComplementaryLemmas.TetrahedronBall

/-- A vector of norm at most one in the half-space is not the centre of the inversion. -/
theorem ne_pole {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ range (𝓡∂ 3)) : z ≠ ClosedBall.pole 3 := by
  rw [range_modelWithCornersEuclideanHalfSpace] at hz
  exact ClosedBall.ne_pole_of_nonneg hz

/-- The position of a point in its preferred chart. -/
def pos (p : ClosedBall 3) : EuclideanSpace ℝ (Fin 3) := extChartAt (𝓡∂ 3) p p

/-- Positions lie in the half-space. -/
theorem pos_mem (p : ClosedBall 3) : pos p ∈ range (𝓡∂ 3) := mem_range_self _

/-- The coordinate `0` of a position is nonnegative. -/
theorem pos_nonneg (p : ClosedBall 3) : 0 ≤ pos p 0 := by
  have := pos_mem p
  rwa [range_modelWithCornersEuclideanHalfSpace] at this

/-- The boundary points are those with vanishing coordinate `0`. -/
theorem mem_boundary_iff (p : ClosedBall 3) : p ∈ (𝓡∂ 3).boundary (ClosedBall 3) ↔ pos p 0 = 0 := by
  change extChartAt (𝓡∂ 3) p p ∈ frontier (range (𝓡∂ 3)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  exact eq_comm

/-- A point is recovered from its position. -/
theorem chart_symm_pos (p : ClosedBall 3) :
    (chartAt (EuclideanHalfSpace 3) p).symm ((chartAt (EuclideanHalfSpace 3) p) p) = p :=
  (chartAt (EuclideanHalfSpace 3) p).left_inv (mem_chart_source _ p)

/-- Each preferred chart is the inversion, up to a sign. -/
theorem exists_sign (p : ClosedBall 3) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    ∀ y : EuclideanHalfSpace 3,
        ((chartAt (EuclideanHalfSpace 3) p).symm y).val =
        σ • inversion (ClosedBall.pole 3) (Real.sqrt 2) y.1 := by
  rw [ClosedBall.chartAt_eq]
  split_ifs with h
  · refine ⟨-1, Or.inr rfl, fun y => ?_⟩
    rw [ClosedBall.val_chart_symm_apply, neg_one_smul]
    rfl
  · refine ⟨1, Or.inl rfl, fun y => ?_⟩
    rw [ClosedBall.val_chart_symm_apply, one_smul]
    rfl

/-- The inversion exchanges the centre of the ball with the first basis vector. -/
theorem inversion_single : inversion (ClosedBall.pole 3) (Real.sqrt 2) 0 =
    EuclideanSpace.single 0 1 := by
  rw [inversion, dist_eq_norm, zero_sub, norm_neg, ClosedBall.norm_pole, div_one,
    Real.sq_sqrt zero_le_two, vsub_eq_sub, vadd_eq_add, zero_sub]
  simp [ClosedBall.pole, two_smul]

/-- The height of an inverted point. -/
theorem inversion_apply_zero (z : EuclideanSpace ℝ (Fin 3)) :
    inversion (ClosedBall.pole 3) (Real.sqrt 2) z 0 = -1 + 2 * frac 1 z := by
  have h : (ClosedBall.pole 3) 0 = -1 := ClosedBall.pole_apply_zero
  rw [inversion, dist_eq_norm, div_pow, Real.sq_sqrt zero_le_two]
  simp [frac, h]
  ring

/-- The squared norm of an inverted point. -/
theorem norm_inversion_sq {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ ClosedBall.pole 3) :
    ‖inversion (ClosedBall.pole 3) (Real.sqrt 2) z‖ ^ 2 = 1 - 4 * frac 0 z := by
  have hn : ‖z - ClosedBall.pole 3‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hz))
  have h1 : ⟪z, ClosedBall.pole 3⟫ = -z 0 := ClosedBall.inner_pole z
  have h2 : ‖ClosedBall.pole 3‖ = 1 := ClosedBall.norm_pole
  rw [inversion, dist_eq_norm, div_pow, Real.sq_sqrt zero_le_two, vsub_eq_sub, vadd_eq_add,
    norm_add_sq_real, norm_smul, mul_pow, inner_smul_left, inner_sub_left, h1,
    real_inner_self_eq_norm_sq, h2]
  simp [frac]
  field_simp
  ring

/-- The coordinate vectors along the boundary are tangent to every stratum. -/
theorem single_mem_stratumTangent (p : ClosedBall 3) {i : Fin 3} (hi : i ≠ 0) :
    EuclideanSpace.single i (1 : ℝ) ∈ stratumTangent p := fun _ => by simp [hi.symm]

/-- The derivative of `frac` along a coordinate vector of the boundary. -/
theorem dfrac_single (c : ℝ) (z : EuclideanSpace ℝ (Fin 3)) {i : Fin 3} (hi : i ≠ 0) :
    dfrac c z (EuclideanSpace.single i 1) =
      -(2 * (c + z 0) * ((‖z - ClosedBall.pole 3‖ ^ 2) ^ 2)⁻¹ * z i) := by
  rw [dfrac_apply]
  simp [ClosedBall.pole, hi, hi.symm, EuclideanSpace.inner_single_right]

/-! ### The height -/

/-- The height on the ball. -/
def height (x : ClosedBall 3) : ℝ := x.val 0

/-- The height is smooth. -/
theorem contMDiff_height : ContMDiff (𝓡∂ 3) 𝓘(ℝ) ∞ height :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contMDiff.comp ClosedBall.contMDiff_val

/-- The height in the preferred charts. -/
theorem isExpression_height (p : ClosedBall 3) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    IsExpression height p fun z => -σ + 2 * σ * frac 1 z := by
  obtain ⟨σ, hσ, h⟩ := exists_sign p
  refine ⟨σ, hσ, fun y => ?_⟩
  rw [height, h, PiLp.smul_apply, inversion_apply_zero, smul_eq_mul]
  ring

/-- The derivative of the height in a preferred chart. -/
theorem hasFDerivAt_height_expression (σ : ℝ) {z : EuclideanSpace ℝ (Fin 3)} (hz :
    z ≠ ClosedBall.pole 3) :
    HasFDerivAt (fun z => -σ + 2 * σ * frac 1 z) ((2 * σ) • dfrac 1 z) z :=
  ((hasFDerivAt_frac 1 hz).const_mul (2 * σ)).const_add (-σ)

/-- At a critical point of the height on a stratum the position is the origin. -/
theorem pos_eq_zero {p : ClosedBall 3} (hp : IsStratumCriticalPoint height p) : pos p = 0 := by
  obtain ⟨σ, hσ, h⟩ := isExpression_height p
  have hz := ne_pole (pos_mem p)
  have hn : ‖pos p - ClosedBall.pole 3‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hz))
  have hσ0 : 2 * σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have h0 := pos_nonneg p
  have hd : ∀ v ∈ stratumTangent p, dfrac 1 (pos p) v = 0 := by
    intro v hv
    have h1 := hp v hv
    rw [mfderiv_eq h (contMDiff_height.mdifferentiableAt (by simp))
      (hasFDerivAt_height_expression σ hz).differentiableAt] at h1
    have h2 := (hasFDerivAt_height_expression σ hz).fderiv
    have h3 : (2 * σ) * dfrac 1 (pos p) v = 0 := by
      refine Eq.trans ?_ h1
      exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h2).symm
    exact (mul_eq_zero.1 h3).resolve_left hσ0
  have hi : ∀ i : Fin 3, i ≠ 0 → pos p i = 0 := by
    intro i hi
    have h1 := hd _ (single_mem_stratumTangent p hi)
    rw [dfrac_single 1 _ hi, neg_eq_zero] at h1
    refine (mul_eq_zero.1 h1).resolve_left ?_
    have : (1 : ℝ) + pos p 0 ≠ 0 := by positivity
    positivity
  have h00 : pos p 0 = 0 := by
    by_contra hne
    have hint : EuclideanSpace.single 0 (1 : ℝ) ∈ stratumTangent p := fun hb =>
      absurd ((mem_boundary_iff p).1 hb) hne
    have h1 := hd _ hint
    have h2 : ‖pos p - ClosedBall.pole 3‖ ^ 2 = (1 + pos p 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [ClosedBall.pole, hi 1 (by decide), hi 2 (by decide)]
      ring
    have h3 : ⟪pos p - ClosedBall.pole 3, EuclideanSpace.single 0 (1 : ℝ)⟫ = 1 + pos p 0 := by
      simp [ClosedBall.pole, EuclideanSpace.inner_single_right]
      ring
    rw [dfrac_apply, h2, h3] at h1
    have h4 : (1 : ℝ) + pos p 0 ≠ 0 := by positivity
    simp at h1
    field_simp at h1
    norm_num at h1
  ext i
  by_cases h : i = 0
  · rw [h, h00]; rfl
  · rw [hi i h]; rfl

/-- At a point of position `0` the height is `1` or `-1`, and it is the sign of the chart. -/
theorem isExpression_height_of_pos_eq_zero {p : ClosedBall 3} (hp : pos p = 0) :
    (height p = 1 ∨ height p = -1) ∧
      IsExpression height p fun z => -height p + 2 * height p * frac 1 z := by
  obtain ⟨σ, hσ, h⟩ := isExpression_height p
  have h5 : height p = σ := by
    have := h ((chartAt (EuclideanHalfSpace 3) p) p)
    rw [chart_symm_pos] at this
    rw [this]
    change -σ + 2 * σ * frac 1 (pos p) = σ
    rw [hp]
    simp [frac, ClosedBall.norm_pole]
    ring
  rw [h5]
  exact ⟨hσ, h⟩

/-- The Hessian of the height at a point of position `0`. -/
theorem hessian_height {p : ClosedBall 3} (hp : pos p = 0) (v w : EuclideanSpace ℝ (Fin 3)) :
    hessian (𝓡∂ 3) height p v w = height p * (8 * (v 0 * w 0) - 4 * ⟪v, w⟫) := by
  have h := (isExpression_height_of_pos_eq_zero hp).2
  set σ := height p with hσ
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ≠ ClosedBall.pole 3 := hp ▸ ne_pole (pos_mem p)
  have h2 : fderiv ℝ (fun z => -σ + 2 * σ * frac 1 z) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 3))]
      fun z => (2 * σ) • fderiv ℝ (frac 1) z := by
    filter_upwards [isOpen_ne.mem_nhds h0] with z hz
    rw [(hasFDerivAt_height_expression σ hz).fderiv, (hasFDerivAt_frac 1 hz).fderiv]
  have h3 : DifferentiableAt ℝ (fderiv ℝ (frac 1)) (0 : EuclideanSpace ℝ (Fin 3)) :=
    ((contDiffAt_frac 1 h0).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h4 :
      DifferentiableAt ℝ (fderiv ℝ (fun z => -σ + 2 * σ * frac 1 z)) (0 :
      EuclideanSpace ℝ (Fin 3)) :=
    (h3.const_smul (2 * σ)).congr_of_eventuallyEq h2
  have hp' : extChartAt (𝓡∂ 3) p p = 0 := hp
  rw [hessian_eq h (fun z hz => (hasFDerivAt_height_expression σ (ne_pole hz)).differentiableAt)
    (by rwa [hp']), hp', h2.fderiv_eq, fderiv_fun_const_smul h3]
  change (2 * σ) * fderiv ℝ (fderiv ℝ (frac 1)) 0 v w = _
  have h6 : ∀ u : EuclideanSpace ℝ (Fin 3), ⟪ClosedBall.pole 3, u⟫ = -u 0 := fun u => by
    rw [real_inner_comm]
    exact ClosedBall.inner_pole u
  rw [fderiv_fderiv_frac 1 h0]
  simp [ClosedBall.norm_pole, h6]
  ring

/-- The derivative of the height into the ball at a point of position `0`. -/
theorem mfderiv_height {p : ClosedBall 3} (hp : pos p = 0) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ) height p (EuclideanSpace.single 0 1) = (-2 * height p : ℝ) := by
  have h := (isExpression_height_of_pos_eq_zero hp).2
  set σ := height p with hσ
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ≠ ClosedBall.pole 3 := hp ▸ ne_pole (pos_mem p)
  have hp' : extChartAt (𝓡∂ 3) p p = 0 := hp
  rw [mfderiv_eq h (contMDiff_height.mdifferentiableAt (by simp))
    (by rw [hp']; exact (hasFDerivAt_height_expression σ h0).differentiableAt), hp',
    (hasFDerivAt_height_expression σ h0).fderiv]
  change (2 * σ) * dfrac 1 0 (EuclideanSpace.single 0 1) = _
  rw [dfrac_apply]
  simp [ClosedBall.pole]
  ring

/-- A point of position `0` is the pole of the sphere with its height. -/
theorem val_eq_of_pos_eq_zero {p : ClosedBall 3} (hp : pos p = 0) :
    p.val = height p • EuclideanSpace.single 0 1 := by
  obtain ⟨σ, hσ, h⟩ := exists_sign p
  have h1 := h ((chartAt (EuclideanHalfSpace 3) p) p)
  rw [chart_symm_pos] at h1
  have h2 : ((chartAt (EuclideanHalfSpace 3) p) p).1 = 0 := hp
  rw [h2] at h1
  rw [inversion_single] at h1
  have h4 : height p = σ := by rw [height, h1]; simp
  rw [h4, h1]

/-- The poles have position `0`. -/
theorem pos_eq_zero_of_height {p : ClosedBall 3} (hp : height p = 1 ∨ height p = -1) :
    pos p = 0 := by
  have hn := p.norm_val_le
  have h1 : ‖p.val‖ ^ 2 = p.val 0 ^ 2 + p.val 1 ^ 2 + p.val 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
  have h2 : p.val 0 ^ 2 = 1 := by
    rcases hp with h | h <;> rw [height] at h <;> rw [h] <;> norm_num
  have h3 : ‖p.val‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hn
  have h4 : p.val 1 = 0 := by nlinarith [sq_nonneg (p.val 1), sq_nonneg (p.val 2)]
  have h5 : p.val 2 = 0 := by nlinarith [sq_nonneg (p.val 1), sq_nonneg (p.val 2)]
  have hv : p.val = height p • EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp [height, h4, h5]
  have hz : inversion (ClosedBall.pole 3) (Real.sqrt 2) (-ClosedBall.pole 3) = 0 := by
    have : dist (-ClosedBall.pole 3) (ClosedBall.pole 3) = 2 := by
      rw [dist_eq_norm, ← neg_add', norm_neg, ← two_smul ℝ, norm_smul, ClosedBall.norm_pole]
      norm_num
    rw [inversion, this, div_pow, Real.sq_sqrt zero_le_two, vsub_eq_sub, vadd_eq_add, ← neg_add',
      ← two_smul ℝ, smul_neg, smul_smul]
    norm_num
  change ((chartAt (EuclideanHalfSpace 3) p) p).1 = 0
  have hsrc := mem_chart_source (EuclideanHalfSpace 3) p
  rw [ClosedBall.chartAt_eq] at hsrc ⊢
  rcases hp with h | h
  · have hne : p.val ≠ ClosedBall.pole 3 := fun h' => by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h'
      simp only [ClosedBall.pole_apply_zero] at this
      rw [height] at h
      linarith
    rw [if_neg hne] at hsrc ⊢
    rw [ClosedBall.val_chart_apply _ hsrc, ← hz]
    congr 1
    rw [hv, h]
    simp [ClosedBall.pole]
  · have he : p.val = ClosedBall.pole 3 := by
      rw [hv, h]
      simp [ClosedBall.pole]
    rw [if_pos he] at hsrc ⊢
    rw [ClosedBall.val_chart_apply _ hsrc, ← hz]
    congr 1
    rw [he]
    rfl

/-- The poles lie on the boundary sphere, and the vectors tangent to the stratum there are those
with vanishing coordinate `0`. -/
theorem mem_stratumTangent_iff {p : ClosedBall 3} (hp : pos p = 0) (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ stratumTangent p ↔ v 0 = 0 :=
  ⟨fun h => h ((mem_boundary_iff p).2 (by rw [hp]; rfl)), fun h _ => h⟩

/-- **The height is a Morse function on the ball.** -/
theorem isBoundaryMorseOn_height : IsBoundaryMorseOn univ height := by
  refine ⟨contMDiff_height, fun p _ hp => ⟨fun _ => ?_, fun v hv h => ?_⟩, fun p hp q hq h => ?_⟩
  · have h0 := pos_eq_zero hp
    rw [mfderiv_height h0]
    change (-2 * height p : ℝ) ≠ 0
    rcases (isExpression_height_of_pos_eq_zero h0).1 with h | h <;> rw [h] <;> norm_num
  · have h0 := pos_eq_zero hp
    have h1 := h v hv
    rw [hessian_height h0, (mem_stratumTangent_iff h0 v).1 hv, real_inner_self_eq_norm_sq] at h1
    rcases (isExpression_height_of_pos_eq_zero h0).1 with h | h <;> rw [h] at h1 <;>
      simpa using h1
  · exact ClosedBall.ext (by
      rw [val_eq_of_pos_eq_zero (pos_eq_zero hp.2), val_eq_of_pos_eq_zero (pos_eq_zero hq.2), h])

/-- The poles are critical for the height on the boundary sphere. -/
theorem isStratumCriticalPoint_height {p : ClosedBall 3} (hp : pos p = 0) :
    IsStratumCriticalPoint height p := by
  intro v hv
  have h := (isExpression_height_of_pos_eq_zero hp).2
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ≠ ClosedBall.pole 3 := hp ▸ ne_pole (pos_mem p)
  have hp' : extChartAt (𝓡∂ 3) p p = 0 := hp
  rw [mfderiv_eq h (contMDiff_height.mdifferentiableAt (by simp))
    (by rw [hp']; exact (hasFDerivAt_height_expression _ h0).differentiableAt), hp',
    (hasFDerivAt_height_expression _ h0).fderiv]
  change (2 * height p) * dfrac 1 0 v = 0
  have h6 : ⟪ClosedBall.pole 3, v⟫ = -v 0 := by
    rw [real_inner_comm]
    exact ClosedBall.inner_pole v
  rw [dfrac_apply]
  simp [h6, (mem_stratumTangent_iff hp v).1 hv]

/-- The critical points of the height are the two poles. -/
theorem isStratumCriticalPoint_height_iff (p : ClosedBall 3) :
    IsStratumCriticalPoint height p ↔ height p = 1 ∨ height p = -1 :=
  ⟨fun h => (isExpression_height_of_pos_eq_zero (pos_eq_zero h)).1,
    fun h => isStratumCriticalPoint_height (pos_eq_zero_of_height h)⟩

/-- The plane of the vectors with vanishing coordinate `0`. -/
def plane : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap

/-- The plane has dimension two. -/
theorem finrank_plane : Module.finrank ℝ plane = 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap
  have h1 : LinearMap.range
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap =
          ⊤ :=
    LinearMap.range_eq_top.2 fun c => ⟨EuclideanSpace.single 0 c, by simp⟩
  rw [h1, finrank_top, finrank_euclideanSpace_fin, Module.finrank_self] at h
  unfold plane
  omega

/-- The upper pole is a critical point of type top 2: a maximum on the sphere at which the height
decreases into the ball. -/
theorem hasCriticalPointType_height_top {p : ClosedBall 3} (hp : height p = 1) :
    HasCriticalPointType height p (.top 2) := by
  have h0 := pos_eq_zero_of_height (Or.inl hp)
  refine ⟨(mem_boundary_iff p).2 (by rw [h0]; rfl), isStratumCriticalPoint_height h0, ?_, ?_⟩
  · refine IsGreatest.csSup_eq ⟨⟨plane, fun v hv => (mem_stratumTangent_iff h0 v).2 hv,
      finrank_plane, fun v hv hv0 => ?_⟩, ?_⟩
    · rw [hessian_height h0, hp, real_inner_self_eq_norm_sq]
      have h1 : v 0 = 0 := hv
      have h2 : 0 < ‖v‖ ^ 2 := by positivity
      rw [h1]
      linarith
    · rintro n ⟨V, hV, rfl, -⟩
      exact (Submodule.finrank_mono fun v hv => (mem_stratumTangent_iff h0 v).1 (hV hv)).trans
        finrank_plane.le
  · rw [mfderiv_height h0, hp]
    norm_num

/-- The lower pole is a critical point of type bottom 0: a minimum on the sphere at which the
height increases into the ball. -/
theorem hasCriticalPointType_height_bottom {p : ClosedBall 3} (hp : height p = -1) :
    HasCriticalPointType height p (.bottom 0) := by
  have h0 := pos_eq_zero_of_height (Or.inr hp)
  refine ⟨(mem_boundary_iff p).2 (by rw [h0]; rfl), isStratumCriticalPoint_height h0, ?_, ?_⟩
  · refine IsGreatest.csSup_eq ⟨⟨⊥, fun v hv => (mem_stratumTangent_iff h0 v).2 ?_, by simp,
      fun v hv hv0 => absurd ((Submodule.mem_bot ℝ).1 hv) hv0⟩, ?_⟩
    · rw [(Submodule.mem_bot ℝ).1 hv]
      rfl
    · rintro n ⟨V, hV, rfl, hneg⟩
      suffices V = ⊥ by simp [this]
      refine (Submodule.eq_bot_iff V).2 fun v hv => ?_
      by_contra hv0
      have h1 := hneg v hv hv0
      rw [hessian_height h0, hp, real_inner_self_eq_norm_sq,
        (mem_stratumTangent_iff h0 v).1 (hV hv)] at h1
      have h2 : 0 < ‖v‖ ^ 2 := by positivity
      linarith
  · rw [mfderiv_height h0, hp]
    norm_num

/-! ### The squared distance from the centre -/

/-- Half of one plus the squared distance from the centre: a function with values in `[1/2, 1]`. -/
def radius (x : ClosedBall 3) : ℝ := (1 + ‖x.val‖ ^ 2) / 2

/-- The radius function is smooth. -/
theorem contMDiff_radius : ContMDiff (𝓡∂ 3) 𝓘(ℝ) ∞ radius := by
  have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => (1 + ‖v‖ ^ 2) / 2 :=
    (contDiff_const.add (contDiff_id.norm_sq ℝ)).div_const 2
  exact h.contMDiff.comp ClosedBall.contMDiff_val

/-- The radius function in the preferred charts. -/
theorem isExpression_radius (p : ClosedBall 3) :
    IsExpression radius p fun z => 1 + -2 * frac 0 z := by
  obtain ⟨σ, hσ, h⟩ := exists_sign p
  intro y
  have h1 : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  rw [radius, h, norm_smul, h1, one_mul, norm_inversion_sq (ClosedBall.ne_pole_of_nonneg y.2)]
  ring

/-- The derivative of the radius function in the preferred charts. -/
theorem hasFDerivAt_radius_expression {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ ClosedBall.pole 3) :
    HasFDerivAt (fun z => 1 + -2 * frac 0 z) ((-2 : ℝ) • dfrac 0 z) z :=
  ((hasFDerivAt_frac 0 hz).const_mul (-2)).const_add 1

/-- The derivative of the radius function. -/
theorem mfderiv_radius (p : ClosedBall 3) (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ) radius p v = (-2 * dfrac 0 (pos p) v : ℝ) := by
  have hz := ne_pole (pos_mem p)
  rw [mfderiv_eq (isExpression_radius p) (contMDiff_radius.mdifferentiableAt (by simp))
    (hasFDerivAt_radius_expression hz).differentiableAt]
  exact congrArg (fun L :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) (hasFDerivAt_radius_expression hz).fderiv

/-- At an interior critical point of the radius function the position is the first basis vector. -/
theorem pos_eq_single {p : ClosedBall 3} (hi : p ∉ (𝓡∂ 3).boundary (ClosedBall 3))
    (hp : IsStratumCriticalPoint radius p) : pos p = EuclideanSpace.single 0 1 := by
  have h0 : 0 < pos p 0 := (pos_nonneg p).lt_of_ne fun h => hi ((mem_boundary_iff p).2 h.symm)
  have hn : ‖pos p - ClosedBall.pole 3‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 (ne_pole (pos_mem p))))
  have hd : ∀ v : EuclideanSpace ℝ (Fin 3), dfrac 0 (pos p) v = 0 := fun v => by
    have h1 := hp v fun hb => absurd hb hi
    rw [mfderiv_radius] at h1
    exact (mul_eq_zero.1 (show (-2 * dfrac 0 (pos p) v : ℝ) = 0 from h1)).resolve_left
      (by norm_num)
  have hi : ∀ i : Fin 3, i ≠ 0 → pos p i = 0 := by
    intro i hi
    have h1 := hd (EuclideanSpace.single i 1)
    rw [dfrac_single 0 _ hi, neg_eq_zero] at h1
    refine (mul_eq_zero.1 h1).resolve_left ?_
    rw [zero_add]
    positivity
  have h1 := hd (EuclideanSpace.single 0 1)
  have h2 : ‖pos p - ClosedBall.pole 3‖ ^ 2 = (1 + pos p 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [ClosedBall.pole, hi 1 (by decide), hi 2 (by decide)]
    ring
  have h3 : ⟪pos p - ClosedBall.pole 3, EuclideanSpace.single 0 (1 : ℝ)⟫ = 1 + pos p 0 := by
    simp [ClosedBall.pole, EuclideanSpace.inner_single_right]
    ring
  rw [dfrac_apply, h2, h3] at h1
  have h4 : (1 : ℝ) + pos p 0 ≠ 0 := by positivity
  simp at h1
  field_simp at h1
  have h5 : pos p 0 = 1 := by linarith
  ext i
  fin_cases i
  · simp [h5]
  · simp [hi 1 (by decide)]
  · simp [hi 2 (by decide)]

/-- The centre of the ball is the only point whose position is the first basis vector. -/
theorem pos_eq_single_iff (p : ClosedBall 3) :
    pos p = EuclideanSpace.single 0 1 ↔ p.val = 0 := by
  constructor
  · intro hp
    obtain ⟨σ, hσ, h⟩ := exists_sign p
    have h1 := h ((chartAt (EuclideanHalfSpace 3) p) p)
    rw [chart_symm_pos] at h1
    have h2 : ((chartAt (EuclideanHalfSpace 3) p) p).1 = EuclideanSpace.single 0 1 := hp
    rw [h1, h2, ← inversion_single, inversion_inversion _ ClosedBall.sqrt_two_ne_zero, smul_zero]
  · intro hp
    have hne : p.val ≠ ClosedBall.pole 3 := fun h => by
      have := ClosedBall.norm_pole (n := 3)
      rw [← h, hp, norm_zero] at this
      exact zero_ne_one this
    change ((chartAt (EuclideanHalfSpace 3) p) p).1 = _
    have hsrc := mem_chart_source (EuclideanHalfSpace 3) p
    rw [ClosedBall.chartAt_eq, if_neg hne] at hsrc ⊢
    rw [ClosedBall.val_chart_apply _ hsrc, hp, map_zero, inversion_single]

/-- The Hessian of the radius function at the centre. -/
theorem hessian_radius {p : ClosedBall 3} (hp : pos p = EuclideanSpace.single 0 1) (v w :
    EuclideanSpace ℝ (Fin 3)) :
    hessian (𝓡∂ 3) radius p v w = 4⁻¹ * ⟪v, w⟫ := by
  have h0 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) ≠ ClosedBall.pole 3 :=
      hp ▸ ne_pole (pos_mem p)
  have h2 :
      fderiv ℝ (fun z => 1 + -2 * frac 0 z) =ᶠ[𝓝 (EuclideanSpace.single 0 1 :
      EuclideanSpace ℝ (Fin 3))]
      fun z => (-2 : ℝ) • fderiv ℝ (frac 0) z := by
    filter_upwards [isOpen_ne.mem_nhds h0] with z hz
    rw [(hasFDerivAt_radius_expression hz).fderiv, (hasFDerivAt_frac 0 hz).fderiv]
  have h3 :
      DifferentiableAt ℝ (fderiv ℝ (frac 0)) (EuclideanSpace.single 0 1 :
      EuclideanSpace ℝ (Fin 3)) :=
    ((contDiffAt_frac 0 h0).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h4 : DifferentiableAt ℝ (fderiv ℝ (fun z => 1 + -2 * frac 0 z))
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) :=
          (h3.const_smul (-2 : ℝ)).congr_of_eventuallyEq h2
  have hp' : extChartAt (𝓡∂ 3) p p = EuclideanSpace.single 0 1 := hp
  rw [hessian_eq (isExpression_radius p)
    (fun z hz => (hasFDerivAt_radius_expression (ne_pole hz)).differentiableAt)
    (by rwa [hp']), hp', h2.fderiv_eq, fderiv_fun_const_smul h3]
  change -2 * fderiv ℝ (fderiv ℝ (frac 0)) (EuclideanSpace.single 0 1) v w = _
  have h5 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) - ClosedBall.pole 3 =
      (2 : ℝ) • EuclideanSpace.single 0 1 := by
    simp [ClosedBall.pole, two_smul]
  have h6 : ∀ u : EuclideanSpace ℝ (Fin 3), ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)),
      u⟫ = u 0 := fun u => by
    simp [EuclideanSpace.inner_single_left]
  rw [fderiv_fderiv_frac 0 h0, h5]
  simp only [inner_smul_left, h6, norm_smul]
  simp
  ring

/-- The points of the ball at which the radius function is less than one are inner points. -/
theorem notMem_boundary {p : ClosedBall 3} (hp : radius p < 1) :
    p ∉ (𝓡∂ 3).boundary (ClosedBall 3) := by
  rw [ClosedBall.boundary_eq]
  intro h
  have h1 : ‖p.val‖ = 1 := h
  rw [radius, h1] at hp
  norm_num at hp

/-- The centre is critical for the radius function. -/
theorem isStratumCriticalPoint_radius {p : ClosedBall 3} (hp : p.val = 0) :
    IsStratumCriticalPoint radius p := by
  intro v _
  rw [mfderiv_radius, (pos_eq_single_iff p).2 hp]
  change (-2 * dfrac 0 (EuclideanSpace.single 0 1) v : ℝ) = 0
  have h5 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) - ClosedBall.pole 3 =
      (2 : ℝ) • EuclideanSpace.single 0 1 := by
    simp [ClosedBall.pole, two_smul]
  have h6 : ∀ u : EuclideanSpace ℝ (Fin 3), ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)),
      u⟫ = u 0 := fun u => by
    simp [EuclideanSpace.inner_single_left]
  rw [dfrac_apply, h5]
  simp only [inner_smul_left, h6, norm_smul]
  simp
  ring

/-- The centre is the only critical point of the radius function inside the ball. -/
theorem val_eq_zero_of_isStratumCriticalPoint {p : ClosedBall 3} (hp : radius p < 1)
    (h : IsStratumCriticalPoint radius p) : p.val = 0 :=
  (pos_eq_single_iff p).1 (pos_eq_single (notMem_boundary hp) h)

/-- Inside the ball the radius function has the centre as only critical point. -/
theorem isStratumCriticalPoint_radius_iff {p : ClosedBall 3} (hp : p ∈ radius ⁻¹' Ioo 0 1) :
    IsStratumCriticalPoint radius p ↔ p.val = 0 :=
  ⟨val_eq_zero_of_isStratumCriticalPoint hp.2, isStratumCriticalPoint_radius⟩

/-- **The radius function is a Morse function inside the ball.** -/
theorem isBoundaryMorseOn_radius : IsBoundaryMorseOn (radius ⁻¹' Ioo 0 1) radius := by
  refine ⟨contMDiff_radius, fun p hr hp => ⟨fun hb => absurd hb (notMem_boundary hr.2),
    fun v _ h => ?_⟩, fun p hp q hq _ => ?_⟩
  · have h1 := h v fun hb => absurd hb (notMem_boundary hr.2)
    rw [hessian_radius (pos_eq_single (notMem_boundary hr.2) hp), real_inner_self_eq_norm_sq] at h1
    simpa using h1
  · exact ClosedBall.ext ((val_eq_zero_of_isStratumCriticalPoint hp.1.2 hp.2).trans
      (val_eq_zero_of_isStratumCriticalPoint hq.1.2 hq.2).symm)

/-- The centre is a critical point of type interior 0. -/
theorem hasCriticalPointType_radius {p : ClosedBall 3} (hp : p.val = 0) :
    HasCriticalPointType radius p (.interior 0) := by
  refine ⟨?_, isStratumCriticalPoint_radius hp, ?_⟩
  · rw [ClosedBall.interior_eq]
    change ‖p.val‖ < 1
    rw [hp, norm_zero]
    exact one_pos
  · refine IsGreatest.csSup_eq ⟨⟨⊥, fun v hv _ => ?_, by simp,
      fun v hv hv0 => absurd ((Submodule.mem_bot ℝ).1 hv) hv0⟩, ?_⟩
    · rw [(Submodule.mem_bot ℝ).1 hv]
      rfl
    · rintro n ⟨V, -, rfl, hneg⟩
      suffices V = ⊥ by simp [this]
      refine (Submodule.eq_bot_iff V).2 fun v hv => ?_
      by_contra hv0
      have h1 := hneg v hv hv0
      rw [hessian_radius ((pos_eq_single_iff p).2 hp), real_inner_self_eq_norm_sq] at h1
      have h2 : 0 < ‖v‖ ^ 2 := by positivity
      linarith

end ComplementaryLemmas.TetrahedronBall
