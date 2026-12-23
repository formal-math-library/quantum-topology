import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The regions of the handles

On `U × ℝ × ℝ × W` let `Q = σ (-|u|² + |b|²)`, `b = (b₀, b₁, w)`, and let `G (u, b)` be the
flattened height `H (|u| b)` of a solid torus of `ℝ × ℝ × W` round a circle through `0`, less
`1/2`.  The region `G ≤ 1`, `|Q| ≤ 1` is compact, and `(G, Q)` is submersive along it where
`|G| ≤ 1/4`: the flow `(u e^{-a}, b e^a)` keeps `|u| b` and moves `Q`.

## Main results

* `HigherBord.TorusHandle.contDiff_comp_norm_smul`: composites with `(u, b) ↦ |u| b`.
* `HigherBord.TorusHandle.isCompact_handleRegion`, `HigherBord.TorusHandle.surjective_handle`.
-/

open Set Filter Function
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace HigherBord.TorusHandle

variable {U B W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- A function that is constant near `0` has a smooth composite with `(u, b) ↦ |u| b`. -/
theorem contDiff_comp_norm_smul {G : B → ℝ} (hG : ContDiff ℝ ∞ G)
    (h0 : ∀ᶠ x in 𝓝 (0 : B), G x = G 0) :
    ContDiff ℝ ∞ fun q : U × B => G (‖q.1‖ • q.2) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  rcases eq_or_ne q.1 0 with hq | hq
  · have hc : Continuous fun q : U × B => ‖q.1‖ • q.2 := by fun_prop
    exact contDiffAt_const.congr_of_eventuallyEq
      ((hc.tendsto' q 0 (by simp [hq])).eventually h0)
  · exact hG.contDiffAt.comp q ((contDiffAt_fst.norm ℝ hq).smul contDiffAt_snd)

/-- The height of the solid torus round the circle through `0` of centre `(1, 0, 0)`. -/
def ringHeight (x : ℝ × ℝ × W) : ℝ := ((x.1 - 1) ^ 2 + x.2.1 ^ 2 - 1) ^ 2 + ‖x.2.2‖ ^ 2

/-- The height of the solid torus made constant near `0`. -/
def flatHeight (x : ℝ × ℝ × W) : ℝ :=
  Real.smoothTransition (16 * ringHeight x - 2) * ringHeight x - 1 / 2

theorem contDiff_ringHeight : ContDiff ℝ ∞ (ringHeight (W := W)) :=
  ((((contDiff_fst.sub contDiff_const).pow 2).add ((contDiff_fst.comp contDiff_snd).pow 2)).sub
    contDiff_const |>.pow 2).add ((contDiff_snd.comp contDiff_snd).norm_sq ℝ)

theorem contDiff_flatHeight : ContDiff ℝ ∞ (flatHeight (W := W)) :=
  ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_ringHeight).sub
    contDiff_const)).mul contDiff_ringHeight).sub contDiff_const

variable {x : ℝ × ℝ × W}

omit [InnerProductSpace ℝ W] in
theorem ringHeight_nonneg : 0 ≤ ringHeight x := by unfold ringHeight; positivity

omit [InnerProductSpace ℝ W] in
theorem flatHeight_eq (h : 3 / 16 ≤ ringHeight x) : flatHeight x = ringHeight x - 1 / 2 := by
  rw [flatHeight, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

omit [InnerProductSpace ℝ W] in
theorem neg_half_le_flatHeight : -(1 / 2) ≤ flatHeight x := by
  have := mul_nonneg (Real.smoothTransition.nonneg (16 * ringHeight x - 2))
    (ringHeight_nonneg (x := x))
  rw [flatHeight]; linarith

omit [InnerProductSpace ℝ W] in
theorem flatHeight_zero_nhds :
    ∀ᶠ y in 𝓝 (0 : ℝ × ℝ × W), flatHeight y = flatHeight (0 : ℝ × ℝ × W) := by
  have h : Continuous (ringHeight (W := W)) := by unfold ringHeight; fun_prop
  filter_upwards [(h.tendsto' 0 0 (by simp [ringHeight])).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 8)] with y hy
  rw [flatHeight, Real.smoothTransition.zero_of_nonpos (by linarith : 16 * ringHeight y - 2 ≤ 0)]
  simp [flatHeight, ringHeight]

omit [InnerProductSpace ℝ W] in
theorem ringHeight_bounds_of_abs_le (h : |flatHeight x| ≤ 1 / 4) :
    1 / 4 ≤ ringHeight x ∧ ringHeight x ≤ 3 / 4 := by
  have h' := abs_le.1 h
  have h1 : 1 / 4 ≤ ringHeight x := by
    by_contra hlt
    have hle : Real.smoothTransition (16 * ringHeight x - 2) * ringHeight x ≤ ringHeight x :=
      mul_le_of_le_one_left ringHeight_nonneg (Real.smoothTransition.le_one _)
    rw [flatHeight] at h'
    linarith [not_le.1 hlt]
  rw [flatHeight_eq (by linarith)] at h'
  exact ⟨h1, by linarith⟩

omit [InnerProductSpace ℝ W] in
theorem norm_le_of_flatHeight_le (h : flatHeight x ≤ 1) : ‖x‖ ≤ 4 := by
  have h1 : ringHeight x ≤ 3 / 2 := by
    by_contra hlt
    rw [flatHeight_eq (by linarith [not_le.1 hlt])] at h
    linarith [not_le.1 hlt]
  obtain ⟨x₀, x₁, w⟩ := x
  simp only [ringHeight] at h1
  have hA : (x₀ - 1) ^ 2 + x₁ ^ 2 ≤ 9 / 4 := by nlinarith [sq_nonneg ‖w‖]
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, ?_⟩
  nlinarith [sq_nonneg ((x₀ - 1) ^ 2 + x₁ ^ 2 - 1), norm_nonneg w]

/-- The levels of the flattened height in `[-1/4, 1/4]` are regular. -/
theorem fderiv_flatHeight_ne_zero (h : |flatHeight x| ≤ 1 / 4) :
    fderiv ℝ (flatHeight (W := W)) x ≠ 0 := by
  intro h0
  obtain ⟨h1, h2⟩ := ringHeight_bounds_of_abs_le h
  have hphi : HasDerivAt (fun r : ℝ => Real.smoothTransition (16 * r - 2) * r - 1 / 2) 1
      (ringHeight x) := by
    have hev : (fun r : ℝ => Real.smoothTransition (16 * r - 2) * r - 1 / 2) =ᶠ[𝓝 (ringHeight x)]
        fun r => r - 1 / 2 := by
      filter_upwards [eventually_gt_nhds (show (3 / 16 : ℝ) < ringHeight x by linarith)] with r hr
      rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
    exact ((hasDerivAt_id _).sub_const _).congr_of_eventuallyEq hev
  have hd : HasFDerivAt (flatHeight (W := W)) (fderiv ℝ ringHeight x) x := by
    have h' := hphi.comp_hasFDerivAt x
      ((contDiff_ringHeight.differentiable (by simp)) x).hasFDerivAt
    rwa [one_smul] at h'
  rw [hd.fderiv] at h0
  have e0 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).sub_const 1).pow 2
  have e1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x.2)).comp x hasFDerivAt_snd).pow 2
  have e2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := x.2)).comp x hasFDerivAt_snd).norm_sq
  have e : HasFDerivAt (ringHeight (W := W)) _ x :=
    (((e0.add e1).sub_const 1).pow 2).add e2
  have key := DFunLike.congr_fun (e.fderiv.symm.trans h0)
  have k0 := key (x.1 - 1, x.2.1, 0)
  have k2 := key (0, 0, x.2.2)
  simp at k0 k2
  rw [ringHeight, k2] at h1 h2
  simp only [norm_zero] at h1 h2
  rcases eq_or_ne ((x.1 - 1) ^ 2 + x.2.1 ^ 2 - 1) 0 with hA | hA
  · rw [hA] at h1; norm_num at h1
  · have : (x.1 - 1) ^ 2 + x.2.1 ^ 2 = 0 := by
      have : ((x.1 - 1) ^ 2 + x.2.1 ^ 2 - 1) * ((x.1 - 1) ^ 2 + x.2.1 ^ 2) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hA
    rw [this] at h2
    norm_num at h2

/-! ### The region of a handle -/

/-- The quadratic function of a handle. -/
def handleQ (σ : ℝ) (q : U × (ℝ × ℝ × W)) : ℝ :=
  σ * (-‖q.1‖ ^ 2 + (q.2.1 ^ 2 + q.2.2.1 ^ 2 + ‖q.2.2.2‖ ^ 2))

/-- The function cutting off a handle. -/
def handleG (q : U × (ℝ × ℝ × W)) : ℝ := flatHeight (‖q.1‖ • q.2)

theorem contDiff_handleQ (σ : ℝ) : ContDiff ℝ ∞ (handleQ (U := U) (W := W) σ) := by
  have h : ContDiff ℝ ∞ fun q : U × (ℝ × ℝ × W) => q.2 := contDiff_snd
  exact contDiff_const.mul ((contDiff_fst.norm_sq ℝ).neg.add
    (((h.fst.pow 2).add (h.snd.fst.pow 2)).add (h.snd.snd.norm_sq ℝ)))

theorem contDiff_handleG : ContDiff ℝ ∞ (handleG (U := U) (W := W)) :=
  contDiff_comp_norm_smul contDiff_flatHeight flatHeight_zero_nhds

omit [InnerProductSpace ℝ U] in
theorem neg_half_le_handleG (q : U × (ℝ × ℝ × W)) : -(1 / 2) ≤ handleG q := neg_half_le_flatHeight

variable {σ : ℝ} {q : U × (ℝ × ℝ × W)}

omit [InnerProductSpace ℝ U] in
/-- The bound on the first coordinate in the region. -/
theorem sq_norm_le_of_mem (hσ : σ ^ 2 = 1) (h : handleG q ≤ 1) :
    ‖q.1‖ ^ 2 * ‖q.1‖ ^ 2 ≤ |handleQ σ q| * ‖q.1‖ ^ 2 + 48 := by
  obtain ⟨u, b₀, b₁, w⟩ := q
  have hn := norm_le_of_flatHeight_le h
  simp only [Prod.smul_mk, smul_eq_mul, Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_mul,
    abs_norm, norm_smul] at hn
  obtain ⟨h0, h1, h2⟩ := hn
  have hQ : -(-‖u‖ ^ 2 + (b₀ ^ 2 + b₁ ^ 2 + ‖w‖ ^ 2)) ≤ |handleQ σ (u, b₀, b₁, w)| := by
    have hσ' : |σ| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg σ) zero_le_one, sq_abs, hσ, one_pow]
    simp only [handleQ, abs_mul, hσ', one_mul]
    exact neg_le_abs _
  have g0 : ‖u‖ ^ 2 * b₀ ^ 2 ≤ 16 := by
    nlinarith [mul_nonneg (norm_nonneg u) (abs_nonneg b₀), sq_abs b₀]
  have g1 : ‖u‖ ^ 2 * b₁ ^ 2 ≤ 16 := by
    nlinarith [mul_nonneg (norm_nonneg u) (abs_nonneg b₁), sq_abs b₁]
  have g2 : ‖u‖ ^ 2 * ‖w‖ ^ 2 ≤ 16 := by
    nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg w)]
  nlinarith [mul_le_mul_of_nonneg_left hQ (sq_nonneg ‖u‖)]

/-- The region `G ≤ 1`, `|Q| ≤ 1` is compact. -/
theorem isCompact_handleRegion [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] (hσ : σ ^ 2 = 1) :
    IsCompact {q : U × (ℝ × ℝ × W) | |handleQ σ q| ≤ 1 ∧ handleG q ≤ 1} := by
  refine (((isCompact_closedBall (0 : U) 8)).prod (((isCompact_Icc (a := (-10 : ℝ)) (b := 10))).prod
    (((isCompact_Icc (a := (-10 : ℝ)) (b := 10))).prod
      (isCompact_closedBall (0 : W) 10)))).of_isClosed_subset
    ((isClosed_le (contDiff_handleQ σ).continuous.abs continuous_const).inter
      (isClosed_le contDiff_handleG.continuous continuous_const)) ?_
  rintro ⟨u, b₀, b₁, w⟩ ⟨hQ, hG⟩
  have h := sq_norm_le_of_mem hσ hG
  have hu : ‖u‖ ^ 2 ≤ 8 := by
    simp only at h
    nlinarith [mul_le_mul_of_nonneg_right hQ (sq_nonneg ‖u‖)]
  have hb : -‖u‖ ^ 2 + (b₀ ^ 2 + b₁ ^ 2 + ‖w‖ ^ 2) ≤ 1 := by
    have hσ' : |σ| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg σ) zero_le_one, sq_abs, hσ, one_pow]
    simp only [handleQ, abs_mul, hσ', one_mul] at hQ
    exact (le_abs_self _).trans hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mem_closedBall_zero_iff.2 (by nlinarith [norm_nonneg u])
  · exact ⟨by nlinarith [sq_nonneg b₁, sq_nonneg ‖w‖],
      by nlinarith [sq_nonneg b₁, sq_nonneg ‖w‖]⟩
  · exact ⟨by nlinarith [sq_nonneg b₀, sq_nonneg ‖w‖],
      by nlinarith [sq_nonneg b₀, sq_nonneg ‖w‖]⟩
  · exact mem_closedBall_zero_iff.2 (by nlinarith [sq_nonneg b₀, sq_nonneg b₁, norm_nonneg w])

/-- Where `|G| ≤ 1/4` the two functions are jointly submersive. -/
theorem surjective_handle (hσ : σ ^ 2 = 1) (h : |handleG q| ≤ 1 / 4) :
    Surjective ((fderiv ℝ (handleG (U := U) (W := W)) q).prod (fderiv ℝ (handleQ σ) q)) := by
  obtain ⟨u, b⟩ := q
  have hu : u ≠ 0 := fun h0 => by
    simp [handleG, h0, flatHeight, ringHeight] at h
    norm_num [Real.smoothTransition.zero_of_nonpos] at h
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  obtain ⟨η, hη⟩ : ∃ η, fderiv ℝ (flatHeight (W := W)) (‖u‖ • b) η ≠ 0 := by
    by_contra hall
    exact fderiv_flatHeight_ne_zero h (ContinuousLinearMap.ext fun η => by
      simpa using not_exists_not.1 hall η)
  have hnorm : HasFDerivAt (fun y : U × (ℝ × ℝ × W) => ‖y.1‖ ^ 2) _ (u, b) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (u, b))).norm_sq
  have hsn : HasFDerivAt (fun y : U × (ℝ × ℝ × W) => ‖y.1‖) _ (u, b) :=
    (hnorm.sqrt (by simpa using hu)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => (Real.sqrt_sq (norm_nonneg y.1)).symm)
  have hG : HasFDerivAt (handleG (U := U) (W := W)) _ (u, b) :=
    (((contDiff_flatHeight.differentiable (by simp)) (‖u‖ • b)).hasFDerivAt).comp (u, b)
      (hsn.smul hasFDerivAt_snd)
  have h0 := (hasFDerivAt_snd (𝕜 := ℝ) (p := (u, b))).fst
  have h1 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := (u, b))).snd).fst
  have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := (u, b))).snd).snd
  have hQ : HasFDerivAt (handleQ σ (U := U) (W := W)) _ (u, b) :=
    (hnorm.neg.add (((h0.pow 2).add (h1.pow 2)).add h2.norm_sq)).const_mul σ
  set L := (fderiv ℝ (handleG (U := U) (W := W)) (u, b)).prod (fderiv ℝ (handleQ σ) (u, b))
  -- the flow and a motion of the second coordinate
  set a₁ := L (-u, b) with ha₁
  set a₂ := L (0, η) with ha₂
  have hsqrt : √(‖u‖ ^ 2) = ‖u‖ := Real.sqrt_sq hun.le
  have e₁G : a₁.1 = 0 := by
    have hz : ‖u‖ • b + ((1 / (2 * √(‖u‖ ^ 2))) • (2 * ⟪u, -u⟫)) • b = 0 := by
      rw [hsqrt, inner_neg_right, real_inner_self_eq_norm_sq, ← add_smul, smul_eq_mul]
      have : ‖u‖ + 1 / (2 * ‖u‖) * (2 * -‖u‖ ^ 2) = 0 := by field_simp; ring
      rw [this, zero_smul]
    simp only [ha₁, L, ContinuousLinearMap.prod_apply, hG.fderiv]
    simp [hsqrt]
    field_simp
    ring
  have e₂G : a₂.1 ≠ 0 := by
    simp only [ha₂, L, ContinuousLinearMap.prod_apply, hG.fderiv]
    simpa using mul_ne_zero hun.ne' hη
  have e₁Q : a₁.2 ≠ 0 := by
    simp only [ha₁, L, ContinuousLinearMap.prod_apply, hQ.fderiv]
    simp
    intro h0
    have hσ0 : σ ≠ 0 := fun h' => by simp [h'] at hσ
    have : σ * (2 * (‖u‖ ^ 2 + b.1 * b.1 + b.2.1 * b.2.1 + ‖b.2.2‖ ^ 2)) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left hσ0
    nlinarith [sq_nonneg b.1, sq_nonneg b.2.1, sq_nonneg ‖b.2.2‖]
  intro w
  refine ⟨((w.2 - a₂.2 / a₂.1 * w.1) / a₁.2) • (-u, b) + (w.1 / a₂.1) • ((0 : U), η), ?_⟩
  rw [map_add, map_smul, map_smul, ← ha₁, ← ha₂]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, e₁G, mul_zero, zero_add]
  · field_simp
  · field_simp
    ring

end HigherBord.TorusHandle
