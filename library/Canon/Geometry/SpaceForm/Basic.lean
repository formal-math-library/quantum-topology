import Canon.Geometry.Manifold.Instances.RealProjectiveSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The hyperboloid and the local lifts of projective space to the sphere

The building blocks of the three model spaces of constant curvature.

## Main definitions

* `SpaceForm.lorentzForm n`: the form `x₁ x₁' + ⋯ + xₙ xₙ' − xₙ₊₁ xₙ₊₁'` of `ℝⁿ⁺¹`.
* `SpaceForm.upperSheet n`: the upper sheet of the hyperboloid `x₁² + ⋯ + xₙ² − xₙ₊₁² = −1`.
* `SpaceForm.centralChart n`: the central projection of the upper sheet onto the open unit ball
  of `ℝⁿ`, the one chart of the atlas that makes the sheet a smooth manifold.
* `SpaceForm.sphereLift j`: the local lift of real projective space to the unit sphere, on the set
  of the lines whose `j`-th coordinate does not vanish.
* `SpaceForm.pullbackForm B f`: the pull-back of a bilinear form of `ℝⁿ⁺¹` under a map from a
  manifold to `ℝⁿ⁺¹`.
* `SpaceForm.hyperbolicMetric`: the restriction of the Lorentz form to the upper sheet.
* `SpaceForm.ellipticMetric`: the metric that projective space inherits from the sphere.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open FinRealProjectiveSpace

noncomputable section

namespace SpaceForm

variable {n : ℕ}

/-- The pull-back of a bilinear form `B` of `ℝⁿ⁺¹` under a map `f` from a manifold of dimension
`n` to `ℝⁿ⁺¹`: at the point `p` the bilinear form `(u, v) ↦ B(df u, df v)` on the tangent space,
where `df` is the derivative of `f` at `p`. -/
def pullbackForm {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (B : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (f : M → EuclideanSpace ℝ (Fin (n + 1))) (p : M) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f p
  B.bilinearComp A A

/-- The Lorentz form `x₁ x₁' + ⋯ + xₙ xₙ' − xₙ₊₁ xₙ₊₁'` of `ℝⁿ⁺¹`, the bilinear form of the
indefinite quadratic form `dx₁² + ⋯ + dxₙ² − dxₙ₊₁²`. -/
def lorentzForm (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
  (∑ i : Fin n, (EuclideanSpace.proj i.castSucc).smulRight (EuclideanSpace.proj i.castSucc)) -
    (EuclideanSpace.proj (Fin.last n)).smulRight (EuclideanSpace.proj (Fin.last n))

/-- The value of the Lorentz form in coordinates. -/
theorem lorentzForm_apply (x x' : EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzForm n x x' =
      ∑ i : Fin n, x i.castSucc * x' i.castSucc - x (Fin.last n) * x' (Fin.last n) := by
  simp [lorentzForm]

/-- The Lorentz form is the Euclidean inner product minus twice the product of the last
coordinates. -/
theorem lorentzForm_eq_inner_sub (x x' : EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzForm n x x' = ⟪x, x'⟫ - 2 * (x (Fin.last n) * x' (Fin.last n)) := by
  rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [RCLike.inner_apply, conj_trivial]
  have : ∀ i : Fin n, x' i.castSucc * x i.castSucc = x i.castSucc * x' i.castSucc :=
    fun i => mul_comm _ _
  rw [Finset.sum_congr rfl fun i _ => this i]
  ring

/-- The upper sheet of the hyperboloid: the points `x` of `ℝⁿ⁺¹` with
`x₁² + ⋯ + xₙ² − xₙ₊₁² = −1` and `xₙ₊₁ > 0`. -/
def upperSheet (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | lorentzForm n x x = -1 ∧ 0 < x (Fin.last n)}

/-- The central projection `x ↦ (x₁ / xₙ₊₁, …, xₙ / xₙ₊₁)` of `ℝⁿ⁺¹` to `ℝⁿ`: the line through
the origin and `x` meets the hyperplane `xₙ₊₁ = 1` at the point `(y, 1)` with `y` the image
of `x`. -/
def centralProj (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n => x i.castSucc / x (Fin.last n)

/-- The point of the upper sheet on the line through the origin and `(y, 1)`, for `y` in the
open unit ball of `ℝⁿ`: the vector `(y, 1) / √(1 − ‖y‖²)`. -/
def sheetParam (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (√(1 - ‖y‖ ^ 2))⁻¹ • affineLift (Fin.last n) y

/-- The Lorentz form on the vectors `(y, 1)`. -/
theorem lorentzForm_affineLift (y y' : EuclideanSpace ℝ (Fin n)) :
    lorentzForm n (affineLift (Fin.last n) y) (affineLift (Fin.last n) y') = ⟪y, y'⟫ - 1 := by
  rw [lorentzForm_apply, PiLp.inner_apply]
  simp only [← Fin.succAbove_last_apply, affineLift_apply_succAbove, affineLift_apply_same,
    RCLike.inner_apply, conj_trivial, mul_one]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The points `(y, 1) / √(1 − ‖y‖²)` with `‖y‖ < 1` lie on the upper sheet. -/
theorem sheetParam_mem {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ < 1) :
    sheetParam y ∈ upperSheet n := by
  have h1 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have h2 : 0 < √(1 - ‖y‖ ^ 2) := Real.sqrt_pos.2 h1
  refine ⟨?_, ?_⟩
  · rw [sheetParam, map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, lorentzForm_affineLift,
      real_inner_self_eq_norm_sq, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
      Real.sq_sqrt h1.le]
    field_simp
    ring
  · rw [sheetParam, PiLp.smul_apply, affineLift_apply_same, smul_eq_mul, mul_one]
    exact inv_pos.2 h2

/-- On the upper sheet the squared norm of the first `n` coordinates is `xₙ₊₁² − 1`. -/
theorem sum_sq_of_mem {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ upperSheet n) :
    ∑ i : Fin n, x i.castSucc ^ 2 = x (Fin.last n) ^ 2 - 1 := by
  have h := hx.1
  rw [lorentzForm_apply] at h
  have : ∑ i : Fin n, x i.castSucc * x i.castSucc = ∑ i : Fin n, x i.castSucc ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [this] at h
  linarith

/-- The squared norm of the central projection of a point of the upper sheet. -/
theorem norm_sq_centralProj {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ upperSheet n) :
    ‖centralProj x‖ ^ 2 = 1 - (x (Fin.last n) ^ 2)⁻¹ := by
  have hl : x (Fin.last n) ≠ 0 := hx.2.ne'
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [centralProj, div_pow]
  rw [← Finset.sum_div, sum_sq_of_mem hx]
  field_simp

/-- The central projection maps the upper sheet into the open unit ball. -/
theorem norm_centralProj_lt {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ upperSheet n) :
    ‖centralProj x‖ < 1 := by
  have h := norm_sq_centralProj hx
  have hl : 0 < (x (Fin.last n) ^ 2)⁻¹ := inv_pos.2 (pow_pos hx.2 2)
  nlinarith [norm_nonneg (centralProj x)]

/-- A point of the upper sheet is recovered from its central projection. -/
theorem sheetParam_centralProj {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ upperSheet n) :
    sheetParam (centralProj x) = x := by
  have hl : 0 < x (Fin.last n) := hx.2
  have hs : (√(1 - ‖centralProj x‖ ^ 2))⁻¹ = x (Fin.last n) := by
    rw [norm_sq_centralProj hx, sub_sub_cancel, Real.sqrt_inv, inv_inv, Real.sqrt_sq hl.le]
  rw [sheetParam, hs]
  ext a
  rcases Fin.eq_self_or_eq_succAbove (Fin.last n) a with rfl | ⟨i, rfl⟩
  · simp
  · rw [PiLp.smul_apply, affineLift_apply_succAbove, smul_eq_mul, Fin.succAbove_last_apply]
    simp only [centralProj]
    field_simp

/-- The central projection of the point `(y, 1) / √(1 − ‖y‖²)` is `y`. -/
theorem centralProj_sheetParam {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ < 1) :
    centralProj (sheetParam y) = y := by
  have h1 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have h2 : (√(1 - ‖y‖ ^ 2))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 h1).ne'
  ext i
  simp only [centralProj, sheetParam, PiLp.smul_apply, affineLift_apply_same, smul_eq_mul,
    mul_one, ← Fin.succAbove_last_apply, affineLift_apply_succAbove]
  field_simp

/-- The central projection is continuous where the last coordinate does not vanish. -/
theorem continuousOn_centralProj :
    ContinuousOn (centralProj (n := n)) {x | x (Fin.last n) ≠ 0} := by
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  exact (PiLp.continuous_apply 2 _ _).continuousOn.div (PiLp.continuous_apply 2 _ _).continuousOn
    fun x hx => hx

/-- The parametrisation `y ↦ (y, 1) / √(1 − ‖y‖²)` is continuous on the open unit ball. -/
theorem continuousOn_sheetParam : ContinuousOn (sheetParam (n := n)) (Metric.ball 0 1) := by
  have h : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, √(1 - ‖y‖ ^ 2) ≠ 0 := by
    intro y hy
    rw [mem_ball_zero_iff] at hy
    exact (Real.sqrt_pos.2 (by nlinarith [norm_nonneg y])).ne'
  have hc : Continuous fun y : EuclideanSpace ℝ (Fin n) => √(1 - ‖y‖ ^ 2) := by fun_prop
  exact (hc.continuousOn.inv₀ h).smul (contDiff_affineLift _).continuous.continuousOn

/-- The central projection of the upper sheet of the hyperboloid onto the open unit ball of
`ℝⁿ`, `x ↦ (x₁ / xₙ₊₁, …, xₙ / xₙ₊₁)`, with inverse `y ↦ (y, 1) / √(1 − ‖y‖²)`: a chart defined
on the whole sheet. Outside the open unit ball, which is the target of the chart, the inverse
takes the value `(0, …, 0, 1)`. -/
def centralChart (n : ℕ) : OpenPartialHomeomorph (upperSheet n) (EuclideanSpace ℝ (Fin n)) where
  toFun x := centralProj x.1
  invFun y :=
    if h : ‖y‖ < 1 then ⟨sheetParam y, sheetParam_mem h⟩
    else ⟨sheetParam 0, sheetParam_mem (by simp)⟩
  source := Set.univ
  target := Metric.ball 0 1
  map_source' x _ := mem_ball_zero_iff.2 (norm_centralProj_lt x.2)
  map_target' _ _ := Set.mem_univ _
  left_inv' x _ := by
    rw [dif_pos (norm_centralProj_lt x.2)]
    exact Subtype.ext (sheetParam_centralProj x.2)
  right_inv' y hy := by
    rw [mem_ball_zero_iff] at hy
    rw [dif_pos hy]
    exact centralProj_sheetParam hy
  open_source := isOpen_univ
  open_target := Metric.isOpen_ball
  continuousOn_toFun := by
    rw [continuousOn_univ]
    exact continuousOn_centralProj.comp_continuous continuous_subtype_val fun x => x.2.2.ne'
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_induced_rng.2 ?_
    have : (Subtype.val ∘ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).domRestrict fun y =>
        if h : ‖y‖ < 1 then (⟨sheetParam y, sheetParam_mem h⟩ : upperSheet n)
        else ⟨sheetParam 0, sheetParam_mem (by simp)⟩) =
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).domRestrict sheetParam := by
      funext y
      have hy : ‖y.1‖ < 1 := mem_ball_zero_iff.1 y.2
      simp only [Function.comp_apply, Set.domRestrict_apply, dif_pos hy]
    rw [this]
    exact continuousOn_iff_continuous_domRestrict.1 continuousOn_sheetParam

/-- The atlas of the upper sheet of the hyperboloid: its one chart is the central projection
onto the open unit ball of `ℝⁿ`. -/
instance instChartedSpaceUpperSheet (n : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) (upperSheet n) :=
  (centralChart n).singletonChartedSpace rfl

/-- The upper sheet of the hyperboloid is a smooth manifold of dimension `n`. -/
instance instIsManifoldUpperSheet (n : ℕ) : IsManifold (𝓡 n) ∞ (upperSheet n) :=
  { (centralChart n).singleton_hasGroupoid rfl (contDiffGroupoid ∞ (𝓡 n)) with }

/-- On the open unit ball the inverse of the central projection is the parametrisation
`y ↦ (y, 1) / √(1 − ‖y‖²)`. -/
theorem centralChart_symm_apply {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ < 1) :
    ((centralChart n).symm y : EuclideanSpace ℝ (Fin (n + 1))) = sheetParam y := by
  have h : (centralChart n).symm y = ⟨sheetParam y, sheetParam_mem hy⟩ := dif_pos hy
  rw [h]

/-- The restriction of the Lorentz form to the upper sheet of the hyperboloid: at the point `p`
the bilinear form `(u, v) ↦ L(dι u, dι v)` on the tangent space of the sheet, where `L` is the
Lorentz form and `dι` the derivative at `p` of the inclusion `ι` of the sheet in `ℝⁿ⁺¹`. -/
def hyperbolicMetric (p : upperSheet n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  pullbackForm (lorentzForm n) (Subtype.val : upperSheet n → EuclideanSpace ℝ (Fin (n + 1))) p

/-- Real projective space has a countable basis of open sets. -/
instance instSecondCountableTopologyProjectiveSpace (n : ℕ) :
    SecondCountableTopology (FinRealProjectiveSpace n) :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) _

/-- The local lift of projective space to the unit sphere of `ℝⁿ⁺¹` on the set of the lines on
which the `j`-th coordinate does not vanish: a line goes to its unit vector whose `j`-th
coordinate is positive. -/
def sphereLift (j : Fin (n + 1)) (q : FinRealProjectiveSpace n) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  ‖affineLift j (affineCoord j q)‖⁻¹ • affineLift j (affineCoord j q)

/-- The local lift to the sphere of a line is the unit vector on the line of the vector of the
line whose `j`-th coordinate is `1`. -/
theorem sphereLift_apply (j : Fin (n + 1)) (q : FinRealProjectiveSpace n) :
    sphereLift j q = ‖affineLift j (affineCoord j q)‖⁻¹ • affineLift j (affineCoord j q) :=
  rfl

/-- An index `j` such that the `j`-th coordinate does not vanish on the line `p`: the index of
the affine chart of projective space that is the preferred chart at `p`. -/
def chartIndex (p : FinRealProjectiveSpace n) : Fin (n + 1) :=
  Classical.choose (exists_mem_affineDomain p)

/-- The metric that projective space inherits from the unit sphere: at the line `p` the bilinear
form `(u, v) ↦ ⟨dσ u, dσ v⟩` on the tangent space, where `σ` is a local lift to the unit sphere
of `ℝⁿ⁺¹`, defined around `p`, `dσ` its derivative at `p`, and `⟨ , ⟩` the Euclidean inner product
of `ℝⁿ⁺¹`, whose restriction is the metric of the sphere. -/
def ellipticMetric (p : FinRealProjectiveSpace n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  pullbackForm (innerSL ℝ) (sphereLift (chartIndex p)) p

end SpaceForm

end
