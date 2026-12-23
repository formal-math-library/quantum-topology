import Canon.Lemmas.Manifold.QuadrantMorse
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Functions on the quadrant whose critical points tell notions of Morse function apart

At a critical point of the restriction to `ℝ^n_+` of a function on `ℝ^n`, the vectors on which the
Hessian is tested are those that vanish along every coordinate with a non-zero partial derivative.
The polynomial `x + y³` has the corner as its one critical point and a vanishing Hessian there; the
function `x + (x - 1) |x - 1|` on the half line has one derivative but not two.
-/

open Set Manifold Manifold.QuadrantModel
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.QuadrantModel

variable {n : ℕ}

/-- At a critical point `p` of the restriction of `F` to `ℝ^n_+`, the vectors of `ker DF(p)` that
vanish along the boundary coordinates with a non-zero partial derivative are the vectors `v` with
`v_i = 0` for all `i` with `∂_i F(p) ≠ 0`. -/
theorem fderiv_apply_eq_zero_and_iff {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (p : EuclideanQuadrant n) (hF : DifferentiableAt ℝ F p.1)
    (hc : IsConeCriticalPoint (modelWithCornersEuclideanQuadrant n)
      (fun q : EuclideanQuadrant n => F q.1) p) (v : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ F p.1 v = 0 ∧ ∀ i, p.1 i = 0 →
        fderiv ℝ F p.1 (EuclideanSpace.single i 1) ≠ 0 → v i = 0) ↔
      ∀ i, fderiv ℝ F p.1 (EuclideanSpace.single i 1) ≠ 0 → v i = 0 := by
  have hint := ((isConeCriticalPoint_comp_val_iff p hF).1 hc).1
  refine ⟨fun h i hi => h.2 i (by_contra fun h0 => hi (hint i h0)) hi,
    fun h => ⟨?_, fun i _ hi => h i hi⟩⟩
  rw [clm_apply_eq_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : fderiv ℝ F p.1 (EuclideanSpace.single i 1) = 0
  · rw [hi, mul_zero]
  · rw [h i hi, zero_mul]

/-- The polynomial `x + y³` on `ℝ²`. -/
def addCube (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 + x 1 ^ 3

/-- The polynomial `x + y³` is smooth. -/
theorem contDiff_addCube : ContDiff ℝ ∞ addCube :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 3)

/-- The derivative of `x + y³`. -/
theorem fderiv_addCube : fderiv ℝ addCube = fun x => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
    (3 * x 1 ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :=
  funext fun x => (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)).add
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)).pow 3)).fderiv.trans
      (by ext; simp)

/-- The partial derivatives of `x + y³`. -/
theorem fderiv_addCube_single (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ addCube x (EuclideanSpace.single 0 1) = 1 ∧
      fderiv ℝ addCube x (EuclideanSpace.single 1 1) = 3 * x 1 ^ 2 := by
  rw [fderiv_addCube]
  constructor <;> simp

/-- The Hessian of `x + y³` vanishes at `0`. -/
theorem fderiv_fderiv_addCube_zero : fderiv ℝ (fderiv ℝ addCube) 0 = 0 := by
  rw [fderiv_addCube]
  refine ((((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := 0)).pow 2).const_mul
    3).smul_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).const_add
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).fderiv.trans ?_
  ext
  simp

/-- On `ℝ²_+` the polynomial `x + y³` has one critical point, the corner. -/
theorem isConeCriticalPoint_addCube_iff (p : EuclideanQuadrant 2) :
    IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2)
      (fun q : EuclideanQuadrant 2 => addCube q.1) p ↔ p.1 0 = 0 ∧ p.1 1 = 0 := by
  rw [isConeCriticalPoint_comp_val_iff p (contDiff_addCube.differentiable (by simp) _)]
  simp only [Fin.forall_fin_two, (fderiv_addCube_single p.1).1, (fderiv_addCube_single p.1).2]
  constructor
  · rintro ⟨⟨h0, h1⟩, -⟩
    refine ⟨by_contra fun h => one_ne_zero (h0 h), by_contra fun h => h ?_⟩
    simpa using h1 h
  · rintro ⟨h0, h1⟩
    simp [h0, h1]

/-- The derivative of `t |t|` is `2 |t|`. -/
theorem hasDerivAt_mul_abs_self (t : ℝ) : HasDerivAt (fun t : ℝ => t * |t|) (2 * |t|) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [hasDerivAt_iff_isLittleO]
    simp only [mul_zero, sub_zero, abs_zero, smul_eq_mul]
    have h : (fun t : ℝ => |t|) =o[nhds 0] fun _ => (1 : ℝ) :=
      (Asymptotics.isLittleO_one_iff ℝ).2 (by simpa using continuous_abs.tendsto (0 : ℝ))
    simpa using (Asymptotics.isBigO_refl (fun t : ℝ => t) (nhds 0)).mul_isLittleO h
  · refine ((hasDerivAt_id t).mul (hasDerivAt_abs ht)).congr_deriv ?_
    rw [id, one_mul, mul_comm t, sign_mul_self, two_mul]

/-- The function `x + (x - 1) |x - 1|` on the line. -/
def addKink (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0 + (x 0 - 1) * |x 0 - 1|

/-- The derivative of `x + (x - 1) |x - 1|` is `1 + 2 |x - 1|`. -/
theorem hasFDerivAt_addKink (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt addKink ((1 + 2 * |x 0 - 1|) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := x)
  have h := h0.add ((hasDerivAt_mul_abs_self (x 0 - 1)).comp_hasFDerivAt x (h0.sub_const 1))
  refine h.congr_fderiv ?_
  rw [add_smul, one_smul]

/-- The restriction of `x + (x - 1) |x - 1|` to the half line is not smooth: it has no second
derivative at `1`. -/
theorem not_contMDiff_addKink : ¬ContMDiff (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, ℝ) ∞
    (fun q : EuclideanQuadrant 1 => addKink q.1) := by
  intro h
  have hγ : ContDiff ℝ ∞ fun t : ℝ => Real.exp t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
    Real.contDiff_exp.smul contDiff_const
  have hr : ∀ t : ℝ, Real.exp t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈
      range (modelWithCornersEuclideanQuadrant 1) := fun t =>
    ⟨⟨_, fun i => by fin_cases i; simpa using (Real.exp_pos t).le⟩, rfl⟩
  have h1 := h.comp_contMDiffOn (modelWithCornersEuclideanQuadrant 1).contMDiffOn_symm
  have h2 : ContDiff ℝ ∞ fun t : ℝ => Real.exp t + (Real.exp t - 1) * |Real.exp t - 1| := by
    refine contMDiff_iff_contDiff.1 ((h1.comp_contMDiff hγ.contMDiff hr).congr fun t => ?_)
    have := congrArg addKink ((modelWithCornersEuclideanQuadrant 1).right_inv (hr t))
    exact (this.trans (by simp [addKink])).symm
  have h3 : deriv (fun t : ℝ => Real.exp t + (Real.exp t - 1) * |Real.exp t - 1|) =
      fun t => Real.exp t + 2 * |Real.exp t - 1| * Real.exp t := by
    funext t
    have h5 := (hasDerivAt_mul_abs_self (Real.exp t - 1)).comp t
      ((Real.hasDerivAt_exp t).sub_const 1)
    exact ((Real.hasDerivAt_exp t).add h5).deriv
  have h4 : Differentiable ℝ fun t => Real.exp t + 2 * |Real.exp t - 1| * Real.exp t := by
    rw [← h3]
    exact (contDiff_succ_iff_deriv.1 (h2.of_le
      (by norm_cast : ((1 : ℕ∞) : ℕ∞ω) + 1 ≤ ∞))).2.2.differentiable one_ne_zero
  have h5 : DifferentiableAt ℝ (fun t => |Real.exp t - 1|) 0 := by
    refine (((h4 0).sub Real.differentiableAt_exp).div (Real.differentiableAt_exp.const_mul 2)
      (by positivity)).congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp only [Pi.sub_apply, Pi.div_apply]
    field_simp
    ring
  have h6 : DifferentiableAt ℝ (fun u : ℝ => Real.log (1 + u)) 0 :=
    (differentiableAt_id.const_add 1).log (by simp)
  have h7 : DifferentiableAt ℝ (fun t => |Real.exp t - 1|) (Real.log (1 + 0)) := by simpa using h5
  refine not_differentiableAt_abs_zero ((h7.comp 0 h6).congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with u hu
  simp [Real.exp_log (show 0 < 1 + u by linarith)]

end ComplementaryLemmas.QuadrantModel
