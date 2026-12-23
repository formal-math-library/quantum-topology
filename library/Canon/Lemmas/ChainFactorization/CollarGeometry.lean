/-
Radial coordinates around a linear subspace.
-/
import Canon.Lemmas.ChainFactorization.SliceExtension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Radial coordinates around `ℝ^d` in `ℝ^n`

A point off the subspace of the first `d` coordinates has the negated logarithm of its distance
from the subspace, its first `d` coordinates and a unit normal direction.  A linear map of
`ℝ^(d+1)` acts on the span of the first `d` coordinates and the direction, and is the identity on
the vectors normal to both.

## Main definitions

* `ChainFactorization.Collar.logRadius`, `direction`, `coords`: the coordinates.
* `ChainFactorization.Collar.radialCLM`: the action of linear maps of `ℝ^(d+1)` at a direction.
* `ChainFactorization.Collar.scaleGL`: the scaling of the normal coordinates.
-/

open Topology FactorizationHomology
open scoped unitInterval

noncomputable section

namespace ChainFactorization.Collar

open SliceExtension

variable {d n : ℕ} (h : d ≤ n)

/-- The inner product of the last `n - d` coordinates. -/
def normalInner (d : ℕ) {n : ℕ} (v w : Fin n → ℝ) : ℝ :=
  ∑ i, rest d n v i * rest d n w i

/-- The squared distance from the subspace. -/
def radiusSq (d : ℕ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  normalInner d x x

theorem radiusSq_pos_iff {x : Fin n → ℝ} : 0 < radiusSq d x ↔ rest d n x ≠ 0 := by
  refine ⟨fun hx h0 => by simp [radiusSq, normalInner, h0] at hx, fun hx => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  refine Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, ?_⟩
  exact mul_self_pos.2 hi

/-- The logarithm of the distance from the subspace. -/
def logRadius (d : ℕ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.log (radiusSq d x) / 2

theorem exp_two_logRadius {x : Fin n → ℝ} (hx : rest d n x ≠ 0) :
    Real.exp (2 * logRadius d x) = radiusSq d x := by
  rw [logRadius, mul_div_cancel₀ _ two_ne_zero, Real.exp_log (radiusSq_pos_iff.2 hx)]

theorem continuous_radiusSq : Continuous (radiusSq d : (Fin n → ℝ) → ℝ) := by
  unfold radiusSq normalInner
  fun_prop

theorem continuousOn_logRadius :
    ContinuousOn (logRadius d) {x : Fin n → ℝ | rest d n x ≠ 0} :=
  (continuous_radiusSq.continuousOn.log fun _ hx => (radiusSq_pos_iff.2 hx).ne').div_const 2

/-- The unit normal direction of a point. -/
def direction (d : ℕ) {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  Real.exp (-logRadius d x) • rest d n x

theorem rest_direction (x : Fin n → ℝ) : rest d n (direction d x) = direction d x := by
  rw [direction, map_smul, rest_rest]

theorem normalInner_direction {x : Fin n → ℝ} (hx : rest d n x ≠ 0) :
    normalInner d (direction d x) (direction d x) = 1 := by
  have h1 : normalInner d (direction d x) (direction d x) =
      Real.exp (-logRadius d x) * Real.exp (-logRadius d x) * radiusSq d x := by
    simp only [normalInner, radiusSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rest_direction, direction, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1, ← exp_two_logRadius hx, ← Real.exp_add, ← Real.exp_add]
  ring_nf
  exact Real.exp_zero

theorem direction_eq_of_rest {x y : Fin n → ℝ} {a : ℝ} (hx : rest d n x ≠ 0) (ha : 0 < a)
    (hy : rest d n y = a • rest d n x) : direction d y = direction d x := by
  have h1 : radiusSq d y = a ^ 2 * radiusSq d x := by
    simp only [radiusSq, normalInner, hy, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : logRadius d y = Real.log a + logRadius d x := by
    rw [logRadius, h1, Real.log_mul (by positivity) (radiusSq_pos_iff.2 hx).ne', Real.log_pow,
      logRadius]
    push_cast
    ring
  rw [direction, direction, hy, h2, smul_smul, neg_add, Real.exp_add, Real.exp_neg (Real.log a),
    Real.exp_log ha]
  congr 1
  field_simp

theorem logRadius_eq_of_rest {x y : Fin n → ℝ} {t : ℝ} (hx : rest d n x ≠ 0)
    (hy : rest d n y = Real.exp t • rest d n x) : logRadius d y = t + logRadius d x := by
  have h1 : radiusSq d y = Real.exp t ^ 2 * radiusSq d x := by
    simp only [radiusSq, normalInner, hy, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [logRadius, h1, Real.log_mul (by positivity) (radiusSq_pos_iff.2 hx).ne', Real.log_pow,
    Real.log_exp, logRadius]
  push_cast
  ring

/-- The negated logarithm of the distance, which grows towards the subspace, followed by the
first `d` coordinates. -/
def coords (x : Fin n → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cons (-logRadius d x) (restrict h x)

theorem continuousOn_coords : ContinuousOn (coords h) {x : Fin n → ℝ | rest d n x ≠ 0} := by
  refine continuousOn_pi.2 fun j => ?_
  induction j using Fin.cases with
  | zero =>
    simp only [coords, Fin.cons_zero]
    exact continuousOn_logRadius.neg
  | succ j => simpa [coords] using
      ((continuous_apply j).comp' (restrict h).continuous).continuousOn

/-- The coordinates of a vector against a direction, followed by those along the first `d`
coordinates. -/
def toRadial (θ : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.cases
    (-∑ i, rest d n θ i • (ContinuousLinearMap.proj i).comp (rest d n))
    fun j => (ContinuousLinearMap.proj j).comp (restrict h))

/-- The vector with given coordinates against a direction and along the first `d` coordinates. -/
def ofRadial (θ : Fin n → ℝ) : (Fin (d + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  pad.comp (ContinuousLinearMap.pi fun j : Fin d => ContinuousLinearMap.proj j.succ) +
    (-ContinuousLinearMap.proj 0).smulRight (rest d n θ)

theorem toRadial_succ (θ v : Fin n → ℝ) (j : Fin d) :
    toRadial h θ v j.succ = restrict h v j := by
  simp [toRadial]

theorem toRadial_zero (θ v : Fin n → ℝ) :
    toRadial h θ v 0 = -normalInner d θ v := by
  simp [toRadial, normalInner]

theorem ofRadial_apply (θ : Fin n → ℝ) (w : Fin (d + 1) → ℝ) :
    ofRadial θ w = pad (fun j => w j.succ) + (-w 0) • rest d n θ :=
  rfl

theorem toRadial_ofRadial {θ : Fin n → ℝ} (hθ : normalInner d θ θ = 1) (w : Fin (d + 1) → ℝ) :
    toRadial h θ (ofRadial θ w) = w := by
  funext j
  induction j using Fin.cases with
  | succ j =>
    rw [toRadial_succ, ofRadial_apply, map_add, map_smul, restrict_pad, restrict_rest]
    simp
  | zero =>
    rw [toRadial_zero, ofRadial_apply]
    have h1 : ∀ i, rest d n (pad (fun j => w j.succ) + (-w 0) • rest d n θ) i =
        -w 0 * rest d n θ i := fun i => by
      simp [map_add, rest_pad, rest_rest]
    simp only [normalInner, h1]
    calc -∑ i, rest d n θ i * (-w 0 * rest d n θ i)
        = w 0 * normalInner d θ θ := by
          rw [normalInner, Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = w 0 := by rw [hθ, mul_one]

/-- The action at a unit direction of a linear map of `ℝ^(d+1)`: on the first `d` coordinates
and the direction it is the map, on the vectors normal to both the identity. -/
def radialCLM (θ : Fin n → ℝ) (L : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ)) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  1 + (ofRadial θ).comp ((L - 1).comp (toRadial h θ))

theorem radialCLM_one (θ : Fin n → ℝ) : radialCLM h θ 1 = 1 := by
  simp [radialCLM]

theorem radialCLM_apply (θ : Fin n → ℝ) (L : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ))
    (v : Fin n → ℝ) :
    radialCLM h θ L v = v + ofRadial θ (L (toRadial h θ v) - toRadial h θ v) := by
  simp [radialCLM]

theorem radialCLM_mul {θ : Fin n → ℝ} (hθ : normalInner d θ θ = 1)
    (L L' : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ)) :
    radialCLM h θ (L * L') = radialCLM h θ L * radialCLM h θ L' := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [mul_apply_eq_comp, radialCLM_apply, map_add, map_sub,
    toRadial_ofRadial h hθ]
  abel

/-- The action of an invertible matrix at a unit direction. -/
def radialGL {θ : Fin n → ℝ} (hθ : normalInner d θ θ = 1) : GLn (d + 1) →* GLn n :=
  Units.map
    { toFun := radialCLM h θ
      map_one' := radialCLM_one h θ
      map_mul' := radialCLM_mul h hθ }

theorem continuous_toRadial : Continuous (toRadial h) := by
  refine continuous_clm_apply.2 fun v => continuous_pi fun j => ?_
  induction j using Fin.cases with
  | zero =>
    simp only [toRadial_zero, normalInner]
    exact (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (rest d n).continuous).mul continuous_const).neg
  | succ j =>
    simp only [toRadial_succ]
    exact continuous_const

theorem continuous_ofRadial :
    Continuous (ofRadial : (Fin n → ℝ) → (Fin (d + 1) → ℝ) →L[ℝ] (Fin n → ℝ)) := by
  refine continuous_clm_apply.2 fun w => ?_
  simp only [ofRadial_apply]
  exact continuous_const.add (by fun_prop)

theorem continuous_radialCLM :
    Continuous fun p : (Fin n → ℝ) × ((Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ)) =>
      radialCLM h p.1 p.2 :=
  continuous_const.add ((continuous_ofRadial.comp continuous_fst).clm_comp
    ((continuous_snd.sub continuous_const).clm_comp ((continuous_toRadial h).comp continuous_fst)))

/-- The scaling of the last `n - d` coordinates by `exp s`. -/
def scaleCLM (d n : ℕ) (s : ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  1 + (Real.exp s - 1) • rest d n

theorem scaleCLM_apply (s : ℝ) (v : Fin n → ℝ) :
    scaleCLM d n s v = v + (Real.exp s - 1) • rest d n v := by
  simp [scaleCLM]

theorem scaleCLM_zero : scaleCLM d n 0 = 1 := by
  simp [scaleCLM]

theorem scaleCLM_add (s t : ℝ) : scaleCLM d n (s + t) = scaleCLM d n s * scaleCLM d n t := by
  refine ContinuousLinearMap.ext fun v => funext fun i => ?_
  simp only [mul_apply_eq_comp, scaleCLM_apply, map_add, map_smul, rest_rest,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add]
  ring

/-- The scaling of the last `n - d` coordinates as an invertible map. -/
def scaleGL (d n : ℕ) (s : ℝ) : GLn n where
  val := scaleCLM d n s
  inv := scaleCLM d n (-s)
  val_inv := by rw [← scaleCLM_add, add_neg_cancel, scaleCLM_zero]
  inv_val := by rw [← scaleCLM_add, neg_add_cancel, scaleCLM_zero]

theorem continuous_scaleCLM : Continuous (scaleCLM d n) :=
  continuous_const.add ((Real.continuous_exp.sub continuous_const).smul continuous_const)

theorem continuous_scaleGL : Continuous (scaleGL d n) :=
  Units.continuous_iff.2 ⟨continuous_scaleCLM, continuous_scaleCLM.comp continuous_neg⟩

theorem scaleGL_zero : scaleGL d n 0 = 1 :=
  Units.ext scaleCLM_zero

end ChainFactorization.Collar
