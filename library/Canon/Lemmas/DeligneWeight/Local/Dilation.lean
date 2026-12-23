/-
Logarithmic forms under the dilations with a given centre, and Cartan's formula.
-/
import Canon.Lemmas.DeligneWeight.Log.Local
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Dilations and the Euler field

Let `T` be a set of coordinates of `ℂ^d` that vanish at the point `x`.  The dilations
`z ↦ x + t (z - x)` keep the hyperplanes `z_i = 0` with `i ∈ T`, so they act on the forms that are
given by their values on the vector fields `z_i ∂/∂z_i` for `i ∈ T` and `∂/∂z_i` for the other `i`.
Their derivative in `t` is the Lie derivative along the Euler field `z - x`, that is, by Cartan's
formula, the sum of the two composites of the exterior derivative and the contraction with this
field.

## Main definitions

* `FurtherNotions.DeligneWeight.dilate T x t f`: the pull-back of `f` along a dilation.
* `FurtherNotions.DeligneWeight.contractEuler T x f`: the contraction of `f` with the Euler field.

## Main results

* `FurtherNotions.DeligneWeight.frameDeriv_contractEuler_add`: Cartan's formula for the dilations.
-/

open ContinuousAlternatingMap

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d n : ℕ} (T : Finset (Fin d)) (x : Fin d → ℂ)

/-- The derivative of the dilation with factor `t`, in the coordinates with respect to the vector
fields. -/
def dilationFrame (t : ℂ) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  ContinuousLinearMap.mul ℂ (Fin d → ℂ) fun i => if i ∈ T then 1 else t

theorem dilationFrame_apply (t : ℂ) (v : Fin d → ℂ) (i : Fin d) :
    dilationFrame T t v i = (if i ∈ T then 1 else t) * v i := rfl

/-- The projection to the coordinates that are not in `T`. -/
def outerProj : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  ContinuousLinearMap.mul ℂ (Fin d → ℂ) fun i => if i ∈ T then 0 else 1

theorem outerProj_apply (v : Fin d → ℂ) (i : Fin d) :
    outerProj T v i = (if i ∈ T then 0 else 1) * v i := rfl

/-- The derivative of the dilation is affine in the factor. -/
theorem hasDerivAt_dilationFrame (t : ℂ) : HasDerivAt (dilationFrame T) (outerProj T) t := by
  refine (ContinuousLinearMap.mul ℂ (Fin d → ℂ)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 fun i => ?_)
  by_cases hi : i ∈ T
  · simpa only [hi, if_true] using hasDerivAt_const t (1 : ℂ)
  · simpa only [hi, if_false] using hasDerivAt_id' t

/-- The coordinates of the Euler field `z - x` with respect to the vector fields. -/
def euler (z : Fin d → ℂ) : Fin d → ℂ := fun i => if i ∈ T then 1 else z i - x i

theorem hasFDerivAt_euler (z : Fin d → ℂ) : HasFDerivAt (euler T x) (outerProj T) z := by
  refine hasFDerivAt_pi'.2 fun i => ?_
  have h1 : ContinuousLinearMap.proj i ∘L outerProj T =
      (if i ∈ T then (0 : ℂ) else 1) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i := by
    ext v
    by_cases hi : i ∈ T <;> simp [outerProj_apply, hi]
  rw [h1]
  by_cases hi : i ∈ T
  · simpa only [euler, hi, if_true, zero_smul] using hasFDerivAt_const (1 : ℂ) z
  · simpa only [euler, hi, if_false, one_smul] using
      (hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin d => ℂ) i z).sub_const (x i)

/-- The **pull-back along the dilation** with centre `x` and factor `t` of a form that is given by
its values on the vector fields. -/
def dilate (t : ℂ) (f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ) (z : Fin d → ℂ) :
    (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ :=
  (f (x + t • (z - x))).compContinuousLinearMap (dilationFrame T t)

/-- The **contraction with the Euler field** of a form that is given by its values on the vector
fields. -/
def contractEuler (f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ) (z : Fin d → ℂ) :
    (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ :=
  (f z).curryLeft (euler T x z)

variable {T x} {t : ℂ} {z : Fin d → ℂ}

theorem frameDeriv_apply (f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ)
    (v : Fin (n + 1) → Fin d → ℂ) : frameDeriv T f z v =
      ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) • fderiv ℂ f z (anchor T z (v i)) (i.removeNth v) :=
  alternatizeUncurryFin_apply _ _

theorem hasFDerivAt_contractEuler {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ}
    (hf : DifferentiableAt ℂ f z) :
    HasFDerivAt (contractEuler T x f) ((f z).curryLeft ∘L outerProj T +
      ((curryLeftLI (𝕜 := ℂ) (E := Fin d → ℂ) (F := ℂ) (n := n)).toContinuousLinearMap ∘L
        fderiv ℂ f z).flip (euler T x z)) z := by
  have h : HasFDerivAt (fun z => (f z).curryLeft)
      ((curryLeftLI (𝕜 := ℂ) (E := Fin d → ℂ) (F := ℂ) (n := n)).toContinuousLinearMap ∘L
        fderiv ℂ f z) z :=
    ((curryLeftLI (𝕜 := ℂ) (E := Fin d → ℂ) (F := ℂ)
      (n := n)).toContinuousLinearMap.hasFDerivAt (x := f z)).comp z hf.hasFDerivAt
  exact h.clm_apply (hasFDerivAt_euler T x z)

theorem anchor_euler (hx : ∀ i ∈ T, x i = 0) : anchor T z (euler T x z) = z - x := by
  ext i
  by_cases hi : i ∈ T <;> simp [anchor_apply, euler, hi, hx]

/-- **Cartan's formula** for the Euler field: the right hand side is the Lie derivative. -/
theorem frameDeriv_contractEuler_add (hx : ∀ i ∈ T, x i = 0)
    {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ} (hf : DifferentiableAt ℂ f z) :
    frameDeriv T (contractEuler T x f) z + contractEuler T x (frameDeriv T f) z =
      fderiv ℂ f z (z - x) + (f z).fderivCompContinuousLinearMap
        (ContinuousLinearMap.id ℂ (Fin d → ℂ)) (outerProj T) := by
  have h3 : ∀ v, outerProj T (anchor T z v) = outerProj T v := fun v => by
    ext i
    by_cases hi : i ∈ T <;> simp [anchor_apply, outerProj_apply, hi]
  have h4 : ∀ (w : Fin (n + 1) → Fin d → ℂ) (i : Fin (n + 1)) (a : Fin d → ℂ),
      i.succ.removeNth (Matrix.vecCons a w : Fin (n + 2) → Fin d → ℂ) =
        Matrix.vecCons a (i.removeNth w) := fun w i a => by
    funext j
    cases j using Fin.cases <;> simp [Fin.removeNth]
  have h5 : ∀ (w : Fin (n + 1) → Fin d → ℂ) (i : Fin (n + 1)),
      f z (fun j => Function.update (fun _ => ContinuousLinearMap.id ℂ (Fin d → ℂ)) i
        (outerProj T) j (w j)) =
        (-1) ^ (i : ℕ) • f z (Matrix.vecCons (outerProj T (w i)) (i.removeNth w)) := fun w i => by
    rw [← map_insertNth]
    congr 1
    funext j
    cases j using i.succAboveCases <;> simp [Fin.removeNth]
  ext w
  simp only [ContinuousAlternatingMap.add_apply, contractEuler, curryLeft_apply_apply,
    frameDeriv_apply, (hasFDerivAt_contractEuler hf).fderiv, fderivCompContinuousLinearMap_apply,
    h5]
  rw [Fin.sum_univ_succ (n := n + 1)]
  simp [anchor_euler hx, h3, h4, pow_succ, Finset.sum_add_distrib]
  ring

theorem anchor_dilationFrame (hx : ∀ i ∈ T, x i = 0) (v : Fin d → ℂ) :
    anchor T (x + t • (z - x)) (dilationFrame T t v) = t • anchor T z v := by
  ext i
  by_cases hi : i ∈ T <;> simp [anchor_apply, dilationFrame_apply, hi, hx, mul_assoc]

section Dilate

variable {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ}
  (hf : DifferentiableAt ℂ f (x + t • (z - x)))

include hf

theorem hasFDerivAt_dilate :
    HasFDerivAt (dilate T x t f) (compContinuousLinearMapCLM (dilationFrame T t) ∘L
      (fderiv ℂ f (x + t • (z - x)) ∘L (t • ContinuousLinearMap.id ℂ (Fin d → ℂ)))) z := by
  have h := hf.hasFDerivAt.comp z ((((hasFDerivAt_id z).sub_const x).const_smul t).const_add x)
  exact (compContinuousLinearMapCLM (dilationFrame T t)).hasFDerivAt.comp z h

/-- The pull-back along a dilation commutes with the exterior derivative. -/
theorem frameDeriv_dilate (hx : ∀ i ∈ T, x i = 0) :
    frameDeriv T (dilate T x t f) z = dilate T x t (frameDeriv T f) z := by
  ext v
  rw [dilate, compContinuousLinearMap_apply, frameDeriv_apply, frameDeriv_apply,
    (hasFDerivAt_dilate hf).fderiv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, ← anchor_dilationFrame hx]
  rfl

/-- The derivative of the pull-back along a dilation in the factor. -/
theorem hasDerivAt_dilate :
    HasDerivAt (fun t => dilate T x t f z)
      ((fderiv ℂ f (x + t • (z - x)) (z - x)).compContinuousLinearMap (dilationFrame T t) +
        (f (x + t • (z - x))).fderivCompContinuousLinearMap (dilationFrame T t)
          (outerProj T)) t := by
  have h := (hf.hasFDerivAt.comp_hasDerivAt t (((hasDerivAt_id t).smul_const (z - x)).const_add
    x)).hasFDerivAt.continuousAlternatingMapCompContinuousLinearMap
      (hasDerivAt_dilationFrame T t).hasFDerivAt
  refine h.hasDerivAt.congr_deriv ?_
  simp

/-- The Lie derivative of the pull-back along a dilation is its derivative in the factor. -/
theorem smul_deriv_dilate :
    t • deriv (fun t => dilate T x t f z) t =
      fderiv ℂ (dilate T x t f) z (z - x) + (dilate T x t f z).fderivCompContinuousLinearMap
        (ContinuousLinearMap.id ℂ (Fin d → ℂ)) (outerProj T) := by
  have h3 : ∀ v, dilationFrame T t (outerProj T v) = t • outerProj T v := fun v => by
    ext i
    by_cases hi : i ∈ T <;> simp [dilationFrame_apply, outerProj_apply, hi]
  rw [(hasDerivAt_dilate hf).deriv, smul_add, (hasFDerivAt_dilate hf).fderiv]
  congr 1
  · ext v
    simp
  · ext v
    rw [ContinuousAlternatingMap.smul_apply, fderivCompContinuousLinearMap_apply,
      fderivCompContinuousLinearMap_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : (fun j => Function.update (fun _ => dilationFrame T t) i (outerProj T) j (v j)) =
        Function.update (fun j => dilationFrame T t (v j)) i (outerProj T (v i)) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    have e2 : dilationFrame T t ∘ (fun j => Function.update
        (fun _ => ContinuousLinearMap.id ℂ (Fin d → ℂ)) i (outerProj T) j (v j)) =
          Function.update (fun j => dilationFrame T t (v j)) i (t • outerProj T (v i)) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp [h3]
      · simp [hj]
    rw [e1, dilate, compContinuousLinearMap_apply, e2, map_update_smul]

end Dilate

/-- **The homotopy formula** for the dilations, in positive degree. -/
theorem frameDeriv_contractEuler_dilate_add (hx : ∀ i ∈ T, x i = 0)
    {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ}
    (hf : DifferentiableAt ℂ f (x + t • (z - x))) :
    frameDeriv T (contractEuler T x (dilate T x t f)) z +
        contractEuler T x (dilate T x t (frameDeriv T f)) z =
      t • deriv (fun t => dilate T x t f z) t := by
  rw [smul_deriv_dilate hf, ← frameDeriv_contractEuler_add hx
    (hasFDerivAt_dilate hf).differentiableAt, contractEuler, contractEuler,
    frameDeriv_dilate hf hx]

/-- **The homotopy formula** for the dilations, in degree zero. -/
theorem contractEuler_dilate_frameDeriv (hx : ∀ i ∈ T, x i = 0)
    {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin 0]→L[ℂ] ℂ}
    (hf : DifferentiableAt ℂ f (x + t • (z - x))) :
    contractEuler T x (dilate T x t (frameDeriv T f)) z =
      t • deriv (fun t => dilate T x t f z) t := by
  rw [smul_deriv_dilate hf, contractEuler, ← frameDeriv_dilate hf hx,
    fderivCompContinuousLinearMap_of_isEmpty, Pi.zero_apply, Pi.zero_apply, _root_.zero_apply,
    add_zero]
  ext v
  rw [curryLeft_apply_apply, frameDeriv_apply, Fin.sum_univ_one]
  simp [anchor_euler hx]

end FurtherNotions.DeligneWeight
