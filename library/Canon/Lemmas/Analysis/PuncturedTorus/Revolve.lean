/-
Revolving the first coordinate about an axis.
-/
import Canon.Lemmas.Analysis.PuncturedTorus.Immersive
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Revolution by the complex exponential

The map `(y, θ) ↦ (exp (y₀ + 2πiθ), y₁, …)` is an immersion of `ℝᵐ⁺¹ × ℝ` into `ℝᵐ⁺²`, periodic
in `θ`.

## Main definitions

* `PuncturedTorus.initVec`, `PuncturedTorus.lastCoord`: the splitting of the last coordinate.
* `PuncturedTorus.revolve`.
-/

open Filter Set Complex
open scoped Topology ContDiff Real

noncomputable section

namespace PuncturedTorus

variable {m : ℕ}

/-- All coordinates but the last. -/
def initVec (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => EuclideanSpace.proj i.castSucc)

/-- The last coordinate. -/
def lastCoord (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
  EuclideanSpace.proj (Fin.last m)

@[simp] theorem initVec_apply (x : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    initVec m x i = x i.castSucc := rfl

@[simp] theorem lastCoord_apply (x : EuclideanSpace ℝ (Fin (m + 1))) :
    lastCoord m x = x (Fin.last m) := rfl

theorem ext_init_last {x y : EuclideanSpace ℝ (Fin (m + 1))} (h : initVec m x = initVec m y)
    (h' : lastCoord m x = lastCoord m y) : x = y := by
  ext i
  induction i using Fin.lastCases with
  | last => exact h'
  | cast i => exact congrArg (fun z : EuclideanSpace ℝ (Fin m) => z i) h

theorem initVec_intVec (k : Fin (m + 1) → ℤ) :
    initVec m (intVec k) = intVec fun i => k i.castSucc := by
  ext i
  rfl

theorem lastCoord_intVec (k : Fin (m + 1) → ℤ) : lastCoord m (intVec k) = k (Fin.last m) := rfl

/-- The exponent of the revolution. -/
def revolveExponent (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) × ℝ →L[ℝ] ℂ :=
  (ofRealCLM.comp (EuclideanSpace.proj 0)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ) +
    (2 * (π : ℂ) * I) •
      ofRealCLM.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ)

theorem revolveExponent_apply (q : EuclideanSpace ℝ (Fin (m + 1)) × ℝ) :
    revolveExponent m q = (q.1 0 : ℂ) + 2 * π * I * q.2 := by
  simp [revolveExponent]

/-- A complex number in the first and last place, the other coordinates from a vector. -/
def revolveFrame (m : ℕ) :
    ℂ × EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2)) :=
  (EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Fin.lastCases (imCLM.comp (ContinuousLinearMap.fst ℝ _ _))
      fun j => if j = 0 then reCLM.comp (ContinuousLinearMap.fst ℝ _ _)
        else (EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ _ _)))

theorem revolveFrame_last (z : ℂ × EuclideanSpace ℝ (Fin (m + 1))) :
    revolveFrame m z (Fin.last (m + 1)) = z.1.im := by
  simp [revolveFrame]

theorem revolveFrame_castSucc (z : ℂ × EuclideanSpace ℝ (Fin (m + 1))) (j : Fin (m + 1)) :
    revolveFrame m z j.castSucc = if j = 0 then z.1.re else z.2 j := by
  simp only [revolveFrame, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply, ContinuousLinearMap.pi_apply,
    Fin.lastCases_castSucc]
  split_ifs <;> rfl

/-- The revolution of the first coordinate. -/
def revolve (m : ℕ) (q : EuclideanSpace ℝ (Fin (m + 1)) × ℝ) : EuclideanSpace ℝ (Fin (m + 2)) :=
  revolveFrame m (exp (revolveExponent m q), q.1)

theorem revolve_add_int (y : EuclideanSpace ℝ (Fin (m + 1))) (θ : ℝ) (k : ℤ) :
    revolve m (y, θ + k) = revolve m (y, θ) := by
  have h : exp (revolveExponent m (y, θ + k)) = exp (revolveExponent m (y, θ)) := by
    simp only [revolveExponent_apply, ofReal_add, ofReal_intCast]
    rw [show (y 0 : ℂ) + 2 * π * I * (θ + k) = (y 0 + 2 * π * I * θ) + k * (2 * π * I) by ring,
      exp_periodic.int_mul k]
  simp only [revolve, h]

theorem contDiff_revolve : ContDiff ℝ ∞ (revolve m) :=
  (revolveFrame m).contDiff.comp ((revolveExponent m).contDiff.cexp.prodMk contDiff_fst)

theorem isImmersiveAt_revolve (q : EuclideanSpace ℝ (Fin (m + 1)) × ℝ) :
    IsImmersiveAt (revolve m) q := by
  refine ⟨Eventually.of_forall fun _ => contDiff_revolve.contDiffAt, ?_⟩
  have h := (revolveFrame m).hasFDerivAt.comp q
    ((revolveExponent m).hasFDerivAt (x := q) |>.cexp.prodMk (hasFDerivAt_fst (𝕜 := ℝ)))
  rw [show revolve m = revolveFrame m ∘ fun q => (exp (revolveExponent m q), q.1) from rfl,
    h.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul] at hv
  have hz : exp (revolveExponent m q) * revolveExponent m v = 0 := by
    refine Complex.ext ?_ ?_
    · have := congrArg (fun z : EuclideanSpace ℝ (Fin (m + 2)) => z (Fin.castSucc 0)) hv
      simp only [revolveFrame_castSucc, if_true] at this
      simpa using this
    · have := congrArg (fun z : EuclideanSpace ℝ (Fin (m + 2)) => z (Fin.last (m + 1))) hv
      simpa [revolveFrame_last] using this
  have he := (mul_eq_zero.1 hz).resolve_left (exp_ne_zero _)
  rw [revolveExponent_apply] at he
  have h0 : v.1 0 = 0 := by simpa using congrArg Complex.re he
  have h1 : v.2 = 0 := by simpa [Real.pi_ne_zero] using congrArg Complex.im he
  refine Prod.ext ?_ h1
  ext j
  rcases eq_or_ne j 0 with rfl | hj
  · exact h0
  · have := congrArg (fun z : EuclideanSpace ℝ (Fin (m + 2)) => z j.castSucc) hv
    simpa [revolveFrame_castSucc, hj] using this

end PuncturedTorus

end
