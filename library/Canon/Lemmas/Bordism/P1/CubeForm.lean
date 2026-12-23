/-
The trace of the cube of the Maurer–Cartan form of a map to the automorphisms of `ℂ³`.
-/
import Canon.Lemmas.Bordism.P1.ComplexForm
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.MaurerCartan

/-!
# The trace of the cube of `g⁻¹ dg`

For a map `g` of a three-manifold to the automorphisms of `ℂ³` let `a = g⁻¹ dg`.  The three-form
`Re tr (a ∧ a ∧ a)` has the value `∑ sign σ · Re tr (a v₀ a v₁ a v₂)`, the vectors permuted by `σ`.

## Main definitions

* `BordismB.leftForm`: the form `g⁻¹ dg`.
* `BordismB.cubeForm`: the three-form.

## Main results

* `BordismB.cubeForm_apply`: its value.
* `BordismB.cubeForm_eventually_const`: it vanishes where the map is constant.
-/

open Set Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

open Manifold3.KKT

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  (g : M → ComplexEnd 3)

/-- The form `g⁻¹ dg`. -/
def leftForm (x : M) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ComplexEnd 3 :=
  (ContinuousLinearMap.compL ℝ (Fin 3 → ℂ) (Fin 3 → ℂ) (Fin 3 → ℂ) (Ring.inverse (g x))).comp
    (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ComplexEnd 3 from mvfderiv (𝓡 3) g x)

/-- The value of `g⁻¹ dg`. -/
theorem leftForm_apply (x : M) (v : TangentSpace (𝓡 3) x) :
    leftForm g x v = Ring.inverse (g x) * mvfderiv (𝓡 3) g x v := rfl

/-- The three-form `Re tr (a ∧ a ∧ a)` of `a = g⁻¹ dg`. -/
def cubeForm (x : M) : TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ :=
  show EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ from
    ContinuousMultilinearMap.alternatization ((reTrace 3).compContinuousMultilinearMap
      ((ContinuousMultilinearMap.mkPiAlgebraFin ℝ 3 (ComplexEnd 3)).compContinuousLinearMap
        fun _ => leftForm g x))

/-- **The value of the three-form.** -/
theorem cubeForm_apply (x : M) (v : Fin 3 → TangentSpace (𝓡 3) x) :
    cubeForm g x v = ∑ e : Equiv.Perm (Fin 3), ((Equiv.Perm.sign e : ℤ) : ℝ) *
      reTrace 3 (leftForm g x (v (e 0)) * leftForm g x (v (e 1)) * leftForm g x (v (e 2))) := by
  show ContinuousMultilinearMap.alternatization _ (show Fin 3 → EuclideanSpace ℝ (Fin 3) from v) = _
  rw [ContinuousMultilinearMap.alternatization_apply_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine congrArg (_ * ·) ?_
  simp [List.ofFn_succ, mul_assoc]
  rfl

variable {g}

/-- The form vanishes where `g` is constant near the point. -/
theorem cubeForm_eventually_const {x : M} {c : ComplexEnd 3} (h : g =ᶠ[𝓝 x] fun _ => c) :
    cubeForm g x = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hz : mvfderiv (𝓡 3) g x = 0 := by
    show mfderiv (𝓡 3) 𝓘(ℝ, ComplexEnd 3) g x = 0
    rw [h.mfderiv_eq, mfderiv_const]
    rfl
  refine (cubeForm_apply g x v).trans ?_
  show _ = (0 : ℝ)
  exact Finset.sum_eq_zero fun e _ => by simp [leftForm_apply, hz]

end BordismB

end
