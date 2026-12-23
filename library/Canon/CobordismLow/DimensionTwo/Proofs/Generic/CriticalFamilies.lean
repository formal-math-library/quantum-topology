import Canon.Lemmas.CobordismLow.Generic.CriticalPoints
import Canon.CobordismLow.DimensionTwo.Proofs.Generic.Fibrewise

/-!
# Jets in families smooth along the fibres

The mixed derivatives of a family of functions on the plane which is smooth along the fibres are
smooth along the fibres again, so continuous in the point and the parameter.

## Main results

* `CobordismLow.continuous_mixedPartial_of_isSmoothAlongFibres`
* `CobordismLow.isSmoothAlongFibres_mixedPartial`
-/

open Set Canon.Bordism
open scoped ContDiff

noncomputable section

namespace CobordismLow

variable {P : Type*} [TopologicalSpace P]

/-- The mixed derivatives of a family smooth along the fibres are again smooth along the
fibres. -/
theorem isSmoothAlongFibres_mixedPartial {f : (ℝ × ℝ) × P → ℝ}
    (hf : IsSmoothAlongFibres f univ) (i j : ℕ) :
    IsSmoothAlongFibres
      (fun q : (ℝ × ℝ) × P => mixedPartial i j (fun e => f (e, q.2)) q.1) univ := by
  have step : ∀ (b : Bool) (g : (ℝ × ℝ) × P → ℝ), IsSmoothAlongFibres g univ →
      IsSmoothAlongFibres
        (fun q : (ℝ × ℝ) × P => planePartial b (fun e => g (e, q.2)) q.1) univ :=
    fun b g hg => (hg.fibreDeriv isOpen_univ).comp_left
      (ContinuousLinearMap.apply ℝ ℝ (planeVector b))
  have hj : ∀ j, IsSmoothAlongFibres
      (fun q : (ℝ × ℝ) × P => (planePartial true)^[j] (fun e => f (e, q.2)) q.1) univ := fun j => by
    induction j with
    | zero => exact hf
    | succ j ih =>
      simp only [Function.iterate_succ_apply']
      exact step true _ ih
  induction i with
  | zero => exact hj j
  | succ i ih =>
    simp only [← planePartial_false_mixedPartial]
    exact step false _ ih

/-- The mixed derivatives of a family smooth along the fibres are continuous in the parameter and
the point. -/
theorem continuous_mixedPartial_of_isSmoothAlongFibres {f : (ℝ × ℝ) × P → ℝ}
    (hf : IsSmoothAlongFibres f univ) (i j : ℕ) :
    Continuous fun q : P × (ℝ × ℝ) => mixedPartial i j (fun e => f (e, q.1)) q.2 :=
  (continuousOn_univ.1 (isSmoothAlongFibres_mixedPartial hf i j).continuousOn).comp
    continuous_swap

end CobordismLow
