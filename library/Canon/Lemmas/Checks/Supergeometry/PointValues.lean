/-
Values of field theories of dimension 0|1 at the points of the manifold.
-/
import Canon.Lemmas.Checks.Supergeometry.PointFamilies
import Canon.Lemmas.Supergeometry.ConnectedValues

/-!
# Values of field theories at points

A field theory of dimension `0|1` gives the constant families at a point of the manifold one real
number, whatever the parameters are, and zero in odd degree.

## Main results

* `Checks.existsUnique_onPath_const`: the value at a point.
* `Checks.onPath_point_eq_zero`: in odd degree the values over the ordinary point are zero.
-/

open Supermanifold
open scoped Manifold ContDiff

namespace Checks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {n : ℤ} (Φ : EuclideanFieldTheory n I X)

/-- **The value at a point**: a theory gives all constant families at `x` the same real number. -/
theorem existsUnique_onPath_const (x : X) : ∃! c : ℝ, ∀ S : Supermanifold,
    Φ.onPath (OddPath.const I S x) = algebraMap ℝ (S.functions ⊤) c := by
  let a := Φ.onPath (OddPath.const I pointSupermanifold x)
  have ha : a = algebraMap ℝ _ (pointFunctionsEquiv a) :=
    pointFunctionsEquiv.injective (AlgEquiv.commutes pointFunctionsEquiv _).symm
  refine ⟨pointFunctionsEquiv a, fun S => ?_, fun c hc => ?_⟩
  · rw [← const_comp x (toPoint S), Φ.onPath_comp]
    exact (congrArg (toPoint S).onGlobal.toAlgHom ha).trans (AlgHom.commutes _ _)
  · exact ((congrArg pointFunctionsEquiv (hc pointSupermanifold)).trans
      (AlgEquiv.commutes _ c)).symm

/-- In odd degree the value over the ordinary point is zero. -/
theorem onPath_point_eq_zero (hn : Odd n) (P : OddPath I X pointSupermanifold) :
    Φ.onPath P = 0 := by
  have h := Φ.parity_onPath P
  rw [parity_function_point, hn.neg_one_zpow, neg_one_smul] at h
  exact pointFunctionsEquiv.injective ((self_eq_neg.1 ((congrArg pointFunctionsEquiv h).trans
    (map_neg pointFunctionsEquiv _))).trans (map_zero pointFunctionsEquiv).symm)

end Checks
