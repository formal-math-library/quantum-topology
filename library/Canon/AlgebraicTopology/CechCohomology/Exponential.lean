/-
The connecting map of the exponential sequence in Čech cohomology.
-/
import Canon.Lemmas.AlgebraicTopology.CechCohomology.Exponential

/-!
# The exponential sequence

## Main definitions

* `CechCohomology.expConnecting`: the connecting map of `0 → ℤ → ℂ → ℂˣ → 1`.
-/

noncomputable section

namespace CechCohomology

universe u

/-- **The connecting map of the exponential sequence** `0 → ℤ → ℂ → ℂˣ → 1`, whose maps are the
inclusion and `z ↦ exp (2πi z)`, on a paracompact Hausdorff space: it takes the class of a cocycle
`exp (2πi a)` to the class of the coboundary of `a`.  Every class has such a cocycle on a fine
enough cover.

See more: teleman-five-lectures-tft p.10 -/
def expConnecting (X : Type u) [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (n : ℕ) :
    CechCohomology X (Additive ℂˣ) n →+ CechCohomology X ℤ (n + 1) :=
  AddMonoidHom.mk' (fun w => (exists_isExpConnected w).choose) fun w w' =>
    (exists_isExpConnected (w + w')).choose_spec.unique
      ((exists_isExpConnected w).choose_spec.add (exists_isExpConnected w').choose_spec)

end CechCohomology
