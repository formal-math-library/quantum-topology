import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseCalculus

/-!
# Rules for the derivative along the fibres

The derivative along the fibres of a trivial bundle is local on open sets of the bundle and
additive on maps smooth along the fibres.

## Main results

* `Canon.Bordism.eqOn_fibreDeriv`: maps equal on an open set have the same derivative there.
* `Canon.Bordism.IsSmoothAlongFibres.fibreDeriv_add_apply`: the derivative of a sum.
-/

open Set Filter

universe u

namespace Canon.Bordism

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {P : Type*} [TopologicalSpace P] {f g : E × P → F} {U : Set (E × P)}

/-- Maps equal on an open set have the same derivative along the fibres there. -/
theorem eqOn_fibreDeriv (hU : IsOpen U) (h : EqOn f g U) :
    EqOn (fibreDeriv f) (fibreDeriv g) U :=
  fun _ hq ↦ (eventuallyEq_slice_of_eqOn hU h hq).fderiv_eq

/-- The derivative along the fibres of a sum is the sum of the derivatives. -/
theorem IsSmoothAlongFibres.fibreDeriv_add_apply (hf : IsSmoothAlongFibres f U)
    (hg : IsSmoothAlongFibres g U) {q : E × P} (hq : q ∈ U) (v : E) :
    Canon.Bordism.fibreDeriv (f + g) q v =
      Canon.Bordism.fibreDeriv f q v + Canon.Bordism.fibreDeriv g q v := by
  show fderiv ℝ ((fun e ↦ f (e, q.2)) + fun e ↦ g (e, q.2)) q.1 v = _
  rw [((hf.hasFDerivAt hq).add (hg.hasFDerivAt hq)).fderiv]
  simp

end Canon.Bordism
