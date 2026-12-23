/-
Spaces with the homotopy type of a CW complex.
-/
import Canon.Lemmas.CWComplex.LocallyPathConnected
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Instances.RatLemmas

/-!
# Path components of spaces of the homotopy type of a CW complex

A homotopy equivalence pulls path components back to path components, so a space homotopy
equivalent to a CW complex has open path components.  The rational numbers, whose path
components are the points, are therefore homotopy equivalent to no CW complex.

## Main results

* `Topology.CWComplex.isOpen_pathComponent_of_homotopyEquiv`: path components are open.
* `Topology.CWComplex.isEmpty_homotopyEquiv_rat`: `ℚ` has not the homotopy type of a CW complex.
-/

open Set Topology
open scoped ContinuousMap

namespace Topology.CWComplex

variable {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]

/-- A homotopy equivalence pulls the path component of the image of a point back to the path
component of the point. -/
theorem preimage_pathComponent_of_homotopyEquiv (e : X ≃ₕ K) (x : X) :
    e.toFun ⁻¹' pathComponent (e.toFun x) = pathComponent x := by
  obtain ⟨H⟩ := e.left_inv
  have hj : ∀ y : X, Joined (e.invFun (e.toFun y)) y := fun y => ⟨H.evalAt y⟩
  refine Set.ext fun y => ⟨fun h => ?_, fun h => h.map e.toFun.continuous⟩
  exact (hj x).symm.trans ((Joined.map h e.invFun.continuous).trans (hj y))

/-- A space homotopy equivalent to a CW complex has open path components. -/
theorem isOpen_pathComponent_of_homotopyEquiv [T2Space K] [CWComplex (univ : Set K)]
    (e : X ≃ₕ K) (x : X) : IsOpen (pathComponent x) := by
  have := locallyPathConnectedSpace K
  rw [← preimage_pathComponent_of_homotopyEquiv e x]
  exact (IsOpen.pathComponent (e.toFun x)).preimage e.toFun.continuous

/-- No CW complex is homotopy equivalent to the rational numbers. -/
theorem isEmpty_homotopyEquiv_rat [T2Space K] [CWComplex (univ : Set K)] :
    IsEmpty (ℚ ≃ₕ K) := by
  refine ⟨fun e => ?_⟩
  have h : pathComponent (0 : ℚ) = {0} :=
    Subset.antisymm ((pathComponent_subset_component 0).trans
      (connectedComponent_eq_singleton 0).subset) (by simp)
  have ho := isOpen_pathComponent_of_homotopyEquiv e 0
  rw [h] at ho
  exact not_isOpen_singleton (0 : ℚ) ho

end Topology.CWComplex
