/-
Elements of the quasi-local algebra that belong to no finite volume.
-/
import Canon.Lemmas.Quantum.Lattice.LocalUnits
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Nonlocal elements

On infinitely many sites the algebras of the finite volumes do not exhaust the quasi-local algebra.

* `ComparisonTheorems.BulkGap.exists_notMem_range`: an element of no finite volume.
-/

open Quantum.Lattice

namespace ComparisonTheorems.BulkGap

/-- On an infinite countable set of sites with at least two levels some element of the quasi-local
algebra belongs to no finite volume. -/
theorem exists_notMem_range {V : Type*} [DecidableEq V] [Infinite V] [Countable V] {d : V → ℕ}
    (hd : ∀ x, 2 ≤ d x) {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι) :
    ∃ a, ∀ X b, ι X b ≠ a := by
  by_contra! h
  let S : Finset V → Submodule ℂ A := fun X => LinearMap.range (ι X).toAlgHom.toLinearMap
  have hS : ∀ X, IsClosed (S X : Set A) := fun X => (S X).closed_of_finiteDimensional
  obtain ⟨X, hX⟩ := nonempty_interior_of_iUnion_of_closed hS
    (Set.eq_univ_of_forall fun a => Set.mem_iUnion.2 (h a))
  have htop := (S X).eq_top_of_nonempty_interior' hX
  obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset X
  let u : ∀ x : ({p} : Finset V), Fin (d x) := fun x => ⟨0, by have := hd x; omega⟩
  let v : ∀ x : ({p} : Finset V), Fin (d x) := fun x => ⟨1, by have := hd x; omega⟩
  have huv : u ≠ v := fun h => by
    have := congrArg Fin.val (congrFun h ⟨p, Finset.mem_singleton_self p⟩)
    simp [u, v] at this
  obtain ⟨b, hb⟩ := LinearMap.range_eq_top.1 htop (ι {p} (matrixUnit {p} u v))
  have hc : Commute (ι X b) (ι {p} (matrixUnit {p} v u)) :=
    hι.commute_apply (Finset.disjoint_singleton_right.2 hp) _ _
  rw [show ι X b = ι {p} (matrixUnit {p} u v) from hb, Commute, SemiconjBy, ← map_mul, ← map_mul,
    matrixUnit_mul, matrixUnit_mul, if_pos rfl, if_pos rfl] at hc
  have h1 := congrFun (congrFun (congrArg opMatrix (hι.injective _ hc)) u) u
  rw [opMatrix_matrixUnit, opMatrix_matrixUnit, Matrix.single_apply_same,
    Matrix.single_apply_of_row_ne huv.symm] at h1
  exact one_ne_zero h1

end ComparisonTheorems.BulkGap
