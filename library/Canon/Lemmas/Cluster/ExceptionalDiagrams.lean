/-
The exceptional diagrams and the Dynkin diagrams.
-/
import Canon.Cluster.ExceptionalQuiver
import Canon.PrincipalGraph.Dynkin
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# The exceptional diagrams and the Dynkin diagrams

The diagrams of the exceptional mutation-finite quivers are compared with the Dynkin diagrams and
with each other.

## Main results

* `Cluster.ExceptionalType.graph_dynkin`: the diagrams of the types `E₆`, `E₇`, `E₈` are those of
  the Cartan matrices.
* `Cluster.ExceptionalType.graph_affine`: the diagrams of the types `Ẽ₆`, `Ẽ₇`, `Ẽ₈` are the
  extended Dynkin diagrams.
* `Cluster.ExceptionalType.graph_elliptic`: doubling a vertex gives the elliptic diagrams.
* `Cluster.ExceptionalType.graph_derksenOwen`: the diagram `X₆` is `X₇` without a vertex.
-/

namespace Cluster.ExceptionalType

/-- **The Dynkin types.**  The diagrams of the types `E₆`, `E₇` and `E₈` are those of the Cartan
matrices of these types. -/
theorem graph_dynkin :
    (∃ e : Fin 6 ≃ Fin E₆.rank,
      CartanMatrix.E₆ = 2 - (E₆.graph.submatrix e e).map fun n => (n : ℤ)) ∧
    (∃ e : Fin 7 ≃ Fin E₇.rank,
      CartanMatrix.E₇ = 2 - (E₇.graph.submatrix e e).map fun n => (n : ℤ)) ∧
    ∃ e : Fin 8 ≃ Fin E₈.rank,
      CartanMatrix.E₈ = 2 - (E₈.graph.submatrix e e).map fun n => (n : ℤ) :=
  ⟨⟨Equiv.trans ⟨![0, 5, 1, 2, 3, 4], ![0, 2, 3, 4, 5, 1], by decide, by decide⟩
      (finCongr rfl), by decide⟩,
    ⟨Equiv.trans ⟨![0, 6, 1, 2, 3, 4, 5], ![0, 2, 3, 4, 5, 6, 1], by decide, by decide⟩
      (finCongr rfl), by decide⟩,
    ⟨Equiv.trans ⟨![0, 7, 1, 2, 3, 4, 5, 6], ![0, 2, 3, 4, 5, 6, 7, 1], by decide, by decide⟩
      (finCongr rfl), by decide⟩⟩

/-- **The affine types.**  The diagrams of the types `Ẽ₆`, `Ẽ₇` and `Ẽ₈` are the extended Dynkin
diagrams. -/
theorem graph_affine :
    (∃ e : Fin 7 ≃ Fin affineE₆.rank, ∀ i j,
      PointedGraph.affineDynkinE6.adj i j = affineE₆.graph (e i) (e j)) ∧
    (∃ e : Fin 8 ≃ Fin affineE₇.rank, ∀ i j,
      PointedGraph.affineDynkinE7.adj i j = affineE₇.graph (e i) (e j)) ∧
    ∃ e : Fin 9 ≃ Fin affineE₈.rank, ∀ i j,
      PointedGraph.affineDynkinE8.adj i j = affineE₈.graph (e i) (e j) := by
  refine ⟨⟨Equiv.trans ⟨![2, 1, 0, 3, 4, 5, 6], ![2, 1, 0, 3, 4, 5, 6], by decide, by decide⟩
      (finCongr rfl), by decide⟩,
    ⟨Equiv.trans ⟨![4, 3, 2, 0, 5, 6, 7, 1], ![3, 7, 2, 1, 0, 4, 5, 6], by decide, by decide⟩
      (finCongr rfl), by decide⟩,
    ⟨Equiv.trans ⟨![8, 7, 6, 5, 4, 0, 2, 3, 1], ![5, 8, 6, 7, 4, 3, 2, 1, 0], by decide, by decide⟩
      (finCongr rfl), by decide⟩⟩

/-- **The elliptic types.**  The diagrams of the types `E₆^(1,1)`, `E₇^(1,1)` and `E₈^(1,1)` arise
from those of the affine types when the centre `0` is replaced by the two ends `0` and `1` of a
double edge. -/
theorem graph_elliptic :
    (∀ i j : Fin 8, ellipticE₆.graph i j = if s(i, j) = s(0, 1) then 2 else
      affineE₆.graph (Fin.predAbove (n := 7) 0 i) (Fin.predAbove (n := 7) 0 j)) ∧
    (∀ i j : Fin 9, ellipticE₇.graph i j = if s(i, j) = s(0, 1) then 2 else
      affineE₇.graph (Fin.predAbove (n := 8) 0 i) (Fin.predAbove (n := 8) 0 j)) ∧
    ∀ i j : Fin 10, ellipticE₈.graph i j = if s(i, j) = s(0, 1) then 2 else
      affineE₈.graph (Fin.predAbove (n := 9) 0 i) (Fin.predAbove (n := 9) 0 j) := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩ <;> fin_cases i <;> fin_cases j <;> rfl

/-- **The types of Derksen and Owen.**  The diagram `X₆` is the diagram `X₇` without an end of one
of its three double edges. -/
theorem graph_derksenOwen (i j : Fin 6) : X₆.graph i j = X₇.graph i.castSucc j.castSucc := by
  fin_cases i <;> fin_cases j <;> rfl

end Cluster.ExceptionalType
