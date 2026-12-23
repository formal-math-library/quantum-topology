/-
The cobordisms made of disks at the smoothing of the bigon with the circle.
-/
import Canon.Lemmas.BarNatan.ReducedEntry
import Canon.Lemmas.BarNatan.ReidemeisterTwo

/-!
# Disks at the circle of the bigon

## Main results

* `BarNatan.bigon_cap_comp_saddle`, `BarNatan.bigon_saddle_comp_cup`: the disk that caps the
  circle off with the saddle from `00` to `01`, and the saddle from `01` to `11` with the disk
  that creates the circle, are cobordisms made of disks between the bigon and parallel strands;
* `BarNatan.cubeSign_bigon`, `BarNatan.bigon_contracted_of_ne`: the signs and the contracted
  states of the cube of the bigon.
-/

open CategoryTheory

namespace BarNatan

open TangleDiagram

/-- The signs of the four edges of the cube of the bigon, its crossings being ordered by their
numbers: only the edge from `10` to `11` carries the sign `-1`. -/
theorem cubeSign_bigon :
    cubeSign (inferInstance : LinearOrder (Fin 2)) ![false, false] ![true, false] = 1 ∧
      cubeSign (inferInstance : LinearOrder (Fin 2)) ![false, false] ![false, true] = 1 ∧
      cubeSign (inferInstance : LinearOrder (Fin 2)) ![false, true] ![true, true] = 1 ∧
      cubeSign (inferInstance : LinearOrder (Fin 2)) ![true, false] ![true, true] = -1 := by
  decide

/-- Every smoothing of the bigon other than `01` is one of the three that the homotopy of the
circle contracts. -/
theorem bigon_contracted_of_ne : ∀ x : Fin 2 → Bool, x ≠ ![false, true] →
    x = ![false, false] ∨ x = ![true, false] ∨ x = ![true, true] := by
  decide

/-- From the smoothing of the bigon with the circle to the parallel strands: the disk that caps
the circle off, followed by the saddle from `00` to `01` and the product cobordism, is the
cobordism made of disks. -/
theorem bigon_cap_comp_saddle :
    (Cobordism.disks (bigon.smoothing ![true, false]) (bigon.smoothing ![false, false])).compSearch
        ((bigon.cubeCob ![false, false] ![false, true]).compSearch
          (Cobordism.disks (bigon.smoothing ![false, true]) (parallel.smoothing ![]))) =
      Cobordism.disks (bigon.smoothing ![true, false]) (parallel.smoothing ![]) := by
  rw [← Cobordism.comp_eq_compSearch, ← Cobordism.comp_eq_compSearch, ← Cobordism.comp_assoc,
    Cobordism.comp_eq_compSearch, Cobordism.comp_eq_compSearch]
  exact (congrArg (Cobordism.compSearch · _) (bigonCube_hasCircle.cap_comp_edge
    (s := ![false, true]) (by decide) (by decide))).trans (bigonCube_hasCircle.disks_out_comp
      (by decide) (fun q => (parallel_pair q).trans (bigon_pair_01 q).symm) (by decide))

/-- From the parallel strands to the smoothing of the bigon with the circle: the product
cobordism and the saddle from `01` to `11`, followed by the disk that creates the circle, is
the cobordism made of disks. -/
theorem bigon_saddle_comp_cup :
    (Cobordism.disks (parallel.smoothing ![]) (bigon.smoothing ![false, true])).compSearch
        ((bigon.cubeCob ![false, true] ![true, true]).compSearch
          (Cobordism.disks (bigon.smoothing ![true, true]) (bigon.smoothing ![true, false]))) =
      Cobordism.disks (parallel.smoothing ![]) (bigon.smoothing ![true, false]) :=
  (congrArg (Cobordism.compSearch _) (bigonCube_hasCircle.edge_comp_cup (s := ![false, true])
    (by decide) (by decide))).trans (bigonCube_hasCircle.comp_disks_into (by decide)
      (fun q => (parallel_pair q).trans (bigon_pair_01 q).symm) (by decide))

end BarNatan
