/-
Planar codes: closed walks of faces bound sets of crossings.
-/
import Canon.Lemmas.Diagram.PlanarityCriterion
import Mathlib.Data.Real.Basic

/-!
# Potentials on the crossings of a planar code

A function `z` on the darts of a code that changes sign along every arc records how often, and in
which direction, a walk from face to face crosses each arc.  The walk is closed when the values of
`z` on the darts of every face add up to zero.  On a planar code every such `z` is the coboundary
of a function on the crossings: `z d = χ d - χ (edge d)` with `χ` constant on the four darts of
every crossing (`Diagram.PD.IsPlanar.exists_crossing_potential`).  This is the form of the Jordan
curve theorem for a closed curve that is transverse to the diagram; it is the statement
`Diagram.PD.IsPlanar.exists_flow_potential` for the dual map, in which faces and crossings are
exchanged.
-/

open CombinatorialMapB

namespace CombinatorialMapB

variable {D : Type*}

/-- The rotation and the involution of a map generate the same subgroup as the face permutation
and the involution. -/
theorem numOrbits_mul_pair (σ α : Equiv.Perm D) (hα : ∀ d, α (α d) = d) :
    numOrbits ({σ * α, α} : Set (Equiv.Perm D)) = numOrbits ({σ, α} : Set (Equiv.Perm D)) := by
  have hαα : α * α = 1 := Equiv.ext fun d => hα d
  have h : Subgroup.closure ({σ * α, α} : Set (Equiv.Perm D)) =
      Subgroup.closure ({σ, α} : Set (Equiv.Perm D)) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert _ _))
          (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
      · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    · rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      · have h1 : g * α ∈ Subgroup.closure ({g * α, α} : Set (Equiv.Perm D)) :=
          Subgroup.subset_closure (Set.mem_insert _ _)
        have h2 : α ∈ Subgroup.closure ({g * α, α} : Set (Equiv.Perm D)) :=
          Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
        have h3 := Subgroup.mul_mem _ h1 h2
        rwa [mul_assoc, hαα, mul_one] at h3
      · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  unfold numOrbits
  rw [h]

end CombinatorialMapB

namespace Diagram

namespace PD

/-- **Closed walks of faces on a planar code.**  Let `z` be a real function on the darts of a
planar code that changes sign along every arc and whose weighted sum against every function
constant around the faces vanishes.  Then `z d = χ d - χ (edge d)` for a function `χ` that takes
the same value on the four darts of every crossing. -/
theorem IsPlanar.exists_crossing_potential {D : PD} (hD : D.IsPlanar) (z : D.Dart → ℝ)
    (hz : ∀ d, z (D.edge d) = -z d)
    (hc : ∀ u : D.Dart → ℝ, (∀ d, u (D.rot (D.edge d)) = u d) → ∑ d, u d * z d = 0) :
    ∃ χ : D.Dart → ℝ, (∀ d, χ (D.rot d) = χ d) ∧ ∀ d, z d = χ d - χ (D.edge d) := by
  have hmul : D.rotPerm * D.edgePerm * D.edgePerm = D.rotPerm :=
    Equiv.ext fun d => by
      simp only [Equiv.Perm.mul_apply, edgePerm_apply, D.edge_edge]
  have euler : numOrbits ({D.rotPerm * D.edgePerm} : Set (Equiv.Perm D.Dart)) +
      numOrbits ({D.rotPerm * D.edgePerm * D.edgePerm} : Set (Equiv.Perm D.Dart)) =
      numOrbits ({D.edgePerm} : Set (Equiv.Perm D.Dart)) +
        2 * numOrbits ({D.rotPerm * D.edgePerm, D.edgePerm} : Set (Equiv.Perm D.Dart)) := by
    rw [hmul, numOrbits_mul_pair _ _ D.edge_edge, numOrbits_rotPerm, numOrbits_edgePerm,
      numOrbits_rotPerm_edgePerm, ← numCycles_eq_numOrbits]
    have h' : D.numFaces = D.numCrossings + 2 * D.numPieces := hD
    unfold numFaces at h'
    omega
  obtain ⟨χ, hχ, hzχ⟩ := exists_face_potential (D.rotPerm * D.edgePerm) D.edgePerm D.edge_edge
    D.edge_ne euler z hz hc
  refine ⟨χ, fun d => ?_, hzχ⟩
  have h := hχ d
  rwa [Equiv.Perm.mul_apply, edgePerm_apply, edgePerm_apply, D.edge_edge, rotPerm_apply] at h

end PD

end Diagram
