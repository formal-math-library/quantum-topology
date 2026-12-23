import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.CombinatorialMap.PlanarityCriterion

/-!
# Planar codes and flows

An integer flow on a code `D : Diagram.PD` is an integer function `z` on the darts that changes
sign along every arc and whose four values at each crossing add up to zero.  A face potential of
the flow is a function `g` on the darts, constant around every face, with `z d = g d - g (edge d)`.

* `Diagram.PD.isPlanar_of_flows_coboundaries`: a code on which every integer flow has a rational
  face potential is planar.
* `Diagram.PD.IsPlanar.exists_flow_potential`: on a planar code every integer flow has a rational
  face potential.
* `Diagram.PD.isPlanar_iff_flows_coboundaries`: the two statements together.

The first statement is the form in which planarity is obtained for codes drawn in the plane: there
the winding number of a flow around the points of a face is a face potential.
-/

open CombinatorialMapB

namespace Diagram

namespace PD

variable (D : PD)

/-- A code on which every integer flow is the coboundary of a rational function on faces is
planar. -/
theorem isPlanar_of_flows_coboundaries
    (h : ∀ z : D.Dart → ℤ, (∀ d, z (D.edge d) = -z d) → (∀ c, ∑ i : ZMod 4, z (c, i) = 0) →
      ∃ g : D.Dart → ℚ, (∀ d, g (D.rot (D.edge d)) = g d) ∧ ∀ d, (z d : ℚ) = g d - g (D.edge d)) :
    D.IsPlanar := by
  have key := euler_of_integer_cycles_coboundaries D.rotPerm D.edgePerm D.edge_edge D.edge_ne ?_
  · rw [numOrbits_rotPerm, numOrbits_edgePerm, numOrbits_rotPerm_edgePerm,
      ← numCycles_eq_numOrbits] at key
    change D.numFaces = D.numCrossings + 2 * D.numPieces
    unfold numFaces
    omega
  · intro z hz hcyc
    refine h z hz fun c => ?_
    have h1 := hcyc (fun d => if d.1 = c then 1 else 0) (fun d => rfl)
    rw [Fintype.sum_prod_type] at h1
    simpa using h1

/-- On a planar code every integer flow is the coboundary of a rational function on faces. -/
theorem IsPlanar.exists_flow_potential {D : PD} (hD : D.IsPlanar) (z : D.Dart → ℤ)
    (hz : ∀ d, z (D.edge d) = -z d) (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) :
    ∃ g : D.Dart → ℚ, (∀ d, g (D.rot (D.edge d)) = g d) ∧ ∀ d, (z d : ℚ) = g d - g (D.edge d) := by
  have euler : numOrbits ({D.rotPerm} : Set (Equiv.Perm D.Dart)) +
      numOrbits ({D.rotPerm * D.edgePerm} : Set (Equiv.Perm D.Dart)) =
      numOrbits ({D.edgePerm} : Set (Equiv.Perm D.Dart)) +
        2 * numOrbits ({D.rotPerm, D.edgePerm} : Set (Equiv.Perm D.Dart)) := by
    rw [numOrbits_rotPerm, numOrbits_edgePerm, numOrbits_rotPerm_edgePerm,
      ← numCycles_eq_numOrbits]
    have h' : D.numFaces = D.numCrossings + 2 * D.numPieces := hD
    unfold numFaces at h'
    omega
  refine exists_face_potential D.rotPerm D.edgePerm D.edge_edge D.edge_ne euler
    (fun d => (z d : ℚ)) (fun d => ?_) (fun u hu => ?_)
  · change ((z (D.edge d) : ℤ) : ℚ) = -(z d : ℚ)
    rw [hz d, Int.cast_neg]
  · have hu' : ∀ (c : D.Crossing) (i : ZMod 4), u (c, i) = u (c, 0) := fun c i =>
      (eq_of_sameCycle (θ := D.rotPerm) (o := u) hu (D.sameCycle_rotPerm c i)).symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun c _ => ?_
    have h2 : ∑ i : ZMod 4, u (c, i) * (z (c, i) : ℚ) = u (c, 0) * ∑ i : ZMod 4, (z (c, i) : ℚ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hu' c i]
    rw [h2, ← Int.cast_sum, hc c, Int.cast_zero, mul_zero]

/-- A code is planar exactly when every integer flow on it is the coboundary of a rational
function on faces. -/
theorem isPlanar_iff_flows_coboundaries :
    D.IsPlanar ↔ ∀ z : D.Dart → ℤ, (∀ d, z (D.edge d) = -z d) →
      (∀ c, ∑ i : ZMod 4, z (c, i) = 0) →
      ∃ g : D.Dart → ℚ, (∀ d, g (D.rot (D.edge d)) = g d) ∧ ∀ d, (z d : ℚ) = g d - g (D.edge d) :=
  ⟨fun hD z hz hc => hD.exists_flow_potential z hz hc, D.isPlanar_of_flows_coboundaries⟩

end PD

end Diagram
