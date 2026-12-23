/-
A raw code on which every flow is a coboundary is planar.
-/
import Canon.Lemmas.Diagram.Raw.Checkerboard
import Canon.Lemmas.CombinatorialMap.PlanarityCriterion

/-!
# Planar raw codes and flows

An integer flow on a raw code `D : Diagram.RawPD` is an integer function `z` on the darts that
changes sign along every arc and whose four values at each crossing add up to zero.  A face
potential of the flow is a function `g` on the darts, constant around every face, with
`z d = g d - g (edge d)`.

* `Diagram.RawPD.isPlanar_of_flows_coboundaries`: a raw code on which every integer flow has a
  rational face potential is planar.

This is the form in which planarity is obtained for codes drawn in the plane: there the winding
number of a flow around the points of a face is a face potential.
-/

open CombinatorialMapB

namespace Diagram

namespace RawPD

variable (D : RawPD)

/-- A raw code on which every integer flow is the coboundary of a rational function on faces is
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

end RawPD

end Diagram
