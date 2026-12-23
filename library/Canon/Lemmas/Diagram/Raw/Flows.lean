/-
The Euler count of a pairing of the ends of strands at crossings, and flows.
-/
import Canon.Lemmas.Diagram.Raw.PlanarityCriterion

/-!
# The Euler count of a pairing of ends, and flows

Let `edge` pair the `4 n` ends of strands at `n` crossings, as the arcs of a diagram code do.  An
integer flow on the arcs is an integer function `z` on the ends that changes sign along every arc
and whose four values at each crossing add up to zero.  A face potential of the flow is a function
`g` on the ends, constant around every face, with `z d = g d - g (edge d)`.

* `Diagram.faceCount_eq_of_flows`: arcs on which every integer flow has a rational face potential
  satisfy Euler's formula for the sphere, `faceCount edge _ = n + 2 * pieceCount edge`.
* `Diagram.exists_flow_potential`: conversely, on arcs that satisfy Euler's formula every integer
  flow has a rational face potential.

The first statement is the form in which the planarity of a construction of diagram codes is
obtained; the second gives potentials on a code that is already known to be planar.
-/

open CombinatorialMapB

namespace Diagram

namespace RawPD

/-- On a planar raw code every integer flow is the coboundary of a rational function on faces. -/
theorem IsPlanar.exists_flow_potential {D : RawPD} (hD : D.IsPlanar) (z : D.Dart → ℤ)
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

/-- A raw code is planar exactly when every integer flow on it is the coboundary of a rational
function on faces. -/
theorem isPlanar_iff_flows_coboundaries (D : RawPD) :
    D.IsPlanar ↔ ∀ z : D.Dart → ℤ, (∀ d, z (D.edge d) = -z d) →
      (∀ c, ∑ i : ZMod 4, z (c, i) = 0) →
      ∃ g : D.Dart → ℚ, (∀ d, g (D.rot (D.edge d)) = g d) ∧ ∀ d, (z d : ℚ) = g d - g (D.edge d) :=
  ⟨fun hD z hz hc => hD.exists_flow_potential z hz hc, D.isPlanar_of_flows_coboundaries⟩

/-- The raw code with given arcs, the strand through the ends `0` and `2` over at every crossing,
and no component without crossings. -/
def ofEdge {n : ℕ} (edge : Fin n × ZMod 4 → Fin n × ZMod 4) (h1 : ∀ d, edge (edge d) = d)
    (h2 : ∀ d, edge d ≠ d) : RawPD :=
  ⟨n, edge, h1, h2, PD.overOfOdd fun _ => false, PD.overOfOdd_rot _, 0⟩

/-- Euler's formula for the arcs `edge` says that the raw code with these arcs is planar. -/
theorem isPlanar_ofEdge_iff {n : ℕ} (edge : Fin n × ZMod 4 → Fin n × ZMod 4)
    (h1 : ∀ d, edge (edge d) = d) (h2 : ∀ d, edge d ≠ d) :
    (ofEdge edge h1 h2).IsPlanar ↔ faceCount edge h1 = n + 2 * pieceCount edge := by
  change (ofEdge edge h1 h2).numFaces = n + 2 * (ofEdge edge h1 h2).numPieces ↔ _
  rw [← faceCount_edge, ← pieceCount_edge]
  rfl

end RawPD

/-- Arcs on which every integer flow is the coboundary of a rational function on faces satisfy
Euler's formula for the sphere. -/
theorem faceCount_eq_of_flows {n : ℕ} (edge : Fin n × ZMod 4 → Fin n × ZMod 4)
    (h1 : ∀ d, edge (edge d) = d) (h2 : ∀ d, edge d ≠ d)
    (h : ∀ z : Fin n × ZMod 4 → ℤ, (∀ d, z (edge d) = -z d) → (∀ c, ∑ i : ZMod 4, z (c, i) = 0) →
      ∃ g : Fin n × ZMod 4 → ℚ, (∀ d, g ((edge d).1, (edge d).2 + 1) = g d) ∧
        ∀ d, (z d : ℚ) = g d - g (edge d)) :
    faceCount edge h1 = n + 2 * pieceCount edge :=
  (RawPD.isPlanar_ofEdge_iff edge h1 h2).1 ((RawPD.ofEdge edge h1 h2).isPlanar_of_flows_coboundaries h)

/-- On arcs that satisfy Euler's formula for the sphere every integer flow is the coboundary of a
rational function on faces. -/
theorem exists_flow_potential {n : ℕ} (edge : Fin n × ZMod 4 → Fin n × ZMod 4)
    (h1 : ∀ d, edge (edge d) = d) (h2 : ∀ d, edge d ≠ d)
    (hp : faceCount edge h1 = n + 2 * pieceCount edge) (z : Fin n × ZMod 4 → ℤ)
    (hz : ∀ d, z (edge d) = -z d) (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) :
    ∃ g : Fin n × ZMod 4 → ℚ, (∀ d, g ((edge d).1, (edge d).2 + 1) = g d) ∧
      ∀ d, (z d : ℚ) = g d - g (edge d) :=
  ((RawPD.isPlanar_ofEdge_iff edge h1 h2).2 hp).exists_flow_potential z hz hc

end Diagram
