import Canon.Jacobi.FullSymmetrization
import Canon.Lemmas.Jacobi.FullSymmetrization
import Canon.Lemmas.Jacobi.FullOpenAlgebra
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.FullWheelingLink
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Module.Rat

/-!
# Tests for the symmetrization map on all open Jacobi diagrams

The symmetrization map sends the empty diagram to the empty chord diagram and the strut to the
chord, which is not zero; a graph without legs, such as the theta graph, stays beside the
skeleton. It keeps the degree. The symmetrization of two struts is an average of chord diagrams
with two chords: a linear form that is `1` on every chord diagram takes the value `1` on it, so
the sum over the `24` orders of the four legs is divided by `24`. On the open diagrams with a leg
on every component the map agrees with the symmetrization map of these diagrams, onto the circle
and onto the interval.
-/

namespace Jacobi

namespace FullSymmetrizationTest

open FullOpenSpace OpenGraph

/-- The empty diagram goes to the empty chord diagram. -/
theorem symmetrization_one (closed : Unit → Bool) :
    FullOpenSpace.symmetrization ℚ closed 1 =
      SupportSpace.of ℚ closed (ListedDiagram.empty Unit) := by
  rw [one_def, symmetrization_of_zero, of_placed_nil]

/-- The strut goes to the chord: its two legs are attached to the skeleton, and the two orders
give the same chord diagram. -/
theorem symmetrization_strut (closed : Unit → Bool) :
    FullOpenSpace.symmetrization ℚ closed (FullOpenSpace.of ℚ 0 2 strut) =
      SupportSpace.of ℚ closed (ListedDiagram.manyChords 1) := by
  rw [FullOpenSpace.symmetrization_strut, of_placed_strut]

/-- The symmetrization of the strut is not zero. -/
theorem symmetrization_strut_ne_zero (closed : Unit → Bool) :
    FullOpenSpace.symmetrization ℚ closed (FullOpenSpace.of ℚ 0 2 strut) ≠ 0 := by
  rw [FullOpenSpace.symmetrization_strut]
  exact SupportSpace.of_ne_zero_of_isEmpty _ (inferInstanceAs (IsEmpty (Fin 0)))

/-- The theta graph, which has no leg, stays beside the skeleton. -/
theorem symmetrization_theta (closed : Unit → Bool) :
    FullOpenSpace.symmetrization ℚ closed (FullOpenSpace.of ℚ 2 0 theta) =
      SupportSpace.of ℚ closed (ListedDiagram.ofClosed Unit Diagram.theta) := by
  rw [symmetrization_of_zero, of_placed_theta]

/-- The symmetrization of the theta graph is not zero: a graph without legs is not lost. -/
theorem symmetrization_theta_ne_zero (closed : Unit → Bool) :
    FullOpenSpace.symmetrization ℚ closed (FullOpenSpace.of ℚ 2 0 theta) ≠ 0 := by
  intro h
  have h1 := toClosed_symmetrization (k := ℚ) (closed := closed) (FullOpenSpace.of ℚ 2 0 theta)
  rw [h, map_zero, closedPart_of_theta] at h1
  exact cls_theta_ne_zero ℚ h1.symm

/-- The symmetrization map keeps the degree, half the number of vertices. -/
theorem symmetrization_mem_degreePart (closed : Unit → Bool) (d : ℕ) (x : FullOpenSpace ℚ)
    (hx : x ∈ degreePart ℚ d) :
    FullOpenSpace.symmetrization ℚ closed x ∈ SupportSpace.degreePart ℚ closed d :=
  FullOpenSpace.symmetrization_mem_degreePart hx

/-- The symmetrization of two struts is an average of chord diagrams with two chords: the linear
form that is `1` on every chord diagram without trivalent vertices takes the value `1` on it.
The sum over the `4! = 24` orders of the legs is divided by `24`. -/
theorem chordIndicator_symmetrization_two_struts (closed : Unit → Bool) :
    SupportSpace.chordIndicator (k := ℚ) (closed := closed) (fun _ => True)
      (fun _ _ _ => Iff.rfl) (fun _ _ _ _ _ _ _ => Iff.rfl)
      (FullOpenSpace.symmetrization ℚ closed
        (FullOpenSpace.of ℚ 0 2 strut * FullOpenSpace.of ℚ 0 2 strut)) = 1 := by
  rw [of_mul_of]
  exact chordIndicator_symmetrization_cls _

/-- The part without univalent vertices of the symmetrization of an open diagram is its part
without legs. -/
theorem toClosed_symmetrization (closed : Unit → Bool) (x : FullOpenSpace ℚ) :
    SupportSpace.toClosed (FullOpenSpace.symmetrization ℚ closed x) = closedPart ℚ x :=
  FullOpenSpace.toClosed_symmetrization x

/-- Link with the symmetrization map of the open diagrams that have a leg on every component
(`Jacobi.symmetrizationAt`), onto the circle: on such a diagram, seen as an open diagram, the two
maps agree. -/
theorem symmetrization_ofOpen_circle (x : OpenSpace ℚ) :
    FullOpenSpace.symmetrization ℚ (fun _ : Unit => true) (ofOpen ℚ x) =
      SupportSpace.ofTangle (closed := fun _ : Unit => true)
        (symmetrizationAt ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) x) :=
  FullOpenSpace.symmetrization_ofOpen_circle x

/-- Link with the symmetrization map of the open diagrams that have a leg on every component,
onto the interval. -/
theorem symmetrization_ofOpen_interval (x : OpenSpace ℚ) :
    FullOpenSpace.symmetrization ℚ (fun _ : Unit => false) (ofOpen ℚ x) =
      SupportSpace.ofTangle (closed := fun _ : Unit => false)
        (symmetrizationAt ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.interval)
          (Or.inl ⟨rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) x) :=
  FullOpenSpace.symmetrization_ofOpen_interval x

end FullSymmetrizationTest

end Jacobi
