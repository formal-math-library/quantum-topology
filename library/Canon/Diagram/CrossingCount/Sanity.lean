import Canon.Diagram.CrossingCount
import Canon.Diagram.Plane.Sanity
import Canon.Lemmas.Diagram.MoveCrossings
import Canon.Lemmas.Diagram.PlaneCircles
import Canon.Lemmas.Diagram.PlaneExamples

/-!
# Tests for the number of crossings of a link diagram

The number `c(D)` is the crossing number of the plane diagram, the cardinality of its finite set
of crossings.  Values: `0` for a round circle and for any number of disjoint circles, `1` for a
kinked circle and for the two figure eights, `2` for two overlapping circles, whether stacked or
linked, `3` for the plane diagram of the trefoil.  The round circle and the figure eights are
diagrams with different `c`, and `c` is `0` exactly when the curves of the diagram are simple and
pairwise disjoint.  It is not changed by switching crossings, by the mirror image, by reversing
or relabelling components; it bounds the writhe and has its parity; the curves of a diagram carry
`2 ^ c(D)` diagrams; the three Reidemeister moves change it by `1`, by `2` and not at all.
-/

namespace Diagram.PlaneDiagram.Sanity.CrossingCount

open Diagram.PlaneDiagram.Sanity

variable {n : ℕ}

/-! ### The notion unfolded -/

/-- `c(D)` is the crossing number of the plane diagram `D`. -/
theorem crossingCount_eq_crossingNumber (D : PlaneDiagram n) :
    D.crossingCount = D.crossingNumber :=
  rfl

/-- `c(D)` is the number of elements of the finite set of crossings of `D`: the points of the
plane through which the curves of `D` pass twice. -/
theorem crossingCount_eq_card (D : PlaneDiagram n) :
    D.crossings.Finite ∧ D.crossingCount = D.finite_crossings.toFinset.card ∧
      D.crossingCount = Nat.card D.crossings :=
  ⟨D.finite_crossings, crossingNumber_eq_card D, (Nat.card_coe_set_eq D.crossings).symm⟩

/-! ### Values -/

/-- The round circle has no crossing. -/
theorem crossingCount_circle : PlaneExample.circle.crossingCount = 0 := by
  rw [crossingCount, crossingNumber, PlaneExample.crossings_circle, Set.ncard_empty]

/-- Any number of disjoint circles has no crossing. -/
theorem crossingCount_splitCircles (n : ℕ) : (PlaneExample.splitCircles n).crossingCount = 0 := by
  rw [crossingCount, crossingNumber, PlaneExample.crossings_splitCircles, Set.ncard_empty]

/-- The kinked circle has one crossing. -/
theorem crossingCount_kinkPlane : Example.kinkPlane.crossingCount = 1 :=
  Example.kinkPlane_crossingNumber

/-- The two figure eights, which differ in the branch that passes over, have one crossing
each. -/
theorem crossingCount_curl : curl.crossingCount = 1 ∧ curlNeg.crossingCount = 1 :=
  ⟨crossingNumber_curl, crossingNumber_curlNeg_hopfPos.1⟩

/-- Two overlapping circles, one lying over the other, have two crossings. -/
theorem crossingCount_stackedCircles : PlaneExample.stackedCircles.crossingCount = 2 :=
  PlaneExample.crossingNumber_stackedCircles

/-- The two diagrams of linked circles have two crossings each. -/
theorem crossingCount_hopf : hopfNeg.crossingCount = 2 ∧ hopfPos.crossingCount = 2 :=
  ⟨crossingNumber_hopfNeg, crossingNumber_curlNeg_hopfPos.2⟩

/-- The plane diagram of the trefoil has three crossings. -/
theorem crossingCount_trefoilPlane : Example.trefoilPlane.crossingCount = 3 :=
  Example.trefoilPlane_crossingNumber

/-- The number belongs to the diagram and no minimum is taken: the round circle and the kinked
circle, two diagrams of one component, have different numbers of crossings. -/
theorem crossingCount_circle_ne_kinkPlane :
    PlaneExample.circle.crossingCount ≠ Example.kinkPlane.crossingCount := by
  rw [crossingCount_circle, crossingCount_kinkPlane]
  exact zero_ne_one

/-! ### Properties -/

/-- `c(D) = 0` exactly when the curves of the diagram are simple and pairwise disjoint. -/
theorem crossingCount_eq_zero_iff (D : PlaneDiagram n) :
    D.crossingCount = 0 ↔ ∀ i j s t, D i s = D j t → SameParam i j s t :=
  crossingNumber_eq_zero_iff_injective D

/-- A diagram without components has no crossing. -/
theorem crossingCount_of_isEmpty (D : PlaneDiagram 0) : D.crossingCount = 0 :=
  crossingNumber_of_isEmpty D

/-- Switching the crossings in any set of points keeps `c(D)`. -/
theorem crossingCount_switch (D : PlaneDiagram n) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    (D.switch S).crossingCount = D.crossingCount :=
  rfl

/-- The mirror image, the reversal of all components and a relabelling of the components keep
`c(D)`. -/
theorem crossingCount_mirror_reverse_reindex (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) :
    D.mirror.crossingCount = D.crossingCount ∧ D.reverse.crossingCount = D.crossingCount ∧
      (D.reindex σ).crossingCount = D.crossingCount :=
  crossingNumber_mirror_reverse_reindex D σ

/-- The writhe is bounded by `c(D)` and has the same parity. -/
theorem writhe_bound_and_parity (D : PlaneDiagram n) :
    |D.writhe| ≤ D.crossingCount ∧ D.writhe % 2 = (D.crossingCount : ℤ) % 2 :=
  Sanity.writhe_bound_and_parity D

/-- The curves of a diagram carry exactly `2 ^ c(D)` diagrams, one for each choice of the
branches that pass over. -/
theorem ncard_diagrams_of_curves (D : PlaneDiagram n) :
    {D' : PlaneDiagram n | ∀ i t, D' i t = D i t}.ncard = 2 ^ D.crossingCount :=
  Sanity.ncard_diagrams_of_curves D

/-- A first Reidemeister move, which adds a kink, raises `c` by one. -/
theorem crossingCount_of_addsKink {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {i : Fin n} {a b s t : ℝ} (h : AddsKink D D' c r i a b s t) :
    D'.crossingCount = D.crossingCount + 1 :=
  h.crossingNumber_eq

/-- A second Reidemeister move, which pushes one strand across another, raises `c` by two. -/
theorem crossingCount_of_addsBigon {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ} (h : AddsBigon D D' c r i j a b a' b' p q) :
    D'.crossingCount = D.crossingCount + 2 :=
  h.crossingNumber_eq

/-- A third Reidemeister move keeps `c`. -/
theorem crossingCount_of_slidesTriangle {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} {i j k : Fin n} {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ}
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    D'.crossingCount = D.crossingCount :=
  h.crossingNumber_eq

end Diagram.PlaneDiagram.Sanity.CrossingCount
