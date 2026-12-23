/-
Cuts of crossing segments on the legs of their ladders.
-/
import Canon.Lemmas.FloerLinks.TraceMatching.Composites
import Canon.Lemmas.FoamCategories.Lasagna.Insertion

/-!
# Cuts on legs

The segment of a crossing that starts or ends at a corner `a` is cut at a point `v` of the leg of
the ladder at `a`, between `a` and the inner node next to it: a plain segment joins `a` and `v`
and the crossing takes `v` in place of `a`.  The inner nodes of the new ladder are moved copies of
the old ones, the one at the cut along the leg, so a resolution of the new diagram is a resolution
of the old one with four nodes moved and one segment cut.

## Main definitions

* `FloerLinks.InnerMoves.IsLegCut`: the two diagrams of such a cut.
* `FloerLinks.InnerMoves.IsLegMotion`: isotopies that move the inner nodes.
* `FloerLinks.InnerMoves.IsMotionMap`: maps made of their traces.

This file contains helper definitions only.
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.InnerMoves

variable {N : ℕ} {A A' : DrawnDiagram}

/-- The segment between a corner and the point at which its leg is cut, in the direction of the
strand: from the corner at the two lower corners, towards it at the upper ones. -/
def legPair (k : Fin 8) (a v : ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  if k < 2 then (a, v) else (v, a)

/-- The diagram `A'` is `A` with the leg of the crossing `c` at the corner of index `k` cut at
`v`. -/
structure IsLegCut (A A' : DrawnDiagram) (c : Fin A.numCrossings) (k : Fin 8) (v : ℝ × ℝ) :
    Prop where
  /-- The index is that of a corner. -/
  index_lt : k < 4
  /-- The crossings are as many. -/
  numCrossings_eq : A'.numCrossings = A.numCrossings
  /-- The signs are kept. -/
  positive : ∀ (d : Fin A.numCrossings) (d' : Fin A'.numCrossings), (d : ℕ) = d' →
    (A'.IsPositive d' ↔ A.IsPositive d)
  /-- The corners are kept, but for the one that is cut off. -/
  corner : ∀ (d : Fin A.numCrossings) (d' : Fin A'.numCrossings), (d : ℕ) = d' →
    ∀ j : Fin 8, j < 4 → A'.node d' j = if d = c ∧ j = k then v else A.node d j
  /-- The plain segments are kept, and one is new. -/
  plain : {x | ∃ e, A'.IsPlain e ∧ x = (A'.tail e, A'.head e)} =
    insert (legPair k (A.node c k) v) {x | ∃ e, A.IsPlain e ∧ x = (A.tail e, A.head e)}
  /-- The cut is on the leg. -/
  mem : v ∈ openSegment ℝ (A.node c k) (A.node c (k + 4))

/-- The isotopy takes the inner nodes of `A` to those of `A'` and keeps the plain segments. -/
structure IsLegMotion (A A' : DrawnDiagram) (ψ : PlaneIsotopy) : Prop where
  /-- The inner nodes go to those of `A'`. -/
  node : ∀ (d : Fin A.numCrossings) (d' : Fin A'.numCrossings), (d : ℕ) = d' →
    ∀ j : Fin 8, 4 ≤ j → ψ.toFun 1 (A.node d j) = A'.node d' j
  /-- The plain segments stay. -/
  plain : ∀ x ∈ plainSupport A, ψ.toFun 1 x = x

/-- The map has on equal choices the traces of the isotopy and no other components. -/
structure IsMotionMap (ψ : PlaneIsotopy) (f : GradedChainMap N A A' 0) : Prop where
  /-- Different choices have no component. -/
  component_eq_zero : ∀ (r : A.State) (r' : A'.State),
    (∃ (d : Fin A.numCrossings) (d' : Fin A'.numCrossings),
      (d : ℕ) = d' ∧ (r d : ℕ) ≠ r' d') → f.component r r' = 0
  /-- Equal choices have a trace. -/
  component_eq : ∀ (r : A.State) (r' : A'.State),
    (∀ (d : Fin A.numCrossings) (d' : Fin A'.numCrossings), (d : ℕ) = d' →
      (r d : ℕ) = r' d') →
    ∃ W : FoamBetween (A.resolution r) (A'.resolution r'),
      IsTraceFoam ψ W ∧ f.component r r' = StateSpace.foamMap N ℤ W

end FloerLinks.InnerMoves

end
