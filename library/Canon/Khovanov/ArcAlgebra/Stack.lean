/-
The code of two tangle diagrams stacked on one another.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.StackPlanar

/-!
# Stacked tangle diagrams

For a code `D₁` from `a` to `b` points and a code `D₂` from `b` to `c` points the diagram `D₂ D₁`
has `D₂` above `D₁`, the middle end points joined in their order.

## Main definitions

* `TangleB.PD.stack D₂ D₁`: the stacked code.
* `TangleB.PD.closingJoin`: the middle pair at which a new closed component closes up.
* `TangleB.PD.Orientation.stack`: its orientation from orientations that agree in the middle.
-/

namespace TangleB.PD

variable {a b c : ℕ}

/-- The code `D₂ D₁` of the diagram made by putting the diagram `D₂` on top of the diagram `D₁`
and joining the `j`-th top end point of `D₁` to the `j`-th bottom end point of `D₂` for every `j`.
Its crossings are those of `D₂` followed by those of `D₁`; a chain of arcs that closes up through
the middle line becomes a closed component without crossings.

See more: khovanov-functor-valued-tangles p.35
See more: khovanov-functor-valued-tangles p.11 -/
def stack (D₂ : PD b c) (D₁ : PD a b) : PD a c where
  numCrossings := D₂.numCrossings + D₁.numCrossings
  edge := stackEdge D₂ D₁
  edge_edge := stackEdge_stackEdge D₂ D₁
  edge_ne := stackEdge_ne D₂ D₁
  oddOver := stackOddOver D₂ D₁
  loops := stackLoops D₂ D₁
  planar := isPlanar_stackEdge D₂ D₁

/-- The number of closed components without crossings after the first `j` middle pairs are
joined. -/
def loopsAfter (D₂ : PD b c) (D₁ : PD a b) (j : ℕ) : ℕ :=
  ((((List.finRange b).map fun i =>
      ((Sum.inl (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inl i))) :
        (D₁.Dart ⊕ D₂.Dart) × (D₁.Dart ⊕ D₂.Dart))).take j).foldl
    TemperleyLiebB.joinStep (Sum.map D₁.edge D₂.edge, D₂.loops + D₁.loops)).2

/-- All middle pairs joined give all closed components without crossings of the stack. -/
theorem loopsAfter_all (D₂ : PD b c) (D₁ : PD a b) :
    loopsAfter D₂ D₁ b = (D₂.stack D₁).loops := by
  rw [loopsAfter, List.take_of_length_le (by simp)]
  rfl

/-- The place on the middle line of the join that closes up the closed component `l` of the stack,
for a component that is not one of the two codes: the rightmost middle point of that component,
the joins being made from the left. -/
def closingJoin (D₂ : PD b c) (D₁ : PD a b) (l : Fin (D₂.stack D₁).loops)
    (h : ¬l.1 < D₂.loops + D₁.loops) : Fin b :=
  have hex : ∃ j, l.1 < loopsAfter D₂ D₁ j := ⟨b, by rw [loopsAfter_all]; exact l.2⟩
  ⟨Nat.find hex - 1, by
    have h0 : Nat.find hex ≠ 0 := fun e => h (by
      have := Nat.find_spec hex
      rw [e] at this
      exact this)
    have hle : Nat.find hex ≤ b := Nat.find_min' hex (by rw [loopsAfter_all]; exact l.2)
    omega⟩

/-- The orientation of the stacked code that restricts to orientations of the two codes, when at
every middle point the strand of one code starts where the strand of the other stops.

See more: khovanov-functor-valued-tangles p.35
Convention: a closed component without crossings of either code keeps its direction bit; one made in the middle gets `true` exactly when it runs upwards at its rightmost middle point, that is, anticlockwise. -/
def Orientation.stack {D₂ : PD b c} {D₁ : PD a b} (o₂ : D₂.Orientation) (o₁ : D₁.Orientation)
    (h : ∀ j, o₂.out (Sum.inr (Sum.inl j)) = !o₁.out (Sum.inr (Sum.inr j))) :
    (D₂.stack D₁).Orientation where
  out x := Sum.elim o₁.out o₂.out (stackIncl D₂ D₁ x)
  out_edge := out_stackEdge D₂ D₁ o₂ o₁ h
  out_opp := by
    rintro ⟨k, i⟩
    induction k using Fin.addCases with
    | left l =>
      exact (congrArg (Sum.elim o₁.out o₂.out) (stackIncl_castAdd D₂ D₁ l (i + 2))).trans
        ((o₂.out_opp (l, i)).trans
          (congrArg (fun w => !Sum.elim o₁.out o₂.out w) (stackIncl_castAdd D₂ D₁ l i).symm))
    | right r =>
      exact (congrArg (Sum.elim o₁.out o₂.out) (stackIncl_natAdd D₂ D₁ r (i + 2))).trans
        ((o₁.out_opp (r, i)).trans
          (congrArg (fun w => !Sum.elim o₁.out o₂.out w) (stackIncl_natAdd D₂ D₁ r i).symm))
  loopDir l :=
    if h₂ : l.1 < D₂.loops then o₂.loopDir ⟨l, h₂⟩
    else if h₁ : l.1 < D₂.loops + D₁.loops then o₁.loopDir ⟨l.1 - D₂.loops, by omega⟩
    else o₂.out (Sum.inr (Sum.inl (closingJoin D₂ D₁ l h₁)))

end TangleB.PD
