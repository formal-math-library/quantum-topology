/-
The data of the code of two tangle diagrams stacked on one another.
-/
import Canon.Tangle.KauffmanBracket
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The arcs of stacked tangle diagram codes

For codes `D₁` with `a` bottom and `b` top end points and `D₂` with `b` bottom and `c` top end
points, the diagram `D₂ D₁`, with `D₂` above, has the crossings of `D₂` followed by those of `D₁`.
Its arcs and new closed components are found by joining the middle end points one after the other.
This file has these data; the code itself is assembled in `Canon.Khovanov.ArcAlgebra.Stack`.

## Main definitions

* `TangleB.PD.stackEdge`, `TangleB.PD.stackLoops`, `TangleB.PD.stackOddOver`: the data.
-/

namespace TangleB

namespace PD

variable {a b c : ℕ} (D₂ : PD b c) (D₁ : PD a b)

/-- The darts of the stacked code. -/
abbrev StackDart : Type :=
  (Fin (D₂.numCrossings + D₁.numCrossings) × ZMod 4) ⊕ (Fin a ⊕ Fin c)

/-- A dart of the stacked code as a dart of one of the two codes. -/
def stackIncl : StackDart D₂ D₁ → D₁.Dart ⊕ D₂.Dart :=
  Sum.elim
    (fun x => Sum.elim (fun k => Sum.inr (Sum.inl (k, x.2))) (fun k => Sum.inl (Sum.inl (k, x.2)))
      (finSumFinEquiv.symm x.1))
    (Sum.elim (fun i => Sum.inl (Sum.inr (Sum.inl i))) fun j => Sum.inr (Sum.inr (Sum.inr j)))

/-- A dart of one of the two codes as a dart of the stacked code, with the value `d` at the
middle end points, which are no darts of it. -/
def stackProj (d : StackDart D₂ D₁) : D₁.Dart ⊕ D₂.Dart → StackDart D₂ D₁
  | Sum.inl (Sum.inl x) => Sum.inl (Fin.natAdd D₂.numCrossings x.1, x.2)
  | Sum.inl (Sum.inr (Sum.inl i)) => Sum.inr (Sum.inl i)
  | Sum.inl (Sum.inr (Sum.inr _)) => d
  | Sum.inr (Sum.inl x) => Sum.inl (Fin.castAdd D₁.numCrossings x.1, x.2)
  | Sum.inr (Sum.inr (Sum.inl _)) => d
  | Sum.inr (Sum.inr (Sum.inr j)) => Sum.inr (Sum.inr j)

/-- The arcs of the two codes with the `j`-th top end point of `D₁` joined to the `j`-th bottom end
point of `D₂`, for all `j`, and the number of closed components without crossings. -/
def stackJoin : (D₁.Dart ⊕ D₂.Dart → D₁.Dart ⊕ D₂.Dart) × ℕ :=
  ((List.finRange b).map fun j =>
      ((Sum.inl (Sum.inr (Sum.inr j)), Sum.inr (Sum.inr (Sum.inl j))) :
        (D₁.Dart ⊕ D₂.Dart) × (D₁.Dart ⊕ D₂.Dart))).foldl
    TemperleyLiebB.joinStep (Sum.map D₁.edge D₂.edge, D₂.loops + D₁.loops)

/-- The arcs of the stacked code. -/
def stackEdge (d : StackDart D₂ D₁) : StackDart D₂ D₁ :=
  stackProj D₂ D₁ d ((stackJoin D₂ D₁).1 (stackIncl D₂ D₁ d))

/-- The number of closed components without crossings of the stacked code. -/
def stackLoops : ℕ :=
  (stackJoin D₂ D₁).2

/-- The strands in front of the stacked code. -/
def stackOddOver : Fin (D₂.numCrossings + D₁.numCrossings) → Bool :=
  Fin.append D₂.oddOver D₁.oddOver

end PD

end TangleB
