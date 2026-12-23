/-
What the nerve of a piece takes from completion and from curve complexes.
-/
import Canon.Lemmas.BordismPresentation.Markings.CurveComplex.LiteralGraph
import Canon.Lemmas.BordismPresentation.Markings.Main
import Canon.Lemmas.BordismPresentation.Markings.Nerve.Curves

/-!
# What the nerve of a piece uses

Two statements about the pieces of a marked surface, from which the nerve is connected and
simply connected in the range where the induction needs it.

## Main definitions

* `BordismPresentation.Markings.HasCompletion`: admissible families occur in markings.
* `BordismPresentation.Markings.HasCurveComplex`: the curve complexes of the pieces.
-/

open scoped Manifold ContDiff
open Set Surface SimpleGraph

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- Finitely many compatible inner curves of a piece, each with one of its points, occur together
in a marking which agrees with the given one outside the piece. -/
def HasCompletion (X : ESurface I S) : Prop :=
  ∀ (U : Set S) (M : Marking X), M.IsAdapted U → ∀ Q : Set (Set S × S), Q.Finite →
    (∀ q ∈ Q, IsInnerCurve U q.1 ∧ q.2 ∈ q.1) → Q.Pairwise (fun q r => Compat U q.1 r.1) →
    ∃ N : Rel U M, ∀ q ∈ Q, Carries U N.1 q

/-- The graphs of essential curves of the pieces are connected from two curves inside on, and
their flag complexes are simply connected from three on. -/
def HasCurveComplex (X : ESurface I S) : Prop :=
  ∀ (U : Set S) (M : Marking X), M.IsAdapted U →
    (2 ≤ (inner M U).ncard → (CurveComplex.literalGraph U).Connected) ∧
      (3 ≤ (inner M U).ncard → ∀ c (p : (CurveComplex.literalGraph U).Walk c c),
        WalkHomotopic (FlagWalks.triangleCells _) p .nil)

end BordismPresentation.Markings
