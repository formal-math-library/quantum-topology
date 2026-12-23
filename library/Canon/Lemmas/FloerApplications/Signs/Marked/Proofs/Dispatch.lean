/-
Lemmas only: the relation of having the same groups of the levels.
-/
import Canon.Lemmas.FloerApplications.Signs.Chain.Proofs.BlockedClass
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm

/-!
# Moves and the groups of the levels

Two marked diagrams have the same groups of levels when, for any data and generic paths on both,
every system of orientations and every level function of the second come with ones of the first
whose groups, level by level and up to one shift, are isomorphic.  This is what the signed maps of
a move give.

## Main results

* `FarFloer.Signs.HasSameLineGroups`: the relation.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.BP
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

/-- For all data and generic paths every system and levels of `Q` have counterparts on `P` with
isomorphic groups of the levels, up to a shift. -/
def HasSameLineGroups (P Q : MarkedDiagram) : Prop :=
  ∀ (A : AnalyticData P.1) (A' : AnalyticData Q.1),
    ∃ Good Good', A.HoldsForGenericPath Good ∧ A'.HoldsForGenericPath Good' ∧
      ∀ J J', Good J → Good' J' →
        ∀ (o' : CoherentOrientation {K | A'.IsPath K} (torus (range ∘ Q.1.lower))
            (torus (range ∘ Q.1.upper))) (L' : Q.1.Generator → ℤ), Q.1.IsLevel Q.2 L' →
          ∃ (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ P.1.lower))
              (torus (range ∘ P.1.upper))) (L : P.1.Generator → ℤ) (κ : ℤ), P.1.IsLevel P.2 L ∧
            ∀ b, Nonempty (lineGroup P.1 P.2 o J L (b + κ) ≃+ lineGroup Q.1 Q.2 o' J' L' b)

end FarFloer.Signs

end
