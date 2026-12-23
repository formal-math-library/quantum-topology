/-
The generic condition under which a quadruple gives equivalent minus complexes.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.Quadruple

/-!
# Quadruples whose triangles give equivalences

The quadruples of handleslides and of short steps are used alike: structures with the facts for
the hat complexes are chosen, in addition, in a generic condition that turns these facts and the
comparison of ranks backwards into an equivalence of the minus complexes of the first two pairs.

## Main definitions

* `FloerAnalysis.MinusMoves.HasTriangleEquivalence`: the condition.
-/

noncomputable section

open scoped Manifold ContDiff
open HeegaardFloer Set

namespace FloerAnalysis.MinusMoves

variable (Good : ∀ P : DoublyPointed, AnalyticData P.D → P.Path → Prop)

/-- On the quadruple `M` with data `Δ`, for generic paths and families, the facts of a handleslide
with the generator `θ` and the rank inequality backwards make the minus complexes of the first two
pairs equivalent up to shifts, if the paths are good. -/
def HasTriangleEquivalence {M : MultiDiagram 4} (hk : M.k = 1) (m : Fin M.k) (q : M.Surface)
    (Δ : MultiAnalyticData M) (θ : M.Generator 1 2) : Prop :=
  Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun K _ =>
    HS.QuadrupleFacts M {q} J K θ →
      HS.RankLE (M.pair 0 2 (by decide)) (J 0 2) {q} (M.pair 0 1 (by decide)) (J 0 1) {q} →
      Good (DoublyPointed.ofPair M m hk q 0 1 (by decide)) (Δ.pairData 0 1 (by decide)) (J 0 1) →
      Good (DoublyPointed.ofPair M m hk q 0 2 (by decide)) (Δ.pairData 0 2 (by decide)) (J 0 2) →
        DoublyPointed.AreRelativelyEquivalent (DoublyPointed.ofPair M m hk q 0 1 (by decide)) (J 0 1)
          (DoublyPointed.ofPair M m hk q 0 2 (by decide)) (J 0 2)

end FloerAnalysis.MinusMoves
