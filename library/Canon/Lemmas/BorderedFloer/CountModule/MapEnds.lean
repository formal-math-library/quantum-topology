/-
The identities of count maps in terms of the ends of one dimensional moduli spaces.
-/
import Canon.Lemmas.BorderedFloer.CountModule.CountMaps
import Canon.Lemmas.BorderedFloer.CountModule.EndsParity

/-!
# Count maps from the ends

A map between two modules of counts, given by counts of curves whose sequences are chains, is a
morphism when the two-story buildings on either side, the resolved crossings and the collisions
are even in number, and a homotopy when their number has the parity of the difference of the two
maps.

## Main results

* `BorderedFloer.countBoundary_eq_ends`: the boundary as a count of ends.
-/

open Finset

namespace BorderedFloer

open MatchedAlgebra AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}

open Classical in
/-- **The boundary of a count map is the count of its ends.** -/
theorem countBoundary_eq_ends [Fintype H.Generator] [Fintype H'.Generator]
    (J : H.StructureFamily) (J' : H'.StructureFamily)
    {F : H.Generator → H'.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2}
    (hF : ∀ x z ρs, F x z ρs ≠ 0 → IsChordChain Z (H.occupied x) ρs) (x : H.Generator)
    (z : H'.Generator) {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hn : ∀ ρ ∈ ρs, ρ.Nonempty) (hc : IsChordChain Z (H.occupied x) ρs) :
    countBoundary J J' F x z ρs =
      (∑ y, ∑ j ∈ range (ρs.length + 1),
          F x y (ρs.take j) * H'.curveCount J' y z (ρs.drop j)) +
        (∑ y, ∑ j ∈ range (ρs.length + 1),
          H.curveCount J x y (ρs.take j) * F y z (ρs.drop j)) +
        (∑ l : Fin ρs.length, ∑ τ with IsResolution ρs[(l : ℕ)] τ ∧
            twiceIota τ = twiceIota ρs[(l : ℕ)] - 2,
          F x z (ρs.set (l : ℕ) τ)) +
        (∑ l : Fin (ρs.length - 1), ∑ τ with
            IsCollision (ρs[(l : ℕ)]'(by omega)) (ρs[(l : ℕ) + 1]'(by omega)) τ ∧
            twiceIota τ = twiceIota (ρs[(l : ℕ)]'(by omega)) +
              twiceIota (ρs[(l : ℕ) + 1]'(by omega)) +
              twiceLink (ρs[(l : ℕ)]'(by omega)) (ρs[(l : ℕ) + 1]'(by omega)),
          F x z (ρs.take (l : ℕ) ++ τ :: ρs.drop ((l : ℕ) + 2))) := by
  rw [countBoundary, chordDiffTerms_eq ρs _ _ hc (hF x z),
    chordMergeTerms_eq ρs _ _ hn hc (hF x z)]
  rfl

end BorderedFloer
