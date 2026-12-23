/-
The circles of a loop and an edge which meet.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.CellCarried

/-!
# A loop and an edge which meet

A handle inserted in the first component and then the first two joined, or joined and then the
handle inserted, are the two sides of a square when their classes are one: the belts are the
longitude of the first handle and the neck after it.

## Main definitions

* `BordismPresentation.StandardPiece.loopEdgeSide`, `edgeLoopSide`: the sides.

## Main results

* `apart_loopEdge`: their circles are apart.
-/

open scoped Manifold ContDiff
open Set Function Topology CategoryTheory Bicategory BordismB

noncomputable section

namespace BordismPresentation.StandardPiece

open Generation Surgery Model
open TwoBordism Oriented.CobBicat

variable {J : BuildInput} (hI : J.IsCircleInput) (hA : J.data.IsAnomalyFree)
  {ι : J.mul.carrier → ℂ}
  (hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι) (a b : ℕ) (hs : List ℕ)

/-- The neck after the new handle. -/
abbrev loopEdgeNeck : C(Circle, (standardSurface (builtModel hA) ((b + a + 1) :: hs)).carrier) :=
  inHead hA hs (neckLoop hA (b + a + 1) ⟨a + 1, by omega⟩)

/-- The longitude of the new handle. -/
abbrev loopEdgeLongitude :
    C(Circle, (standardSurface (builtModel hA) ((b + a + 1) :: hs)).carrier) :=
  inHead hA hs (handleLoop hA hι (b + a + 1) 0)

/-- The handle inserted, then the join. -/
def loopEdgeSide {X : standardSurface (builtModel hA) (a :: b :: hs) ⟶
      standardSurface (builtModel hA) ((b + a + 1) :: hs)}
    (e : Cell.cls (builtModel hA) (.genus a (b :: hs)) ≫
      Cell.cls (builtModel hA) (.join (a + 1) b hs) = X) :
    Side X (loopEdgeNeck hA a b hs) (loopEdgeLongitude hA hι a b hs) where
  middle := standardSurface (builtModel hA) ((a + 1) :: b :: hs)
  fst := Cell.cls (builtModel hA) (.genus a (b :: hs))
  snd := Cell.cls (builtModel hA) (.join (a + 1) b hs)
  belt₁ := genusBelt hI hA hι a (b :: hs)
  belt₂ := joinBelt hI hA (a + 1) b hs
  isBelt_fst := (genusBelt_spec hI hA hι a (b :: hs)).elim
    fun _ h => h.elim fun _ h => isBelt_of_isBeltAt h.1 h.2.2.1
  isBelt_snd := (joinBelt_spec hI hA (a + 1) b hs).elim
    fun _ h => h.elim fun _ h => isBelt_of_isBeltAt h.1 h.2.2.1
  comp_eq := e
  sameCircle := (sameCircle_joinBelt hA hs hI (a + 1) b).symm
  carried := (carried_join_handleLoop hA hι (a + 1) b hs 0).congr
    (sameCircle_genusBelt hA hι (b :: hs) hI a).symm (.refl _)

/-- The join, then the handle inserted. -/
def edgeLoopSide {X : standardSurface (builtModel hA) (a :: b :: hs) ⟶
      standardSurface (builtModel hA) ((b + a + 1) :: hs)}
    (e : Cell.cls (builtModel hA) (.join a b hs) ≫
      Cell.cls (builtModel hA) (.genus (b + a) hs) = X) :
    Side X (loopEdgeLongitude hA hι a b hs) (loopEdgeNeck hA a b hs) where
  middle := standardSurface (builtModel hA) ((b + a) :: hs)
  fst := Cell.cls (builtModel hA) (.join a b hs)
  snd := Cell.cls (builtModel hA) (.genus (b + a) hs)
  belt₁ := joinBelt hI hA a b hs
  belt₂ := genusBelt hI hA hι (b + a) hs
  isBelt_fst := (joinBelt_spec hI hA a b hs).elim
    fun _ h => h.elim fun _ h => isBelt_of_isBeltAt h.1 h.2.2.1
  isBelt_snd := (genusBelt_spec hI hA hι (b + a) hs).elim
    fun _ h => h.elim fun _ h => isBelt_of_isBeltAt h.1 h.2.2.1
  comp_eq := e
  sameCircle := (sameCircle_genusBelt hA hι hs hI (b + a)).symm
  carried := (carried_genus_neckLoop hA (b + a) hs ⟨a, by omega⟩).congr
    (sameCircle_joinBelt hA hs hI a b).symm (.refl _)

/-- **The circles of the two sides are apart.** -/
theorem apart_loopEdge :
    Apart (some (loopEdgeNeck hA a b hs)) (some (loopEdgeLongitude hA hι a b hs)) :=
  (apart_handleLoop_neckLoop hA hι hs (a + 1) b ⟨0, by omega⟩).symm

end BordismPresentation.StandardPiece
