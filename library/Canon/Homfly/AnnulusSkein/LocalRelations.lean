/-
The two local moves behind the relations of the framed Homfly skein.
-/
import Canon.Homfly.CrossingCurlSkein

/-!
# Crossing triples and inserted curls

A crossing triple consists of three framed tangles over a surface that differ only in one small
disc, where they show the two crossings and their oriented smoothing; an inserted curl changes one
strand inside such a disc. `Homfly.CrossingCurlSkein` is the quotient by the relations of these two
moves.

## Main definitions

* `FurtherTheory.IsCrossingTriple Dp Dm D₀`: `(D₊, D₋, D₀)`.
* `FurtherTheory.IsCurlInsertion D D'`: `D'` is `D` with a positive curl inserted.
-/

noncomputable section

namespace FurtherTheory

open Homfly

variable {F Qin Qout : Set ℂ}

/-- The framed tangles `Dp`, `Dm`, `D₀` over the surface `F` form a crossing triple
`(D₊, D₋, D₀)`: there is a disc in `F` outside which they are the same and inside which `Dp` is a
positive crossing, `Dm` the negative crossing obtained from it by changing the upper strand, and
`D₀` the oriented smoothing, all with the blackboard framing.

See more: aiston-morton-idempotents-hecke p.3
Convention: the disc is an oriented coordinate cube of the interior of F × ℝ; the crossing is positive when, seen from above, the upper strand runs to the right and the lower one upwards; the smoothing joins each incoming end to the outgoing end beside it. -/
def IsCrossingTriple (Dp Dm D₀ : {L // IsSurfaceTangle F Qin Qout L}) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsChartIn (thickening F) φ ∧
    ShowsPicture φ positiveCrossing Dp.1 ∧ ShowsPicture φ negativeCrossing Dm.1 ∧
    ShowsPicture φ orientedSmoothing D₀.1 ∧ AgreeOff φ Dp.1 Dm.1 ∧ AgreeOff φ Dp.1 D₀.1

/-- The framed tangle `D'` over the surface `F` is obtained from `D` by inserting one positive
curl in one strand: outside some disc the two are the same, and inside it `D` is a straight strand
with the blackboard framing and `D'` is that strand with a positive curl.

See more: aiston-morton-idempotents-hecke p.3
Convention: the disc is an oriented coordinate cube of the interior of F × ℝ; a positive curl, pulled straight, is one right-handed full turn of the parallel around the strand. -/
def IsCurlInsertion (D D' : {L // IsSurfaceTangle F Qin Qout L}) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsChartIn (thickening F) φ ∧
    ShowsPicture φ (twistedStrand 0) D.1 ∧ ShowsPicture φ (twistedStrand 1) D'.1 ∧
    AgreeOff φ D'.1 D.1

end FurtherTheory
