/-
The squares of the built standard pieces over every two pairs of components.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquareChain
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquareEdgesApart
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquareLoopApart
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquareLoopsOne
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquareMeet
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquareParallel
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquaresOp

/-!
# Squares over all pairs of components

The squares over the seven patterns of leading components give, for the standard pieces with
the values of a model, squares over every two pairs of points of a closed surface.

## Main results

* `BordismPresentation.StandardPiece.hasSquareOver_builtPieces`: the squares, for the pieces and
  for them read backwards.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

open BordismB Generation Surgery Model MappingClass
open Lyubashenko.MappingClass
open StandardAction (IsComponentAction componentMod)

variable {J : BuildInput} {hI : J.IsCircleInput} {ι : J.mul.carrier → ℂ}
  {hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι}
  {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {ρ : ∀ h, componentMod (builtModel hI.isAnomalyFree_data) h →*
    Aut (φ.sentence (closedComponentSentence h))}
  {H : IsComponentAction (builtModel hI.isAnomalyFree_data) φ ρ}
  {cover exists_translate natural}
  {b : Aut (torus (dataOfModel φ))}
  {middle : Aut ((torus (dataOfModel φ) ≫ torus (dataOfModel φ)) ≫ torus (dataOfModel φ))}

/-- **Squares over all pairs**, forwards and backwards. -/
theorem hasSquareOver_builtPieces
    (V : ∀ g, ℕ → Set (componentValue (builtModel hI.isAnomalyFree_data) g).carrier)
    (hT : ∀ g, 1 ≤ g → (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
      g).toHandleData.IsClosedHandleTwists g)
    (hcurves : ∀ g, 1 ≤ g → IsHandleCurves g (componentMeridian (I := J) (collarWidth / 2) g)
      (componentLongitude (I := J) ι g) (V g))
    (htwist : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∃ q,
      Surface.IsDehnTwist (componentValue (builtModel hI.isAnomalyFree_data) g).orientation ∅
        (humphriesChain (componentMeridian (I := J) (collarWidth / 2) g)
          (componentLongitude (I := J) ι g) (V g) i)
        (if Action.twistSign then QuotientGroup.mk (toMember q)
          else (QuotientGroup.mk (toMember q))⁻¹))
    (hval : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∀ q,
      Surface.IsDehnTwist (componentValue (builtModel hI.isAnomalyFree_data) g).orientation ∅
        (humphriesChain (componentMeridian (I := J) (collarWidth / 2) g)
          (componentLongitude (I := J) ι g) (V g) i)
        (if Action.twistSign then QuotientGroup.mk (toMember q)
          else (QuotientGroup.mk (toMember q))⁻¹) →
      HEq (ρ g (QuotientGroup.mk (toMember q))).hom
        ((torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
          g).toHandleData.chainTwist i).hom)
    (hb : b.hom = (dataOfModel φ).dehnTwistA)
    (K : ClosedOrientedManifold 2) (p q : Bool → K.carrier) :
    HasSquareOver (builtPieces hI hι H cover exists_translate natural) p q ∧
      HasSquareOver (builtPieces hI hι H cover exists_translate natural).op p q :=
  have h := hasSquareOver_of_patterns (preconnectedSpace_componentValue hI hI.isAnomalyFree_data)
    cover (hasLeadingSquares_loopsOne V hT hcurves htwist hval hb) hasLeadingSquares_loopsApart
    hasLeadingSquares_meet hasLeadingSquares_loopEdgeApart
    (hasLeadingSquares_parallel V hT hcurves htwist hval hb) hasLeadingSquares_chain
    hasLeadingSquares_edgesApart p q
  ⟨h, h.op⟩

end BordismPresentation.StandardPiece
