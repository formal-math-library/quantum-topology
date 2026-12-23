/-
Exchange for the standard pieces of a built model.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Indices
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquaresBuilt
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.StandardSpheres

/-!
# Exchange for the built pieces

The built pieces have the squares over all pairs and the squares of births, and births cancel, so
any two pieces exchange.

## Main results

* `BordismPresentation.StandardPiece.exchange_builtPieces`: exchange.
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

/-- **Exchange of any two pieces of the built standard pieces.** -/
theorem exchange_builtPieces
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
    {L M M' P : ClosedOrientedManifold 2} {x : L ⟶ M} {y : M ⟶ P} {x' : L ⟶ M'}
    {y' : M' ⟶ P} (p : Piece x) (q : Piece y) (q' : Piece x') (p' : Piece y')
    (heq : x ≫ y = x' ≫ y') (hi : p.index = p'.index) (hj : q.index = q'.index)
    (c₁ : Carried y p.outCircle p'.outCircle) (c₂ : Carried y' q'.outCircle q.outCircle)
    (c₃ : Carried x q'.inCircle q.inCircle) (c₄ : Carried x' p.inCircle p'.inCircle)
    (a₁ : Apart p.outCircle q.inCircle) (a₂ : Apart q'.outCircle p'.inCircle)
    (a₃ : Apart p'.outCircle q.outCircle) (a₄ : Apart p.inCircle q'.inCircle) :
    let S := builtPieces hI hι H cover exists_translate natural
    S.el p ≫ S.el q = S.el q' ≫ S.el p' := by
  intro S
  obtain ⟨h₀, h₀'⟩ := hasBirthSquares_standard hI hI.isAnomalyFree_data hι H (cover := cover)
    (exists_translate := exists_translate) (natural := natural)
  exact StandardPieces.exchange_of_squares
    (fun K p q => (hasSquareOver_builtPieces V hT hcurves htwist hval hb K p q).1)
    p q q' p' heq hi hj c₁ c₂ c₃ c₄ a₁ a₂ a₃ a₄ h₀ h₀'
    (cancelsBirths hI hI.isAnomalyFree_data hι H)

end BordismPresentation.StandardPiece
