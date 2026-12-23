/-
Cancellation for the standard pieces of the model of an input of the circle.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Cancel.Cases
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Cancel.GenusPair

/-!
# Cancellation

With values of diffeomorphisms given by an action on the components which gives Humphries' twists
the values of the twists of a row of tori, the standard pieces of the model of an input of the
circle satisfy the cancellation rule: two pieces of successive indices whose composite is the
class of a diffeomorphism, with circles which cross once if there are any, have the value of that
class.

## Main results

* `BordismPresentation.StandardPiece.el_comp_el_of_cancel`: the rule.
-/

open scoped Manifold ContDiff
open Set CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

open Generation MappingClass Surgery
open BordismPresentation.Model
open StandardAction (IsComponentAction componentMod)

variable {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {I : BuildInput} (hI : I.IsCircleInput)
  {b : Aut (torus (dataOfModel φ))}
  {middle : Aut ((torus (dataOfModel φ) ≫ torus (dataOfModel φ)) ≫ torus (dataOfModel φ))}
  {ι : I.mul.carrier → ℂ}
  (hι : IsStandardPants (I.mul : BordismB (circle.sum circle) circle) ι)
  (V : ∀ g, ℕ → Set (componentValue (builtModel hI.isAnomalyFree_data) g).carrier)
  {ρ : ∀ g, componentMod (builtModel hI.isAnomalyFree_data) g →*
    Aut (φ.sentence (closedComponentSentence g))}
  (H : IsComponentAction (builtModel hI.isAnomalyFree_data) φ ρ)
  (hcurves : ∀ g, 1 ≤ g → IsHandleCurves g (componentMeridian (I := I) (collarWidth / 2) g)
    (componentLongitude (I := I) ι g) (V g))
  (htwist : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∃ q,
    Surface.IsDehnTwist (componentValue (builtModel hI.isAnomalyFree_data) g).orientation ∅
      (humphriesChain (componentMeridian (I := I) (collarWidth / 2) g)
        (componentLongitude (I := I) ι g) (V g) i)
      (if Action.twistSign then QuotientGroup.mk (toMember q)
        else (QuotientGroup.mk (toMember q))⁻¹))
  (hval : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∀ q,
    Surface.IsDehnTwist (componentValue (builtModel hI.isAnomalyFree_data) g).orientation ∅
      (humphriesChain (componentMeridian (I := I) (collarWidth / 2) g)
        (componentLongitude (I := I) ι g) (V g) i)
      (if Action.twistSign then QuotientGroup.mk (toMember q)
        else (QuotientGroup.mk (toMember q))⁻¹) →
    HEq (ρ g (QuotientGroup.mk (toMember q))).hom
      ((torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
        g).toHandleData.chainTwist i).hom)
  {cover : ∀ L : ClosedOrientedManifold 2, ∃ (hs : List ℕ)
    (f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface (builtModel hI.isAnomalyFree_data) hs).carrier),
    L.orientation.Preserves (standardSurface (builtModel hI.isAnomalyFree_data) hs).orientation f}
  {exists_translate : ∀ {L M : ClosedOrientedManifold 2} {x : L ⟶ M} (p : Piece x), ∃ (c : Cell)
    (f : (standardSurface (builtModel hI.isAnomalyFree_data) c.src).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      L.carrier)
    (hf : (standardSurface (builtModel hI.isAnomalyFree_data) c.src).orientation.Preserves
      L.orientation f)
    (g : (standardSurface (builtModel hI.isAnomalyFree_data) c.tgt).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      M.carrier)
    (hg : (standardSurface (builtModel hI.isAnomalyFree_data) c.tgt).orientation.Preserves
      M.orientation g),
    (pieceOf hI hI.isAnomalyFree_data hι c).IsTranslate f hf g hg p}
  {natural : ∀ {c c' : Cell}
    (f : (standardSurface (builtModel hI.isAnomalyFree_data) c.src).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface (builtModel hI.isAnomalyFree_data) c'.src).carrier)
    (hf : (standardSurface (builtModel hI.isAnomalyFree_data) c.src).orientation.Preserves
      (standardSurface (builtModel hI.isAnomalyFree_data) c'.src).orientation f)
    (g : (standardSurface (builtModel hI.isAnomalyFree_data) c.tgt).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface (builtModel hI.isAnomalyFree_data) c'.tgt).carrier)
    (hg : (standardSurface (builtModel hI.isAnomalyFree_data) c.tgt).orientation.Preserves
      (standardSurface (builtModel hI.isAnomalyFree_data) c'.tgt).orientation g),
    (pieceOf hI hI.isAnomalyFree_data hι c).IsTranslate f hf g hg
      (pieceOf hI hI.isAnomalyFree_data hι c') →
    φ.paragraph c.para ≫ StandardAction.map H _ (diffeoClasses.ofDiffeo g hg) =
      StandardAction.map H _ (diffeoClasses.ofDiffeo f hf) ≫ φ.paragraph c'.para}

include hI hι hcurves htwist hval

/-- **Cancellation for the standard pieces**: the cancellation rule of
`Surgery.StandardPieces.toRules`. -/
theorem el_comp_el_of_cancel {L M P : ClosedOrientedManifold 2} {x : L ⟶ M} {y : M ⟶ P}
    (p : Piece x) (q : Piece y) (hxy : diffeoClasses 2 (x ≫ y)) (hidx : q.index = p.index + 1)
    (hc : CrossesOnce p.outCircle q.inCircle) :
    (standardPieces (builtModel hI.isAnomalyFree_data) φ (fun x hx => StandardAction.map H x hx)
        (StandardAction.map_id H) (fun hx hy => StandardAction.map_comp H hx hy)
        (pieceOf hI hI.isAnomalyFree_data hι) cover exists_translate natural).el p ≫
      (standardPieces (builtModel hI.isAnomalyFree_data) φ (fun x hx => StandardAction.map H x hx)
        (StandardAction.map_id H) (fun hx hy => StandardAction.map_comp H hx hy)
        (pieceOf hI hI.isAnomalyFree_data hι) cover exists_translate natural).el q =
      (standardPieces (builtModel hI.isAnomalyFree_data) φ (fun x hx => StandardAction.map H x hx)
        (StandardAction.map_id H) (fun hx hy => StandardAction.map_comp H hx hy)
        (pieceOf hI hI.isAnomalyFree_data hι) cover exists_translate natural).mapOf _ hxy := by
  cases p with
  | zero hx =>
    cases q with
    | one γ hy =>
      exact el_comp_el_birth H (exists_translate := exists_translate) (natural := natural) hx hy hxy
    | zero hy => exact absurd hidx (Nat.zero_ne_one)
    | two δ hy => exact absurd hidx (by simp [Piece.index])
    | three hy => exact absurd hidx (by simp [Piece.index])
  | one γ hx =>
    cases q with
    | two δ hy =>
      exact el_comp_el_crossing H (exists_translate := exists_translate) (natural := natural)
        (exists_genus_lower_pair hI hι V H hcurves htwist hval) hx hy hxy hc
    | zero hy => exact absurd hidx (by simp [Piece.index])
    | one δ hy => exact absurd hidx (by simp [Piece.index])
    | three hy => exact absurd hidx (by simp [Piece.index])
  | two γ hx =>
    cases q with
    | three hy =>
      exact el_comp_el_death H (exists_translate := exists_translate) (natural := natural) hx hy hxy
    | zero hy => exact absurd hidx (by simp [Piece.index])
    | one δ hy => exact absurd hidx (by simp [Piece.index])
    | two δ hy => exact absurd hidx (by simp [Piece.index])
  | three hx => cases q <;> simp [Piece.index] at hidx

end BordismPresentation.StandardPiece
