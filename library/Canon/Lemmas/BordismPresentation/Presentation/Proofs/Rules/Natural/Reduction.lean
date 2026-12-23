/-
The values of diffeomorphisms are natural for translations of standard pieces.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Birth
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Dichotomy
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.SplitNatural

/-!
# Naturality of the standard values

A translation keeps the index, and handles in one component and handles between two components
are not translates, so a translation of standard pieces is one of births, of deaths, of handles
inserted, of handles removed, of joins or of splits, and each of these is natural.  The joins and
splits use the stabiliser of the neck and one translation for each exchange of the summands.

## Main results

* `BordismPresentation.StandardPiece.natural_of_joins`: the field `natural` of the standard
  pieces.
-/

open scoped Manifold ContDiff
open Set CategoryTheory Bicategory BordismB
open Lyubashenko.MappingClass

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

open Generation MappingClass Surgery
open BordismPresentation.Model
open StandardAction (IsComponentAction componentMod)

variable {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {I : BuildInput} (hI : I.IsCircleInput)
  {b : Aut (torus (dataOfModel φ))} (hb : b.hom = (dataOfModel φ).dehnTwistA)
  {middle : Aut ((torus (dataOfModel φ) ≫ torus (dataOfModel φ)) ≫ torus (dataOfModel φ))}
  (hT : ∀ g, 1 ≤ g → (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
    g).toHandleData.IsClosedHandleTwists g)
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
  (hstab : ∀ (a b : ℕ) (hs : List ℕ)
    (γ : C(Circle, (componentValue (builtModel hI.isAnomalyFree_data) (b + a)).carrier))
    (x : CollarDiffeo (componentValue (builtModel hI.isAnomalyFree_data) (b + a))
      (componentValue (builtModel hI.isAnomalyFree_data) (b + a))),
    Topology.IsEmbedding γ → range γ = componentNeck I a b →
    SameCircle ((x.toDiffeomorph.toHomeomorph :
      C((componentValue (builtModel hI.isAnomalyFree_data) (b + a)).carrier,
        (componentValue (builtModel hI.isAnomalyFree_data) (b + a)).carrier)).comp γ) γ →
    ∃ (s : (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).carrier
        ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).carrier)
      (hs' : (standardSurface (builtModel hI.isAnomalyFree_data)
        (a :: b :: hs)).orientation.Preserves
        (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).orientation s),
      φ.paragraph (joinPara a b hs) ≫
          ((ρ (b + a) (QuotientGroup.mk (toMember x))).hom ▷ φ.sentence (closedStandard hs)) =
        mapValue H s hs' ≫ φ.paragraph (joinPara a b hs))
  (hstab' : ∀ (a b : ℕ) (hs : List ℕ)
    (γ : C(Circle, (componentValue (builtModel hI.isAnomalyFree_data) (b + a)).carrier))
    (x : CollarDiffeo (componentValue (builtModel hI.isAnomalyFree_data) (b + a))
      (componentValue (builtModel hI.isAnomalyFree_data) (b + a))),
    Topology.IsEmbedding γ → range γ = componentNeck I a b →
    SameCircle ((x.toDiffeomorph.toHomeomorph :
      C((componentValue (builtModel hI.isAnomalyFree_data) (b + a)).carrier,
        (componentValue (builtModel hI.isAnomalyFree_data) (b + a)).carrier)).comp γ) γ →
    ∃ (s : (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).carrier
        ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).carrier)
      (hs' : (standardSurface (builtModel hI.isAnomalyFree_data)
        (a :: b :: hs)).orientation.Preserves
        (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).orientation s),
      ((ρ (b + a) (QuotientGroup.mk (toMember x))).hom ▷ φ.sentence (closedStandard hs)) ≫
          φ.paragraph (splitPara a b hs) =
        φ.paragraph (splitPara a b hs) ≫ mapValue H s hs')
  (hcross : ∀ (a b : ℕ) (hs : List ℕ),
    ∃ (s : (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).carrier
        ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface (builtModel hI.isAnomalyFree_data) (b :: a :: hs)).carrier)
      (hs₁ : (standardSurface (builtModel hI.isAnomalyFree_data)
        (a :: b :: hs)).orientation.Preserves
        (standardSurface (builtModel hI.isAnomalyFree_data) (b :: a :: hs)).orientation s)
      (t : (standardSurface (builtModel hI.isAnomalyFree_data) ((b + a) :: hs)).carrier
        ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
          (standardSurface (builtModel hI.isAnomalyFree_data) ((a + b) :: hs)).carrier)
      (ht₁ : (standardSurface (builtModel hI.isAnomalyFree_data)
        ((b + a) :: hs)).orientation.Preserves
          (standardSurface (builtModel hI.isAnomalyFree_data) ((a + b) :: hs)).orientation t),
      (pieceOf hI hI.isAnomalyFree_data hι (.join a b hs)).IsTranslate s hs₁ t ht₁
          (pieceOf hI hI.isAnomalyFree_data hι (.join b a hs)) ∧
        φ.paragraph (joinPara a b hs) ≫ mapValue H t ht₁ =
          mapValue H s hs₁ ≫ φ.paragraph (joinPara b a hs))
  (hcross' : ∀ (a b : ℕ) (hs : List ℕ),
    ∃ (s : (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).carrier
        ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface (builtModel hI.isAnomalyFree_data) (b :: a :: hs)).carrier)
      (hs₁ : (standardSurface (builtModel hI.isAnomalyFree_data)
        (a :: b :: hs)).orientation.Preserves
        (standardSurface (builtModel hI.isAnomalyFree_data) (b :: a :: hs)).orientation s)
      (t : (standardSurface (builtModel hI.isAnomalyFree_data) ((b + a) :: hs)).carrier
        ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
          (standardSurface (builtModel hI.isAnomalyFree_data) ((a + b) :: hs)).carrier)
      (ht₁ : (standardSurface (builtModel hI.isAnomalyFree_data)
        ((b + a) :: hs)).orientation.Preserves
          (standardSurface (builtModel hI.isAnomalyFree_data) ((a + b) :: hs)).orientation t),
      (pieceOf hI hI.isAnomalyFree_data hι (.split a b hs)).IsTranslate t ht₁ s hs₁
          (pieceOf hI hI.isAnomalyFree_data hι (.split b a hs)) ∧
        φ.paragraph (splitPara a b hs) ≫ mapValue H s hs₁ =
          mapValue H t ht₁ ≫ φ.paragraph (splitPara b a hs))

include hb hT hcurves htwist hval hstab hstab' hcross hcross' in
/-- **The values are natural for translations of standard pieces**, once joins and splits pass
the stabilisers of necks and their exchanges. -/
theorem natural_of_joins {c c' : Cell}
    {f : (standardSurface (builtModel hI.isAnomalyFree_data) c.src).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface (builtModel hI.isAnomalyFree_data) c'.src).carrier}
    {hf : (standardSurface (builtModel hI.isAnomalyFree_data) c.src).orientation.Preserves
      (standardSurface (builtModel hI.isAnomalyFree_data) c'.src).orientation f}
    {g : (standardSurface (builtModel hI.isAnomalyFree_data) c.tgt).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface (builtModel hI.isAnomalyFree_data) c'.tgt).carrier}
    {hg : (standardSurface (builtModel hI.isAnomalyFree_data) c.tgt).orientation.Preserves
      (standardSurface (builtModel hI.isAnomalyFree_data) c'.tgt).orientation g}
    (ht : (pieceOf hI hI.isAnomalyFree_data hι c).IsTranslate f hf g hg
      (pieceOf hI hI.isAnomalyFree_data hι c')) :
    φ.paragraph c.para ≫ mapValue H g hg = mapValue H f hf ≫ φ.paragraph c'.para := by
  have hi := ht.index_eq
  cases c <;> cases c' <;> simp only [pieceOf, Piece.index] at hi <;>
    first
      | exact absurd hi (by decide)
      | skip
  case birth.birth hs hs' =>
    exact natural_birth φ H f hf g hg (isBirth_cls hI hI.isAnomalyFree_data hs) ht.comm
  case death.death hs hs' =>
    exact natural_death φ H g hg f hf (isBirth_reverse_cls hI hI.isAnomalyFree_data hs') ht.comm
  case genus.genus a hs a' hs' => exact natural_genus hI hb hT hι V H hcurves htwist hval ht
  case lower.lower a hs a' hs' => exact natural_lower hI hb hT hι V H hcurves htwist hval ht
  case join.join a b hs a' b' hs' => exact natural_join hI hι H hstab hcross ht
  case split.split a b hs a' b' hs' => exact natural_split hI hι H hstab' hcross' ht
  case join.genus a b hs c hs' =>
    exact (not_isTranslate_join_genus hI hι rfl rfl
      (show (Piece.one _ (isBelt_join hI a b hs)).IsTranslate f hf g hg
        (pieceOf hI hI.isAnomalyFree_data hι (.genus c hs')) from ht)).elim
  case genus.join c hs' a b hs =>
    exact (not_isTranslate_join_genus hI hι rfl rfl
      (show (Piece.one _ (isBelt_join hI a b hs)).IsTranslate _ _ _ _
        (pieceOf hI hI.isAnomalyFree_data hι (.genus c hs')) from ht.symm)).elim
  case split.lower a b hs c hs' =>
    obtain ⟨_, _, -, h, hW, -⟩ := joinBelt_spec hI hI.isAnomalyFree_data a b hs
    obtain ⟨_, _, -, h', hW', -⟩ := genusBelt_spec hI hI.isAnomalyFree_data hι c hs'
    exact (not_isTranslate_join_genus hI hι (reverse_cls_split hI a b hs)
      (reverse_cls_lower hI hι c hs') (Piece.IsTranslate.isTranslate_reverse.1
        (ht : (Piece.two _ (isBelt_of_isBeltAt h hW)).IsTranslate f hf g hg
          (Piece.two _ (isBelt_of_isBeltAt h' hW'))))).elim
  case lower.split c hs' a b hs =>
    obtain ⟨_, _, -, h, hW, -⟩ := joinBelt_spec hI hI.isAnomalyFree_data a b hs
    obtain ⟨_, _, -, h', hW', -⟩ := genusBelt_spec hI hI.isAnomalyFree_data hι c hs'
    exact (not_isTranslate_join_genus hI hι (reverse_cls_split hI a b hs)
      (reverse_cls_lower hI hι c hs') (Piece.IsTranslate.isTranslate_reverse.1
        (ht.symm : (Piece.two _ (isBelt_of_isBeltAt h hW)).IsTranslate _ _ _ _
          (Piece.two _ (isBelt_of_isBeltAt h' hW'))))).elim

end BordismPresentation.StandardPiece
