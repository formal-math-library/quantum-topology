/-
Handles inserted and removed are natural for translations.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.TopLift
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.CellValue
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.GenusStabiliser
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Head
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Pieces

/-!
# Naturality of handles inserted or removed

A translation between two standard handles inserted carries the first longitude to the first
longitude, so it keeps the first component, which has one number of handles on both sides, and
there it passes the handle; on the other components it interchanges with the handle.  So the
values are natural, and likewise for handles removed.

## Main results

* `BordismPresentation.StandardPiece.natural_genus`, `natural_lower`: naturality.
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

/-- An embedded circle onto the image of a set of the first surface is a circle of the first
surface onto that set. -/
theorem exists_lift_first_of_range {M N P : ClosedOrientedManifold 1} [IsEmpty M.carrier]
    [IsEmpty N.carrier] [IsEmpty P.carrier] (S : BordismB M N) (S' : BordismB N P)
    {γ : C(Circle, (toSurface (glue S S')).carrier)} (hγ : Topology.IsEmbedding γ)
    {L : Set S.carrier} (h : range γ = surfaceEquiv (glue S S') '' (glueL S S' '' L)) :
    ∃ γ₀ : C(Circle, S.carrier),
      γ = (inFirst S S').comp γ₀ ∧ Topology.IsEmbedding γ₀ ∧ range γ₀ = L := by
  obtain ⟨γ₀, rfl⟩ := exists_lift_first fun u => by
    obtain ⟨_, ⟨w, -, rfl⟩, hw⟩ := h.le (mem_range_self u)
    exact ⟨w, hw⟩
  refine ⟨γ₀, rfl, Topology.IsEmbedding.of_comp γ₀.continuous (inFirst S S').continuous hγ, ?_⟩
  rw [ContinuousMap.coe_comp, range_comp, ← image_comp] at h
  exact (isEmbedding_inFirst S S').injective.image_injective h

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

include hI hb hT hι hcurves htwist hval

/-- **A handle inserted is natural.** -/
theorem natural_genus {a a' : ℕ} {hs hs' : List ℕ}
    {f : (standardSurface (builtModel hI.isAnomalyFree_data) (a :: hs)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface (builtModel hI.isAnomalyFree_data) (a' :: hs')).carrier}
    {hf : (standardSurface (builtModel hI.isAnomalyFree_data) (a :: hs)).orientation.Preserves
      (standardSurface (builtModel hI.isAnomalyFree_data) (a' :: hs')).orientation f}
    {g : (standardSurface (builtModel hI.isAnomalyFree_data) ((a + 1) :: hs)).carrier
      ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (standardSurface (builtModel hI.isAnomalyFree_data) ((a' + 1) :: hs')).carrier}
    {hg : (standardSurface (builtModel hI.isAnomalyFree_data) ((a + 1) :: hs)).orientation.Preserves
      (standardSurface (builtModel hI.isAnomalyFree_data) ((a' + 1) :: hs')).orientation g}
    (ht : (pieceOf hI hI.isAnomalyFree_data hι (.genus a hs)).IsTranslate f hf g hg
      (pieceOf hI hI.isAnomalyFree_data hι (.genus a' hs'))) :
    φ.paragraph (genusPara a hs) ≫ mapValue H g hg =
      mapValue H f hf ≫ φ.paragraph (genusPara a' hs') := by
  obtain ⟨W, d, hxW, -, hW, hemb, hd, hr⟩ := genusBelt_spec hI hI.isAnomalyFree_data hι a hs
  obtain ⟨W', d', hxW', -, hW', hemb', -, hr'⟩ := genusBelt_spec hI hI.isAnomalyFree_data hι a' hs'
  obtain ⟨γ₀, hγ, hγe, hγr⟩ := exists_lift_first_of_range _ _ hemb hr
  obtain ⟨γ₀', hγ', hγe', hγr'⟩ := exists_lift_first_of_range _ _ hemb' hr'
  have hp := isBelt_of_isBeltAt hxW hW
  have hq := isBelt_of_isBeltAt hxW' hW'
  replace ht : (Piece.one _ hp).IsTranslate f hf g hg (Piece.one _ hq) := ht
  clear hW'
  revert hp hq hW ht
  rw [hγ, hγ']
  intro hW hp hq ht
  obtain ⟨hcirc⟩ := ht.outCircle
  have := (H.isOfType (a + 1)).connectedSpace
  have := (H.isOfType (a' + 1)).connectedSpace
  obtain ⟨x, -, -, -⟩ := exists_split_of_sameCircle
    (S := componentValue (builtModel hI.isAnomalyFree_data) (a + 1))
    (T := componentValue (builtModel hI.isAnomalyFree_data) (a' + 1))
    (S' := closedValue (builtModel hI.isAnomalyFree_data) hs)
    (T' := closedValue (builtModel hI.isAnomalyFree_data) hs') g hg γ₀ γ₀' hcirc
  obtain rfl : a = a' := Nat.succ_injective
    (((H.isOfType (a + 1)).of_homeomorph x.toDiffeomorph.toHomeomorph).genus_unique
      (H.isOfType (a' + 1)))
  refine natural_first_one H (x := Cell.cls _ (.genus a hs)) (x' := Cell.cls _ (.genus a hs'))
    (Cell.toClass_cls _ (.genus a hs)) (Cell.toClass_cls _ (.genus a hs')) hxW hW hd
    (fun y hy => ?_) (paragraph_genusPara_natural φ a) ht
  exact (exists_passing_genus hI hb hT V ρ hcurves htwist hval y γ₀ hγe hγr
    (hy.trans (sameCircle_of_range_eq hγe' hγe (hγr'.trans hγr.symm))) hs).1

/-- **A handle removed is natural.** -/
theorem natural_lower {a a' : ℕ} {hs hs' : List ℕ}
    {f : (standardSurface (builtModel hI.isAnomalyFree_data) ((a + 1) :: hs)).carrier
      ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (standardSurface (builtModel hI.isAnomalyFree_data) ((a' + 1) :: hs')).carrier}
    {hf : (standardSurface (builtModel hI.isAnomalyFree_data) ((a + 1) :: hs)).orientation.Preserves
      (standardSurface (builtModel hI.isAnomalyFree_data) ((a' + 1) :: hs')).orientation f}
    {g : (standardSurface (builtModel hI.isAnomalyFree_data) (a :: hs)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface (builtModel hI.isAnomalyFree_data) (a' :: hs')).carrier}
    {hg : (standardSurface (builtModel hI.isAnomalyFree_data) (a :: hs)).orientation.Preserves
      (standardSurface (builtModel hI.isAnomalyFree_data) (a' :: hs')).orientation g}
    (ht : (pieceOf hI hI.isAnomalyFree_data hι (.lower a hs)).IsTranslate f hf g hg
      (pieceOf hI hI.isAnomalyFree_data hι (.lower a' hs'))) :
    φ.paragraph (lowerPara a hs) ≫ mapValue H g hg =
      mapValue H f hf ≫ φ.paragraph (lowerPara a' hs') := by
  obtain ⟨W, d, -, hxW, hW, hemb, hd, hr⟩ := genusBelt_spec hI hI.isAnomalyFree_data hι a hs
  obtain ⟨W', d', -, hxW', hW', hemb', -, hr'⟩ := genusBelt_spec hI hI.isAnomalyFree_data hι a' hs'
  obtain ⟨γ₀, hγ, hγe, hγr⟩ := exists_lift_first_of_range _ _ hemb hr
  obtain ⟨γ₀', hγ', hγe', hγr'⟩ := exists_lift_first_of_range _ _ hemb' hr'
  have hp := isBelt_of_isBeltAt hxW hW
  have hq := isBelt_of_isBeltAt hxW' hW'
  replace ht : (Piece.two _ hp).IsTranslate f hf g hg (Piece.two _ hq) := ht
  clear hW'
  revert hp hq hW ht
  rw [hγ, hγ']
  intro hW hp hq ht
  obtain ⟨hcirc⟩ := ht.inCircle
  have := (H.isOfType (a + 1)).connectedSpace
  have := (H.isOfType (a' + 1)).connectedSpace
  obtain ⟨x, -, -, -⟩ := exists_split_of_sameCircle
    (S := componentValue (builtModel hI.isAnomalyFree_data) (a + 1))
    (T := componentValue (builtModel hI.isAnomalyFree_data) (a' + 1))
    (S' := closedValue (builtModel hI.isAnomalyFree_data) hs)
    (T' := closedValue (builtModel hI.isAnomalyFree_data) hs') f hf γ₀ γ₀' hcirc
  obtain rfl : a = a' := Nat.succ_injective
    (((H.isOfType (a + 1)).of_homeomorph x.toDiffeomorph.toHomeomorph).genus_unique
      (H.isOfType (a' + 1)))
  refine natural_first_two H (x := Cell.cls _ (.lower a hs)) (x' := Cell.cls _ (.lower a hs'))
    (Cell.toClass_cls _ (.lower a hs)) (Cell.toClass_cls _ (.lower a hs')) hxW hW hd
    (fun y hy => ?_) (paragraph_lowerPara_natural φ a) ht
  exact (exists_passing_genus hI hb hT V ρ hcurves htwist hval y γ₀ hγe hγr
    (hy.trans (sameCircle_of_range_eq hγe' hγe (hγr'.trans hγr.symm))) hs).2

end BordismPresentation.StandardPiece
