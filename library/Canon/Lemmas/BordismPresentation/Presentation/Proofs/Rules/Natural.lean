/-
The values of diffeomorphisms are natural for translations of the standard pieces.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Crossing
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.NeckCarried
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Reduction
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.StabiliserJoins

/-!
# Naturality of the standard pieces

The stabiliser of a neck passes the join and the split, the exchange of two equal rows keeping the
neck and crossing it, and the exchanges of summands are translations of joins and of splits.  So
the values of diffeomorphisms are natural for translations of the standard pieces.

## Main results

* `BordismPresentation.StandardPiece.natural`: the field `natural` of the standard pieces.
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
  (hjunction : ∀ g, 1 ≤ g → IsJunctionCurves ι g (V g))

include hb hT hjunction hcurves htwist hval in
/-- **The values are natural for translations of the standard pieces.** -/
theorem natural {c c' : Cell}
    (f : (standardSurface (builtModel hI.isAnomalyFree_data) c.src).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface (builtModel hI.isAnomalyFree_data) c'.src).carrier)
    (hf : (standardSurface (builtModel hI.isAnomalyFree_data) c.src).orientation.Preserves
      (standardSurface (builtModel hI.isAnomalyFree_data) c'.src).orientation f)
    (g : (standardSurface (builtModel hI.isAnomalyFree_data) c.tgt).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface (builtModel hI.isAnomalyFree_data) c'.tgt).carrier)
    (hg : (standardSurface (builtModel hI.isAnomalyFree_data) c.tgt).orientation.Preserves
      (standardSurface (builtModel hI.isAnomalyFree_data) c'.tgt).orientation g)
    (ht : (pieceOf hI hI.isAnomalyFree_data hι c).IsTranslate f hf g hg
      (pieceOf hI hI.isAnomalyFree_data hι c')) :
    φ.paragraph c.para ≫ mapValue H g hg = mapValue H f hf ≫ φ.paragraph c'.para := by
  have hrow : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∃ u, HEq (ρ g u).hom
      ((torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
        g).toHandleData.chainTwist i).hom := fun g hg i hi =>
    let ⟨q, hq⟩ := htwist g hg i hi
    ⟨_, hval g hg i hi q hq⟩
  have hstab : ∀ {a b : ℕ}
      (γ : C(Circle, (componentValue (builtModel hI.isAnomalyFree_data) (b + a)).carrier))
      (x : CollarDiffeo (componentValue (builtModel hI.isAnomalyFree_data) (b + a))
        (componentValue (builtModel hI.isAnomalyFree_data) (b + a))),
      Topology.IsEmbedding γ → range γ = componentNeck I a b →
      SameCircle ((x.toDiffeomorph.toHomeomorph :
        C((componentValue (builtModel hI.isAnomalyFree_data) (b + a)).carrier,
          (componentValue (builtModel hI.isAnomalyFree_data) (b + a)).carrier)).comp γ) γ →
      QuotientGroup.mk (toMember x) ∈ neckPassing H a b := fun {a c} γ x hγ hγr hx =>
    mem_neckPassing_of_sameCircle hI hT hι V H hjunction hcurves htwist hval γ x hγ hγr hx
      fun ha he => by
        subst he
        obtain ⟨q, hq, hqn⟩ := exists_mem_neckPassing_rowExchange H hb hT hrow a
        refine ⟨q, hqn, sameCircle_neck_of_rowExchange hI H hb hT hrow a q hq hγ hγr,
          fun h hh hhγ F G hcut hF hG => ?_⟩
        exact inter_nonempty_of_rowExchange hI H hb hT hrow ha h (by rwa [hh]) hhγ hcut hF hG
  exact natural_of_joins hI hb hT hι V H hcurves htwist hval
    (fun a b hs γ x hγ hγr hx => (hstab γ x hγ hγr hx hs).1)
    (fun a b hs γ x hγ hγr hx => (hstab γ x hγ hγr hx hs).2)
    (fun a b hs => exists_crossed_join hI hb hT hι H hrow (fun m n hs s hs₁ t ht₁ h =>
      sameCircle_joinBelt_of_comm hI h) a b hs)
    (fun a b hs => exists_crossed_split hI hb hT hι H hrow (fun m n hs s hs₁ t ht₁ h =>
      sameCircle_joinBelt_of_comm hI h) a b hs) ht

end BordismPresentation.StandardPiece
