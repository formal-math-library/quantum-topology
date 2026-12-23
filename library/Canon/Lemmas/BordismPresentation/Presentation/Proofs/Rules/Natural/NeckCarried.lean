/-
The exchanges of summands carry the neck to the neck.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.BeltUnique.Belts
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Lift
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Join
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.SideExchange

/-!
# The neck carried

Diffeomorphisms which commute with two joins carry the belt to the belt, a join having one belt.
So an isomorphism with the value of the exchange of two equal rows keeps their neck up to
homotopy and reversal.

## Main results

* `BordismPresentation.StandardPiece.sameCircle_joinBelt_of_comm`: belts.
* `BordismPresentation.StandardPiece.sameCircle_neck_of_rowExchange`: the neck.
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

/-- Equal circles are the same circle. -/
private theorem sameCircle_of_eq {X : Type*} [TopologicalSpace X] {γ δ : C(Circle, X)}
    (h : γ = δ) : SameCircle γ δ := h ▸ .refl γ

variable {I : BuildInput} (hI : I.IsCircleInput)

/-- **A translation of joins carries the belt to the belt.** -/
theorem sameCircle_joinBelt_of_comm {a b a' b' : ℕ} {hs hs' : List ℕ}
    {s : (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).carrier
      ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (standardSurface (builtModel hI.isAnomalyFree_data) (a' :: b' :: hs')).carrier}
    {hs₁ : (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).orientation.Preserves
      (standardSurface (builtModel hI.isAnomalyFree_data) (a' :: b' :: hs')).orientation s}
    {t : (standardSurface (builtModel hI.isAnomalyFree_data) ((b + a) :: hs)).carrier
      ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (standardSurface (builtModel hI.isAnomalyFree_data) ((b' + a') :: hs')).carrier}
    {ht₁ : (standardSurface (builtModel hI.isAnomalyFree_data)
      ((b + a) :: hs)).orientation.Preserves
        (standardSurface (builtModel hI.isAnomalyFree_data) ((b' + a') :: hs')).orientation t}
    (h : Cell.cls (builtModel hI.isAnomalyFree_data) (.join a b hs) ≫ Hom.ofDiffeo t ht₁ =
      Hom.ofDiffeo s hs₁ ≫ Cell.cls (builtModel hI.isAnomalyFree_data) (.join a' b' hs')) :
    SameCircle ((t.toHomeomorph : C(_, _)).comp (joinBelt hI hI.isAnomalyFree_data a b hs))
      (joinBelt hI hI.isAnomalyFree_data a' b' hs') := by
  let φ₀ := builtModel hI.isAnomalyFree_data
  obtain ⟨W, d, hxW, -, hW, -, ⟨w, hw⟩, ⟨w', hw'⟩, -⟩ :=
    joinBelt_spec hI hI.isAnomalyFree_data a b hs
  obtain ⟨γ₀, -, hγ, -⟩ := exists_lift_joinBelt hI hI.isAnomalyFree_data a b hs
  let S := componentValue φ₀ (b + a)
  have : PreconnectedSpace S.carrier :=
    preconnectedSpace_componentValue hI hI.isAnomalyFree_data (b + a)
  have : ConnectedSpace (toSurface S).carrier :=
    { toPreconnectedSpace :=
        (surfaceEquiv S).surjective.denseRange.preconnectedSpace (surfaceEquiv S).continuous
      toNonempty := ⟨surfaceEquiv S (γ₀ 1)⟩ }
  let ι : C((toSurface S).carrier, (standardSurface φ₀ ((b + a) :: hs)).carrier) :=
    (inFirst S (closedValue φ₀ hs)).comp ((surfaceEquiv S).toHomeomorph.symm : C(_, _))
  have hr : range ι = range (inFirst S (closedValue φ₀ hs)) :=
    (surfaceEquiv S).toHomeomorph.symm.surjective.range_comp _
  have key := ((isBelt_join hI a b hs).sameCircle ((isBelt_join hI a' b' hs').of_comm h)
    (hW.linked hxW false) (hW.linked hxW true)
    (hw ▸ hw' ▸ second_notMem_component w w') (ι := ι)
    ((isEmbedding_inFirst S (closedValue φ₀ hs)).comp
      (surfaceEquiv S).toHomeomorph.symm.isEmbedding)
    (hr ▸ isClopen_range_inFirst S (closedValue φ₀ hs))
    (hr ▸ hγ ▸ mem_range_self (γ₀ 1))).map (t.toHomeomorph :
      C((standardSurface φ₀ ((b + a) :: hs)).carrier,
        (standardSurface φ₀ ((b' + a') :: hs')).carrier))
  exact key.trans (sameCircle_of_eq (ContinuousMap.ext fun u => t.apply_symm_apply _))

variable {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {ρ : ∀ g, componentMod (builtModel hI.isAnomalyFree_data) g →*
    Aut (φ.sentence (closedComponentSentence g))}
  (H : IsComponentAction (builtModel hI.isAnomalyFree_data) φ ρ)
  {b : Aut (torus (dataOfModel φ))} (hb : b.hom = (dataOfModel φ).dehnTwistA)
  {middle : Aut ((torus (dataOfModel φ) ≫ torus (dataOfModel φ)) ≫ torus (dataOfModel φ))}
  (hT : ∀ g, 1 ≤ g → (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
    g).toHandleData.IsClosedHandleTwists g)
  (hrow : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∃ u, HEq (ρ g u).hom
    ((torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
      g).toHandleData.chainTwist i).hom)

include H hb hT hrow in
/-- **The exchange of equal rows keeps their neck** up to homotopy and reversal. -/
theorem sameCircle_neck_of_rowExchange (a : ℕ)
    (q : CollarDiffeo (componentValue (builtModel hI.isAnomalyFree_data) (a + a))
      (componentValue (builtModel hI.isAnomalyFree_data) (a + a)))
    (hq : HEq (ρ _ (QuotientGroup.mk (toMember q))).hom
      (JoinSwap.rowExchange (isAnomalyFree_dataOfModel φ).1.1 a a))
    {γ : C(Circle, (componentValue (builtModel hI.isAnomalyFree_data) (a + a)).carrier)}
    (hγ : Topology.IsEmbedding γ) (hγr : range γ = componentNeck I a a) :
    SameCircle ((q.toDiffeomorph.toHomeomorph :
      C((componentValue (builtModel hI.isAnomalyFree_data) (a + a)).carrier,
        (componentValue (builtModel hI.isAnomalyFree_data) (a + a)).carrier)).comp γ) γ := by
  let φ₀ := builtModel hI.isAnomalyFree_data
  obtain ⟨sq, -, hc⟩ := exists_comm_of_rowExchange hI H hb hT hrow a q hq
  have ht := sameCircle_joinBelt_of_comm hI hc
  obtain ⟨γ₀, γ₁, hβ, h₀₁, hγ₁, hr₁⟩ := exists_lift_joinBelt hI hI.isAnomalyFree_data a a []
  let S := componentValue φ₀ (a + a)
  let F := inFirst S (closedValue φ₀ [])
  have hFγ : SameCircle (F.comp γ) (joinBelt hI hI.isAnomalyFree_data a a []) := by
    rw [hβ]
    exact ((sameCircle_of_range_eq hγ hγ₁ (hγr.trans hr₁.symm)).trans h₀₁.symm).map F
  refine sameCircle_of_inFirst (S := S) (S' := closedValue φ₀ []) ?_
  refine SameCircle.trans ?_ (ht.trans hFγ.symm)
  refine SameCircle.trans (sameCircle_of_eq (ContinuousMap.ext fun u => ?_)) (hFγ.map _)
  exact (congrArg (surfaceEquiv _)
    ((congrArg (glueDiffeo q (CollarDiffeo.refl (closedValue φ₀ [])))
      ((surfaceEquiv _).symm_apply_apply _)).trans
        (glueDiffeo_glueL q (CollarDiffeo.refl (closedValue φ₀ [])) (γ u)))).symm

end BordismPresentation.StandardPiece
