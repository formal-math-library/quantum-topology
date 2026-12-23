/-
Steps between bouquets of modular data as composites of standard cells.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Cut.BirthNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Cut.BirthSlide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Cut.JoinSlide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Cut.JoinNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.AddNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HexagonHead
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.TransposeNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.Class
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.PairMoves
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PairMapNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.ScanStableInputs
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Carried
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.ScannedEnds
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Join

/-!
# Steps of modular data

The laws of a modular object with both hexagons give the pentagon, the triangle and both hexagons
at the head, so joins and new colours are natural with the transpositions, joins associate and
slide, and maps of colours carry planar loops.  So a step between bouquets is a composite of
standard cells as soon as effects are natural, layers have their laws and the rows of merged
states hold.

## Main results

* `Push.isComposite_of_step_of_laws`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (braiding swapHeadInvolution
  isZigzag_swapHeadInvolution)
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Push

open MappingClass

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} (hR : D.IsRibbon)
  (hH : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)

include hR in
/-- The passage of a colour by itself passes the associativity of the pants. -/
theorem isCompatible_passSelf_pantsAssoc (q : ℕ) :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj))
          (Forest.pantsAssoc D.assoc (Forest.slots D.obj q)))
        (Forest.passSelf D.mul D.assoc D.braid (q + 1) 0))
      (BicatSquare.paste
        (Forest.Carries.shift (Forest.passSelf D.mul D.assoc D.braid (q + 1) 0))
        (Forest.pantsAssoc D.assoc (Forest.slots D.obj q)))
      (Forest.pantsCarries D.mul (Forest.act D.mul (q + 1) 0))
      (Forest.passSelf D.mul D.assoc D.braid (q + 1) 0) := by
  let γ : D.mul ≅ braiding D.obj D.obj ≫ D.mul :=
    Planar.reverseBraid N.symmetric.syllepsis D.mul D.braid
  have hγ : ∀ c, Forest.pantsBraid D.mul γ c =
      Forest.reverseAlong (swapHeadInvolution D.obj D.obj c)
        (Forest.pantsBraid D.mul D.braid c) := fun c => by
    simp only [γ, reverseBraid_eq]; exact Forest.pantsBraid_reverse D.braid c
  have hβ : ∀ c, Forest.pantsBraid D.mul D.braid c = Forest.reverseAlong
      (swapHeadInvolution D.obj D.obj c) (Forest.pantsBraid D.mul γ c) := fun c => by
    rw [hγ]
    exact (Forest.reverseAlong_reverseAlong _ (isZigzag_swapHeadInvolution _ _ c) _).symm
  have h₀ := rigidityLaw_of_isRibbon hR
  exact Forest.isCompatible_join_collide q (hγ _)
    (Forest.isNatural_join (headPentagon_slots D h₀ (pentagonLaw_of_isRibbon hR) 0)
      (headTriangle_slots D h₀ (triangleLaw_of_isRibbon hR) 0)
      (headTriangle_slots D h₀ (triangleLaw_of_isRibbon hR) 1)
      (fun q => Forest.ColourMap.isNatural_transpose q)
      (headHexagon_slots D h₀ D.braid (hexagonLaw_of_isRibbon hR) 0) (hβ _) q)

variable {h : D.RigidityLaw} (hM : D.ModularityLaw) (hl : HasLayerLaws.{w, v, u₁, u} D)
  (hN : IsHeadNatural D) (hsame : HasLoopSwapCells.{w, v, u₁, u} D hR h)
  (hspan : ∀ (q g : ℕ) (ps : List (Fin q × Fin q)),
    (segments D (constNest (0 : Fin (q + 1)) (newestEnds q g ([] : List PUnit.{u + 1})))).map
        (componentFront h q g ps) ≤
      (componentTwists D hR g).map
        (afterHom (surface D g) ((⟨q, PUnit.unit, ps⟩ : State.{u} []).value D)))
  (htr : ∀ (a b : ℕ) (hs : List ℕ), IsMergedPush.{w, v, u₁, u} D h (IsStandardCell D hR)
    (.transpose D hs.length []) (bouquetColours (a :: b :: hs)))

include hR hH hM hl hN hsame hspan htr

/-- **A step between bouquets of modular data with both hexagons is a composite of standard
cells**, given that effects are natural, the laws of layers and
the rows of merged states. -/
theorem isComposite_of_step_of_laws {hs hs' : List ℕ}
    {z : (bouquet.{u} hs).value D ⟶ (bouquet.{u} hs').value D}
    (hz : Step D (bouquet.{u} hs) (bouquet hs') z) :
    IsComposite D (IsStandardCell D hR)
      ((bouquetIso D h hs).inv ≫ z ≫ (bouquetIso D h hs').hom) := by
  have hP := fun q => headPentagon_slots D (rigidityLaw_of_isRibbon hR)
    (pentagonLaw_of_isRibbon hR) q
  have hT := fun q => headTriangle_slots D (rigidityLaw_of_isRibbon hR)
    (triangleLaw_of_isRibbon hR) q
  have hB := biadjointLaw_of_isRibbon hR
  have hu := Forest.unitsAgree_of_laws hP hT
  have ht : ∀ q, (Forest.ColourMap.transpose D.mul q).IsNatural D.assoc D.leftUnit :=
    fun q => Forest.ColourMap.isNatural_transpose q
  have h₀ := rigidityLaw_of_isRibbon hR
  have hj := isBraidNatural_join_of_transpose D hR
    (headHexagon_slots D h₀ D.braid (hexagonLaw_of_isRibbon hR) 0)
    (headHexagon_reverseBraid D h₀ hH 0) ht
  have hb := balanceLaw_of_isRibbon hR
  have ha := fun q => Forest.ColourMap.isNatural_add D.unit D.assoc D.leftUnit q
  have he := hasEndsLaws.{w, v, u₁, u} D
  have hj' := fun q => (hj q).toIsNatural
  have hbu : Forest.BraidUnit D.assoc D.leftUnit D.braid :=
    Forest.braidUnit_of_headHexagon hP hT ht
      fun q => headHexagon_slots D h₀ D.braid (hexagonLaw_of_isRibbon hR) q
  have hjo := fun a b hs =>
    isMergedPush_join.{w, v, u₁, u} D h hB hu hbu ht hT hj' (hR := hR) a b hs
  have hjl := fun a b hs =>
    isMergedPull_join.{w, v, u₁, u} D h hB hu hbu ht hT hj' (hR := hR) a b hs
  have hnat : ∀ {k : ℕ} (x : Fin k), (ColourMap.pair D x x).IsNatural D.assoc D.leftUnit :=
    fun x => hN.isNatural_pair x x
  exact isComposite_of_step hl he hB hu hb ht hj ha hnat hsame
    hspan htr hjo
    (fun M hG ps _ hx => M.exists_segments_endsHom (L := ([] : List PUnit.{u + 1})) hl hG.natural
      ps PUnit.unit hx)
    hM hP hT (hasBirthSquares D) (hasBirthSlideSquares D) (hasJoinSquares D)
    (hasAssocSquares D hB hu hP hT hj'
      (isCompatible_passSelf_pantsAssoc hR))
    (hasSlideSquares D hB hu ht) hjl
    (fun hp => (hp.reduces hb hB hu ht hj ha hN hnat (exchange_cancel hnat) hsame hP hT hl he
      hspan htr hjo).1)
    (fun hp => (hp.reduces hb hB hu ht hj ha hN hnat (exchange_cancel hnat) hsame hP hT hl he
      hspan htr hjo).2)
    hz

end BordismPresentation.Push
