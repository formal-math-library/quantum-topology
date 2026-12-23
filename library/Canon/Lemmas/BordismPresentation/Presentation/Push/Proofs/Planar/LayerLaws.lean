/-
The laws of merges, exchanges and layers hold for the data.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.AddNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.TransposeNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.JoinInputs
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.SegmentLaws
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.ExchangeSteps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.FlipAbsorbed
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.FlipStable
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.MapsNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.ThreeExchangeMoves
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.UnitLaws

/-!
# The laws of layers

An exchange of two different colours is undone by the exchange the other way round, which is by
the flip of the passage, exchanges commute with what follows them, and satisfy the braid relation
when passages go along actions.  So ribbon data with both hexagons satisfy the laws at all colours,
and with the laws of cups and of a new colour those under which scans keep the twists of segments.

## Main results

* `Push.hasPlanarColourLaws`: the laws of merges and exchanges of all colours.
* `Push.hasLayerLaws`: the laws of layers.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q : ℕ}

/-- Exchanges of two different colours cancel. -/
theorem agrees_exchange_pass {c d : Fin q} (h : c ≠ d) {Y : N.carrier}
    (f : Y ⟶ Forest.slots D.obj q) :
    Move.Agrees
      ((Move.exchange f (Forest.pass D.mul D.assoc D.braid q c d)).comp
        (Move.exchange f (Forest.pass D.mul D.assoc D.braid q d c)))
      (Move.refl (cons (Forest.act D.mul q d) (cons (Forest.act D.mul q c) f))) := by
  have he : Forest.pass D.mul D.assoc D.braid q d c =
      (Forest.pass D.mul D.assoc D.braid q c d).flip := by
    simp only [Forest.pass, h, Ne.symm h, dite_false]
    rw [Forest.passDistinct_symm D.mul c d h]
  rw [he]
  exact Move.agrees_exchange_flip _

/-- Passages which go along actions satisfy the braid relation in front of any product. -/
theorem pull_exchange_braid (hY : IsPassSlide D) (c d e : Fin q) {Y : N.carrier}
    (f : Y ⟶ Forest.slots D.obj q)
    (x : Aut (cons (Forest.act D.mul q e)
      (cons (Forest.act D.mul q d) (cons (Forest.act D.mul q c) f)))) :
    let σ := Forest.pass D.mul D.assoc D.braid q
    ((Move.exchange f (σ d e)).lift).pull ((Move.exchange (cons _ f) (σ c e)).pull
        (((Move.exchange f (σ c d)).lift).pull x)) =
      (Move.exchange (cons _ f) (σ c d)).pull (((Move.exchange f (σ c e)).lift).pull
        ((Move.exchange (cons _ f) (σ d e)).pull x)) :=
  Move.pull_exchange_three f
    ((Forest.pass_succ_succ D.mul D.braid D.assoc q c d) ▸ hY q c d e) x

/-- For ribbon data with natural transpositions a letter passes a merged pair as it passes the two
letters. -/
theorem pull_merge_exchange (hR : D.IsRibbon)
    (ht : ∀ k, (Forest.ColourMap.transpose (m := D.mul) k).IsNatural D.assoc D.leftUnit)
    {c d : Fin q} (h : c ≠ d) {Y : N.carrier} (f : Y ⟶ Forest.slots D.obj q)
    (x : Aut (cons (Forest.act D.mul q c) (cons (Forest.act D.mul q d) f))) :
    let σ := Forest.pass D.mul D.assoc D.braid q
    ((Move.exchange f (σ d c)).lift).pull
        ((Move.merge (cons _ f) (Forest.merge D.mul D.assoc q c)).pull x) =
      (Move.exchange (cons _ f) (σ c d)).pull
        (((Move.merge f (Forest.merge D.mul D.assoc q c)).lift).pull
          ((Move.exchange f (σ d c)).pull x)) := by
  intro σ
  rw [← Move.pull_merge_pass _ _ (isCompatible_pass_merge_of_ribbon hR ht d c) f x]
  exact ((Move.pull_comp _ _ _).symm.trans ((DFunLike.congr_fun
    (agrees_exchange_pass (Ne.symm h) _).pull_eq _).trans (Move.pull_refl _ _))).symm

variable (hR : D.IsRibbon)
  (h' : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
include hR h'

/-- **The laws of merges and exchanges of all colours** hold for ribbon data with both hexagons. -/
theorem hasPlanarColourLaws (q : ℕ) : HasPlanarColourLaws D q := by
  have ht := fun k => Forest.ColourMap.isNatural_transpose (m := D.mul) (α := D.assoc)
    (l := D.leftUnit) k
  have hY := isPassSlide_of_transpose D hR
    (headHexagon_reverseBraid D (rigidityLaw_of_isRibbon hR) h' 0) ht
  exact
    { self := hasSegmentLaws hR h' ht
      exchange_natural := fun _ _ _ _ _ ν x => Move.pull_exchange_natural _ ν x
      exchange_exchange := fun h _ f => agrees_exchange_pass h f
      braid := fun {c d e} _ _ f x => pull_exchange_braid hY c d e f x
      merge_exchange := fun h _ f x => pull_merge_exchange hR ht h f x }

/-- **The laws of layers** hold for ribbon data with both hexagons: scans keep the twists of
segments. -/
theorem hasLayerLaws : HasLayerLaws.{w, v, u₁, u} D := by
  have hP := fun k => headPentagon_slots D (rigidityLaw_of_isRibbon hR)
    (pentagonLaw_of_isRibbon hR) k
  have hT := fun k => headTriangle_slots D (rigidityLaw_of_isRibbon hR)
    (triangleLaw_of_isRibbon hR) k
  have ht := fun k => Forest.ColourMap.isNatural_transpose (m := D.mul) (α := D.assoc)
    (l := D.leftUnit) k
  have hj := isNatural_join_of_transpose D hR
    (headHexagon_reverseBraid D (rigidityLaw_of_isRibbon hR) h' 0) ht
  have hb := Forest.braidUnit_of_headHexagon hP hT ht
    fun k => headHexagon_slots D (rigidityLaw_of_isRibbon hR) D.braid
      (hexagonLaw_of_isRibbon hR) k
  exact
    { colours := hasPlanarColourLaws hR h'
      units := fun q => hasUnitLaws (twistUnit_of_isRibbon hR) hP hT ht hj hb q
      flip := fun q c d L cs =>
        isStable_exchange_flip (balanceLaw_of_isRibbon hR) (hasPlanarColourLaws hR h' q) c d L cs
      add := fun q => hasMapLaws_of_isNatural (Iso.refl (Forest.addAll D.unit (q + 1)))
        (Forest.ColourMap.isNatural_add D.unit D.assoc D.leftUnit q) }

end BordismPresentation.Push
