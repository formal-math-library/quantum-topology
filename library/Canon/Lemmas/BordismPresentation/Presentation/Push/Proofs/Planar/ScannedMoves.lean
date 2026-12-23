/-
The scan of a layer as the move of its effect.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.OpenPlanar
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PairExchange
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.ActMap
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.CapLetter
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.CarriedMoves
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.LayerMoves

/-!
# The scan of a layer is the move of its effect

A layer with the cell of its scan is the move of the layer after what its effect puts in at the
head: the cap of a new colour before it, or the pair of new ends after it.  This goes past further
letters by the passages of letters past caps and pairs.

## Main definitions

* `Push.Effect.scannedMove`: the move of an effect with what it puts in.

## Main results

* `Push.agrees_scanActCell`: a layer with its cell is that move.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest coevHead tensorHom tensorIso Layer)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Bases

variable {B : Type*} [Bicategory B] {Y Y' X Z : B} {f : Y ⟶ X} {g g' : Y' ⟶ Y}

/-- An isomorphism after an identical 1-cell. -/
theorem iso_refl_whisker {h : Y' ⟶ X} (j : g ≫ f ≅ h) :
    j = whiskerRightIso (Iso.refl g) f ≪≫ j :=
  Iso.ext (by simp)

/-- A cell after an identity before it. -/
theorem iso_whisker_front (η : g' ≅ g) {h : Y' ⟶ Z} {t : Z ⟶ X} (j : g ≫ f ≅ h ≫ t) :
    whiskerRightIso η f ≪≫ j = whiskerRightIso (η ≪≫ (λ_ g).symm) f ≪≫
      (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 Y') j ≪≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (λ_ h) t)) :=
  Iso.ext (by simp)

/-- A cell after an identity behind it. -/
theorem iso_whisker_back (η : g' ≅ g) {h : Y' ⟶ X} (j : g ≫ f ≅ h) :
    whiskerRightIso η f ≪≫ j = whiskerRightIso (η ≪≫ (ρ_ g).symm) f ≪≫
      (α_ _ _ _ ≪≫ whiskerLeftIso g (λ_ f) ≪≫ j) :=
  Iso.ext (by simp)

end Bases

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q : ℕ}

variable (D) in
/-- The move of an effect with what the effect puts in at the head. -/
def Effect.scannedMove : {p : ℕ} → (e : Effect q p) → {L L' : List PUnit.{u + 1}} →
    (c : NestColouring q L') → (cs : NestColouring p L) →
    Move (Forest.openForest D.mul D.unit p (e.startColouring c))
      (Forest.openForest D.mul D.unit p (endsColouring (e.pairs []) cs)) →
    Move (Forest.openForest D.mul D.unit q c) (Forest.openForest D.mul D.unit p cs ≫ e.hom D)
  | _, .keep, _, _, _, _, ν => ⟨ν.map, ν.iso ≪≫ (ρ_ _).symm⟩
  | _, .colour, _, L', c, _, ν =>
    (Move.mk (Forest.capHead D.counit (nest (letterValue D) L'))
      (Forest.capCell D.counit D.rightUnit c)).comp
        (ν.after (Forest.capHead D.counit (Forest.slots D.obj q)))
  | _, .pair a b, L, _, _, cs, ν =>
    ν.comp ⟨coevHead (D.unit ≫ D.comul) (nest (letterValue D) L),
      Forest.pairCell (D.unit ≫ D.comul) a b cs⟩

/-- The lift past a carried letter is the cell past the letter. -/
theorem liftAlong_eq {p : ℕ} {L L' : List PUnit.{u + 1}} (x : Fin q) {x' : Fin p}
    {c : NestColouring q L'} {cs : NestColouring p L}
    {H : Forest.slots D.obj p ⟶ Forest.slots D.obj q}
    (e : Forest.Carries (Forest.act D.mul p x') (Forest.act D.mul q x) H)
    (κ : Move (Forest.openForest D.mul D.unit q c) (Forest.openForest D.mul D.unit p cs ≫ H)) :
    κ.liftAlong e = ⟨tensorHom (𝟙 D.obj) κ.map,
      Forest.liftCellMap (L := L) (L' := L') (cs := c) (cs' := cs) x e κ.iso⟩ :=
  congrArg (Move.mk _) (Iso.ext (by
    simp [Move.lift, carriesPast, Forest.liftCellMap]))

/-- A letter goes past a pair by the flips of its passages. -/
theorem agrees_pairPast_flip {x a b : Fin q} {L : List PUnit.{u + 1}} (cs : NestColouring q L) :
    Move.Agrees
      ((Move.mk (coevHead (D.unit ≫ D.comul) (nest (letterValue D) L))
          (Forest.pairCell (i := D.unit) (m := D.mul) (D.unit ≫ D.comul) a b cs)).liftAlong
        (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) a b x))
      (((Move.exchange (f := cons (Forest.act D.mul q b)
            (Forest.openForest D.mul D.unit q cs))
          (Forest.pass D.mul D.assoc D.braid q x a).flip).comp
        (Move.exchange (Forest.openForest D.mul D.unit q cs)
          (Forest.pass D.mul D.assoc D.braid q x b).flip).lift).comp
        ⟨coevHead (D.unit ≫ D.comul) (nest (letterValue D) (PUnit.unit :: L)),
          Forest.pairCell (i := D.unit) (L := PUnit.unit :: L) (D.unit ≫ D.comul) a b
            (x, cs)⟩) := by
  have hP := agrees_pairPast (i := D.unit) (D.unit ≫ D.comul) cs
    (Forest.pass D.mul D.assoc D.braid q x a) (Forest.pass D.mul D.assoc D.braid q x b)
  let σa := Forest.pass D.mul D.assoc D.braid q x a
  let σb := Forest.pass D.mul D.assoc D.braid q x b
  have ha := Move.agrees_exchange_flip
    (f := cons (Forest.act D.mul q b) (Forest.openForest D.mul D.unit q cs)) σa.flip
  have hb := Move.agrees_exchange_flip (f := Forest.openForest D.mul D.unit q cs) σb.flip
  rw [Forest.Carries.flip_flip] at ha hb
  have hb' := ((Move.agrees_lift_comp (p := Forest.act D.mul q a) _ _).symm.trans
    hb.lift).trans (Move.agrees_lift_refl _)
  have hYX := (Move.agrees_assoc (Move.exchange _ σa.flip)
      ((Move.exchange (Forest.openForest D.mul D.unit q cs) σb.flip).lift
        (p := Forest.act D.mul q a))
      (((Move.exchange (Forest.openForest D.mul D.unit q cs) σb).lift
        (p := Forest.act D.mul q a)).comp (Move.exchange _ σa))).trans
    ((Move.Agrees.comp_left _
      ((Move.agrees_assoc _ _ _).symm.trans
        ((hb'.comp_right _).trans (Move.agrees_refl_comp _)))).trans ha)
  rw [liftAlong_eq x]
  exact (Move.agrees_refl_comp _).symm.trans
    ((hYX.symm.comp_right _).trans ((Move.agrees_assoc _ _ _).trans
      (Move.Agrees.comp_left _ hP)))

/-- A further letter carries the move of an effect to the move behind it. -/
theorem Effect.agrees_scannedMove_behind : ∀ {p : ℕ} (e : Effect q p) (x : Fin q)
    {L L' : List PUnit.{u + 1}} (c : NestColouring q L') (cs : NestColouring p L)
    (ν : Move (Forest.openForest D.mul D.unit p (e.startColouring c))
      (Forest.openForest D.mul D.unit p (endsColouring (e.pairs []) cs))),
    Move.Agrees ((e.scannedMove D c cs ν).liftAlong (e.carries D x))
      (e.scannedMove D (L := PUnit.unit :: L) (L' := PUnit.unit :: L') (x, c) (e.shift x, cs)
        (e.behindMove D x c cs ν))
  | _, .keep, x, L, L', c, cs, ν => by
    rw [liftAlong_eq x]
    exact ⟨Iso.refl _, (liftCellMap_keep (L := L) (L' := L') (c := c) (col := cs) x ν.iso).trans
      (iso_refl_whisker ((ν.lift (p := Forest.act D.mul q x)).iso ≪≫ (ρ_ _).symm))⟩
  | _, .colour, x, L, L', c, cs, ν => by
    have hc := agrees_capPast (m := D.mul) (i := D.unit) D.counit D.rightUnit x c
    rw [← Forest.pass_succ_zero (α := D.assoc) (β := D.braid) (m := D.mul) x] at hc
    have e := liftAlong_eq (L := PUnit.unit :: L') (L' := L') (c := c) (x' := x.succ)
      (cs := ((0 : Fin (q + 1)), c.map Fin.succ)) x
      (Forest.capCarries D.counit (Forest.act D.mul q x))
      ⟨Forest.capHead D.counit (nest (letterValue D) L'), Forest.capCell D.counit D.rightUnit c⟩
    refine (Move.agrees_liftAlong_after _ _ _).trans ?_
    exact (((Move.Agrees.of_eq e).trans hc).comp_right _).trans ((Move.agrees_assoc _ _ _).trans
      (Move.Agrees.comp_left _ (Move.agrees_after_comp _ _ _).symm))
  | _, .pair a b, x, L, L', c, cs, ν =>
    (Move.agrees_liftAlong_comp _ _ _).trans
      ((Move.Agrees.comp_left _ (agrees_pairPast_flip cs)).trans (Move.agrees_assoc _ _ _).symm)

/-- **A layer with the cell of its scan is the move of its effect with what that puts in.** -/
theorem agrees_scanActCell : ∀ {L L' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L')
    (c : NestColouring q L'),
    Move.Agrees ⟨f.eval (letterValue D) (fun g => layerValue D g), scanActCell D f c⟩
      ((scanAct f c).effect.scannedMove D c (scanAct f c).colouring (scanMove D f c))
  | _, _, .swap _ _ _, c => ⟨Iso.refl _, iso_refl_whisker (scanActCell D (.swap _ _ _) c)⟩
  | _, _, .of (.pants L), c => ⟨pantsLayerIso D L, rfl⟩
  | _, _, .of (.cup L), c => ⟨cupLayerIso D L, rfl⟩
  | _, _, .of (.cap L), c => ⟨capLayerIso D L ≪≫ (λ_ _).symm,
      iso_whisker_front (capLayerIso D L) (Forest.capCell D.counit D.rightUnit c)⟩
  | _, _, .of (.pair L), c => ⟨pairLayerIso D L ≪≫ (ρ_ _).symm,
      iso_whisker_back (pairLayerIso D L)
        (Forest.pairCell (D.unit ≫ D.comul) c.1 c.2.1 c.2.2)⟩
  | _, _, .cons _ f, c => by
    have h := agrees_scanActCell f c.2
    refine Move.Agrees.trans ?_
      ((h.liftAlong ((scanAct f c.2).effect.carries D c.1)).trans
        ((scanAct f c.2).effect.agrees_scannedMove_behind c.1 c.2 _ _))
    rw [liftAlong_eq c.1]
    exact Move.Agrees.rfl

end BordismPresentation.Push
