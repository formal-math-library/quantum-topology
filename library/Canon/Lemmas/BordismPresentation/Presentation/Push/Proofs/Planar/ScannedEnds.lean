/-
Scans carry the automorphisms given behind the ends.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Bridge
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.CapEnds

/-!
# Scans and ends

A layer with the cell of its scan is the move of its effect, so it carries the value of a state as
that move does in front of the pairs.  For each effect this is what the move does behind the ends:
a cap of a new colour passes the pairs of older ones, and a new pair is the newest of the pairs.

## Main results

* `Push.Effect.endsHom_endsScan`: an effect carries what is given behind the ends.
* `Push.hasEndsLaws`: twists and scans commute with the ends.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest Layer)

noncomputable section

namespace BordismPresentation.Push

open MappingClass

section Tails

variable {B : Type u₁} [Bicategory.{w, v} B] {X X' Y Y' Y₂ U : B} {O : Y ⟶ X} {O' : Y' ⟶ X'}
  {H : X' ⟶ X} {R : X ⟶ X} {R' : X' ⟶ X'} {E : X ⟶ U} {E' : X' ⟶ U}

/-- A move onto a 1-cell followed by one which has tails of its own, in front of a tail. -/
def Move.withTail (κ : Move O (O' ≫ H)) (d : H ≫ R ≫ E ≅ R' ≫ E') :
    Move (O ≫ R ≫ E) (O' ≫ R' ≫ E') where
  map := κ.map
  iso := (α_ _ _ _).symm ≪≫ whiskerRightIso κ.iso _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ d

/-- Moves which agree do so in front of a tail. -/
theorem Move.Agrees.withTail {κ κ' : Move O (O' ≫ H)} (h : Move.Agrees κ κ')
    (d : H ≫ R ≫ E ≅ R' ≫ E') : Move.Agrees (κ.withTail d) (κ'.withTail d) := by
  obtain ⟨(θ : κ.map ≅ κ'.map), hθ⟩ := h
  refine ⟨θ, Iso.ext ?_⟩
  simp only [Move.withTail, hθ, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  bicategory

/-- A move of letters in front of a tail. -/
theorem Move.pull_withTail_keep {O₁ : Y' ⟶ X} (ν : Move O O₁) (z : Aut (O ≫ R)) :
    ((Move.mk ν.map (ν.iso ≪≫ (ρ_ O₁).symm)).withTail (λ_ (R ≫ E))).pull
        (carryHom (α_ O R E) (afterHom _ E z)) =
      carryHom (α_ O₁ R E) (afterHom _ E ((ν.after R).pull z)) := by
  refine Iso.ext ?_
  show _ = (α_ O₁ R E).inv ≫ ((ν.after R).pull z).hom ▷ E ≫ (α_ O₁ R E).hom
  simp only [Move.pull_hom, Move.withTail, Move.after, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  show _ ≫ ν.map ◁ ((α_ O R E).inv ≫ z.hom ▷ E ≫ (α_ O R E).hom) ≫ _ = _
  generalize z.hom = zh
  bicategory

/-- A new pair is the newest of a tail. -/
theorem Move.pull_withTail_pair {O₂ : Y₂ ⟶ X} {P : X ⟶ X} {O₁ : Y' ⟶ X} (ν : Move O O₂)
    (δ : Move O₂ (O₁ ≫ P)) (z : Aut (O ≫ R)) :
    ((ν.comp δ).withTail (α_ P R E).symm).pull (carryHom (α_ O R E) (afterHom _ E z)) =
      carryHom (α_ O₁ (P ≫ R) E) (afterHom _ E ((δ.andAfter R).pull ((ν.after R).pull z))) := by
  refine Iso.ext ?_
  show _ = (α_ O₁ (P ≫ R) E).inv ≫ ((δ.andAfter R).pull ((ν.after R).pull z)).hom ▷ E ≫
    (α_ O₁ (P ≫ R) E).hom
  simp only [Move.pull_hom, Move.withTail, Move.after, Move.andAfter, Move.comp, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  show _ ≫ (δ.map ≫ ν.map) ◁ ((α_ O R E).inv ≫ z.hom ▷ E ≫ (α_ O R E).hom) ≫ _ = _
  generalize z.hom = zh
  bicategory

/-- What a passed cap carries, in front of a tail. -/
theorem Move.pull_withTail_cap (κ : Move O (O' ≫ H)) (n : H ≫ R ≅ R' ≫ H) (z : Aut (O ≫ R))
    (z' : Aut (O' ≫ R')) (h : afterHom _ H z' = (capTail κ n).pull z) :
    (κ.withTail ((α_ H R E).symm ≪≫ whiskerRightIso n E ≪≫ α_ R' H E)).pull
        (carryHom (α_ O R E) (afterHom _ E z)) =
      carryHom (α_ O' R' (H ≫ E)) (afterHom _ (H ≫ E) z') := by
  refine Iso.ext ?_
  have h' : z'.hom ▷ H = (capTail κ n).iso.inv ≫ κ.map ◁ z.hom ≫ (capTail κ n).iso.hom :=
    congrArg Iso.hom h
  show _ = (α_ O' R' (H ≫ E)).inv ≫ z'.hom ▷ (H ≫ E) ≫ (α_ O' R' (H ≫ E)).hom
  simp only [Move.pull_hom, Move.withTail, capTail, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv] at h' ⊢
  show _ ≫ κ.map ◁ ((α_ O R E).inv ≫ z.hom ▷ E ≫ (α_ O R E).hom) ≫ _ = _
  generalize z.hom = zh at h' ⊢
  generalize z'.hom = zh' at h' ⊢
  calc
    _ = 𝟙 _ ⊗≫ (zh' ▷ H) ▷ E ⊗≫ 𝟙 _ := by rw [h']; bicategory
    _ = _ := by bicategory

/-- A move of letters after a cap passes what passes the cap. -/
theorem agrees_capTail_after {O₂ : Y₂ ⟶ X'} (κ : Move O (O₂ ≫ H)) (ν : Move O₂ O')
    (n : H ≫ R ≅ R' ≫ H) :
    Move.Agrees ((capTail κ n).comp ((ν.after R').after H))
      (capTail (κ.comp (ν.after H)) n) := by
  refine ⟨Iso.refl _, Iso.ext ?_⟩
  simp only [Move.comp, Move.after, capTail, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ ν.map ◁ κ.iso.hom ▷ R ⊗≫
        ((ν.map ≫ O₂) ◁ n.hom ≫ ν.iso.hom ▷ (R' ≫ H)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end Tails

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q : ℕ}

/-- **An effect carries the automorphisms given behind the ends** as its move does, with what it
puts in. -/
theorem Effect.endsHom_endsScan : ∀ {p : ℕ} (e : Effect q p) (ps : List (Fin q × Fin q))
    {L L' : List PUnit.{u + 1}} (c : NestColouring q L') (cs : NestColouring p L)
    (ν : Move (Forest.openForest D.mul D.unit p (e.startColouring c))
      (Forest.openForest D.mul D.unit p (endsColouring (e.pairs []) cs)))
    (x : Aut (Forest.openForest D.mul D.unit q (endsColouring ps c))),
    endsHom D (e.pairs ps) cs (e.endsScan D ps c cs ν x) =
      ((e.scannedMove D c cs ν).withTail (e.dropIso D ps)).pull (endsHom D ps c x)
  | _, .keep, ps, L, L', c, cs, ν, x => by
    have h := Move.pull_withTail_keep (E := Forest.dropAll D.counit q) (R := pairsRun D ps) ν
      ((endsMove D ps c).pull x)
    rw [← endsMove_endsLift ps ν x] at h
    exact h.symm
  | _, .pair a b, ps, L, L', c, cs, ν, x => by
    have h := Move.pull_withTail_pair (E := Forest.dropAll D.counit q) (R := pairsRun D ps) ν
      ⟨Canon.SymmetricMonoidalBicategoryData.coevHead (D.unit ≫ D.comul)
        (nest (letterValue D) L),
        Forest.pairCell (i := D.unit) (m := D.mul) (D.unit ≫ D.comul) a b cs⟩
      ((endsMove D ps c).pull x)
    refine Eq.trans ?_ h.symm
    exact congrArg (fun z => carryHom (α_ _ _ _) (afterHom _ (Forest.dropAll D.counit q) z))
      ((Move.pull_comp _ _ _).trans (congrArg _
        (endsMove_endsLift ps (L := PUnit.unit :: PUnit.unit :: L) (cs := (a, b, cs)) ν x)))
  | _, .colour, ps, L, L', c, cs, ν, x => by
    have hw := afterHom_endsInsert_endsMapped ps c x
    have hz := (congrArg (afterHom _ (Forest.capHead D.counit (Forest.slots D.obj q)))
      (endsMove_endsLift (D := D)
        (ColourMap.mapPairs (Forest.ColourMap.add D.mul D.unit q) ps) ν _)).trans
        ((Move.pull_after _ _ _).symm.trans ((congrArg _ hw).trans
          ((Move.pull_comp _ _ _).symm.trans
            (DFunLike.congr_fun (agrees_capTail_after _ ν (capPairs D ps)).pull_eq _))))
    exact (Move.pull_withTail_cap (E := Forest.dropAll D.counit q) _ _ _ _ hz).symm

/-- **Twists and scans commute with the ends.** -/
theorem hasEndsLaws (D : ModularObjectData N) : HasEndsLaws.{w, v, u₁, u} D where
  twist c cs ps := endsHom_twist c cs ps
  scan f t x :=
    (congrArg Iso.hom ((scanAct f t.colouring).effect.endsHom_endsScan t.pairs t.colouring _ _
      x)).trans (congrArg Iso.hom (DFunLike.congr_fun
        (((agrees_scanActCell f t.colouring).withTail _).pull_eq) _)).symm

end BordismPresentation.Push
