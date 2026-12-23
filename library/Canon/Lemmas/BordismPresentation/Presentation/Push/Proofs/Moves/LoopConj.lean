/-
A loop at the cup scans to the move which inserts a pair of one colour.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Steps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.LoopHeads
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Tracked
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.CircleScalarNat
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LiftPaths

/-!
# Loops at the cup on states

At a state without effects the loop opened at a cup, conjugated by the scans of the cup and of
the pair followed by pants, is the move which inserts a pair of one colour among the pairs; the
loop closed deletes it.  Both are steps.

## Main results

* `Push.conjugateCell_loopHead`, `Push.conjugateCell_loopCloseHead`.
* `Push.mem_loopInsert`, `Push.mem_loopDelete`: classes with the pushes and pulls of loops contain
  them; so do the steps, `Push.step_loopInsert`, `Push.step_loopDelete`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData
open Canon.SymmetricMonoidalComputad (Word)

noncomputable section

namespace BordismPresentation.Push.Forest

section

variable {M : Type u₁} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}

open HomFunctor in
/-- The exchange past a first factor is natural in that factor. -/
theorem elbowExchange_natural {p q c c' : M} {x y : p ⟶ q} (η : x ⟶ y) (h : c ⟶ c') :
    tensorHom (𝟙 p) h ◁ tensorHom₂ η (𝟙 (𝟙 c')) ≫ (elbowExchangeSquare y h).hom =
      (elbowExchangeSquare x h).hom ≫ tensorHom₂ η (𝟙 (𝟙 c)) ▷ tensorHom (𝟙 q) h := by
  change _ ≫ (tensorComp _ _ _ _).hom ≫ tensorHom₂ _ _ ≫ (tensorComp _ _ _ _).inv =
    ((tensorComp _ _ _ _).hom ≫ tensorHom₂ _ _ ≫ (tensorComp _ _ _ _).inv) ≫ _
  have e₁ := tensorComp_natural (𝟙 (𝟙 p)) (𝟙 h) η (𝟙 (𝟙 c'))
  have e₂ := tensorComp_natural η (𝟙 (𝟙 c)) (𝟙 (𝟙 q)) (𝟙 h)
  simp only [HomFunctor.tensorHom₂_id, id_whiskerRight, whiskerLeft_id, Category.id_comp,
    Category.comp_id] at e₁ e₂
  rw [reassoc_of% e₁, Category.assoc, Category.assoc]
  refine congrArg ((tensorComp _ _ _ _).hom ≫ ·) ?_
  rw [← cancel_mono (tensorComp y (𝟙 c) (𝟙 q) h).hom]
  simp only [Category.assoc, e₂, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]
  rw [← tensorHom₂_comp, ← tensorHom₂_comp]
  congr 1 <;> simp

/-- The cup at the head is natural in its 1-cell. -/
theorem cupHeadNat_cell {i j : unit ⟶ a} (θ : i ⟶ j) {X Y : M} (F : X ⟶ Y) :
    BicatSquare.IsNatural (Iso.symm (cupHeadNat i F) :
        BicatSquare F (tensorHom (𝟙 a) F) (cupHead i X) (cupHead i Y))
      (Iso.symm (cupHeadNat j F) :
        BicatSquare F (tensorHom (𝟙 a) F) (cupHead j X) (cupHead j Y))
      ((leftUnitor X).inv ◁ tensorHom₂ θ (𝟙 (𝟙 X)))
      ((leftUnitor Y).inv ◁ tensorHom₂ θ (𝟙 (𝟙 Y))) := by
  have e : tensorHom (𝟙 unit) F ◁ tensorHom₂ θ (𝟙 (𝟙 Y)) ≫ (elbowExchangeSquare j F).hom =
      (elbowExchangeSquare i F).hom ≫ tensorHom₂ θ (𝟙 (𝟙 X)) ▷ tensorHom (𝟙 a) F :=
    elbowExchange_natural θ F
  simp only [BicatSquare.IsNatural, cupHeadNat, BicatSquare.paste]
  generalize (leftUnitorNat F).mate = A
  generalize tensorHom₂ θ (𝟙 (𝟙 X)) = p at e ⊢
  generalize tensorHom₂ θ (𝟙 (𝟙 Y)) = p' at e ⊢
  generalize elbowExchangeSquare i F = E at e ⊢
  generalize elbowExchangeSquare j F = E' at e ⊢
  simp only [Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv]
  have e' : p ▷ tensorHom (𝟙 a) F ≫ E'.inv = E.inv ≫ tensorHom (𝟙 unit) F ◁ p' := by
    rw [Iso.comp_inv_eq, Category.assoc, e, Iso.inv_hom_id_assoc]
  calc _ = 𝟙 _ ⊗≫ (leftUnitor X).inv ◁ (p ▷ tensorHom (𝟙 a) F ≫ E'.inv) ⊗≫
        A.inv ▷ tensorHom j (𝟙 Y) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (leftUnitor X).inv ◁ E.inv ⊗≫
        (((leftUnitor X).inv ≫ tensorHom (𝟙 unit) F) ◁ p' ≫ A.inv ▷ tensorHom j (𝟙 Y)) ⊗≫ 𝟙 _ := by
      rw [e']; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The pair followed by pants commutes with what follows it as the cup of their composite. -/
theorem coevPants_natural (m : tensorObj a a ⟶ a) (k : unit ⟶ tensorObj a a) {X Y : M}
    (F : X ⟶ Y) :
    BicatSquare.IsCompatible (u := coevHead k X ≫ pantsHead m X) (v := coevHead k Y ≫ pantsHead m Y)
      (BicatSquare.paste (coevHeadNat k F) (pantsHeadNat m F)) (cupHeadNat (k ≫ m) F)
      (coevPants m k X) (coevPants m k Y) := by
  have hs : BicatSquare.paste
        (λ_ k ≪≫ (ρ_ k).symm ≪≫ whiskerLeftIso k (tensorId a a).symm :
          BicatSquare k k (𝟙 unit) (tensorHom (𝟙 a) (𝟙 a)))
        (whiskerRightIso (tensorId a a) m ≪≫ λ_ m ≪≫ (ρ_ m).symm : BicatSquare m m _ (𝟙 a)) =
      BicatSquare.idSides (k ≫ m) := by
    ext
    dsimp [BicatSquare.paste, BicatSquare.idSides, whiskerLeftIso, whiskerRightIso]
    simp
  have hc : BicatSquare.IsCompatible _
      (BicatSquare.tensor (BicatSquare.idSides (k ≫ m)) (BicatSquare.id F))
      (compTensorRight k m X) (compTensorRight k m Y) :=
    (congrArg (fun s => BicatSquare.tensor s (BicatSquare.id F)) hs).subst
      (motive := fun t => BicatSquare.IsCompatible _ t (compTensorRight k m X)
        (compTensorRight k m Y))
      (isCompatible_compTensorRight _ _ F)
  dsimp only [coevPants, coevHeadNat, pantsHeadNat, cupHeadNat]
  repeat' with_reducible first
    | exact hc
    | apply BicatSquare.IsCompatible.pasteLeft
    | apply BicatSquare.IsCompatible.pasteRight
    | apply BicatSquare.IsCompatible.trans
    | exact (isCompatible_associator_unit _ _ _).symm
    | exact BicatSquare.isCompatible_id_paste _
    | exact BicatSquare.isCompatible_paste_assoc _ _ _
    | exact (BicatSquare.isCompatible_paste_assoc _ _ _).symm

/-- A colour carried by the identity, behind a further letter. -/
theorem carryId_step {X Y : M} {O O' : X ⟶ Y} (p : tensorObj a Y ⟶ Y) (W : O ≫ 𝟙 Y ≅ O')
    (g : O' ⟶ O)
    (e : W.hom ≫ g = (ρ_ O).hom) :
    (α_ (tensorHom (𝟙 a) O) p (𝟙 Y) ≪≫ whiskerLeftIso _ (Carries.id p).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (compTensorLeft a O (𝟙 Y) ≪≫ tensorIso (Iso.refl _) W) p).hom ≫
        tensorHom₂ (𝟙 (𝟙 a)) g ▷ p = (ρ_ _).hom := by
  have hC := compTensorLeft_comp_id a O
  simp only [Carries.id]
  generalize compTensorLeft a O (𝟙 Y) = C at hC ⊢
  generalize tensorId a Y = T at hC ⊢
  have hr : tensorHom₂ (𝟙 (𝟙 a)) W.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) g =
      tensorHom₂ (𝟙 (𝟙 a)) (ρ_ O).hom := by
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id, e]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    Category.assoc]
  erw [← comp_whiskerRight, Category.assoc, hr]
  generalize tensorHom₂ (𝟙 (𝟙 a)) (ρ_ O).hom = r at hC ⊢
  dsimp [BicatSquare.changeSides, BicatSquare.idSides, whiskerLeftIso, whiskerRightIso]
  calc _ = 𝟙 _ ⊗≫ (tensorHom (𝟙 a) O ◁ T.inv ≫ C.hom ≫ r) ▷ p ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [hC]; bicategory

/-- A colouring mapped by the identity is itself. -/
theorem colouring_map_id {q : ℕ} :
    ∀ {L : List PUnit.{u + 1}} (cs : NestColouring q L), cs.map _root_.id = cs
  | [], _ => rfl
  | _ :: _, (c, cs) => congrArg (Prod.mk c) (colouring_map_id cs)

/-- The identity of the colours gives the right unitor on open forests. -/
theorem mapCell_id (m : tensorObj a a ⟶ a) (i : unit ⟶ a) {q : ℕ} :
    ∀ {L : List PUnit.{u + 1}} (cs : NestColouring q L),
    (mapCell (ColourMap.id (m := m) q) (ρ_ (addAll i q)) cs).hom ≫
        eqToHom (congrArg (openForest m i q) (colouring_map_id cs)) = (ρ_ _).hom
  | [], _ => by simp [mapCell]
  | _ :: L, (c, cs) => by
    have ih := mapCell_id m i cs
    have cast : ∀ {cs' : NestColouring q L} (h : cs' = cs),
        eqToHom (congrArg (fun z => openForest m i q (L := PUnit.unit :: L) (c, z)) h) =
          tensorHom₂ (𝟙 (𝟙 a)) (eqToHom (congrArg (openForest m i q) h)) ▷ act m q c := by
      rintro _ rfl
      simp [HomFunctor.tensorHom₂_id]
    erw [cast (colouring_map_id cs)]
    exact carryId_step _ _ _ ih

end

end BordismPresentation.Push.Forest

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q : ℕ} {L : List PUnit.{u + 1}}

/-- A class which contains the pushes of loops contains the insertion of a loop between pairs. -/
theorem mem_loopInsert {S : StepClass.{w, v, u₁, u} D} (c : Fin q) (cs : NestColouring q L)
    (ps : List (Fin q × Fin q)) (hS : S ⟨q, cs, ps⟩
      ⟨q, cs.map (TailMove.loop D c ps).map.toFun, (c, c) :: ps⟩ ((TailMove.loop D c ps).push cs)) :
    S ⟨q, cs, ps⟩ ⟨q, cs, (c, c) :: ps⟩
      (Forest.openForest D.mul D.unit q cs ◁ ((TailMove.loop D c ps).hom ≫ (λ_ _).hom)) := by
  have cast : ∀ {cs' : NestColouring q L} (h : cs' = cs)
      {z : (⟨q, cs, ps⟩ : State L).value D ⟶ (⟨q, cs', (c, c) :: ps⟩ : State L).value D},
      S ⟨q, cs, ps⟩ ⟨q, cs', (c, c) :: ps⟩ z →
      S ⟨q, cs, ps⟩ ⟨q, cs, (c, c) :: ps⟩
        (z ≫ eqToHom (congrArg (Forest.openForest D.mul D.unit q) h) ▷ tail D ((c, c) :: ps)) := by
    rintro _ rfl z hz
    erw [eqToHom_refl, id_whiskerRight, Category.comp_id]
    exact hz
  have key := cast (Forest.colouring_map_id cs) hS
  refine (congrArg (S (⟨q, cs, ps⟩ : State L) ⟨q, cs, (c, c) :: ps⟩) ?_).mp key
  simp only [TailMove.push]
  generalize (TailMove.loop D c ps).hom = h
  erw [Category.assoc, Category.assoc, ← comp_whiskerRight, Forest.mapCell_id D.mul D.unit cs,
    Bicategory.whiskerLeft_comp]
  erw [triangle_assoc_comp_right]
  rfl

/-- A class which contains the pulls of loops contains the deletion of a loop from the pairs. -/
theorem mem_loopDelete {S : StepClass.{w, v, u₁, u} D} (c : Fin q) (cs : NestColouring q L)
    (ps : List (Fin q × Fin q)) (hS : S ⟨q, cs.map (TailMove.loop D c ps).map.toFun, (c, c) :: ps⟩
      ⟨q, cs, ps⟩ ((TailMove.loop D c ps).pull cs)) :
    S ⟨q, cs, (c, c) :: ps⟩ ⟨q, cs, ps⟩
      (Forest.openForest D.mul D.unit q cs ◁ ((λ_ _).inv ≫ (TailMove.loop D c ps).inv)) := by
  have cast : ∀ {cs' : NestColouring q L} (h : cs = cs')
      {z : (⟨q, cs', (c, c) :: ps⟩ : State L).value D ⟶ (⟨q, cs, ps⟩ : State L).value D},
      S ⟨q, cs', (c, c) :: ps⟩ ⟨q, cs, ps⟩ z →
      S ⟨q, cs, (c, c) :: ps⟩ ⟨q, cs, ps⟩
        (eqToHom (congrArg (Forest.openForest D.mul D.unit q) h) ▷ tail D ((c, c) :: ps) ≫ z) := by
    rintro _ rfl z hz
    erw [eqToHom_refl, id_whiskerRight, Category.id_comp]
    exact hz
  have key := cast (Forest.colouring_map_id cs).symm hS
  refine (congrArg (S (⟨q, cs, (c, c) :: ps⟩ : State L) ⟨q, cs, ps⟩) ?_).mp key
  have aux : ∀ {A B C : nest (letterValue D) L ⟶ Forest.slots D.obj q} (M : A ≅ B) (R : A ≅ C)
      (h : B = C), M.hom ≫ eqToHom h = R.hom → eqToHom h.symm ≫ M.inv = R.inv := by
    rintro A B C M R rfl h
    obtain rfl : M = R := Iso.ext (by simpa using h)
    simp
  have e := aux (Forest.mapCell (Forest.ColourMap.id (m := D.mul) q) (ρ_ _) cs) (ρ_ _) _
    (Forest.mapCell_id D.mul D.unit cs)
  simp only [TailMove.pull]
  generalize (TailMove.loop D c ps).inv = h
  erw [← comp_whiskerRight_assoc, e, Bicategory.whiskerLeft_comp]
  erw [← Category.assoc, triangle_assoc_comp_right_inv]
  rfl

/-- A loop of one colour inserted between the pairs is a step. -/
theorem step_loopInsert (c : Fin q) (cs : NestColouring q L) (ps : List (Fin q × Fin q)) :
    Step D ⟨q, cs, ps⟩ ⟨q, cs, (c, c) :: ps⟩
      (Forest.openForest D.mul D.unit q cs ◁ ((TailMove.loop D c ps).hom ≫ (λ_ _).hom)) :=
  mem_loopInsert c cs ps (Step.push cs (IsTailMove.loop c ps))

/-- A loop of one colour deleted from the pairs is a step. -/
theorem step_loopDelete (c : Fin q) (cs : NestColouring q L) (ps : List (Fin q × Fin q)) :
    Step D ⟨q, cs, (c, c) :: ps⟩ ⟨q, cs, ps⟩
      (Forest.openForest D.mul D.unit q cs ◁ ((λ_ _).inv ≫ (TailMove.loop D c ps).inv)) :=
  mem_loopDelete c cs ps (Step.pull cs (IsTailMove.loop c ps))

/-- The scan of a cup into a state without effects. -/
theorem pathCell_cup (c : Fin q) (cs : NestColouring q L) (ps : List (Fin q × Fin q)) :
    pathCell D (.cons (.of (.cup L)) (.nil _)) (⟨q, (c, cs), ps⟩ : State (letter :: L)) =
      α_ _ _ _ ≪≫ whiskerLeftIso _ (λ_ _) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerRightIso (cupLayerIso D L) _ ≪≫
          Forest.unitCell D.leftUnit c cs ≪≫ (ρ_ _).symm) (tail D ps) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (Forest.openForest D.mul D.unit q cs) (λ_ (tail D ps)) :=
  rfl

/-- The scan of a pair and pants into a state: the pair is added. -/
theorem pathCell_pairPants (c : Fin q) (cs : NestColouring q L) (ps : List (Fin q × Fin q)) :
    pathCell D (.cons (.of (.pair L)) (.cons (.of (.pants L)) (.nil _)))
        (⟨q, (c, cs), ps⟩ : State (letter :: L)) =
      α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (λ_ _) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerRightIso (pantsLayerIso D L) _ ≪≫
          Forest.mergeCell D.assoc c cs ≪≫ (ρ_ _).symm) (tail D ps) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso
          (Forest.openForest D.mul D.unit q (L := letter :: letter :: L) (c, c, cs))
          (λ_ (tail D ps))) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerRightIso (pairLayerIso D L) _ ≪≫
          Forest.pairCell (D.unit ≫ D.comul) c c cs) (tail D ps) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (Forest.openForest D.mul D.unit q cs)
          (α_ (Forest.pairAct D.mul (D.unit ≫ D.comul) c c) _ _).symm :=
  rfl

/-- A cell inserted at the head scans to the inserted cell of the slots. -/
theorem conjugate_insert {B : Type u₁} [Bicategory.{w, v} B] {n n₁ n₂ y y₁ y₂ e : B}
    {cuX kmX : n ⟶ n₁} {cuY kmY : y ⟶ y₁} {lp pX : n ⟶ n₂} {lq qX : n₂ ⟶ n₁}
    {pY : y ⟶ y₂} {qY t : y₂ ⟶ y₁} {O : n ⟶ y} {G : n₁ ⟶ y₁} {G₂ : n₂ ⟶ y₂} {G' : n₂ ⟶ y₁}
    {act : y₁ ⟶ y} (T : y ⟶ e)
    (A : cuY ≫ act ≅ 𝟙 y) (Nu : O ≫ cuY ≅ cuX ≫ G) (w : cuX ⟶ kmX) (wY : cuY ⟶ kmY)
    (z : pX ≫ qX ≅ kmX) (zY : pY ≫ qY ≅ kmY) (P : lp ≅ pX) (R : lq ≅ qX)
    (Nkm : O ≫ kmY ≅ kmX ≫ G) (Np : O ≫ pY ≅ pX ≫ G₂) (Nq : G₂ ≫ qY ≅ qX ≫ G)
    (M : t ≫ act ≅ qY ≫ act) (C : G₂ ≫ t ≅ G')
    (hn : w ▷ G ≫ Nkm.inv = Nu.inv ≫ O ◁ wY)
    (hp : O ◁ zY.hom ≫ Nkm.hom =
      ((α_ _ _ _).inv ≫ Np.hom ▷ qY ≫ (α_ _ _ _).hom ≫ pX ◁ Nq.hom ≫ (α_ _ _ _).inv) ≫
        z.hom ▷ G) :
    𝟙 (O ≫ T) ⊗≫ (O ◁ A.inv ⊗≫ Nu.hom ▷ act) ▷ T ⊗≫
        (w ≫ z.inv ⊗≫ P.inv ▷ qX ⊗≫ lp ◁ R.inv) ▷ (G ≫ act ≫ T) ⊗≫
        lp ◁ (R.hom ▷ (G ≫ act) ⊗≫ Nq.inv ▷ act ⊗≫ G₂ ◁ M.inv ⊗≫ C.hom ▷ act) ▷ T ⊗≫
        (P.hom ▷ (G' ≫ act) ⊗≫ pX ◁ C.inv ▷ act ⊗≫ Np.inv ▷ (t ≫ act)) ▷ T ⊗≫
        𝟙 (O ≫ (pY ≫ t ≫ act) ≫ T) =
      O ◁ (𝟙 T ⊗≫ (A.inv ≫ wY ▷ act ≫ zY.inv ▷ act ⊗≫ pY ◁ M.inv) ▷ T ⊗≫
        𝟙 ((pY ≫ t ≫ act) ≫ T)) := by
  have hn' : Nu.hom ≫ w ▷ G = O ◁ wY ≫ Nkm.hom := by
    rw [← Iso.eq_inv_comp, ← Category.assoc, ← Iso.comp_inv_eq]
    exact hn
  have hp' : Nkm.hom ≫ z.inv ▷ G = O ◁ zY.inv ≫
      ((α_ _ _ _).inv ≫ Np.hom ▷ qY ≫ (α_ _ _ _).hom ≫ pX ◁ Nq.hom ≫ (α_ _ _ _).inv) := by
    rw [← cancel_epi (O ◁ zY.hom), ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id,
      Category.id_comp, ← Category.assoc, hp]
    simp
  calc _ = 𝟙 (O ≫ T) ⊗≫ (O ◁ A.inv ⊗≫ (Nu.hom ≫ w ▷ G ≫ z.inv ▷ G) ▷ act) ▷ T ⊗≫
        (P.inv ▷ qX ≫ lp ◁ R.inv) ▷ (G ≫ act ≫ T) ⊗≫
        lp ◁ (R.hom ▷ (G ≫ act) ⊗≫ Nq.inv ▷ act ⊗≫ G₂ ◁ M.inv ⊗≫ C.hom ▷ act) ▷ T ⊗≫
        (P.hom ▷ (G' ≫ act) ⊗≫ pX ◁ C.inv ▷ act ⊗≫ Np.inv ▷ (t ≫ act)) ▷ T ⊗≫
        𝟙 (O ≫ (pY ≫ t ≫ act) ≫ T) := by bicategory
    _ = 𝟙 (O ≫ T) ⊗≫ (O ◁ A.inv ⊗≫ (O ◁ wY ≫ O ◁ zY.inv) ▷ act ⊗≫
          (Np.hom ▷ qY ⊗≫ pX ◁ Nq.hom) ▷ act) ▷ T ⊗≫
        (P.inv ▷ qX) ▷ (G ≫ act ≫ T) ⊗≫
        lp ◁ ((R.inv ≫ R.hom) ▷ (G ≫ act) ⊗≫ Nq.inv ▷ act ⊗≫ G₂ ◁ M.inv ⊗≫ C.hom ▷ act) ▷ T ⊗≫
        (P.hom ▷ (G' ≫ act) ⊗≫ pX ◁ C.inv ▷ act ⊗≫ Np.inv ▷ (t ≫ act)) ▷ T ⊗≫
        𝟙 (O ≫ (pY ≫ t ≫ act) ≫ T) := by
      rw [reassoc_of% hn', hp']; bicategory
    _ = 𝟙 (O ≫ T) ⊗≫ (O ◁ A.inv ⊗≫ (O ◁ wY ≫ O ◁ zY.inv) ▷ act ⊗≫
          (Np.hom ▷ qY ⊗≫ pX ◁ Nq.hom) ▷ act ⊗≫
          (P.inv ▷ ((qX ≫ G) ≫ act) ≫
            lp ◁ (Nq.inv ▷ act ⊗≫ G₂ ◁ M.inv ⊗≫ C.hom ▷ act))) ▷ T ⊗≫
        (P.hom ▷ (G' ≫ act) ⊗≫ pX ◁ C.inv ▷ act ⊗≫ Np.inv ▷ (t ≫ act)) ▷ T ⊗≫
        𝟙 (O ≫ (pY ≫ t ≫ act) ≫ T) := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 (O ≫ T) ⊗≫ (O ◁ A.inv ⊗≫ (O ◁ wY ≫ O ◁ zY.inv) ▷ act ⊗≫
          Np.hom ▷ (qY ≫ act) ⊗≫ pX ◁ (Nq.hom ≫ Nq.inv) ▷ act ⊗≫
          pX ◁ (G₂ ◁ M.inv ⊗≫ C.hom ▷ act) ⊗≫ (P.inv ≫ P.hom) ▷ (G' ≫ act) ⊗≫
          pX ◁ C.inv ▷ act ⊗≫ Np.inv ▷ (t ≫ act)) ▷ T ⊗≫
        𝟙 (O ≫ (pY ≫ t ≫ act) ≫ T) := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 (O ≫ T) ⊗≫ (O ◁ A.inv ⊗≫ (O ◁ wY ≫ O ◁ zY.inv) ▷ act ⊗≫
          Np.hom ▷ (qY ≫ act) ⊗≫ pX ◁ G₂ ◁ M.inv ⊗≫ pX ◁ (C.hom ≫ C.inv) ▷ act ⊗≫
          Np.inv ▷ (t ≫ act)) ▷ T ⊗≫ 𝟙 (O ≫ (pY ≫ t ≫ act) ≫ T) := by
      rw [Iso.hom_inv_id, Iso.inv_hom_id]; bicategory
    _ = 𝟙 (O ≫ T) ⊗≫ (O ◁ A.inv ⊗≫ (O ◁ wY ≫ O ◁ zY.inv) ▷ act ⊗≫
          (Np.hom ▷ (qY ≫ act) ≫ (pX ≫ G₂) ◁ M.inv) ⊗≫
          Np.inv ▷ (t ≫ act)) ▷ T ⊗≫ 𝟙 (O ≫ (pY ≫ t ≫ act) ≫ T) := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 (O ≫ T) ⊗≫ (O ◁ A.inv ⊗≫ (O ◁ wY ≫ O ◁ zY.inv) ▷ act ⊗≫
          (O ≫ pY) ◁ M.inv ⊗≫ (Np.hom ≫ Np.inv) ▷ (t ≫ act)) ▷ T ⊗≫
        𝟙 (O ≫ (pY ≫ t ≫ act) ≫ T) := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- A cell inserted between layers isomorphic to the heads scans to the inserted cell. -/
theorem conjugate_insert_layers {B : Type u₁} [Bicategory.{w, v} B] {n n₁ n₂ y y₁ y₂ e₁ e : B}
    {lc hk cuX kmX : n ⟶ n₁} {cuY kmY : y ⟶ y₁} {lp pX : n ⟶ n₂} {lq qX : n₂ ⟶ n₁}
    {pY : y ⟶ y₂} {qY t : y₂ ⟶ y₁} {O : n ⟶ y} {G : n₁ ⟶ y₁} {G₂ : n₂ ⟶ y₂} {G' : n₂ ⟶ y₁}
    {act : y₁ ⟶ y} (T₁ : y ⟶ e₁) (T₂ : e₁ ⟶ e)
    (UC : lc ≅ cuX) (EK : hk ≅ kmX) (w' : lc ⟶ hk)
    (A : cuY ≫ act ≅ 𝟙 y) (Nu : O ≫ cuY ≅ cuX ≫ G) (w : cuX ⟶ kmX) (wY : cuY ⟶ kmY)
    (z : pX ≫ qX ≅ kmX) (zY : pY ≫ qY ≅ kmY) (P : lp ≅ pX) (R : lq ≅ qX)
    (Nkm : O ≫ kmY ≅ kmX ≫ G) (Np : O ≫ pY ≅ pX ≫ G₂) (Nq : G₂ ≫ qY ≅ qX ≫ G)
    (M : t ≫ act ≅ qY ≫ act) (C : G₂ ≫ t ≅ G')
    (hn : w ▷ G ≫ Nkm.inv = Nu.inv ≫ O ◁ wY)
    (hp : O ◁ zY.hom ≫ Nkm.hom =
      ((α_ _ _ _).inv ≫ Np.hom ▷ qY ≫ (α_ _ _ _).hom ≫ pX ◁ Nq.hom ≫ (α_ _ _ _).inv) ≫
        z.hom ▷ G)
    (hw : w' ≫ EK.hom = UC.hom ≫ w) :
    (α_ lc (𝟙 n₁) ((G ≫ act) ≫ T₁ ≫ T₂) ≪≫ whiskerLeftIso lc (λ_ _) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerRightIso UC (G ≫ act) ≪≫ ((α_ _ _ _).symm ≪≫
          whiskerRightIso Nu.symm act ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso O A ≪≫ ρ_ O) ≪≫
          (ρ_ O).symm) (T₁ ≫ T₂) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso O (λ_ (T₁ ≫ T₂))).inv ≫
      (w' ▷ 𝟙 n₁ ≫ (ρ_ hk ≪≫ EK ≪≫
        ((whiskerLeftIso lp (ρ_ lq) ≪≫ whiskerRightIso P lq ≪≫ whiskerLeftIso pX R) ≪≫
          z).symm).hom) ▷ ((G ≫ act) ≫ T₁ ≫ T₂) ≫
      (α_ lp (lq ≫ 𝟙 n₁) _ ≪≫ whiskerLeftIso lp (α_ _ _ _ ≪≫ whiskerLeftIso lq (λ_ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerRightIso R (G ≫ act) ≪≫
          ((α_ _ _ _).symm ≪≫ whiskerRightIso Nq.symm act ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso G₂ M.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso C act) ≪≫
          (ρ_ (G' ≫ act)).symm) (T₁ ≫ T₂) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (G' ≫ act) (λ_ (T₁ ≫ T₂))) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerRightIso P (G' ≫ act) ≪≫
          whiskerLeftIso pX (whiskerRightIso C.symm act ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso Np.symm (t ≫ act) ≪≫ α_ _ _ _) (T₁ ≫ T₂) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso O (α_ _ T₁ T₂).symm).hom =
      O ◁ (((λ_ (T₁ ≫ T₂)).inv ≫
        (A.inv ≫ wY ▷ act ≫ (whiskerLeftIso pY M ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso zY act).inv) ▷ (T₁ ≫ T₂) ≫ (α_ _ T₁ T₂).inv ≫ (λ_ _).inv) ≫
        (λ_ _).hom) := by
  have hw' : w' = UC.hom ≫ w ≫ EK.inv := by
    rw [← Category.assoc, ← hw, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [hw', Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  calc _ = 𝟙 (O ≫ T₁ ≫ T₂) ⊗≫ (O ◁ A.inv ⊗≫ Nu.hom ▷ act) ▷ (T₁ ≫ T₂) ⊗≫
        ((UC.inv ≫ UC.hom) ≫ w ≫ (EK.inv ≫ EK.hom) ≫ z.inv ⊗≫ (pX ◁ R.inv ≫ P.inv ▷ lq)) ▷
          (G ≫ act ≫ T₁ ≫ T₂) ⊗≫
        lp ◁ (R.hom ▷ (G ≫ act) ⊗≫ Nq.inv ▷ act ⊗≫ G₂ ◁ M.inv ⊗≫ C.hom ▷ act) ▷
          (T₁ ≫ T₂) ⊗≫
        (P.hom ▷ (G' ≫ act) ⊗≫ pX ◁ C.inv ▷ act ⊗≫ Np.inv ▷ (t ≫ act)) ▷ (T₁ ≫ T₂) ⊗≫
        𝟙 (O ≫ (pY ≫ t ≫ act) ≫ T₁ ≫ T₂) ⊗≫ 𝟙 (O ≫ ((pY ≫ t ≫ act) ≫ T₁) ≫ T₂) := by bicategory
    _ = (𝟙 (O ≫ T₁ ≫ T₂) ⊗≫ (O ◁ A.inv ⊗≫ Nu.hom ▷ act) ▷ (T₁ ≫ T₂) ⊗≫
        (w ≫ z.inv ⊗≫ P.inv ▷ qX ⊗≫ lp ◁ R.inv) ▷ (G ≫ act ≫ T₁ ≫ T₂) ⊗≫
        lp ◁ (R.hom ▷ (G ≫ act) ⊗≫ Nq.inv ▷ act ⊗≫ G₂ ◁ M.inv ⊗≫ C.hom ▷ act) ▷
          (T₁ ≫ T₂) ⊗≫
        (P.hom ▷ (G' ≫ act) ⊗≫ pX ◁ C.inv ▷ act ⊗≫ Np.inv ▷ (t ≫ act)) ▷ (T₁ ≫ T₂) ⊗≫
        𝟙 (O ≫ (pY ≫ t ≫ act) ≫ T₁ ≫ T₂)) ⊗≫ 𝟙 (O ≫ ((pY ≫ t ≫ act) ≫ T₁) ≫ T₂) := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id, Category.id_comp, Category.id_comp, whisker_exchange]
      bicategory
    _ = _ := by
      rw [conjugate_insert (T₁ ≫ T₂) A Nu w wY z zY P R Nkm Np Nq M C hn hp]
      bicategory

/-- A cell closing an insertion at the head scans to the closing cell of the slots. -/
theorem conjugate_delete {B : Type u₁} [Bicategory.{w, v} B] {n n₁ n₂ y y₁ y₂ e : B}
    {cuX kmX : n ⟶ n₁} {cuY kmY : y ⟶ y₁} {lp pX : n ⟶ n₂} {lq qX : n₂ ⟶ n₁}
    {pY : y ⟶ y₂} {qY t : y₂ ⟶ y₁} {O : n ⟶ y} {G : n₁ ⟶ y₁} {G₂ : n₂ ⟶ y₂} {G' : n₂ ⟶ y₁}
    {act : y₁ ⟶ y} (T : y ⟶ e)
    (A : cuY ≫ act ≅ 𝟙 y) (Nu : O ≫ cuY ≅ cuX ≫ G) (w : kmX ⟶ cuX) (wY : kmY ⟶ cuY)
    (z : pX ≫ qX ≅ kmX) (zY : pY ≫ qY ≅ kmY) (P : lp ≅ pX) (R : lq ≅ qX)
    (Nkm : O ≫ kmY ≅ kmX ≫ G) (Np : O ≫ pY ≅ pX ≫ G₂) (Nq : G₂ ≫ qY ≅ qX ≫ G)
    (M : t ≫ act ≅ qY ≫ act) (C : G₂ ≫ t ≅ G')
    (hn : w ▷ G ≫ Nu.inv = Nkm.inv ≫ O ◁ wY)
    (hp : O ◁ zY.hom ≫ Nkm.hom =
      ((α_ _ _ _).inv ≫ Np.hom ▷ qY ≫ (α_ _ _ _).hom ≫ pX ◁ Nq.hom ≫ (α_ _ _ _).inv) ≫
        z.hom ▷ G) :
    𝟙 (O ≫ (pY ≫ t ≫ act) ≫ T) ⊗≫
        (Np.hom ▷ (t ≫ act) ⊗≫ pX ◁ C.hom ▷ act ⊗≫ P.inv ▷ (G' ≫ act)) ▷ T ⊗≫
        lp ◁ (C.inv ▷ act ⊗≫ G₂ ◁ M.hom ⊗≫ Nq.hom ▷ act ⊗≫ R.inv ▷ (G ≫ act)) ▷ T ⊗≫
        (lp ◁ R.hom ⊗≫ P.hom ▷ qX ⊗≫ z.hom ≫ w) ▷ (G ≫ act ≫ T) ⊗≫
        (Nu.inv ▷ act ⊗≫ O ◁ A.hom) ▷ T ⊗≫ 𝟙 (O ≫ T) =
      O ◁ (𝟙 ((pY ≫ t ≫ act) ≫ T) ⊗≫
        (pY ◁ M.hom ⊗≫ (zY.hom ▷ act ≫ wY ▷ act ≫ A.hom)) ▷ T ⊗≫ 𝟙 T) := by
  have hn' : Nkm.hom ≫ w ▷ G ≫ Nu.inv = O ◁ wY := by rw [hn, Iso.hom_inv_id_assoc]
  calc _ = 𝟙 (O ≫ (pY ≫ t ≫ act) ≫ T) ⊗≫
        (Np.hom ▷ (t ≫ act) ⊗≫ pX ◁ C.hom ▷ act ⊗≫
          (P.inv ▷ (G' ≫ act) ≫ lp ◁ (C.inv ▷ act ⊗≫ G₂ ◁ M.hom ⊗≫ Nq.hom ▷ act)) ⊗≫
          lp ◁ (R.inv ≫ R.hom) ▷ (G ≫ act)) ▷ T ⊗≫
        (P.hom ▷ qX ⊗≫ z.hom ≫ w) ▷ (G ≫ act ≫ T) ⊗≫
        (Nu.inv ▷ act ⊗≫ O ◁ A.hom) ▷ T ⊗≫ 𝟙 (O ≫ T) := by bicategory
    _ = 𝟙 (O ≫ (pY ≫ t ≫ act) ≫ T) ⊗≫
        (Np.hom ▷ (t ≫ act) ⊗≫ pX ◁ (C.hom ≫ C.inv) ▷ act ⊗≫
          pX ◁ (G₂ ◁ M.hom ⊗≫ Nq.hom ▷ act) ⊗≫ (P.inv ≫ P.hom) ▷ (qX ≫ G ≫ act)) ▷ T ⊗≫
        (z.hom ≫ w) ▷ (G ≫ act ≫ T) ⊗≫
        (Nu.inv ▷ act ⊗≫ O ◁ A.hom) ▷ T ⊗≫ 𝟙 (O ≫ T) := by
      rw [← whisker_exchange, Iso.inv_hom_id R]; bicategory
    _ = 𝟙 (O ≫ (pY ≫ t ≫ act) ≫ T) ⊗≫
        ((Np.hom ▷ (t ≫ act) ≫ (pX ≫ G₂) ◁ M.hom) ⊗≫ pX ◁ Nq.hom ▷ act) ▷ T ⊗≫
        (z.hom ≫ w) ▷ (G ≫ act ≫ T) ⊗≫
        (Nu.inv ▷ act ⊗≫ O ◁ A.hom) ▷ T ⊗≫ 𝟙 (O ≫ T) := by
      rw [Iso.hom_inv_id, Iso.inv_hom_id]; bicategory
    _ = 𝟙 (O ≫ (pY ≫ t ≫ act) ≫ T) ⊗≫ (O ◁ pY ◁ M.hom ⊗≫
        ((((α_ _ _ _).inv ≫ Np.hom ▷ qY ≫ (α_ _ _ _).hom ≫ pX ◁ Nq.hom ≫ (α_ _ _ _).inv) ≫
          z.hom ▷ G) ≫ w ▷ G ≫ Nu.inv) ▷ act ⊗≫ O ◁ A.hom) ▷ T ⊗≫ 𝟙 (O ≫ T) := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [← hp, Category.assoc, hn']; bicategory

/-- A cell closing an insertion between layers isomorphic to the heads scans to the closing
cell. -/
theorem conjugate_delete_layers {B : Type u₁} [Bicategory.{w, v} B] {n n₁ n₂ y y₁ y₂ e₁ e : B}
    {lc hk cuX kmX : n ⟶ n₁} {cuY kmY : y ⟶ y₁} {lp pX : n ⟶ n₂} {lq qX : n₂ ⟶ n₁}
    {pY : y ⟶ y₂} {qY t : y₂ ⟶ y₁} {O : n ⟶ y} {G : n₁ ⟶ y₁} {G₂ : n₂ ⟶ y₂} {G' : n₂ ⟶ y₁}
    {act : y₁ ⟶ y} (T₁ : y ⟶ e₁) (T₂ : e₁ ⟶ e)
    (UC : lc ≅ cuX) (EK : hk ≅ kmX) (w' : hk ⟶ lc)
    (A : cuY ≫ act ≅ 𝟙 y) (Nu : O ≫ cuY ≅ cuX ≫ G) (w : kmX ⟶ cuX) (wY : kmY ⟶ cuY)
    (z : pX ≫ qX ≅ kmX) (zY : pY ≫ qY ≅ kmY) (P : lp ≅ pX) (R : lq ≅ qX)
    (Nkm : O ≫ kmY ≅ kmX ≫ G) (Np : O ≫ pY ≅ pX ≫ G₂) (Nq : G₂ ≫ qY ≅ qX ≫ G)
    (M : t ≫ act ≅ qY ≫ act) (C : G₂ ≫ t ≅ G')
    (hn : w ▷ G ≫ Nu.inv = Nkm.inv ≫ O ◁ wY)
    (hp : O ◁ zY.hom ≫ Nkm.hom =
      ((α_ _ _ _).inv ≫ Np.hom ▷ qY ≫ (α_ _ _ _).hom ≫ pX ◁ Nq.hom ≫ (α_ _ _ _).inv) ≫
        z.hom ▷ G)
    (hw : w' ≫ UC.hom = EK.hom ≫ w) :
    (α_ lp (lq ≫ 𝟙 n₁) _ ≪≫ whiskerLeftIso lp (α_ _ _ _ ≪≫ whiskerLeftIso lq (λ_ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerRightIso R (G ≫ act) ≪≫
          ((α_ _ _ _).symm ≪≫ whiskerRightIso Nq.symm act ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso G₂ M.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso C act) ≪≫
          (ρ_ (G' ≫ act)).symm) (T₁ ≫ T₂) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (G' ≫ act) (λ_ (T₁ ≫ T₂))) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerRightIso P (G' ≫ act) ≪≫
          whiskerLeftIso pX (whiskerRightIso C.symm act ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso Np.symm (t ≫ act) ≪≫ α_ _ _ _) (T₁ ≫ T₂) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso O (α_ _ T₁ T₂).symm).inv ≫
      ((ρ_ hk ≪≫ EK ≪≫ ((whiskerLeftIso lp (ρ_ lq) ≪≫ whiskerRightIso P lq ≪≫
        whiskerLeftIso pX R) ≪≫ z).symm).inv ≫ w' ▷ 𝟙 n₁) ▷ ((G ≫ act) ≫ T₁ ≫ T₂) ≫
      (α_ lc (𝟙 n₁) ((G ≫ act) ≫ T₁ ≫ T₂) ≪≫ whiskerLeftIso lc (λ_ _) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerRightIso UC (G ≫ act) ≪≫ ((α_ _ _ _).symm ≪≫
          whiskerRightIso Nu.symm act ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso O A ≪≫ ρ_ O) ≪≫
          (ρ_ O).symm) (T₁ ≫ T₂) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso O (λ_ (T₁ ≫ T₂))).hom =
      O ◁ ((λ_ _).inv ≫ (λ_ _).hom ≫ (α_ _ T₁ T₂).hom ≫
        ((whiskerLeftIso pY M ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso zY act).hom ≫
          wY ▷ act ≫ A.hom) ▷ (T₁ ≫ T₂) ≫ (λ_ (T₁ ≫ T₂)).hom) := by
  have hw' : w' = EK.hom ≫ w ≫ UC.inv := by
    rw [← Category.assoc, ← hw, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [hw', Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  calc _ = 𝟙 (O ≫ ((pY ≫ t ≫ act) ≫ T₁) ≫ T₂) ⊗≫
        (Np.hom ▷ (t ≫ act) ⊗≫ pX ◁ C.hom ▷ act ⊗≫ P.inv ▷ (G' ≫ act)) ▷ (T₁ ≫ T₂) ⊗≫
        lp ◁ (C.inv ▷ act ⊗≫ G₂ ◁ M.hom ⊗≫ Nq.hom ▷ act ⊗≫ R.inv ▷ (G ≫ act)) ▷ (T₁ ≫ T₂) ⊗≫
        ((P.hom ▷ lq ≫ pX ◁ R.hom) ≫ z.hom ≫ (EK.inv ≫ EK.hom) ≫ w ≫ (UC.inv ≫ UC.hom)) ▷
          (G ≫ act ≫ T₁ ≫ T₂) ⊗≫
        (Nu.inv ▷ act ⊗≫ O ◁ A.hom) ▷ (T₁ ≫ T₂) ⊗≫ 𝟙 (O ≫ T₁ ≫ T₂) := by bicategory
    _ = _ := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id, Category.comp_id, Category.id_comp, ← whisker_exchange]
      refine Eq.trans ?_ ((congrArg (fun x => 𝟙 (O ≫ ((pY ≫ t ≫ act) ≫ T₁) ≫ T₂) ⊗≫ x)
        (conjugate_delete (T₁ ≫ T₂) A Nu w wY z zY P R Nkm Np Nq M C hn hp)).trans ?_) <;>
        bicategory

/-- **A loop opened at the cup scans to the inserted loop of the colour.** -/
theorem conjugateCell_loopHead (c : Fin q) (cs : NestColouring q L) (ps : List (Fin q × Fin q)) :
    conjugateCell (loopHead D L) (⟨q, (c, cs), ps⟩ : State (letter :: L)) =
      Forest.openForest D.mul D.unit q cs ◁ ((TailMove.loop D c ps).hom ≫ (λ_ _).hom) := by
  have hn := Forest.cupHeadNat_cell (loopAtCup D) (Forest.openForest D.mul D.unit q cs)
  have hp := Forest.coevPants_natural D.mul (D.unit ≫ D.comul)
    (Forest.openForest D.mul D.unit q cs)
  simp only [BicatSquare.IsNatural, BicatSquare.IsCompatible, BicatSquare.paste, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hn hp
  simp only [conjugateCell, pathCell_cup, pathCell_pairPants]
  exact conjugate_insert_layers (pairsRun D ps) (Forest.dropAll D.counit q) (cupLayerIso D L)
    (whiskerLeftIso _ (ρ_ (tensorHom ((D.unit ≫ D.comul) ≫ D.mul)
      (𝟙 (nest (letterValue D) L)))))
    _ (Forest.absorb D.mul D.leftUnit q c) (Forest.cupHeadNat D.unit _) _ _ _
    (Forest.coevPants D.mul (D.unit ≫ D.comul) (Forest.slots D.obj q)) (pairLayerIso D L)
    (pantsLayerIso D L) (Forest.cupHeadNat ((D.unit ≫ D.comul) ≫ D.mul) _)
    (coevHeadNat (D.unit ≫ D.comul) _) (Forest.pantsHeadNat D.mul _)
    (Forest.merge D.mul D.assoc q c)
    (compTensorLeft D.obj _ (Forest.act D.mul q c)) hn hp (by simp [cupLayerIso])

/-- **A loop closed at the cup scans to the deleted loop of the colour.** -/
theorem conjugateCell_loopCloseHead (c : Fin q) (cs : NestColouring q L)
    (ps : List (Fin q × Fin q)) :
    conjugateCell (loopCloseHead D L) (⟨q, (c, cs), ps⟩ : State (letter :: L)) =
      Forest.openForest D.mul D.unit q cs ◁ ((λ_ _).inv ≫ (TailMove.loop D c ps).inv) := by
  have hn := Forest.cupHeadNat_cell (loopAtCupClose D) (Forest.openForest D.mul D.unit q cs)
  have hp := Forest.coevPants_natural D.mul (D.unit ≫ D.comul)
    (Forest.openForest D.mul D.unit q cs)
  simp only [BicatSquare.IsNatural, BicatSquare.IsCompatible, BicatSquare.paste, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hn hp
  simp only [conjugateCell, pathCell_cup, pathCell_pairPants]
  exact conjugate_delete_layers (pairsRun D ps) (Forest.dropAll D.counit q) (cupLayerIso D L)
    (whiskerLeftIso _ (ρ_ (tensorHom ((D.unit ≫ D.comul) ≫ D.mul)
      (𝟙 (nest (letterValue D) L)))))
    _ (Forest.absorb D.mul D.leftUnit q c) (Forest.cupHeadNat D.unit _) _ _ _
    (Forest.coevPants D.mul (D.unit ≫ D.comul) (Forest.slots D.obj q)) (pairLayerIso D L)
    (pantsLayerIso D L) (Forest.cupHeadNat ((D.unit ≫ D.comul) ≫ D.mul) _)
    (coevHeadNat (D.unit ≫ D.comul) _) (Forest.pantsHeadNat D.mul _)
    (Forest.merge D.mul D.assoc q c)
    (compTensorLeft D.obj _ (Forest.act D.mul q c)) hn hp (by simp [cupLayerIso])

end BordismPresentation.Push
