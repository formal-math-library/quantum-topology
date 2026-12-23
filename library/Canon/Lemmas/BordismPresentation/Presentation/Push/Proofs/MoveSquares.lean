/-
Squares of moves and the equations between their pushes and pulls.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Steps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PairPasses

/-!
# Squares of moves

Two composites of moves with the same colours and pairs, with a comparison of their maps which
respects the colours and the cups, form a square.  When their cells on the tails agree through the
comparison, the pushes of states without letters agree, and likewise the pulls, or a pull followed
by a push and a push followed by a pull.

## Main definitions

* `Push.TailMove.homAt`, `Push.TailMove.invAt`, `Push.TailMove.pushAt`, `Push.TailMove.pullAt`:
  the cells of a move between equal pairs.
* `Push.MoveSquare`, with `Push.MoveSquare.IsPush`, `Push.MoveSquare.IsPull`,
  `Push.MoveSquare.IsMate`.

## Main results

* `Push.MoveSquare.IsPush.push_eq`, `Push.MoveSquare.IsPull.pull_eq`,
  `Push.MoveSquare.IsMate.pull_push_eq`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B] {A Q R P K Z : B} {oq : A ⟶ Q} {or' : A ⟶ R} {op : A ⟶ P}
  {ok : A ⟶ K} {F : Q ⟶ R} {G : R ⟶ K} {F' : Q ⟶ P} {G' : P ⟶ K} {tq : Q ⟶ Z} {tr : R ⟶ Z}
  {tp : P ⟶ Z} {tk : K ⟶ Z} (hF : oq ≫ F ≅ or') (hG : or' ≫ G ≅ ok) (hF' : oq ≫ F' ≅ op)
  (hG' : op ≫ G' ≅ ok) (φ : F ≫ G ≅ F' ≫ G')

/-- Two composites of cells forward agree. -/
theorem forward_forward_eq (dF : tq ⟶ F ≫ tr) (dG : tr ⟶ G ≫ tk) (dF' : tq ⟶ F' ≫ tp)
    (dG' : tp ⟶ G' ≫ tk)
    (hc : (α_ _ _ _).symm ≪≫ whiskerRightIso hF G ≪≫ hG =
      whiskerLeftIso oq φ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso hF' G' ≪≫ hG')
    (hd : dF ≫ F ◁ dG ≫ (α_ _ _ _).inv ≫ φ.hom ▷ tk ≫ (α_ _ _ _).hom = dF' ≫ F' ◁ dG') :
    (oq ◁ dF ≫ (α_ _ _ _).inv ≫ hF.hom ▷ tr) ≫ or' ◁ dG ≫ (α_ _ _ _).inv ≫ hG.hom ▷ tk =
      (oq ◁ dF' ≫ (α_ _ _ _).inv ≫ hF'.hom ▷ tp) ≫ op ◁ dG' ≫ (α_ _ _ _).inv ≫
        hG'.hom ▷ tk := by
  have hc' := congrArg Iso.hom hc
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at hc'
  calc
    _ = 𝟙 _ ⊗≫ oq ◁ dF ⊗≫ (hF.hom ▷ tr ≫ or' ◁ dG) ⊗≫ hG.hom ▷ tk ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ oq ◁ (dF ≫ F ◁ dG) ⊗≫
          ((α_ oq F G).inv ≫ hF.hom ▷ G ≫ hG.hom) ▷ tk ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ oq ◁ (dF ≫ F ◁ dG ≫ (α_ _ _ _).inv ≫ φ.hom ▷ tk ≫ (α_ _ _ _).hom) ⊗≫
          hF'.hom ▷ G' ▷ tk ⊗≫ hG'.hom ▷ tk ⊗≫ 𝟙 _ := by
      rw [hc']; bicategory
    _ = 𝟙 _ ⊗≫ oq ◁ dF' ⊗≫ ((oq ≫ F') ◁ dG' ≫ hF'.hom ▷ (G' ≫ tk)) ⊗≫
          hG'.hom ▷ tk ⊗≫ 𝟙 _ := by
      rw [hd]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- Two composites of cells backward agree. -/
theorem backward_backward_eq (eF : F ≫ tr ⟶ tq) (eG : G ≫ tk ⟶ tr) (eF' : F' ≫ tp ⟶ tq)
    (eG' : G' ≫ tk ⟶ tp)
    (hc : (α_ _ _ _).symm ≪≫ whiskerRightIso hF G ≪≫ hG =
      whiskerLeftIso oq φ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso hF' G' ≪≫ hG')
    (hd : F ◁ eG ≫ eF =
      (α_ _ _ _).inv ≫ φ.hom ▷ tk ≫ (α_ _ _ _).hom ≫ F' ◁ eG' ≫ eF') :
    (hG.inv ▷ tk ≫ (α_ _ _ _).hom ≫ or' ◁ eG) ≫ hF.inv ▷ tr ≫ (α_ _ _ _).hom ≫ oq ◁ eF =
      (hG'.inv ▷ tk ≫ (α_ _ _ _).hom ≫ op ◁ eG') ≫ hF'.inv ▷ tp ≫ (α_ _ _ _).hom ≫
        oq ◁ eF' := by
  have hc' := congrArg Iso.inv hc
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv] at hc'
  calc
    _ = 𝟙 _ ⊗≫ hG.inv ▷ tk ⊗≫ (or' ◁ eG ≫ hF.inv ▷ tr) ⊗≫ oq ◁ eF ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (hG.inv ≫ hF.inv ▷ G ≫ (α_ oq F G).hom) ▷ tk ⊗≫
          oq ◁ (F ◁ eG ≫ eF) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ hG'.inv ▷ tk ⊗≫ hF'.inv ▷ G' ▷ tk ⊗≫ oq ◁ (φ.inv ≫ φ.hom) ▷ tk ⊗≫
          oq ◁ (F' ◁ eG' ≫ eF') ⊗≫ 𝟙 _ := by
      simp only [Category.assoc] at hc'
      rw [hd, hc']; bicategory
    _ = 𝟙 _ ⊗≫ hG'.inv ▷ tk ⊗≫ (hF'.inv ▷ (G' ≫ tk) ≫ (oq ≫ F') ◁ eG') ⊗≫
          oq ◁ eF' ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A cell backward followed by one forward is a cell forward followed by one backward. -/
theorem backward_forward_eq (eF : F ≫ tr ⟶ tq) (dF' : tq ⟶ F' ≫ tp) (dG : tr ⟶ G ≫ tk)
    (eG' : G' ≫ tk ⟶ tp)
    (hc : (α_ _ _ _).symm ≪≫ whiskerRightIso hF G ≪≫ hG =
      whiskerLeftIso oq φ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso hF' G' ≪≫ hG')
    (hd : eF ≫ dF' =
      F ◁ dG ≫ (α_ _ _ _).inv ≫ φ.hom ▷ tk ≫ (α_ _ _ _).hom ≫ F' ◁ eG') :
    (hF.inv ▷ tr ≫ (α_ _ _ _).hom ≫ oq ◁ eF) ≫ oq ◁ dF' ≫ (α_ _ _ _).inv ≫ hF'.hom ▷ tp =
      (or' ◁ dG ≫ (α_ _ _ _).inv ≫ hG.hom ▷ tk) ≫ hG'.inv ▷ tk ≫ (α_ _ _ _).hom ≫
        op ◁ eG' := by
  have hc₂ : hG.hom ≫ hG'.inv =
      hF.inv ▷ G ≫ (α_ oq F G).hom ≫ oq ◁ φ.hom ≫ (α_ oq F' G').inv ≫ hF'.hom ▷ G' := by
    have h := congrArg Iso.hom hc
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h
    rw [← cancel_epi ((α_ oq F G).inv ≫ hF.hom ▷ G), ← cancel_mono hG'.hom]
    simp [h]
  calc
    _ = 𝟙 _ ⊗≫ hF.inv ▷ tr ⊗≫ oq ◁ (eF ≫ dF') ⊗≫ hF'.hom ▷ tp ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (hF.inv ▷ tr ≫ (oq ≫ F) ◁ dG) ⊗≫ oq ◁ φ.hom ▷ tk ⊗≫
          ((oq ≫ F') ◁ eG' ≫ hF'.hom ▷ tp) ⊗≫ 𝟙 _ := by
      rw [hd]; bicategory
    _ = 𝟙 _ ⊗≫ or' ◁ dG ⊗≫ (hF.inv ▷ G ≫ (α_ oq F G).hom ≫ oq ◁ φ.hom) ▷ tk ⊗≫
          ((oq ≫ F') ◁ eG' ≫ hF'.hom ▷ tp) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ or' ◁ dG ⊗≫
          (hF.inv ▷ G ≫ (α_ oq F G).hom ≫ oq ◁ φ.hom ≫ (α_ oq F' G').inv ≫ hF'.hom ▷ G') ▷ tk
            ⊗≫ op ◁ eG' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [← hc₂]; bicategory

end Cells

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q r p k : ℕ}

/-- The cell of a move forward on the tails, between equal pairs. -/
def TailMove.homAt (T : TailMove D q r) {ps : List (Fin q × Fin q)}
    {ps' : List (Fin r × Fin r)} (h : T.source = ps) (h' : T.target = ps') :
    tail D ps ⟶ T.map.hom ≫ tail D ps' :=
  eqToHom (congrArg (tail D) h.symm) ≫ T.hom ≫ T.map.hom ◁ eqToHom (congrArg (tail D) h')

/-- The cell of a move backward on the tails, between equal pairs. -/
def TailMove.invAt (T : TailMove D q r) {ps : List (Fin q × Fin q)}
    {ps' : List (Fin r × Fin r)} (h : T.source = ps) (h' : T.target = ps') :
    T.map.hom ≫ tail D ps' ⟶ tail D ps :=
  T.map.hom ◁ eqToHom (congrArg (tail D) h'.symm) ≫ T.inv ≫ eqToHom (congrArg (tail D) h)

/-- A push without letters, between equal pairs. -/
def TailMove.pushAt (T : TailMove D q r) {ps : List (Fin q × Fin q)}
    {ps' : List (Fin r × Fin r)} (h : T.source = ps) (h' : T.target = ps') :
    (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D ⟶ (⟨r, PUnit.unit, ps'⟩ : State.{u} []).value D :=
  Forest.addAll D.unit q ◁ T.homAt h h' ≫ (α_ _ _ _).inv ≫ T.cups.hom ▷ tail D ps'

/-- A pull without letters, between equal pairs. -/
def TailMove.pullAt (T : TailMove D q r) {ps : List (Fin q × Fin q)}
    {ps' : List (Fin r × Fin r)} (h : T.source = ps) (h' : T.target = ps') :
    (⟨r, PUnit.unit, ps'⟩ : State.{u} []).value D ⟶ (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D :=
  T.cups.inv ▷ tail D ps' ≫ (α_ _ _ _).hom ≫ Forest.addAll D.unit q ◁ T.invAt h h'

/-- At its own pairs the cell forward is that of the move. -/
theorem TailMove.homAt_rfl (T : TailMove D q r) : T.homAt rfl rfl = T.hom := by
  simp [TailMove.homAt]

/-- At its own pairs the cell backward is that of the move. -/
theorem TailMove.invAt_rfl (T : TailMove D q r) : T.invAt rfl rfl = T.inv := by
  simp [TailMove.invAt]

/-- At its own pairs the push of a move is its push. -/
theorem TailMove.pushAt_rfl (T : TailMove D q r) :
    T.pushAt.{w, v, u₁, u} rfl rfl =
      T.push (L := ([] : List PUnit.{u + 1})) PUnit.unit := by
  simp [TailMove.pushAt, TailMove.homAt, TailMove.push, Forest.mapCell]

/-- At its own pairs the pull of a move is its pull. -/
theorem TailMove.pullAt_rfl (T : TailMove D q r) :
    T.pullAt.{w, v, u₁, u} rfl rfl =
      T.pull (L := ([] : List PUnit.{u + 1})) PUnit.unit := by
  simp [TailMove.pullAt, TailMove.invAt, TailMove.pull, Forest.mapCell]

variable (T : TailMove D q r) (U : TailMove D q p) (V : TailMove D r k) (W : TailMove D p k)

/-- Two composites of moves with the same colours and pairs, compared by a cell of their maps. -/
structure MoveSquare where
  /-- The same pairs before. -/
  source : U.source = T.source
  /-- The pairs between, on one side. -/
  right : V.source = T.target
  /-- The pairs between, on the other side. -/
  down : W.source = U.target
  /-- The same pairs after. -/
  target : W.target = V.target
  /-- The comparison of the maps. -/
  iso : T.map.hom ≫ V.map.hom ≅ U.map.hom ≫ W.map.hom
  /-- The same colours. -/
  colours (c : Fin q) : W.map.toFun (U.map.toFun c) = V.map.toFun (T.map.toFun c)
  /-- The comparison respects the colours. -/
  respects (c : Fin q) :
    Forest.Respects iso ((T.map.carries c).comp (V.map.carries (T.map.toFun c)))
      (colours c ▸ (U.map.carries c).comp (W.map.carries (U.map.toFun c)))
  /-- The comparison respects the cups. -/
  cups : (α_ _ _ _).symm ≪≫ whiskerRightIso T.cups V.map.hom ≪≫ V.cups =
    whiskerLeftIso _ iso ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso U.cups W.map.hom ≪≫ W.cups

variable {T U V W} (S : MoveSquare T U V W)

/-- The cells forward of the two composites agree. -/
def MoveSquare.IsPush : Prop :=
  T.hom ≫ T.map.hom ◁ V.homAt S.right rfl ≫ (α_ _ _ _).inv ≫ S.iso.hom ▷ _ ≫ (α_ _ _ _).hom =
    U.homAt S.source rfl ≫ U.map.hom ◁ W.homAt S.down S.target

/-- The cells backward of the two composites agree. -/
def MoveSquare.IsPull : Prop :=
  T.map.hom ◁ V.invAt S.right rfl ≫ T.inv =
    (α_ _ _ _).inv ≫ S.iso.hom ▷ _ ≫ (α_ _ _ _).hom ≫ U.map.hom ◁ W.invAt S.down S.target ≫
      U.invAt S.source rfl

/-- The cell backward of the first move and that forward of the second are the cells forward and
backward of the other two. -/
def MoveSquare.IsMate : Prop :=
  T.inv ≫ U.homAt S.source rfl =
    T.map.hom ◁ V.homAt S.right rfl ≫ (α_ _ _ _).inv ≫ S.iso.hom ▷ _ ≫ (α_ _ _ _).hom ≫
      U.map.hom ◁ W.invAt S.down S.target

variable {S}

/-- The two composites of pushes agree. -/
theorem MoveSquare.IsPush.push_eq (h : S.IsPush) :
    T.pushAt.{w, v, u₁, u} rfl rfl ≫ V.pushAt S.right rfl =
      U.pushAt S.source rfl ≫ W.pushAt S.down S.target :=
  forward_forward_eq T.cups V.cups U.cups W.cups S.iso _ _ _ _ S.cups
    (by simpa [TailMove.homAt, MoveSquare.IsPush] using h)

/-- The two composites of pulls agree. -/
theorem MoveSquare.IsPull.pull_eq (h : S.IsPull) :
    V.pullAt.{w, v, u₁, u} S.right rfl ≫ T.pullAt rfl rfl =
      W.pullAt S.down S.target ≫ U.pullAt S.source rfl :=
  backward_backward_eq T.cups V.cups U.cups W.cups S.iso _ _ _ _ S.cups
    (by simpa [TailMove.invAt, MoveSquare.IsPull] using h)

/-- A pull and a push agree with the push and the pull of the other two moves. -/
theorem MoveSquare.IsMate.pull_push_eq (h : S.IsMate) :
    T.pullAt.{w, v, u₁, u} rfl rfl ≫ U.pushAt S.source rfl =
      V.pushAt S.right rfl ≫ W.pullAt S.down S.target :=
  backward_forward_eq T.cups V.cups U.cups W.cups S.iso _ _ _ _ S.cups
    (by simpa [TailMove.invAt, TailMove.homAt, MoveSquare.IsMate] using h)

end BordismPresentation.Push
