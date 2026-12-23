/-
Cells of scanned open forests which shift effects along moves of colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.OpenSteps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.MapLaws

/-!
# Open shifts

Two scans may differ by a map of the colours after their effects, as when two caps are exchanged
or two pairs are put in by the other order.  The effects before are then the map followed by the
effects after, and if in front of all pairs this is a move of colours, the cell between the open
forests which the map gives is a push in every state.  These cells and open steps, composed, are
closed under letters in front and give steps of states.

## Main definitions

* `Push.EffectsShift`: effects before as a map of colours and the effects after.
* `Push.shiftCell`: the cell which this gives between scanned open forests.
* `Push.IsOpenShift`: composites of these cells, their inverses and open steps.

## Main results

* `Push.IsOpenShift.front`, `Push.IsOpenShift.step`.
* `Push.tracked_of_openShifts`: the criterion, for a cell and its inverse.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest Layers tensorHom tensorHom₂ tensorIso
  tensorIso_refl compTensorLeft)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The move behind effects which are a map of colours followed by further effects. -/
abbrev shiftMove {q p p' : ℕ} {E : Effects q p} {E' : Effects q p'} (F : ColourMap D p p')
    (h : Forest.addAll D.unit p ≫ F.hom ≅ Forest.addAll D.unit p')
    (φ : E.hom D ≅ F.hom ≫ E'.hom D) (ps : List (Fin q × Fin q)) : TailMove D p p' :=
  let τ : tail D (E.pairs ps) ≅ F.hom ≫ tail D (E'.pairs ps) :=
    (E.dropIso D ps).symm ≪≫ whiskerRightIso φ _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso F.hom (E'.dropIso D ps)
  ⟨F, h, E.pairs ps, E'.pairs ps, τ.hom, τ.inv⟩

/-- Effects which are a map of colours followed by further effects, with what they carry, the
map being a move in front of all pairs. -/
structure EffectsShift {q p p' : ℕ} (E : Effects q p) (E' : Effects q p') (F : ColourMap D p p')
    (h : Forest.addAll D.unit p ≫ F.hom ≅ Forest.addAll D.unit p')
    (φ : E.hom D ≅ F.hom ≫ E'.hom D) : Prop where
  /-- The carried colours. -/
  carries (c : Fin q) :
    ∃ e : Forest.Carries (Forest.act D.mul p' (F.toFun (E.shift c))) (Forest.act D.mul q c)
        (E'.hom D),
      (⟨F.toFun (E.shift c), e⟩ :
        Σ x : Fin p', Forest.Carries (Forest.act D.mul p' x) (Forest.act D.mul q c) (E'.hom D)) =
          ⟨E'.shift c, E'.carries D c⟩ ∧
      Forest.Respects φ (E.carries D c) (Forest.Carries.comp (F.carries (E.shift c)) e)
  /-- The move. -/
  drop (ps : List (Fin q × Fin q)) : IsTailMove D (shiftMove D F h φ ps)

/-- The cell of scanned open forests given by a shift of effects. -/
abbrev shiftCell {q p p' : ℕ} {E : Effects q p} {E' : Effects q p'} (F : ColourMap D p p')
    (h : Forest.addAll D.unit p ≫ F.hom ≅ Forest.addAll D.unit p')
    (φ : E.hom D ≅ F.hom ≫ E'.hom D) {L : List PUnit.{u + 1}} (col : NestColouring p L) :
    (⟨p, E, col⟩ : PathScanned q L).value D ≅
      (⟨p', E', col.map F.toFun⟩ : PathScanned q L).value D :=
  whiskerLeftIso _ φ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (Forest.mapCell F h col) _

/-- Composites of shifts of effects, their inverses and open steps. -/
inductive IsOpenShift : ∀ {q : ℕ} {L : List PUnit.{u + 1}} {s s' : PathScanned q L},
    (s.value D ⟶ s'.value D) → Prop
  /-- An open step. -/
  | step {q : ℕ} {L : List PUnit.{u + 1}} {s s' : PathScanned q L}
      {z : s.value D ⟶ s'.value D} : IsOpenStep D z → IsOpenShift z
  /-- A shift. -/
  | push {q p p' : ℕ} {L : List PUnit.{u + 1}} {E : Effects q p} {E' : Effects q p'}
      {F : ColourMap D p p'} {h : Forest.addAll D.unit p ≫ F.hom ≅ Forest.addAll D.unit p'}
      {φ : E.hom D ≅ F.hom ≫ E'.hom D} (col : NestColouring p L) :
      EffectsShift D E E' F h φ →
      IsOpenShift (s := ⟨p, E, col⟩) (s' := ⟨p', E', col.map F.toFun⟩) (shiftCell D F h φ col).hom
  /-- A shift backwards. -/
  | pull {q p p' : ℕ} {L : List PUnit.{u + 1}} {E : Effects q p} {E' : Effects q p'}
      {F : ColourMap D p p'} {h : Forest.addAll D.unit p ≫ F.hom ≅ Forest.addAll D.unit p'}
      {φ : E.hom D ≅ F.hom ≫ E'.hom D} (col : NestColouring p L) :
      EffectsShift D E E' F h φ →
      IsOpenShift (s := ⟨p', E', col.map F.toFun⟩) (s' := ⟨p, E, col⟩) (shiftCell D F h φ col).inv
  /-- A composite. -/
  | comp {q : ℕ} {L : List PUnit.{u + 1}} {r s t : PathScanned q L}
      {y : r.value D ⟶ s.value D} {z : s.value D ⟶ t.value D} :
      IsOpenShift y → IsOpenShift z → IsOpenShift (y ≫ z)

variable {D} {q : ℕ} {L : List PUnit.{u + 1}} {s s' : PathScanned q L}

/-- Composites of cells with a letter in front. -/
theorem frontCell_comp {r : PathScanned q L} (y : r.value D ⟶ s.value D)
    (z : s.value D ⟶ s'.value D) (a : Fin q) (x : PUnit.{u + 1}) :
    frontCell (y ≫ z) a x = frontCell y a x ≫ frontCell z a x := by
  simp only [frontCell, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← comp_whiskerRight_assoc, ← Canon.HomFunctor.tensorHom₂_comp, Category.id_comp]

/-- An invertible cell with a letter in front. -/
theorem frontCell_iso (X : s.value D ≅ s'.value D) (a : Fin q) (x : PUnit.{u + 1}) :
    frontCell X.hom a x = (Forest.mapStep (s.effects.carries D a) X ≪≫
      (Forest.mapStep (s'.effects.carries D a) (Iso.refl (s'.value D))).symm).hom ∧
    frontCell X.inv a x = (Forest.mapStep (s.effects.carries D a) X ≪≫
      (Forest.mapStep (s'.effects.carries D a) (Iso.refl (s'.value D))).symm).inv := by
  constructor <;>
    simp [frontCell, frontIso, Forest.mapStep, tensorIso_refl, comp_whiskerRight]

/-- Open shifts are closed under letters in front. -/
theorem IsOpenShift.front {z : s.value D ⟶ s'.value D} (a : Fin q) (x : PUnit.{u + 1})
    (hz : IsOpenShift D z) : IsOpenShift D (frontCell z a x) := by
  induction hz with
  | step hz => exact .step (hz.front a x)
  | comp _ _ ih ih' => exact frontCell_comp _ _ a x ▸ .comp ih ih'
  | @push p p' L E E' F h φ col hφ =>
    obtain ⟨e, he, hr⟩ := hφ.carries a
    suffices key : ∀ A : Σ y : Fin p', Forest.Carries (Forest.act D.mul p' y)
        (Forest.act D.mul q a) (E'.hom D), ⟨F.toFun (E.shift a), e⟩ = A →
        IsOpenShift D (s := (⟨p, E, col⟩ : PathScanned q L).front a x)
          (s' := ⟨p', E', (A.1, col.map F.toFun)⟩)
          (Forest.mapStep (E.carries D a) (shiftCell D F h φ col) ≪≫
            (Forest.mapStep A.2 (Iso.refl _)).symm).hom by
      rw [(frontCell_iso (s := ⟨p, E, col⟩) (shiftCell D F h φ col) a x).1]
      exact key _ he
    rintro _ rfl
    convert IsOpenShift.push (L := x :: L) (E.shift a, col) hφ using 1
    refine congrArg Iso.hom ?_
    rw [Forest.mapStep_congr hr]
    refine (congrArg (fun Z => (_ ≪≫ Forest.mapStep _ Z) ≪≫ _)
      (show ((α_ _ _ _).symm ≪≫ whiskerRightIso (Forest.mapCell F h col) (E'.hom D)) =
        (α_ _ _ _).symm ≪≫ whiskerRightIso (Forest.mapCell F h col) (E'.hom D) ≪≫ Iso.refl _ from
        by simp)).trans ?_
    rw [Forest.mapStep_comp]
    simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
    rfl
  | @pull p p' L E E' F h φ col hφ =>
    obtain ⟨e, he, hr⟩ := hφ.carries a
    suffices key : ∀ A : Σ y : Fin p', Forest.Carries (Forest.act D.mul p' y)
        (Forest.act D.mul q a) (E'.hom D), ⟨F.toFun (E.shift a), e⟩ = A →
        IsOpenShift D (s' := (⟨p, E, col⟩ : PathScanned q L).front a x)
          (s := ⟨p', E', (A.1, col.map F.toFun)⟩)
          (Forest.mapStep (E.carries D a) (shiftCell D F h φ col) ≪≫
            (Forest.mapStep A.2 (Iso.refl _)).symm).inv by
      rw [(frontCell_iso (s := ⟨p, E, col⟩) (shiftCell D F h φ col) a x).2]
      exact key _ he
    rintro _ rfl
    convert IsOpenShift.pull (L := x :: L) (E.shift a, col) hφ using 1
    refine congrArg Iso.inv ?_
    rw [Forest.mapStep_congr hr]
    refine (congrArg (fun Z => (_ ≪≫ Forest.mapStep _ Z) ≪≫ _)
      (show ((α_ _ _ _).symm ≪≫ whiskerRightIso (Forest.mapCell F h col) (E'.hom D)) =
        (α_ _ _ _).symm ≪≫ whiskerRightIso (Forest.mapCell F h col) (E'.hom D) ≪≫ Iso.refl _ from
        by simp)).trans ?_
    rw [Forest.mapStep_comp]
    simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
    rfl

/-- A shifted open forest in front of pairs and dropped colours. -/
theorem shiftStep_eq {B : Type u₁} [Bicategory.{w, v} B] {W X X' Z Q : B} {O : W ⟶ X}
    {O' : W ⟶ X'} {E : X ⟶ Z} {E' : X' ⟶ Z} {F : X ⟶ X'} (φ : E ≅ F ≫ E') (M : O ≫ F ≅ O')
    {t : Z ⟶ Q} {t₁ : X ⟶ Q} {t₁' : X' ⟶ Q} (d : E ≫ t ≅ t₁) (d' : E' ≫ t ≅ t₁') :
    whiskerLeftIso O d.symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerLeftIso O φ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso M E') t ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso O' d' =
      whiskerLeftIso O (d.symm ≪≫ whiskerRightIso φ t ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso F d') ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso M t₁' := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ O ◁ d.inv ⊗≫ O ◁ φ.hom ▷ t ⊗≫
          (M.hom ▷ (E' ≫ t) ≫ O' ◁ d'.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- Open shifts give steps of states. -/
theorem IsOpenShift.state {z : s.value D ⟶ s'.value D} (ps : List (Fin q × Fin q))
    (hz : IsOpenShift D z) : Step D (s.state ps) (s'.state ps) (stateStep z ps) := by
  induction hz with
  | step hz => exact hz.step ps
  | @comp L r s t y z _ _ ih ih' =>
    have e : stateStep (y ≫ z) ps = stateStep y ps ≫ stateStep z ps := by
      simp only [stateStep, Category.assoc, comp_whiskerRight]
      erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc]
    exact e ▸ ih.comp ih'
  | @push p p' L E E' F h φ col hφ =>
    have e := congrArg Iso.hom (shiftStep_eq φ (Forest.mapCell F h col)
      (E.dropIso D ps) (E'.dropIso D ps))
    exact (congrArg (Step D _ _) e).mpr (.push col (hφ.drop ps))
  | @pull p p' L E E' F h φ col hφ =>
    have e := congrArg Iso.inv (shiftStep_eq φ (Forest.mapCell F h col)
      (E.dropIso D ps) (E'.dropIso D ps))
    simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv,
      Category.assoc] at e
    refine (congrArg (Step D _ _) ?_).mpr (.pull col (hφ.drop ps))
    simp only [stateStep, TailMove.pull, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
      Iso.symm_inv, Category.assoc, Bicategory.whiskerLeft_comp] at e ⊢
    exact e

/-- An isomorphism of paths is tracked both ways when on open forests it is an open shift both
ways. -/
theorem tracked_of_openShifts {L' : List PUnit.{u + 1}} {p p' : Layers RibbonLayer L L'}
    (m : pathValue D p ≅ pathValue D p')
    (hm : ∀ (q : ℕ) (c : NestColouring q L'), IsOpenShift D (openConjugate m.hom c) ∧
      IsOpenShift D (openConjugate m.inv c)) :
    IsInvertible (Tracked.{w, v, u₁, u} (Step D)) m :=
  ⟨tracked_of_open (IsOpenShift D) (fun a x h => h.front a x) (fun ps h => h.state ps)
      fun q c => (hm q c).1,
    tracked_of_open (IsOpenShift D) (fun a x h => h.front a x) (fun ps h => h.state ps)
      fun q c => (hm q c).2⟩

end BordismPresentation.Push
