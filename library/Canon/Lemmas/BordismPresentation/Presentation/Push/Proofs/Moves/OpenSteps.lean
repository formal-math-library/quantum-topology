/-
Cells of scanned open forests which differ by planar loops.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.OpenPlanar
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Composites
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PathScan

/-!
# Open steps

Two scans whose effects agree, by an isomorphism which respects the carried colours and the added
pairs and colours, differ by a planar loop when their open forests do.  Such cells are closed under
letters in front and give planar steps of states, so a cell of paths is tracked once it is one on
open forests.

## Main definitions

* `Push.EffectsAgree`: an isomorphism of effects which respects what they carry.
* `Push.IsOpenStep`: planar loops followed by agreements of effects.

## Main results

* `Push.tracked_of_openSteps`: the criterion, for a cell and its inverse.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest Layers tensorHom tensorHom₂ tensorIso
  compTensorLeft)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- An isomorphism of the 1-cells of effects which respects carried colours and what is added to
pairs and dropped colours. -/
structure EffectsAgree {q p : ℕ} (E E' : Effects q p) (φ : E.hom D ≅ E'.hom D) : Prop where
  /-- The carried colours. -/
  carries (c : Fin q) :
    (⟨E.shift c, BicatSquare.changeSides (tensorIso (Iso.refl _) φ) φ (E.carries D c)⟩ :
      Σ x : Fin p, Forest.Carries (Forest.act D.mul p x) (Forest.act D.mul q c) (E'.hom D)) =
      ⟨E'.shift c, E'.carries D c⟩
  /-- The pairs and dropped colours. -/
  drop (ps : List (Fin q × Fin q)) :
    (⟨E.pairs ps, whiskerRightIso φ.symm _ ≪≫ E.dropIso D ps⟩ :
      Σ l : List (Fin p × Fin p), E'.hom D ≫ pairsRun D ps ≫ Forest.dropAll D.counit q ≅
        pairsRun D l ≫ Forest.dropAll D.counit p) = ⟨E'.pairs ps, E'.dropIso D ps⟩

/-- Equal effects agree by the identity. -/
theorem effectsAgree_refl {q p : ℕ} (E : Effects q p) : EffectsAgree D E E (Iso.refl _) where
  carries c := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    rw [Canon.SymmetricMonoidalBicategoryData.tensorIso_refl]
    exact BicatSquare.changeSides_refl _
  drop ps := by
    refine Sigma.ext rfl (heq_of_eq (Iso.ext ?_))
    simp

variable {D}

/-- Agreements agree backwards. -/
theorem EffectsAgree.symm {q p : ℕ} {E E' : Effects q p} {φ : E.hom D ≅ E'.hom D}
    (h : EffectsAgree D E E' φ) : EffectsAgree D E' E φ.symm where
  carries c := by
    refine (congrArg (fun z : Σ x : Fin p, Forest.Carries (Forest.act D.mul p x)
      (Forest.act D.mul q c) (E'.hom D) =>
        (⟨z.1, BicatSquare.changeSides (tensorIso (Iso.refl _) φ.symm) φ.symm z.2⟩ :
          Σ x : Fin p, Forest.Carries (Forest.act D.mul p x) (Forest.act D.mul q c) (E.hom D)))
      (h.carries c)).symm.trans ?_
    refine Sigma.ext rfl (heq_of_eq ?_)
    rw [BicatSquare.changeSides_changeSides, Forest.tensorIso_trans_tensorIso, Iso.refl_trans,
      Iso.self_symm_id, Canon.SymmetricMonoidalBicategoryData.tensorIso_refl]
    exact BicatSquare.changeSides_refl _
  drop ps := by
    refine (congrArg (fun z : Σ l : List (Fin p × Fin p),
        E'.hom D ≫ pairsRun D ps ≫ Forest.dropAll D.counit q ≅
          pairsRun D l ≫ Forest.dropAll D.counit p =>
        (⟨z.1, whiskerRightIso φ _ ≪≫ z.2⟩ : Σ l : List (Fin p × Fin p),
          E.hom D ≫ pairsRun D ps ≫ Forest.dropAll D.counit q ≅
            pairsRun D l ≫ Forest.dropAll D.counit p)) (h.drop ps)).symm.trans ?_
    refine Sigma.ext rfl (heq_of_eq (Iso.ext ?_))
    simp

variable (D)

/-- A planar loop of an open forest followed by an agreement of effects. -/
inductive IsOpenStep : ∀ {q : ℕ} {L : List PUnit.{u + 1}} {s s' : PathScanned q L},
    (s.value D ⟶ s'.value D) → Prop
  /-- The cell. -/
  | mk {q p : ℕ} {L : List PUnit.{u + 1}} {E E' : Effects q p} {φ : E.hom D ≅ E'.hom D}
      {col : NestColouring p L}
      {w : Forest.openForest D.mul D.unit p col ≅ Forest.openForest D.mul D.unit p col} :
      EffectsAgree D E E' φ → IsOpenPlanar D col w →
      IsOpenStep (s := ⟨p, E, col⟩) (s' := ⟨p, E', col⟩)
        (w.hom ▷ E.hom D ≫ _ ◁ φ.hom)

variable {D}

/-- A loop and an agreement, read with a factor in front. -/
theorem frontCell_eq {B : Type u₁} [Bicategory.{w, v} B] {W X Y Z Q : B} {O : W ⟶ X}
    {P : X ⟶ Y} {E E' : Y ⟶ Z} {e e' : X ⟶ Q} {A : Q ⟶ Z} {O₂ O₂' : W ⟶ Q} (φ : E ≅ E')
    (f : e ≅ e') (C : O ≫ e ≅ O₂) (C' : O ≫ e' ≅ O₂') (S : e ≫ A ≅ P ≫ E)
    (w : O ⟶ O) (z : O₂ ⟶ O₂') (hz : C.hom ≫ z = (w ▷ e ≫ O ◁ f.hom) ≫ C'.hom) :
    ((α_ O P E) ≪≫ whiskerLeftIso O S.symm ≪≫ (α_ O e A).symm ≪≫ whiskerRightIso C A).hom ≫
        z ▷ A ≫
      ((α_ O P E') ≪≫ whiskerLeftIso O
          (whiskerRightIso f.symm A ≪≫ S ≪≫ whiskerLeftIso P φ).symm ≪≫
        (α_ O e' A).symm ≪≫ whiskerRightIso C' A).inv =
      (w ▷ P) ▷ E ≫ (O ≫ P) ◁ φ.hom := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ O ◁ S.inv ⊗≫ (C.hom ≫ z) ▷ A ⊗≫ C'.inv ▷ A ⊗≫
          O ◁ f.inv ▷ A ⊗≫ O ◁ S.hom ⊗≫ (O ≫ P) ◁ φ.hom := by bicategory
    _ = 𝟙 _ ⊗≫ (O ◁ S.inv ≫ w ▷ (e ≫ A)) ⊗≫ O ◁ f.hom ▷ A ⊗≫ (C'.hom ≫ C'.inv) ▷ A ⊗≫
          O ◁ f.inv ▷ A ⊗≫ O ◁ S.hom ⊗≫ (O ≫ P) ◁ φ.hom := by rw [hz]; bicategory
    _ = 𝟙 _ ⊗≫ w ▷ (P ≫ E) ⊗≫ O ◁ S.inv ⊗≫ O ◁ (f.hom ≫ f.inv) ▷ A ⊗≫ O ◁ S.hom ⊗≫
          (O ≫ P) ◁ φ.hom := by
      rw [whisker_exchange, Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ w ▷ (P ≫ E) ⊗≫ O ◁ (S.inv ≫ S.hom) ⊗≫ (O ≫ P) ◁ φ.hom := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A loop and an agreement with a letter in front are the loop behind that letter and the
agreement, whatever is said of the colour which the agreement carries. -/
theorem frontCell_agree {q p : ℕ} {L : List PUnit.{u + 1}} {E E' : Effects q p}
    {φ : E.hom D ≅ E'.hom D} {col : NestColouring p L} (hφ : EffectsAgree D E E' φ)
    (w : Forest.openForest D.mul D.unit p col ≅ Forest.openForest D.mul D.unit p col) (a : Fin q)
    (x : PUnit.{u + 1})
    (Z : ∀ y : Fin p, (((⟨p, E, col⟩ : PathScanned q L).front a x).value D ⟶
      PathScanned.value D (L := x :: L) ⟨p, E', (y, col)⟩) → Prop)
    (h : Z (E.shift a) ((behindLetter (Forest.act D.mul p (E.shift a)) _ w).hom ▷ E.hom D ≫
      Forest.openForest D.mul D.unit p (L := x :: L) (E.shift a, col) ◁ φ.hom)) :
    Z (E'.shift a) (frontCell (s := ⟨p, E, col⟩) (s' := ⟨p, E', col⟩)
      (w.hom ▷ E.hom D ≫ _ ◁ φ.hom) a x) := by
  let O := Forest.openForest D.mul D.unit p col
  suffices key : ∀ A : Σ y : Fin p, Forest.Carries (Forest.act D.mul p y) (Forest.act D.mul q a)
      (E'.hom D),
      (⟨E.shift a, BicatSquare.changeSides (tensorIso (Iso.refl _) φ) φ (E.carries D a)⟩ :
        Σ y : Fin p, Forest.Carries (Forest.act D.mul p y) (Forest.act D.mul q a) (E'.hom D)) =
          A →
      Z A.1 ((frontIso (D := D) ⟨p, E, col⟩ a x).hom ≫
          tensorHom₂ (𝟙 (𝟙 D.obj)) (w.hom ▷ E.hom D ≫ O ◁ φ.hom) ▷ _ ≫
          (α_ _ _ _ ≪≫ whiskerLeftIso _ A.2.symm ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso (compTensorLeft D.obj O (E'.hom D)) _).inv) from
    key _ (hφ.carries a)
  rintro _ rfl
  convert h using 1
  refine frontCell_eq φ (tensorIso (Iso.refl (𝟙 D.obj)) φ) (compTensorLeft D.obj O (E.hom D))
    (compTensorLeft D.obj O (E'.hom D)) (E.carries D a)
    (tensorHom₂ (𝟙 (𝟙 D.obj)) w.hom) _ ?_
  have h₁ := Canon.HomFunctor.compTensorLeft_natural_left D.obj w.hom (E.hom D)
  have h₂ := Canon.HomFunctor.compTensorLeft_natural_right D.obj O φ.hom
  rw [← Category.comp_id (𝟙 (𝟙 D.obj)), Canon.HomFunctor.tensorHom₂_comp, ← reassoc_of% h₁,
    ← h₂]
  simp only [Category.comp_id, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc]

/-- Open steps are closed under letters in front. -/
theorem IsOpenStep.front {q : ℕ} {L : List PUnit.{u + 1}} {s s' : PathScanned q L}
    {z : s.value D ⟶ s'.value D} (a : Fin q) (x : PUnit.{u + 1}) (hz : IsOpenStep D z) :
    IsOpenStep D (frontCell z a x) := by
  cases hz with
  | @mk p L E E' φ col w hφ hw => ?_
  exact frontCell_agree hφ w a x
    (fun y z => IsOpenStep D (s := (⟨p, E, col⟩ : PathScanned q L).front a x)
      (s' := ⟨p, E', (y, col)⟩) z)
    (IsOpenStep.mk (L := x :: L) (col := (E.shift a, col)) hφ (hw.front (E.shift a)))

/-- A loop and an agreement in front of pairs and dropped colours. -/
theorem stateStep_eq {B : Type u₁} [Bicategory.{w, v} B] {W X Z Q : B} {O : W ⟶ X}
    {E E' : X ⟶ Z} {t : Z ⟶ Q} {t' : X ⟶ Q} (φ : E ≅ E') (d : E ≫ t ≅ t') (w : O ⟶ O) :
    O ◁ d.inv ≫ (α_ O E t).inv ≫ (w ▷ E ≫ O ◁ φ.hom) ▷ t ≫ (α_ O E' t).hom ≫
        O ◁ (whiskerRightIso φ.symm t ≪≫ d).hom = w ▷ t' := by
  dsimp [whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ (O ◁ d.inv ≫ w ▷ (E ≫ t)) ⊗≫ O ◁ (φ.hom ≫ φ.inv) ▷ t ⊗≫ O ◁ d.hom ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ w ▷ t' ⊗≫ O ◁ (d.inv ≫ d.hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A loop and an agreement in front of pairs and dropped colours are the loop, whatever is said
of the pairs which the agreement gives. -/
theorem stateStep_agree {q p : ℕ} {L : List PUnit.{u + 1}} {E E' : Effects q p}
    {φ : E.hom D ≅ E'.hom D} {col : NestColouring p L} (hφ : EffectsAgree D E E' φ)
    (w : Forest.openForest D.mul D.unit p col ⟶ Forest.openForest D.mul D.unit p col)
    (ps : List (Fin q × Fin q))
    (Z : ∀ l : List (Fin p × Fin p),
      (State.value D ⟨p, col, E.pairs ps⟩ ⟶ State.value D ⟨p, col, l⟩) → Prop)
    (h : Z (E.pairs ps) (w ▷ (pairsRun D (E.pairs ps) ≫ Forest.dropAll D.counit p))) :
    Z (E'.pairs ps) (stateStep (s := ⟨p, E, col⟩) (s' := ⟨p, E', col⟩)
      (w ▷ E.hom D ≫ _ ◁ φ.hom) ps) := by
  let O := Forest.openForest D.mul D.unit p col
  suffices key : ∀ A : Σ l : List (Fin p × Fin p),
        E'.hom D ≫ pairsRun D ps ≫ Forest.dropAll D.counit q ≅
          pairsRun D l ≫ Forest.dropAll D.counit p,
      (⟨E.pairs ps, whiskerRightIso φ.symm _ ≪≫ E.dropIso D ps⟩ :
        Σ l : List (Fin p × Fin p), E'.hom D ≫ pairsRun D ps ≫ Forest.dropAll D.counit q ≅
          pairsRun D l ≫ Forest.dropAll D.counit p) = A →
      Z A.1 (O ◁ (E.dropIso D ps).inv ≫ (α_ _ _ _).inv ≫
          (w ▷ E.hom D ≫ O ◁ φ.hom) ▷ _ ≫ (α_ _ _ _).hom ≫ O ◁ A.2.hom) from
    key _ (hφ.drop ps)
  rintro _ rfl
  exact (congrArg (Z _) (stateStep_eq φ (E.dropIso D ps) w)).mpr h

/-- Open steps give steps of states. -/
theorem IsOpenStep.step {q : ℕ} {L : List PUnit.{u + 1}} {s s' : PathScanned q L}
    {z : s.value D ⟶ s'.value D} (ps : List (Fin q × Fin q)) (hz : IsOpenStep D z) :
    Step D (s.state ps) (s'.state ps) (stateStep z ps) := by
  cases hz with
  | @mk p L E E' φ col w hφ hw => ?_
  exact stateStep_agree hφ w.hom ps (fun l z => Step D ⟨p, col, E.pairs ps⟩ ⟨p, col, l⟩ z)
    (.planar (hw.isPlanar (E.pairs ps)).1)

/-- The inverse of a loop and an agreement. -/
theorem openStep_inv {B : Type u₁} [Bicategory.{w, v} B] {W X Z : B} {O : W ⟶ X} {E E' : X ⟶ Z}
    (φ : E ≅ E') (w : O ≅ O) :
    (whiskerRightIso w E ≪≫ whiskerLeftIso O φ).inv =
      w.inv ▷ E' ≫ O ◁ φ.inv := by
  simp [whisker_exchange]

/-- An isomorphism of paths is tracked both ways when on open forests it is a planar loop followed
by an agreement of effects. -/
theorem tracked_of_openSteps {L L' : List PUnit.{u + 1}} {p p' : Layers RibbonLayer L L'}
    (m : pathValue D p ≅ pathValue D p')
    (hm : ∀ (q : ℕ) (c : NestColouring q L'), IsOpenStep D (openConjugate m.hom c) ∧
      IsOpenStep D (openConjugate m.inv c)) :
    IsInvertible (Tracked.{w, v, u₁, u} (Step D)) m :=
  ⟨tracked_of_open (IsOpenStep D) (fun a x h => h.front a x) (fun ps h => h.step ps)
      fun q c => (hm q c).1,
    tracked_of_open (IsOpenStep D) (fun a x h => h.front a x) (fun ps h => h.step ps)
      fun q c => (hm q c).2⟩

end BordismPresentation.Push
