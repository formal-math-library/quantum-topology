/-
The scans of cells of paths behind a cup.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.Interchanges
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapCells
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadIdentities

/-!
# Cells behind a cup

A cup in front of a path with a letter in front absorbs the letter: the scan is that of the path,
through the square of the cup at the path.  So a cell of paths with a letter in front, behind a
cup, has the conjugate of the cell.

## Main results

* `Push.pathCell_cupBehind`: the scan of a path behind a cup.
* `Push.conjugateCell_cupBehind`: the conjugate of a cell behind a cup.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorHom tensorHom₂)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

/-- A scanned path behind a cup, from the compatibility of the units. -/
theorem cupBehind_stages {B : Type u₁} [Bicategory.{w, v} B] {A A' W W' S P I : B}
    {C Cu : A ⟶ W} {C' Cu' : A' ⟶ W'} {f : A ⟶ A'} {lf Lf : W ⟶ W'} {O' : W ⟶ S} {O'' : A ⟶ S}
    {Oac : W' ⟶ P} {Oc : A' ⟶ P} {H : S ⟶ P} {T : P ⟶ I} {T' : S ⟶ I} (k : C ≅ Cu) (k' : C' ≅ Cu')
    (el : lf ≅ Lf) (n : f ≫ Cu' ≅ Cu ≫ Lf) (LS : Lf ≫ Oac ≅ O' ≫ H) (U : Cu ≫ O' ≅ O'')
    (U' : Cu' ≫ Oac ≅ Oc) (s : f ≫ Oc ≅ O'' ≫ H) (d : H ≫ T ≅ T')
    (e : f ◁ U'.hom ≫ s.hom = ((α_ _ _ _).inv ≫ n.hom ▷ Oac ≫ (α_ _ _ _).hom ≫
      Cu ◁ LS.hom ≫ (α_ _ _ _).inv) ≫ U.hom ▷ H) :
    (α_ C lf (Oac ≫ T)).hom ≫
        C ◁ ((α_ _ _ _).inv ≫ (el.hom ▷ Oac ≫ LS.hom) ▷ T ≫ (α_ _ _ _).hom ≫ O' ◁ d.hom) ≫
        (α_ _ _ _).inv ≫ (k.hom ▷ O' ≫ U.hom ≫ (ρ_ O'').inv) ▷ T' ≫ (α_ _ _ _).hom ≫
          O'' ◁ (λ_ T').hom =
      (C ◁ el.hom ≫ k.hom ▷ Lf ≫ n.inv ≫ f ◁ k'.inv) ▷ (Oac ≫ T) ≫ (α_ _ _ _).hom ≫
        f ◁ ((α_ _ _ _).inv ≫ (k'.hom ▷ Oac ≫ U'.hom ≫ (ρ_ Oc).inv) ▷ T ≫ (α_ _ _ _).hom ≫
          Oc ◁ (λ_ T).hom) ≫
        (α_ _ _ _).inv ≫ s.hom ▷ T ≫ (α_ _ _ _).hom ≫ O'' ◁ d.hom := by
  symm
  calc _ = 𝟙 _ ⊗≫ (C ◁ el.hom ≫ k.hom ▷ Lf ≫ n.inv) ▷ (Oac ≫ T) ⊗≫
        f ◁ (k'.inv ≫ k'.hom) ▷ (Oac ≫ T) ⊗≫ (f ◁ U'.hom ≫ s.hom) ▷ T ⊗≫
        O'' ◁ d.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (C ◁ el.hom ≫ k.hom ▷ Lf ≫ (n.inv ≫ n.hom)) ▷ (Oac ≫ T) ⊗≫
        Cu ◁ LS.hom ▷ T ⊗≫ (U.hom ▷ (H ≫ T) ≫ O'' ◁ d.hom) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id k', e]; bicategory
    _ = 𝟙 _ ⊗≫ C ◁ el.hom ▷ (Oac ≫ T) ⊗≫ (k.hom ▷ ((Lf ≫ Oac) ≫ T) ≫ Cu ◁ LS.hom ▷ T) ⊗≫
        ((Cu ≫ O') ◁ d.hom ≫ U.hom ▷ T') ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ C ◁ (el.hom ▷ Oac ≫ LS.hom) ▷ T ⊗≫
        (k.hom ▷ (O' ≫ H ≫ T) ≫ Cu ◁ O' ◁ d.hom) ⊗≫ U.hom ▷ T' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- The absorption of a cup commutes with effects. -/
theorem isCompatible_absorb_effects (hN : IsHeadNatural D) {q : ℕ} : ∀ {p : ℕ} (E : Effects q p)
    (a : Fin q),
    BicatSquare.IsCompatible
      (BicatSquare.paste (Forest.cupHeadNat D.unit (E.hom D)) (E.carries D a))
      (BicatSquare.id (E.hom D))
      (Forest.absorb D.mul D.leftUnit p (E.shift a)) (Forest.absorb D.mul D.leftUnit q a)
  | _, .nil, a => by
    change BicatSquare.IsCompatible
      (BicatSquare.paste (Forest.cupHeadNat D.unit (𝟙 _)) (Forest.Carries.id _))
      (BicatSquare.id (𝟙 _)) _ _
    rw [Forest.cupHeadNat_id, Forest.Carries.id, BicatSquare.paste_changeSides,
      BicatSquare.paste_idSides, BicatSquare.changeSides_refl, BicatSquare.id_id]
    exact BicatSquare.isCompatible_idSides _
  | _, .snoc E e, a => by
    have h := (hN.absorb e (E.shift a)).comp (isCompatible_absorb_effects hN E a)
    rw [← BicatSquare.comp_paste, BicatSquare.id_comp] at h
    change BicatSquare.IsCompatible
      (BicatSquare.paste (Forest.cupHeadNat D.unit (e.hom D ≫ E.hom D))
        ((e.carries D (E.shift a)).comp (E.carries D a)))
      (BicatSquare.id (e.hom D ≫ E.hom D)) _ _
    rw [Forest.cupHeadNat_comp, Forest.Carries.comp, BicatSquare.paste_changeSides,
      BicatSquare.changeSides_refl]
    exact h

/-- A scanned open forest behind a cup with the letter absorbed. -/
theorem openCell_cupBehind (hN : IsHeadNatural D) {q : ℕ} {L L' : List PUnit.{u + 1}}
    (p : Layers RibbonLayer L L') (a : Fin q) (c : NestColouring q L') :
    pathValue D p ◁ (Forest.unitCell D.leftUnit a c).hom ≫ (pathOpenCell D p c).hom =
      ((α_ _ _ _).inv ≫ (Forest.cupHeadNat D.unit (pathValue D p)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ (Forest.liftCellMap a ((pathScan p c).effects.carries D a)
          (pathOpenCell D p c)).hom ≫ (α_ _ _ _).inv) ≫
        (Forest.unitCell D.leftUnit ((pathScan p c).effects.shift a)
          (pathScan p c).colouring).hom ▷ (pathScan p c).effects.hom D := by
  have h := Forest.isCompatible_unitCell D.leftUnit (f := pathValue D p)
    (s := pathOpenCell D p c) ((pathScan p c).effects.carries D a)
    (isCompatible_absorb_effects hN (pathScan p c).effects a)
  simp only [BicatSquare.IsCompatible, BicatSquare.paste, Forest.stepSquare, tensor_id_square] at h
  simp only [Forest.liftCellMap]
  exact h

variable (D) in
/-- A cup passes a path with a letter in front. -/
def cupPass {L L' : List PUnit.{u + 1}} (p : Layers RibbonLayer L L') :
    (Layer.of (RibbonLayer.cup L)).eval (letterValue D) (fun g => layerValue D g) ≫
        pathValue D (p.lift letter) ≅
      pathValue D p ≫
        (Layer.of (RibbonLayer.cup L')).eval (letterValue D) (fun g => layerValue D g) :=
  whiskerLeftIso _ (p.evalLift (letterValue D) (fun g => layerValue D g) letter) ≪≫
    whiskerRightIso (cupLayerIso D L) _ ≪≫ (Forest.cupHeadNat D.unit (pathValue D p)).symm ≪≫
      whiskerLeftIso _ (cupLayerIso D L').symm

/-- The scan of a path with a letter in front, behind a cup, is the scan of the path. -/
theorem pathCell_cupBehind (hN : IsHeadNatural D) {q : ℕ} {L L' : List PUnit.{u + 1}}
    (p : Layers RibbonLayer L L') (a : Fin q) (c : NestColouring q L')
    (ps : List (Fin q × Fin q)) :
    (⟨scanPath (.cons (.of (.cup L)) (p.lift letter)) ⟨q, (a, c), ps⟩,
        pathCell D (.cons (.of (.cup L)) (p.lift letter)) ⟨q, (a, c), ps⟩⟩ :
      Σ s : State L, pathValue D (.cons (.of (.cup L)) (p.lift letter)) ≫
        (⟨q, (a, c), ps⟩ : State (letter :: L')).value D ≅ s.value D) =
      ⟨scanPath p ⟨q, c, ps⟩, whiskerRightIso (cupPass D p) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (stateCell D (.of (.cup L')) (⟨q, (a, c), ps⟩ : State (letter :: L'))) ≪≫
          pathCell D p ⟨q, c, ps⟩⟩ := by
  let cupStep : (Σ s : State (letter :: L), pathValue D (p.lift letter) ≫
        (⟨q, (a, c), ps⟩ : State (letter :: L')).value D ≅ s.value D) →
      (Σ s : State L, pathValue D (.cons (.of (.cup L)) (p.lift letter)) ≫
        (⟨q, (a, c), ps⟩ : State (letter :: L')).value D ≅ s.value D) :=
    fun z => ⟨scanState (.of (.cup L)) z.1,
      α_ _ _ _ ≪≫ whiskerLeftIso _ z.2 ≪≫ stateCell D (.of (.cup L)) z.1⟩
  let open' : (Σ s : PathScanned q (letter :: L), BicatSquare
        (Forest.openForest D.mul D.unit s.count s.colouring)
        (Forest.openForest D.mul D.unit q (L := letter :: L') (a, c))
        (pathValue D (p.lift letter)) (s.effects.hom D)) →
      (Σ s : State (letter :: L), pathValue D (p.lift letter) ≫
        (⟨q, (a, c), ps⟩ : State (letter :: L')).value D ≅ s.value D) :=
    fun z => ⟨z.1.state ps, (α_ _ _ _).symm ≪≫ whiskerRightIso z.2 _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (z.1.effects.dropIso D ps)⟩
  let pass : (Σ s : State L, pathValue D p ≫ (⟨q, c, ps⟩ : State L').value D ≅ s.value D) →
      (Σ s : State L, pathValue D (.cons (.of (.cup L)) (p.lift letter)) ≫
        (⟨q, (a, c), ps⟩ : State (letter :: L')).value D ≅ s.value D) :=
    fun z => ⟨z.1, whiskerRightIso (cupPass D p) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (stateCell D (.of (.cup L')) (⟨q, (a, c), ps⟩ : State (letter :: L'))) ≪≫
        z.2⟩
  refine ((congrArg cupStep (pathScan_state (D := D) (p.lift letter) (a, c) ps)).trans
    (congrArg (cupStep ∘ open') (pathScan_lift (D := D) letter a p c))).trans
      (Eq.trans ?_ (congrArg pass (pathScan_state (D := D) p c ps).symm))
  refine Sigma.ext rfl (heq_of_eq (Iso.ext ?_))
  exact cupBehind_stages (cupLayerIso D L) (cupLayerIso D L')
    (p.evalLift (letterValue D) (fun g => layerValue D g) letter)
    (Forest.cupHeadNat D.unit (pathValue D p)) _ _ (Forest.unitCell D.leftUnit a c)
    (pathOpenCell D p c) ((pathScan p c).effects.dropIso D ps) (by
      simpa [BicatSquare.changeSides] using openCell_cupBehind hN p a c)

/-- A cup passes a cell with a letter in front. -/
theorem cupPass_natural {L L' : List PUnit.{u + 1}} {p p' : Layers RibbonLayer L L'}
    (m : pathValue D p ⟶ pathValue D p') :
    (Layer.of (RibbonLayer.cup L)).eval (letterValue D) (fun g => layerValue D g) ◁
        liftOneCell letter m ≫ (cupPass D p').hom =
      (cupPass D p).hom ≫
        m ▷ (Layer.of (RibbonLayer.cup L')).eval (letterValue D) (fun g => layerValue D g) := by
  have hn : m ▷ Forest.cupHead D.unit (nest (letterValue D) L') ≫
      (Forest.cupHeadNat D.unit (pathValue D p')).hom =
        (Forest.cupHeadNat D.unit (pathValue D p)).hom ≫
          Forest.cupHead D.unit (nest (letterValue D) L) ◁ tensorHom₂ (𝟙 (𝟙 D.obj)) m :=
    Forest.cupHeadNat_natural ..
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at hn
  simp only [cupPass, liftOneCell, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Bicategory.whiskerLeft_comp, Category.assoc]
  simp only [whiskerLeft_inv_hom_assoc]
  rw [whisker_exchange_assoc]
  slice_lhs 3 4 => rw [← hn]
  simp only [Category.assoc, whisker_exchange]

/-- A cell between two scans which pass a cell. -/
theorem conjugateCell_pass_stages {B : Type u₁} [Bicategory.{w, v} B] {a' b' c : B}
    {M M' N N' S S' : a' ⟶ c} {P Q : a' ⟶ b'} {C V : b' ⟶ c} (iP : M ≅ N) (jP : N ≅ P ≫ V)
    (iQ : M' ≅ N') (jQ : N' ≅ Q ≫ V) (g : M ⟶ M') (m : P ⟶ Q) (k : V ≅ C)
    (zP : P ≫ C ≅ S) (zQ : Q ≫ C ≅ S')
    (e : g ≫ iQ.hom ≫ jQ.hom = iP.hom ≫ jP.hom ≫ m ▷ V) :
    (iP ≪≫ jP ≪≫ whiskerLeftIso P k ≪≫ zP).inv ≫ g ≫
        (iQ ≪≫ jQ ≪≫ whiskerLeftIso Q k ≪≫ zQ).hom =
      zP.inv ≫ m ▷ C ≫ zQ.hom := by
  simp only [Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv, whiskerLeftIso_hom, Category.assoc]
  rw [reassoc_of% e, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, ← whisker_exchange_assoc,
    whiskerLeft_inv_hom_assoc]

/-- **A cell with a letter in front, behind a cup, has the conjugate of the cell.** -/
theorem conjugateCell_cupBehind (hN : IsHeadNatural D) {q : ℕ} {L L' : List PUnit.{u + 1}}
    {p p' : Layers RibbonLayer L L'} (m : pathValue D p ⟶ pathValue D p') (a : Fin q)
    (c : NestColouring q L') (ps : List (Fin q × Fin q)) :
    HEq (conjugateCell (p := .cons (.of (.cup L)) (p.lift letter))
        (q := .cons (.of (.cup L)) (p'.lift letter))
        ((Layer.of (RibbonLayer.cup L)).eval (letterValue D) (fun g => layerValue D g) ◁
          liftOneCell letter m) (⟨q, (a, c), ps⟩ : State (letter :: L')))
      (conjugateCell m (⟨q, c, ps⟩ : State L')) := by
  have hp := pathCell_cupBehind hN p a c ps
  have hq := pathCell_cupBehind hN p' a c ps
  have key : ∀ (zp : Σ s : State L, pathValue D (.cons (.of (.cup L)) (p.lift letter)) ≫
        (⟨q, (a, c), ps⟩ : State (letter :: L')).value D ≅ s.value D)
      (zq : Σ s : State L, pathValue D (.cons (.of (.cup L)) (p'.lift letter)) ≫
        (⟨q, (a, c), ps⟩ : State (letter :: L')).value D ≅ s.value D),
      zp = ⟨scanPath p ⟨q, c, ps⟩, whiskerRightIso (cupPass D p) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (stateCell D (.of (.cup L')) (⟨q, (a, c), ps⟩ : State (letter :: L'))) ≪≫
          pathCell D p ⟨q, c, ps⟩⟩ →
      zq = ⟨scanPath p' ⟨q, c, ps⟩, whiskerRightIso (cupPass D p') _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (stateCell D (.of (.cup L')) (⟨q, (a, c), ps⟩ : State (letter :: L'))) ≪≫
          pathCell D p' ⟨q, c, ps⟩⟩ →
      HEq (zp.2.inv ≫ ((Layer.of (RibbonLayer.cup L)).eval (letterValue D)
          (fun g => layerValue D g) ◁ liftOneCell letter m) ▷ _ ≫ zq.2.hom)
        (conjugateCell m (⟨q, c, ps⟩ : State L')) := by
    rintro _ _ rfl rfl
    refine heq_of_eq ?_
    have e := congrArg (fun x => x ▷ (⟨q, (a, c), ps⟩ : State (letter :: L')).value D)
      (cupPass_natural m)
    simp only [comp_whiskerRight] at e
    let v := (⟨q, (a, c), ps⟩ : State (letter :: L')).value D
    refine conjugateCell_pass_stages (whiskerRightIso (cupPass D p) v) (α_ _ _ _)
      (whiskerRightIso (cupPass D p') v) (α_ _ _ _) _ m _ _ _ ?_
    rw [whiskerRightIso_hom, whiskerRightIso_hom, reassoc_of% e, associator_naturality_left]
  exact key _ _ hp hq

end BordismPresentation.Push
