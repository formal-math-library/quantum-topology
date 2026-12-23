/-
Interchanges of pants, cups and pairs with the layers behind their letters are tracked.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.LayerHeadCells
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.InterchangeScan
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.OpenShifts
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PairExchange

/-!
# Interchanges at the head are tracked

Pants or a cup at the head and a layer behind their letters scan in either order to the same
colouring and the same effect, since the effect commutes with the merge and with the absorption of
a cup.  On open forests the interchange is then only a change of units, so it is tracked.

## Main definitions

* `Push.IsHeadNatural`: the effects commute with merges, absorptions and passages.

## Main results

* `Push.hasInterchanges_pants`, `Push.hasInterchanges_cup`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalComputad (Word LayerReading)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorIso compTensorLeft_comp_id
  tensorIso_refl tensorHom)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- Every effect commutes with the merge and the passages of the colours present before it and
with the absorption of a cup by each. -/
structure IsHeadNatural : Prop where
  /-- The merge. -/
  merge {q p : ℕ} (e : Effect q p) (c : Fin q) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj)) (e.carries D c))
        (e.carries D c))
      (BicatSquare.paste (Forest.pantsHeadNat D.mul (e.hom D)) (e.carries D c))
      (Forest.merge D.mul D.assoc p (e.shift c)) (Forest.merge D.mul D.assoc q c)
  /-- The absorption. -/
  absorb {q p : ℕ} (e : Effect q p) (c : Fin q) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (Forest.cupHeadNat D.unit (e.hom D)) (e.carries D c))
      (BicatSquare.id (e.hom D))
      (Forest.absorb D.mul D.leftUnit p (e.shift c)) (Forest.absorb D.mul D.leftUnit q c)
  /-- The passages. -/
  pass {q p : ℕ} (e : Effect q p) (c d : Fin q) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj)) (e.carries D d))
        (e.carries D c))
      (BicatSquare.paste (e.carries D c).shift (e.carries D d))
      (Forest.pass D.mul D.assoc D.braid p (e.shift c) (e.shift d))
      (Forest.pass D.mul D.assoc D.braid q c d)

variable {D}

/-- Compatible cells without effects, with the units of the slots added. -/
theorem keepCells_eq {B : Type u₁} [Bicategory.{w, v} B] {P₀ P₁ Q₀ Q₁ Sp Sq : B}
    {g₁ : P₀ ⟶ P₁} {g₁' : Q₀ ⟶ Q₁} {G : P₀ ⟶ Q₀} {F : P₁ ⟶ Q₁} {u₀ : P₀ ⟶ Sp} {u₁ : P₁ ⟶ Sp}
    {v₀ : Q₀ ⟶ Sq} {v₁ : Q₁ ⟶ Sq} {H : Sp ⟶ Sq} (X : BicatSquare g₁ g₁' G F)
    (M : g₁ ≫ u₁ ≅ u₀) (s₁ : F ≫ v₁ ≅ u₁ ≫ H) (M' : g₁' ≫ v₁ ≅ v₀) (s₂ : G ≫ v₀ ≅ u₀ ≫ H)
    (k : BicatSquare.IsCompatible (BicatSquare.paste X (s₁ : BicatSquare u₁ v₁ F H))
      (s₂ : BicatSquare u₀ v₀ G H) M M') :
    G ◁ (M' ≪≫ (ρ_ v₀).symm).hom ≫ (α_ G v₀ (𝟙 Sq)).inv ≫ s₂.hom ▷ 𝟙 Sq ≫
        (α_ u₀ H (𝟙 Sq)).hom =
      (α_ G g₁' v₁).inv ≫ X.hom ▷ v₁ ≫ (α_ g₁ F v₁).hom ≫ g₁ ◁ s₁.hom ≫ (α_ g₁ u₁ H).inv ≫
        (M ≪≫ (ρ_ u₀).symm).hom ▷ H ≫ (α_ u₀ (𝟙 Sp) H).hom ≫
          (whiskerLeftIso u₀ (λ_ H ≪≫ (ρ_ H).symm)).hom := by
  simp only [BicatSquare.IsCompatible] at k
  dsimp [whiskerLeftIso, whiskerRightIso] at k ⊢
  calc
    _ = 𝟙 _ ⊗≫ (G ◁ M'.hom ≫ s₂.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [k]; bicategory

/-- The tails after two effects, one of which keeps the slots, in either order. -/
theorem keepDrop_eq {B : Type u₁} [Bicategory.{w, v} B] {X Y Z : B} {H : X ⟶ Y} {t : Y ⟶ Z}
    {t' : X ⟶ Z} (d : H ≫ t ≅ t') :
    (whiskerRightIso (whiskerLeftIso (𝟙 X) (ρ_ H) ≪≫ (λ_ H ≪≫ (ρ_ H).symm) ≪≫
          whiskerLeftIso H (ρ_ (𝟙 Y)).symm).symm t ≪≫
        α_ (𝟙 X) (H ≫ 𝟙 Y) t ≪≫
          whiskerLeftIso (𝟙 X) (α_ H (𝟙 Y) t ≪≫ whiskerLeftIso H (λ_ t) ≪≫ d) ≪≫ λ_ t').hom =
      (α_ H (𝟙 Y ≫ 𝟙 Y) t ≪≫
        whiskerLeftIso H (α_ (𝟙 Y) (𝟙 Y) t ≪≫ whiskerLeftIso (𝟙 Y) (λ_ t) ≪≫ λ_ t) ≪≫ d).hom := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- Two exchanged effects, one of which keeps the slots, agree. -/
theorem effectsAgree_keep {q p : ℕ} (e : Effect q p) :
    EffectsAgree D ((Effects.nil.snoc e).snoc .keep) ((Effects.nil.snoc Effect.keep).snoc e)
      (whiskerLeftIso (𝟙 _) (ρ_ (e.hom D)) ≪≫ (λ_ (e.hom D) ≪≫ (ρ_ (e.hom D)).symm) ≪≫
        whiskerLeftIso (e.hom D) (ρ_ (𝟙 _)).symm) where
  carries c := by
    have h : Forest.Respects
        (whiskerLeftIso (𝟙 _) (ρ_ (e.hom D)) ≪≫ (λ_ (e.hom D) ≪≫ (ρ_ (e.hom D)).symm) ≪≫
          whiskerLeftIso (e.hom D) (ρ_ (𝟙 _)).symm)
        (Forest.Carries.comp (Forest.Carries.id _)
          ((e.carries D c).comp (Forest.Carries.id _)))
        ((e.carries D c).comp (Forest.Carries.comp (Forest.Carries.id _)
          (Forest.Carries.id _))) :=
      (Forest.Respects.whiskerLeft _ (Forest.respects_rightUnitor (e.carries D c))).trans
        (((Forest.respects_leftUnitor _).trans
            (Forest.respects_rightUnitor (e.carries D c)).symm).trans
          (Forest.Respects.whiskerLeft _ (Forest.respects_rightUnitor _).symm))
    exact Sigma.ext rfl (heq_of_eq (BicatSquare.IsNatural.changeSides_eq h))
  drop ps := by
    refine Sigma.ext rfl (heq_of_eq (Iso.ext ?_))
    exact keepDrop_eq (e.dropIso D ps)

/-- An iso between scans with agreeing effects is tracked both ways. -/
theorem isOpenShift_of_agree {q p : ℕ} {L L' : List PUnit.{u + 1}}
    {x y : Layers RibbonLayer L L'} {m : pathValue D x ≅ pathValue D y} {c : NestColouring q L'}
    {E E' : Effects q p} {col : NestColouring p L} {φ : E.hom D ≅ E'.hom D}
    (hx : pathScan x c = ⟨p, E, col⟩) (hy : pathScan y c = ⟨p, E', col⟩)
    (hφ : EffectsAgree D E E' φ)
    (h : HEq (openConjugate m.hom c)
      (whiskerLeftIso (Forest.openForest D.mul D.unit p col) φ).hom) :
    IsOpenShift D (openConjugate m.hom c) ∧ IsOpenShift D (openConjugate m.inv c) := by
  revert h
  suffices key : ∀ (X : (pathScan x c).value D ≅ (pathScan y c).value D),
      openConjugate m.hom c = X.hom → IsOpenShift D X.hom → IsOpenShift D X.inv →
      IsOpenShift D (openConjugate m.hom c) ∧ IsOpenShift D (openConjugate m.inv c) by
    intro h
    have aux : ∀ s s', s = (⟨p, E, col⟩ : PathScanned q L) →
        s' = (⟨p, E', col⟩ : PathScanned q L) → ∀ z : s.value D ⟶ s'.value D,
        HEq z (whiskerLeftIso (Forest.openForest D.mul D.unit p col) φ).hom →
        ∃ X : s.value D ≅ s'.value D,
          z = X.hom ∧ IsOpenShift D X.hom ∧ IsOpenShift D X.inv := by
      rintro _ _ rfl rfl z hz
      refine ⟨_, eq_of_heq hz, .step ?_, .step ?_⟩
      · convert IsOpenStep.mk (D := D) (col := col) hφ (.refl col) using 1
        simp
      · convert IsOpenStep.mk (D := D) (col := col) hφ.symm (.refl col) using 1
        simp
    obtain ⟨X, e, h₁, h₂⟩ := aux _ _ hx hy _ h
    exact key X e h₁ h₂
  intro X e h₁ h₂
  exact ⟨e ▸ h₁, openConjugate_inv m e ▸ h₂⟩

/-- Three cells behind one 1-cell. -/
theorem whiskerLeftIso_trans₃ {B : Type u₁} [Bicategory.{w, v} B] {a b c : B} (u : a ⟶ b)
    {g h k n : b ⟶ c} (α : g ≅ h) (β : h ≅ k) (γ : k ≅ n) :
    whiskerLeftIso u (α ≪≫ β ≪≫ γ) =
      whiskerLeftIso u α ≪≫ whiskerLeftIso u β ≪≫ whiskerLeftIso u γ := by
  ext
  simp

/-- A comparison undone in front of a cell. -/
theorem whiskerRightIso_self_symm {B : Type u₁} [Bicategory.{w, v} B] {a b c : B}
    {h h' : a ⟶ b} (r : h ≅ h') (g : b ⟶ c) {k : a ⟶ c} (C : h ≫ g ≅ k) :
    whiskerRightIso (r ≪≫ r.symm).symm g ≪≫ C = C := by
  ext
  simp

/-- Two letters in front of the unit of a layer. -/
theorem tensorIso_lift_trans {M : Type u₁} [Bicategory.{w, v} M]
    [Canon.SymmetricMonoidalBicategory M] {a b c : M}
    {W : Canon.SymmetricMonoidalBicategoryData.tensorObj a b ⟶
      Canon.SymmetricMonoidalBicategoryData.tensorObj a c}
    {F F₁ F₂ : b ⟶ c} (s : F ≅ F₁) (r : W ≅ tensorHom (𝟙 a) F₁) (s' : F₁ ≅ F₂) :
    (r ≪≫ tensorIso (Iso.refl _) s.symm) ≪≫ tensorIso (Iso.refl _) (s ≪≫ s') =
      r ≪≫ tensorIso (Iso.refl _) s' := by
  rw [Iso.trans_assoc, Forest.tensorIso_trans_tensorIso, Iso.refl_trans, Iso.symm_self_id_assoc]

/-- A layer and one behind its letter, with the unit in front. -/
theorem evalLift_single_eq {L L' : List PUnit.{u + 1}} (l : Layer RibbonLayer L L') :
    (Layers.single l).evalLift (letterValue D) (fun g => layerValue D g) letter =
      ρ_ _ ≪≫ tensorIso (Iso.refl _)
        (ρ_ (l.eval (letterValue D) fun g => layerValue D g)).symm :=
  Iso.ext ((Iso.eq_comp_inv (tensorIso (Iso.refl _) (ρ_ _))).2
    ((Category.assoc _ _ _).trans (compTensorLeft_comp_id _ _)))

/-- The interchange of pants scans, on open forests, to the agreement of the effects. -/
theorem openConjugate_interchange_pants (hN : IsHeadNatural D) {L L' : List PUnit.{u + 1}}
    (l : Layer RibbonLayer L L') {q : ℕ} (x : Fin q) (cs : NestColouring q L') :
    openConjugate (p := ((pantsReading D).path L).append
          ((circle : Word PUnit.{u + 1}).liftLayers (Layers.single l)))
        (p' := (Word.liftLayers (.tensor circle circle) (Layers.single l)).append
          ((pantsReading D).path L'))
        (((pantsReading D).path L).evalAppend (letterValue D) (fun f => layerValue D f) _ ≪≫
          LayerReading.exchange ((pantsReading D).square L) ((pantsReading D).square L')
            (Layers.single l) ≪≫
          ((Word.liftLayers (.tensor circle circle) (Layers.single l)).evalAppend (letterValue D)
            (fun f => layerValue D f) ((pantsReading D).path L')).symm).hom
        ((x, cs) : NestColouring q (letter :: L')) =
      (whiskerLeftIso (Forest.openForest D.mul D.unit (scanAct l cs).count
          (L := letter :: letter :: L)
          ((scanAct l cs).effect.shift x, (scanAct l cs).effect.shift x, (scanAct l cs).colouring))
        (whiskerLeftIso (𝟙 _) (ρ_ ((scanAct l cs).effect.hom D)) ≪≫
          (λ_ ((scanAct l cs).effect.hom D) ≪≫ (ρ_ ((scanAct l cs).effect.hom D)).symm) ≪≫
          whiskerLeftIso ((scanAct l cs).effect.hom D) (ρ_ (𝟙 _)).symm)).hom := by
  let e := (scanAct l cs).effect
  rw [exchange_pants_head]
  let f := l.eval (letterValue D) fun g => layerValue D g
  let S : (f ≫ 𝟙 _) ≫ Forest.openForest D.mul D.unit q cs ≅
      Forest.openForest D.mul D.unit (scanAct l cs).count (scanAct l cs).colouring ≫ e.hom D :=
    whiskerRightIso (ρ_ f) _ ≪≫ scanActCell D l cs
  change openConjugate (p := .cons (.of (.pants L)) (.cons (.cons letter l) (.nil _)))
    (p' := .cons (.cons letter (.cons letter l)) (.cons (.of (.pants L')) (.nil _))) _ (x, cs) = _
  dsimp only [openConjugate, pathOpenCell, scanActCell, scanRibbonCell, pathScan, scanAct,
    scanRibbon]
  refine (interchangeScan_eq (pantsLayerIso D L) (pantsLayerIso D L')
    (tensorIso (Iso.refl _) (ρ_ f).symm)
    (tensorIso (Iso.refl _) (tensorIso (Iso.refl _) (ρ_ f).symm))
    (Forest.pantsHeadNat D.mul (f ≫ 𝟙 _))
    (Forest.mergeCell D.assoc (e.shift x) (scanAct l cs).colouring ≪≫ (ρ_ _).symm)
    (Forest.liftCellMap x (e.carries D x) (scanActCell D l cs))
    (Forest.mergeCell D.assoc x cs ≪≫ (ρ_ _).symm)
    (Forest.liftCellMap (L := letter :: L) (L' := letter :: L')
      (cs := ((x, cs) : NestColouring q (letter :: L')))
      (cs' := ((e.shift x, (scanAct l cs).colouring) :
        NestColouring (scanAct l cs).count (letter :: L)))
      x (e.carries D x) (Forest.liftCellMap x (e.carries D x) (scanActCell D l cs)))
    (whiskerLeftIso _ (λ_ _ ≪≫ (ρ_ _).symm)) ?_ _ ?_).trans ?_
  · have h₁ := congrArg Iso.hom (liftCellMap_whiskerRight D (ρ_ f) (e.carries D x)
      (scanActCell D l cs))
    have h₂ := congrArg Iso.hom ((congrArg (Forest.liftCellMap x (e.carries D x))
      (liftCellMap_whiskerRight D (ρ_ f) (e.carries D x) (scanActCell D l cs))).trans
        (liftCellMap_whiskerRight D (L := letter :: L) (L' := letter :: L')
          (tensorIso (Iso.refl _) (ρ_ f)) (e.carries D x) _))
    refine (congrArg (fun z => _ ≫ _ ≫ z ▷ _ ≫ _) h₂.symm).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => _ ≫ _ ≫ _ ≫ _ ◁ z ≫ _) h₁)
    refine keepCells_eq _ _ (Forest.liftCellMap x (e.carries D x) S) _ _ ?_
    rw [liftCellMap_eq_stepSquare, liftCellMap_eq_stepSquare]
    exact Forest.isCompatible_mergeCell D.assoc (s := S) (e.carries D x) (hN.merge e x)
  · rw [evalLift_single_eq, show ((Layers.single l).lift letter).evalLift (letterValue D)
      (fun g => layerValue D g) letter = _ from evalLift_single_eq (Layer.cons letter l)]
    erw [tensorIso_lift_trans]
    simp only [Layers.evalAppend]
    rfl
  · exact congrArg Iso.hom (whiskerLeftIso_trans₃ _ _ _ _).symm

/-- The interchanges of pants are tracked. -/
theorem hasInterchanges_pants (hN : IsHeadNatural D) :
    HasInterchanges D
      (fun {_ _ _ _} m => IsInvertible (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) m)
      (pantsReading D) := by
  intro L L' l
  refine tracked_of_openShifts _ fun q c => ?_
  obtain ⟨x, cs⟩ := c
  exact isOpenShift_of_agree (E := (Effects.nil.snoc (scanAct l cs).effect).snoc .keep) rfl rfl
    (effectsAgree_keep _) (heq_of_eq (openConjugate_interchange_pants hN l x cs))

/-- The interchanges of cups are tracked. -/
theorem hasInterchanges_cup (hN : IsHeadNatural D) :
    HasInterchanges D
      (fun {_ _ _ _} m => IsInvertible (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) m)
      (cupReading D) := by
  intro L L' l
  refine tracked_of_openShifts _ fun q c => ?_
  obtain ⟨x, cs⟩ := c
  let e := (scanAct l cs).effect
  refine isOpenShift_of_agree (E := (Effects.nil.snoc e).snoc .keep) rfl rfl
    (effectsAgree_keep e) (heq_of_eq ?_)
  rw [exchange_cup_head]
  let f := l.eval (letterValue D) fun g => layerValue D g
  let S : (f ≫ 𝟙 _) ≫ Forest.openForest D.mul D.unit q cs ≅
      Forest.openForest D.mul D.unit (scanAct l cs).count (scanAct l cs).colouring ≫ e.hom D :=
    whiskerRightIso (ρ_ f) _ ≪≫ scanActCell D l cs
  change openConjugate (p := .cons (.of (.cup L)) (.cons (.cons letter l) (.nil _)))
    (p' := .cons l (.cons (.of (.cup L')) (.nil _))) _ (x, cs) = _
  dsimp only [openConjugate, pathOpenCell, scanActCell, scanRibbonCell, pathScan, scanAct,
    scanRibbon]
  refine (interchangeScan_eq (cupLayerIso D L) (cupLayerIso D L')
    (tensorIso (Iso.refl _) (ρ_ f).symm) (ρ_ f).symm
    (Forest.cupHeadNat D.unit (f ≫ 𝟙 _))
    (Forest.unitCell D.leftUnit (e.shift x) (scanAct l cs).colouring ≪≫ (ρ_ _).symm)
    (Forest.liftCellMap x (e.carries D x) (scanActCell D l cs))
    (Forest.unitCell D.leftUnit x cs ≪≫ (ρ_ _).symm)
    (scanActCell D l cs)
    (whiskerLeftIso _ (λ_ _ ≪≫ (ρ_ _).symm)) ?_ _ ?_).trans ?_
  · have h₁ := congrArg Iso.hom (liftCellMap_whiskerRight D (ρ_ f) (e.carries D x)
      (scanActCell D l cs))
    refine Eq.trans ?_ (congrArg (fun z => _ ≫ _ ≫ _ ≫ _ ◁ z ≫ _) h₁)
    refine keepCells_eq _ _ (Forest.liftCellMap x (e.carries D x) S) _ S ?_
    rw [liftCellMap_eq_stepSquare]
    exact Forest.isCompatible_unitCell D.leftUnit (s := S) (e.carries D x) (hN.absorb e x)
  · rw [evalLift_single_eq]
    simp only [Layers.evalAppend]
    refine congrArg (fun z => _ ≪≫ z ≪≫ _) ?_
    exact congrArg (fun z => _ ≪≫ _ ≪≫ _ ≪≫ z)
      (whiskerRightIso_self_symm (ρ_ f) _ _).symm
  · exact congrArg Iso.hom (whiskerLeftIso_trans₃ _ _ _ _).symm

end BordismPresentation.Push
