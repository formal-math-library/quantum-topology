/-
The moves of exchanges are tracked.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.OpenSteps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.MonodromyPlanar
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PairExchange
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Flip
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.ThreeExchanges
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.MapSquare
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PassAct
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.ExchangeMoves

/-!
# The moves of exchanges are tracked

The scans of the two paths of a move of exchanges on an open forest differ by the units of the
effects and, for two opposite exchanges of letters of one colour, by the monodromy, a planar loop.
So the moves are tracked both ways.

## Main results

* `Push.isInvertible_involution`, `Push.isInvertible_slide`, `Push.isInvertible_braid`.
* `Push.isPassNatural_keep`, `Push.isPassNatural_colour`, `Push.isPassNatural_pair`: effects
  which commute with passages.
* `Push.isPassSlide_of_isNatural`: passages go along actions.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers Move swapHead swapHeadInvolution
  swapHeadNat tensorHom tensorIso compTensorLeft tensorId)

noncomputable section

namespace BordismPresentation.Push

section Abstract

variable {B : Type u₁} [Bicategory.{w, v} B] {W W' X X' : B}

/-- Two squares of keeping layers which cancel up to a loop, read from the empty path. -/
theorem openConjugate_cancel {s t : W ⟶ W} {O O' : W ⟶ X} (Ss : s ≫ O' ≅ O) (St : t ≫ O ≅ O')
    (I : s ≫ t ≅ 𝟙 W) (y : O ≅ O)
    (h : s ◁ St.hom ≫ Ss.hom = (α_ s t O).inv ≫ I.hom ▷ O ≫ (λ_ O).hom ≫ y.hom) :
    (BicatSquare.comp (v := O') (Ss ≪≫ (ρ_ O).symm : BicatSquare O O' s (𝟙 X))
        (BicatSquare.comp (Iso.trans St (ρ_ O').symm : BicatSquare O' O t (𝟙 X))
          (BicatSquare.idSides O))).inv ≫
        (whiskerLeftIso s (ρ_ t) ≪≫ I).hom ▷ O ≫ (BicatSquare.idSides O).hom =
      y.inv ▷ (𝟙 X ≫ 𝟙 X ≫ 𝟙 X) ≫
        O ◁ (λ_ (𝟙 X ≫ 𝟙 X) ≪≫ λ_ (𝟙 X)).hom := by
  have h' : I.hom ▷ O ≫ (λ_ O).hom =
      (α_ s t O).hom ≫ s ◁ St.hom ≫ Ss.hom ≫ y.inv := by
    rw [reassoc_of% h, y.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ Ss.inv ⊗≫ s ◁ St.inv ⊗≫ (I.hom ▷ O ≫ (λ_ O).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ Ss.inv ⊗≫ s ◁ (St.inv ≫ St.hom) ⊗≫ Ss.hom ⊗≫ y.inv ⊗≫ 𝟙 _ := by
      rw [h']; bicategory
    _ = 𝟙 _ ⊗≫ (Ss.inv ≫ Ss.hom) ⊗≫ y.inv ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The scans of the two paths of a slide which commute with the squares differ by units. -/
theorem openConjugate_slide {s : W ⟶ W} {t : W' ⟶ W'} {f g : W ⟶ W'} {O O₁ : W ⟶ X}
    {O₂ O₃ : W' ⟶ X'} {E : X ⟶ X'} (Ss : s ≫ O₁ ≅ O) (Sf : g ≫ O₃ ≅ O₁ ≫ E)
    (St : t ≫ O₃ ≅ O₂) (Sg : f ≫ O₂ ≅ O ≫ E) (N : f ≫ t ≅ s ≫ g)
    (h : f ◁ St.hom ≫ Sg.hom = (α_ f t O₃).inv ≫ N.hom ▷ O₃ ≫ (α_ s g O₃).hom ≫
      s ◁ Sf.hom ≫ (α_ s O₁ E).inv ≫ Ss.hom ▷ E) :
    (BicatSquare.comp (v := O₁) (Ss ≪≫ (ρ_ O).symm : BicatSquare O O₁ s (𝟙 X))
        (BicatSquare.comp (Sf : BicatSquare O₁ O₃ g E) (BicatSquare.idSides O₃))).inv ≫
        (whiskerLeftIso s (ρ_ g) ≪≫ N.symm ≪≫ whiskerLeftIso f (ρ_ t).symm).hom ▷ O₃ ≫
        (BicatSquare.comp (Sg : BicatSquare O O₂ f E)
          (BicatSquare.comp (Iso.trans St (ρ_ O₂).symm : BicatSquare O₂ O₃ t (𝟙 X'))
            (BicatSquare.idSides O₃))).hom =
      (Iso.refl O).hom ▷ (𝟙 X ≫ E ≫ 𝟙 X') ≫
        O ◁ (λ_ (E ≫ 𝟙 X') ≪≫ whiskerLeftIso E (λ_ (𝟙 X')).symm).hom := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ Ss.inv ▷ E ⊗≫ s ◁ Sf.inv ⊗≫ N.inv ▷ O₃ ⊗≫ (f ◁ St.hom ≫ Sg.hom) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ Ss.inv ▷ E ⊗≫ s ◁ Sf.inv ⊗≫ (N.inv ≫ N.hom) ▷ O₃ ⊗≫ s ◁ Sf.hom ⊗≫
          Ss.hom ▷ E ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ Ss.inv ▷ E ⊗≫ s ◁ (Sf.inv ≫ Sf.hom) ⊗≫ Ss.hom ▷ E ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (Ss.inv ≫ Ss.hom) ▷ E ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The scans of two paths of three layers with natural composites agree. -/
theorem openConjugate_three {s₁ s₂ s₃ t₁ t₂ t₃ : W ⟶ W} {O O₁ O₂ O₃ P₁ P₂ : W ⟶ X}
    {C₁ : BicatSquare O O₁ s₁ (𝟙 X)} {C₂ : BicatSquare O₁ O₂ s₂ (𝟙 X)}
    {C₃ : BicatSquare O₂ O₃ s₃ (𝟙 X)} {D₁ : BicatSquare O P₁ t₁ (𝟙 X)}
    {D₂ : BicatSquare P₁ P₂ t₂ (𝟙 X)} {D₃ : BicatSquare P₂ O₃ t₃ (𝟙 X)}
    (I : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂ ≫ t₃)
    (h : BicatSquare.IsNatural (BicatSquare.comp C₁ (BicatSquare.comp C₂ C₃))
      (BicatSquare.comp D₁ (BicatSquare.comp D₂ D₃)) I.hom (𝟙 _)) :
    (BicatSquare.comp C₁ (BicatSquare.comp C₂ (BicatSquare.comp C₃
        (BicatSquare.idSides O₃)))).inv ≫
        (whiskerLeftIso s₁ (whiskerLeftIso s₂ (ρ_ s₃)) ≪≫ I ≪≫
          whiskerLeftIso t₁ (whiskerLeftIso t₂ (ρ_ t₃).symm)).hom ▷ O₃ ≫
        (BicatSquare.comp D₁ (BicatSquare.comp D₂ (BicatSquare.comp D₃
          (BicatSquare.idSides O₃)))).hom =
      (Iso.refl O).hom ▷ (𝟙 X ≫ 𝟙 X ≫ 𝟙 X ≫ 𝟙 X) ≫ O ◁ (Iso.refl _).hom := by
  simp only [BicatSquare.IsNatural, Bicategory.whiskerLeft_id, Category.comp_id] at h
  generalize hC : BicatSquare.comp C₁ (BicatSquare.comp C₂ C₃) = C at h
  have eC : (BicatSquare.comp C₁ (BicatSquare.comp C₂ (BicatSquare.comp C₃
      (BicatSquare.idSides O₃)))).inv = 𝟙 _ ⊗≫ C.inv ⊗≫ 𝟙 _ := by
    subst hC; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
  generalize hD : BicatSquare.comp D₁ (BicatSquare.comp D₂ D₃) = E at h
  have eD : (BicatSquare.comp D₁ (BicatSquare.comp D₂ (BicatSquare.comp D₃
      (BicatSquare.idSides O₃)))).hom = 𝟙 _ ⊗≫ E.hom ⊗≫ 𝟙 _ := by
    subst hD; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
  rw [eC, eD]
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ C.inv ⊗≫ (I.hom ▷ O₃ ≫ E.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (C.inv ≫ C.hom) ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end Abstract

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- Exchanges commute with two lifts of a cell which changes the slots, in cells. -/
theorem exchangeCell_slide {q r : ℕ} {L L' : List PUnit.{u + 1}}
    {f : nest (letterValue D) L ⟶ nest (letterValue D) L'}
    {H : Forest.slots D.obj q ⟶ Forest.slots D.obj r} {cs : NestColouring q L}
    {cs' : NestColouring r L'} {c d : Fin q} {c' d' : Fin r}
    {p : Forest.Carries (Forest.shift (Forest.act D.mul q c)) (Forest.act D.mul q c)
      (Forest.act D.mul q d)}
    {p' : Forest.Carries (Forest.shift (Forest.act D.mul r c')) (Forest.act D.mul r c')
      (Forest.act D.mul r d')}
    (s : BicatSquare (Forest.openForest D.mul D.unit q cs) (Forest.openForest D.mul D.unit r cs')
      f H)
    (e : Forest.Carries (Forest.act D.mul q c) (Forest.act D.mul r c') H)
    (e' : Forest.Carries (Forest.act D.mul q d) (Forest.act D.mul r d') H)
    (hp : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj)) e') e)
      (BicatSquare.paste e.shift e') p p') :
    tensorHom (𝟙 D.obj) (tensorHom (𝟙 D.obj) f) ◁ (Forest.exchangeCell (i := D.unit) p' cs').hom ≫
        (Forest.liftCellMap (i := D.unit) (L := PUnit.unit :: L) (L' := PUnit.unit :: L')
          (cs := (d', cs')) (cs' := (d, cs)) (f := tensorHom (𝟙 D.obj) f) c' e
          (Forest.liftCellMap (i := D.unit) d' e' s)).hom =
      (α_ _ _ _).inv ≫ (swapHeadNat (𝟙 D.obj) (𝟙 D.obj) f).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        swapHead D.obj D.obj _ ◁ (Forest.liftCellMap (i := D.unit) (L := PUnit.unit :: L)
          (L' := PUnit.unit :: L') (cs := (c', cs')) (cs' := (c, cs)) (f := tensorHom (𝟙 D.obj) f)
          d' e'
          (Forest.liftCellMap (i := D.unit) c' e s)).hom ≫
        (α_ _ _ _).inv ≫ (Forest.exchangeCell (i := D.unit) p cs).hom ▷ H := by
  have hc := Forest.isCompatible_exchangeCell (i := D.unit) (s := s) e e' hp
  simp only [BicatSquare.IsCompatible] at hc
  rw [liftCellMap_eq_stepSquare, liftCellMap_eq_stepSquare, liftCellMap_eq_stepSquare,
    liftCellMap_eq_stepSquare]
  refine hc.trans ?_
  simp

/-- A cell of paths is tracked both ways when on each open forest it is a planar loop followed by
an agreement of effects. -/
theorem isInvertible_of_openConjugate {L L' : List PUnit.{u + 1}}
    {p p' : Layers RibbonLayer L L'} (m : pathValue D p ≅ pathValue D p')
    (hm : ∀ (q : ℕ) (c : NestColouring q L'), IsOpenStep D (openConjugate m.hom c)) :
    IsInvertible (Tracked.{w, v, u₁, u} (Step D)) m := by
  refine tracked_of_openSteps m fun q c => ⟨hm q c, ?_⟩
  have e : openConjugate m.inv c ≫ openConjugate m.hom c = 𝟙 _ := by
    simp [openConjugate]
  suffices key : ∀ (s s' : PathScanned q L) (z : s.value D ⟶ s'.value D)
      (z' : s'.value D ⟶ s.value D), IsOpenStep D z → z' ≫ z = 𝟙 _ → IsOpenStep D z' from
    key _ _ _ _ (hm q c) e
  intro s s' z z' hz e
  cases hz with
  | @mk p L E E' φ col w hφ hw =>
    have e' : z' = w.inv ▷ E'.hom D ≫ _ ◁ φ.inv := by
      rw [← openStep_inv φ w, Iso.trans_inv, ← Category.id_comp (_ ≫ _), ← e]
      simp [whiskerLeftIso, whiskerRightIso]
    exact e' ▸ IsOpenStep.mk (φ := φ.symm) (w := w.symm) hφ.symm hw.symm

/-- An effect past a kept one. -/
theorem effectsAgree_keepSlide {q p : ℕ} (e : Effect q p) :
    EffectsAgree D ((Effects.nil.snoc e).snoc .keep) ((Effects.nil.snoc .keep).snoc e)
      (λ_ (e.hom D ≫ 𝟙 _) ≪≫ whiskerLeftIso (e.hom D) (λ_ (𝟙 _)).symm) where
  carries c := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact ((Forest.respects_leftUnitor ((e.carries D c).comp (Forest.Carries.id _))).trans
      ((Forest.respects_leftUnitor (Forest.Carries.id (Forest.act D.mul q c))).symm.whiskerLeft
        (e.carries D c))).changeSides_eq
  drop ps := by
    refine Sigma.ext rfl (heq_of_eq (Iso.ext ?_))
    simp [Effects.dropIso, Effects.hom, Effects.pairs, Effect.dropIso, Effect.hom, Effect.pairs]
    bicategory

/-- Two kept effects are none. -/
theorem effectsAgree_keepTwice (q : ℕ) :
    EffectsAgree D ((Effects.nil.snoc .keep).snoc .keep) (Effects.nil (q := q))
      (λ_ (𝟙 _ ≫ 𝟙 (Forest.slots D.obj q)) ≪≫ λ_ (𝟙 _)) where
  carries c := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact ((Forest.respects_leftUnitor _).trans
      (Forest.respects_leftUnitor (Forest.Carries.id (Forest.act D.mul q c)))).changeSides_eq
  drop ps := by
    refine Sigma.ext rfl (heq_of_eq (Iso.ext ?_))
    simp [Effects.dropIso, Effects.hom, Effects.pairs, Effect.dropIso, Effect.hom, Effect.pairs]
    bicategory

/-- Two opposite exchanges cancel up to a planar loop. -/
theorem isInvertible_involution
    (hb : BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist)
    (L : List PUnit.{u + 1}) :
    IsInvertible (Tracked.{w, v, u₁, u} (Step D))
      ((Move.involution (G := RibbonLayer) letter letter L).eval (letterValue D)
        fun g => layerValue D g) := by
  refine isInvertible_of_openConjugate _ fun q c => ?_
  obtain ⟨a, b, cs⟩ := c
  obtain ⟨y, hy, e⟩ : ∃ y, IsOpenPlanar D (L := letter :: letter :: L) (a, b, cs) y ∧
      swapHead D.obj D.obj (nest (letterValue D) L) ◁
          (Forest.exchangeCell (i := D.unit) (Forest.pass D.mul D.assoc D.braid q b a) cs).hom ≫
        (Forest.exchangeCell (Forest.pass D.mul D.assoc D.braid q a b) cs).hom =
      (α_ _ _ _).inv ≫
        (swapHeadInvolution D.obj D.obj (nest (letterValue D) L)).hom ▷ _ ≫ (λ_ _).hom ≫ y.hom := by
    by_cases hab : a = b
    · subst hab
      obtain ⟨y, hy, e⟩ := exists_isOpenPlanar_selfLoop D hb a cs
      refine ⟨y, hy, ?_⟩
      rw [e]
      simp only [Forest.pass, ↓reduceDIte]
      exact Forest.exchangeCell_self D.mul D.braid D.assoc a cs
    · refine ⟨Iso.refl _, .refl _, ?_⟩
      simp only [Forest.pass, hab, Ne.symm hab, ↓reduceDIte]
      rw [Forest.passDistinct_symm D.mul a b hab]
      refine (Forest.exchangeCell_flip _ cs).trans ?_
      simp
  exact (congrArg (IsOpenStep D) (openConjugate_cancel
    (Forest.exchangeCell (Forest.pass D.mul D.assoc D.braid q a b) cs)
    (Forest.exchangeCell (Forest.pass D.mul D.assoc D.braid q b a) cs)
    (swapHeadInvolution D.obj D.obj (nest (letterValue D) L)) y e)).mpr
    (IsOpenStep.mk (w := y.symm) (effectsAgree_keepTwice q) hy.symm)

/-- Carried squares of an effect commute with passages. -/
def Effect.IsPassNatural {q p : ℕ} (D : ModularObjectData N) (e : Effect q p) : Prop :=
  ∀ c d : Fin q, BicatSquare.IsCompatible
    (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj)) (e.carries D d))
      (e.carries D c))
    (BicatSquare.paste (e.carries D c).shift (e.carries D d))
    (Forest.pass D.mul D.assoc D.braid p (e.shift c) (e.shift d))
    (Forest.pass D.mul D.assoc D.braid q c d)

/-- Kept colours commute with passages. -/
theorem isPassNatural_keep (q : ℕ) : (Effect.keep : Effect q q).IsPassNatural D :=
  fun _ _ => isCompatible_carriesId_pass _

/-- A new colour commutes with passages. -/
theorem isPassNatural_colour (q : ℕ) : (Effect.colour : Effect q (q + 1)).IsPassNatural D := by
  intro c d
  rw [show Forest.pass D.mul D.assoc D.braid (q + 1) (Effect.colour.shift c)
      (Effect.colour.shift d) = _ from Forest.pass_succ_succ D.mul D.braid D.assoc q c d]
  exact Forest.isCompatible_capPass D.counit (Forest.pass D.mul D.assoc D.braid q c d)

/-- An exchange slides past a layer whose effect commutes with passages. -/
theorem isInvertible_slide {L L' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L')
    (he : ∀ {q : ℕ} (c : NestColouring q L'), (scanAct f c).effect.IsPassNatural D) :
    IsInvertible (Tracked.{w, v, u₁, u} (Step D))
      ((Move.slide letter letter f).eval (letterValue D) fun g => layerValue D g) := by
  refine isInvertible_of_openConjugate _ fun q c => ?_
  obtain ⟨a, b, cs⟩ := c
  dsimp only [openConjugate, pathOpenCell, pathScan, scanAct, scanActCell, Move.eval]
  exact (congrArg (IsOpenStep D) (openConjugate_slide _ _ _ _ _
    (exchangeCell_slide (scanActCell D f cs) ((scanAct f cs).effect.carries D b)
      ((scanAct f cs).effect.carries D a) (he cs b a)))).mpr
    (IsOpenStep.mk (w := Iso.refl _) (effectsAgree_keepSlide _) (.refl _))

/-- The passage of two colours goes along the action of every colour to their passage. -/
def IsPassSlide (D : ModularObjectData N) : Prop :=
  ∀ (q : ℕ) (c d e : Fin q), BicatSquare.IsCompatible
    (BicatSquare.paste
      (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj)) (Forest.pass D.mul D.assoc D.braid q d e))
      (Forest.pass D.mul D.assoc D.braid q c e))
    (BicatSquare.paste (Forest.pass D.mul D.assoc D.braid q c e).shift
      (Forest.pass D.mul D.assoc D.braid q d e))
    (Forest.pass D.mul D.assoc D.braid (q + 1) c.succ d.succ)
    (Forest.pass D.mul D.assoc D.braid q c d)

/-- Passages go along the action of every colour when transpositions and joins are natural. -/
theorem isPassSlide_of_isNatural
    (ht : ∀ n, (Forest.ColourMap.transpose (m := D.mul) n).IsNatural D.assoc D.leftUnit)
    (hj : ∀ n, (Forest.ColourMap.join D.assoc D.braid n).IsNatural D.assoc D.leftUnit) :
    IsPassSlide D :=
  fun q c d e => Forest.isCompatible_pass_act D.mul D.assoc D.braid ht hj q e c d

/-- Three exchanges and three in the other order are related by a tracked cell. -/
theorem isInvertible_braid (hY : IsPassSlide D) (L : List PUnit.{u + 1}) :
    IsInvertible (Tracked.{w, v, u₁, u} (Step D))
      ((Move.braid (G := RibbonLayer) letter letter letter L).eval (letterValue D)
        fun g => layerValue D g) := by
  refine isInvertible_of_openConjugate _ fun q c => ?_
  obtain ⟨e, b, a, cs⟩ := c
  have hp := hY q a b e
  have hp := (Forest.pass_succ_succ D.mul D.braid D.assoc q a b) ▸ hp
  have h := Forest.threeExchanges_forest (i := D.unit) cs hp
  dsimp only [openConjugate, pathOpenCell, pathScan, scanAct, scanActCell, Move.eval]
  rw [liftCellMap_eq_stepSquare, liftCellMap_eq_stepSquare, liftCellMap_eq_stepSquare]
  exact (congrArg (IsOpenStep D) (openConjugate_three _ h)).mpr
    (IsOpenStep.mk (w := Iso.refl _) (effectsAgree_refl D _) (.refl _))

/-- A pair commutes with passages, as passages go along the action of every colour. -/
theorem isPassNatural_pair (hY : IsPassSlide D) {q : ℕ} (a b : Fin q) :
    (Effect.pair a b).IsPassNatural D := by
  intro c d
  have h := fun e => (Forest.pass_succ_succ D.mul D.braid D.assoc q c d) ▸ hY q c d e
  dsimp only [Effect.carries, Effect.shift, Effect.hom]
  exact Forest.isCompatible_pairCarriesOf_pass (D.unit ≫ D.comul) (h a) (h b)

end BordismPresentation.Push
