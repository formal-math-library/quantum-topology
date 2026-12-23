/-
The left Frobeniusator scans to trivial cells.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.FrameDefect
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Proofs.FrameSlideLinear
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PentagonHead
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.CellSteps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.Frame
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PairInterchange
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The left Frobeniusator scans exactly

Between paths of pants and at most one pair the interchanges and associativity scan to trivial
cells between equal states.  These structure cells give a cell of paths matching the left
Frobeniusator, so that cell scans to an identity of states and carries loops to loops unchanged.

## Main definitions

* `Push.IsEqStep`: a step which is an equality of states.
* `Push.IsExactLight`: a cell which scans to such steps if its paths have at most one pair and
  otherwise only pants.

## Main results

* `Push.exists_exact_frobeniusatorLeft`: the exact cell of the left Frobeniusator.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorIso)
open Canon.SymmetricMonoidalComputad (Word Sentence LayerReading)
open BordismPresentation.Planar

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- The scans on open forests of a cell between paths of two layers which scans to a trivial
cell. -/
theorem openConjugate_two {B : Type*} [Bicategory B] {X₃ X₂ X₁ Z : B} {f₁ f₃ P' E : X₃ ⟶ X₂}
    {f₂ P : X₂ ⟶ X₁} {O₁ : X₁ ⟶ Z} {O₂ : X₂ ⟶ Z} {O₃ : X₃ ⟶ Z} (K₁ : f₁ ≅ P') (K₃ : f₃ ≅ E)
    (K₂ : f₂ ≅ P) (μ : P ≫ O₁ ≅ O₂) (μ₁ : P' ≫ O₂ ≅ O₃) (μ₃ : E ≫ O₂ ≅ O₃)
    (A : E ≫ P ≅ P' ≫ P)
    (e : A.inv ▷ O₁ ≫ (α_ _ _ _).hom ≫ E ◁ μ.hom ≫ μ₃.hom =
      (α_ _ _ _).hom ≫ P' ◁ μ.hom ≫ μ₁.hom) :
    (BicatSquare.comp (whiskerRightIso K₁ O₂ ≪≫ μ₁ ≪≫ (ρ_ O₃).symm : BicatSquare O₃ O₂ f₁ (𝟙 Z))
        (BicatSquare.comp (whiskerRightIso K₂ O₁ ≪≫ μ ≪≫ (ρ_ O₂).symm : BicatSquare O₂ O₁ f₂ (𝟙 Z))
          (BicatSquare.idSides O₁))).inv ≫
      ((whiskerLeftIso f₁ (ρ_ f₂) ≪≫ whiskerRightIso K₁ f₂ ≪≫ whiskerLeftIso P' K₂) ≪≫ A.symm ≪≫
        whiskerRightIso K₃.symm P ≪≫ whiskerLeftIso f₃ (K₂.symm ≪≫ (ρ_ f₂).symm)).hom ▷ O₁ ≫
      (BicatSquare.comp (whiskerRightIso K₃ O₂ ≪≫ μ₃ ≪≫ (ρ_ O₃).symm : BicatSquare O₃ O₂ f₃ (𝟙 Z))
        (BicatSquare.comp (whiskerRightIso K₂ O₁ ≪≫ μ ≪≫ (ρ_ O₂).symm : BicatSquare O₂ O₁ f₂ (𝟙 Z))
          (BicatSquare.idSides O₁))).hom = O₃ ◁ (Iso.refl (𝟙 Z ≫ 𝟙 Z ≫ 𝟙 Z)).hom := by
  have h := conjugate_two_two (𝟙 Z) K₁ K₃ K₂ μ μ₁ μ₃ A e
  dsimp [whiskerLeftIso, whiskerRightIso] at h ⊢
  refine Eq.trans ?_ ((congrArg (fun z =>
    𝟙 (O₃ ≫ 𝟙 Z ≫ 𝟙 Z ≫ 𝟙 Z) ⊗≫ z ⊗≫ 𝟙 (O₃ ≫ 𝟙 Z ≫ 𝟙 Z ≫ 𝟙 Z)) h).trans ?_) <;> bicategory

variable (D) in
/-- A step which is the identity of equal states. -/
def IsEqStep : StepClass.{w, v, u₁, u} D :=
  fun _ s t y => ∃ e : s = t, y = eqToHom (congrArg (fun z => State.value D z) e)

/-- Equalities of states are carried along layers. -/
theorem isScanStable_eq : IsScanStable (IsEqStep.{w, v, u₁, u} D) where
  id _ := ⟨rfl, by simp⟩
  comp := by
    rintro _ _ _ _ y z ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨rfl, by simp⟩
  layer {L L'} f {s t z} := by
    rintro ⟨rfl, rfl⟩
    exact ⟨rfl, by simp⟩

/-- An agreement of effects on open forests. -/
inductive IsAgreeStep : ∀ {q : ℕ} {L : List PUnit.{u + 1}} {s s' : PathScanned q L},
    (s.value D ⟶ s'.value D) → Prop
  /-- The cell. -/
  | mk {q p : ℕ} {L : List PUnit.{u + 1}} {E E' : Effects q p} {φ : E.hom D ≅ E'.hom D}
      {col : NestColouring p L} :
      EffectsAgree D E E' φ →
      IsAgreeStep (s := ⟨p, E, col⟩) (s' := ⟨p, E', col⟩)
        (Forest.openForest D.mul D.unit p col ◁ φ.hom)

/-- Agreements are closed under letters in front. -/
theorem IsAgreeStep.front {q : ℕ} {L : List PUnit.{u + 1}} {s s' : PathScanned q L}
    {z : s.value D ⟶ s'.value D} (a : Fin q) (x : PUnit.{u + 1}) (hz : IsAgreeStep z) :
    IsAgreeStep (frontCell z a x) := by
  cases hz with
  | @mk p L E E' φ col hφ => ?_
  have h := frontCell_agree hφ (Iso.refl (Forest.openForest D.mul D.unit p col)) a x
    (fun y z => IsAgreeStep (D := D) (s := (⟨p, E, col⟩ : PathScanned q L).front a x)
      (s' := ⟨p, E', (y, col)⟩) z)
    ((congrArg (IsAgreeStep (D := D)) (by
      rw [show behindLetter (Forest.act D.mul p (E.shift a)) _ (Iso.refl _) = Iso.refl _ from
        map_one _]
      simp)).mpr
      (IsAgreeStep.mk (L := x :: L) (col := (E.shift a, col)) hφ))
  simpa using h

/-- Agreements give equalities of states. -/
theorem IsAgreeStep.step {q : ℕ} {L : List PUnit.{u + 1}} {s s' : PathScanned q L}
    {z : s.value D ⟶ s'.value D} (ps : List (Fin q × Fin q)) (hz : IsAgreeStep z) :
    IsEqStep D (s.state ps) (s'.state ps) (stateStep z ps) := by
  cases hz with
  | @mk p L E E' φ col hφ => ?_
  have h := stateStep_agree hφ (𝟙 (Forest.openForest D.mul D.unit p col)) ps
    (fun l z => IsEqStep D ⟨p, col, E.pairs ps⟩ ⟨p, col, l⟩ z) ⟨rfl, id_whiskerRight _ _⟩
  simpa using h

/-- An isomorphism of paths scans both ways to equalities when it scans to agreements. -/
theorem tracked_of_agree {L L' : List PUnit.{u + 1}} {p p' : Layers RibbonLayer L L'}
    (m : pathValue D p ≅ pathValue D p')
    (hm : ∀ (q : ℕ) (c : NestColouring q L'),
      IsAgreeStep (openConjugate m.hom c) ∧ IsAgreeStep (openConjugate m.inv c)) :
    IsInvertible (Tracked (IsEqStep.{w, v, u₁, u} D)) m :=
  ⟨tracked_of_open (fun z => IsAgreeStep z) (fun a x h => h.front a x) (fun ps h => h.step ps)
      fun q c => (hm q c).1,
    tracked_of_open (fun z => IsAgreeStep z) (fun a x h => h.front a x) (fun ps h => h.step ps)
      fun q c => (hm q c).2⟩

/-- The weight of a layer at the head: nothing for pants, one for a pair, two otherwise. -/
def ribbonWeight {L L' : List PUnit.{u + 1}} : RibbonLayer L L' → ℕ
  | .pants _ => 0
  | .pair _ => 1
  | .cup _ => 2
  | .cap _ => 2

/-- The weight of a layer: that at its head, two for an exchange. -/
def layerWeight : {L L' : List PUnit.{u + 1}} → Layer RibbonLayer L L' → ℕ
  | _, _, .swap _ _ _ => 2
  | _, _, .of g => ribbonWeight g
  | _, _, .cons _ f => layerWeight f

/-- The weight of a path. -/
def pathWeight : {L L' : List PUnit.{u + 1}} → Layers RibbonLayer L L' → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons f p => layerWeight f + pathWeight p

/-- Weights add. -/
theorem pathWeight_append : ∀ {L L' L'' : List PUnit.{u + 1}} (p : Layers RibbonLayer L L')
    (r : Layers RibbonLayer L' L''), pathWeight (p.append r) = pathWeight p + pathWeight r
  | _, _, _, .nil _, r => (Nat.zero_add _).symm
  | _, _, _, .cons f p, r => by
    simp only [pathWeight, pathWeight_append p r]
    omega

/-- A letter in front keeps the weight. -/
theorem pathWeight_lift (x : PUnit.{u + 1}) : ∀ {L L' : List PUnit.{u + 1}}
    (p : Layers RibbonLayer L L'), pathWeight (p.lift x) = pathWeight p
  | _, _, .nil _ => rfl
  | _, _, .cons f p => congrArg (layerWeight f + ·) (pathWeight_lift x p)

/-- A layer without weight has no effect. -/
theorem effect_of_weight_zero {q : ℕ} : ∀ {L L' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L'),
    layerWeight f = 0 → ∀ c : NestColouring q L',
      ∃ col, scanAct f c = ⟨q, .keep, col⟩
  | _, _, .swap _ _ _, h, _ => by simp [layerWeight] at h
  | _, _, .of (.pants _), _, c => ⟨_, rfl⟩
  | _, _, .of (.pair _), h, _ => by simp [layerWeight, ribbonWeight, ribbonWeight] at h
  | _, _, .of (.cup _), h, _ => by simp [layerWeight, ribbonWeight, ribbonWeight] at h
  | _, _, .of (.cap _), h, _ => by simp [layerWeight, ribbonWeight, ribbonWeight] at h
  | _, _, .cons x f, h, c => by
    obtain ⟨col, e⟩ := effect_of_weight_zero f h c.2
    refine ⟨(c.1, col), ?_⟩
    simp only [scanAct]
    rw [e]
    rfl

variable (D) in
/-- A cell between paths of one weight which scans to equalities when that is at most one. -/
def IsExactLight : CellClass.{w, v, u₁, u} D :=
  fun _ _ p q m => pathWeight p = pathWeight q ∧
    (pathWeight p ≤ 1 → Tracked (IsEqStep.{w, v, u₁, u} D) m)

/-- The exact cells form a congruence. -/
theorem isCellCongruence_exactLight : IsCellCongruence D (IsExactLight.{w, v, u₁, u} D) :=
  have hT := isCellCongruence_tracked (isScanStable_eq (D := D))
  { id := fun p => ⟨rfl, fun _ => hT.id p⟩
    comp := fun h h' => ⟨h.1.trans h'.1, fun hw => hT.comp (h.2 hw) (h'.2 (h.1 ▸ hw))⟩
    prepend := fun f _ _ _ h => ⟨congrArg (layerWeight f + ·) h.1,
      fun hw => hT.prepend f (h.2 ((Nat.le_add_left _ _).trans hw))⟩
    append := fun r h => ⟨by simp only [pathWeight_append, h.1],
      fun hw => hT.append r (h.2 (by rw [pathWeight_append] at hw; omega))⟩
    lift := fun x _ _ _ _ _ h => ⟨by simp only [pathWeight_lift, h.1],
      fun hw => hT.lift x (h.2 (by rwa [pathWeight_lift] at hw))⟩ }

/-- Invertible exact cells from agreements. -/
theorem exactLight_of_agree {L L' : List PUnit.{u + 1}} {p p' : Layers RibbonLayer L L'}
    (m : pathValue D p ≅ pathValue D p') (e : pathWeight p = pathWeight p')
    (hm : pathWeight p ≤ 1 → ∀ (q : ℕ) (c : NestColouring q L'),
      IsAgreeStep (openConjugate m.hom c) ∧ IsAgreeStep (openConjugate m.inv c)) :
    IsInvertible (IsExactLight.{w, v, u₁, u} D) m :=
  ⟨⟨e, fun hw => (tracked_of_agree m (hm hw)).1⟩,
    ⟨e.symm, fun hw => (tracked_of_agree m (hm (e.symm ▸ hw))).2⟩⟩

/-- Slides are exact, being heavy. -/
theorem exactLight_slide {L L' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L') :
    IsInvertible (IsExactLight.{w, v, u₁, u} D)
      ((Canon.SymmetricMonoidalBicategoryData.Move.slide letter letter f).eval (letterValue D)
        fun g => layerValue D g) :=
  exactLight_of_agree _
    (by simp [pathWeight, layerWeight, Nat.add_comm])
    fun hw => absurd hw (by simp [pathWeight, layerWeight]; omega)

/-- Interchanges of pants are exact. -/
theorem hasInterchanges_pants_exact (hN : IsHeadNatural D) :
    HasInterchanges D (fun {_ _ _ _} m => IsInvertible (IsExactLight.{w, v, u₁, u} D) m)
      (pantsReading D) := by
  intro L L' l
  refine exactLight_of_agree _
    (by simp [pantsReading, pathWeight, layerWeight, ribbonWeight,
      Layers.single]) fun _ q c => ?_
  obtain ⟨x, cs⟩ := c
  have h := openConjugate_interchange_pants hN l x cs
  exact ⟨h ▸ IsAgreeStep.mk (effectsAgree_keep _),
    openConjugate_inv _ h ▸ IsAgreeStep.mk (effectsAgree_keep _).symm⟩

/-- Interchanges of pairs are exact. -/
theorem hasInterchanges_pair_exact (hN : IsHeadNatural D) :
    HasInterchanges D (fun {_ _ _ _} m => IsInvertible (IsExactLight.{w, v, u₁, u} D) m)
      (pairReading D) := by
  intro L L' l
  refine exactLight_of_agree _ (by simp [pairReading, pathWeight, layerWeight, ribbonWeight,
      Layers.single, Nat.add_comm]) fun hw q c => ?_
  obtain ⟨x, y, cs⟩ := c
  have hl : layerWeight l = 0 := by
    simp [pairReading, pathWeight, layerWeight, ribbonWeight, Layers.single] at hw
    omega
  have h := openConjugate_interchange_pair (D := D) l x y cs
  have h' := openConjugate_inv _ h
  obtain ⟨col, e⟩ := effect_of_weight_zero l hl cs
  have hA : ∀ r : NestScanned q L, r = ⟨q, .keep, col⟩ →
      IsAgreeStep (s := ⟨r.count, (Effects.nil.snoc r.effect).snoc
          (.pair (r.effect.shift x) (r.effect.shift y)), r.colouring⟩)
        (s' := ⟨r.count, (Effects.nil.snoc (Effect.pair x y)).snoc r.effect, r.colouring⟩)
        (whiskerLeftIso (Forest.openForest D.mul D.unit r.count r.colouring)
          (pairShiftIso r.effect x y)).hom ∧
      IsAgreeStep (s := ⟨r.count, (Effects.nil.snoc (Effect.pair x y)).snoc r.effect, r.colouring⟩)
        (s' := ⟨r.count, (Effects.nil.snoc r.effect).snoc
          (.pair (r.effect.shift x) (r.effect.shift y)), r.colouring⟩)
        (whiskerLeftIso (Forest.openForest D.mul D.unit r.count r.colouring)
          (pairShiftIso r.effect x y)).inv := by
    rintro _ rfl
    exact ⟨.mk (effectsAgree_pairShift_keep hN x y), .mk (effectsAgree_pairShift_keep hN x y).symm⟩
  exact ⟨h ▸ (hA _ e).1, h' ▸ (hA _ e).2⟩

section

variable (hD : D.IsRibbon) (hN : IsHeadNatural D)
  (ht : ∀ q, (Forest.ColourMap.transpose (m := D.mul) q).IsNatural D.assoc D.leftUnit)
include hD ht

/-- The associator at the head is exact. -/
theorem exactLight_assocHead (L : List PUnit.{u + 1}) :
    IsInvertible (IsExactLight.{w, v, u₁, u} D) (assocHead D L) := by
  refine exactLight_of_agree _ (by simp [pathWeight, layerWeight, ribbonWeight]) fun _ q c => ?_
  obtain ⟨c, cs⟩ := c
  suffices h : openConjugate (assocHead D L).hom ((c, cs) : NestColouring q (letter :: L)) =
      (whiskerLeftIso (Forest.openForest D.mul D.unit q
          (L := letter :: letter :: letter :: L) (c, c, c, cs))
        (Iso.refl (Effects.hom D
          (((Effects.nil : Effects q q).snoc .keep).snoc .keep)))).hom from
    ⟨h ▸ IsAgreeStep.mk (effectsAgree_refl D _),
      openConjugate_inv (assocHead D L) (c := ((c, cs) : NestColouring q (letter :: L))) h ▸
        IsAgreeStep.mk (effectsAgree_refl D _).symm⟩
  dsimp only [openConjugate, pathOpenCell]
  erw [scanActCell_cons_pants c cs]
  exact openConjugate_two (pantsLayerIso D (letter :: L))
    (tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L)) (pantsLayerIso D L)
    (Forest.mergeCell D.assoc c cs) _ _ (Forest.pantsAssoc D.assoc (nest (letterValue D) L))
    (Forest.mergeCell_assoc D.assoc
      (Forest.isCompatible_merge_act
        (fun r => headPentagon_slots D (rigidityLaw_of_isRibbon hD) (pentagonLaw_of_isRibbon hD) r)
        ht q c)
      cs)

include hN

/-- **The left Frobeniusator scans exactly.** -/
theorem exists_exact_frobeniusatorLeft (l : List PUnit.{u + 1}) :
    let f : Sentence GeneratorHom.{u} (.tensor circle circle) (.tensor circle circle) :=
      .comp (.tensor (.id circle) (.of .copants))
        (.comp (.assocInv circle circle circle) (.tensor (.of .pants) (.id circle)))
    let g : Sentence GeneratorHom.{u} (.tensor circle circle) (.tensor circle circle) :=
      .comp (.of .pants) (.of .copants)
    ∃ n : pathValue D ((ribbonReading D (rigidityLaw_of_isRibbon hD)).layers f l) ≅
        pathValue D ((ribbonReading D (rigidityLaw_of_isRibbon hD)).layers g l),
      (∀ t, ∃ e : scanPath ((ribbonReading D (rigidityLaw_of_isRibbon hD)).layers f l) t =
          scanPath ((ribbonReading D (rigidityLaw_of_isRibbon hD)).layers g l) t,
        conjugateCell n.hom t = eqToHom (congrArg (fun z => State.value D z) e)) ∧
      (ribbonReading D (rigidityLaw_of_isRibbon hD)).Matches (f := f) (g := g)
        (frobeniusatorLeftIso D (rigidityLaw_of_isRibbon hD)).hom l n.hom := by
  intro f g
  have hA := exactLight_assocHead.{w, v, u₁, u} hD ht
  have hm := isMatched_of_slide (h := (rigidityLaw_of_isRibbon hD)) isCellCongruence_exactLight
      exactLight_slide
    (hasInterchanges_pants_exact hN) (hasInterchanges_pair_exact hN)
    (isMatchedParagraph_alpha fun L => (hA L).1) (isMatchedParagraph_alphaInv fun L => (hA L).2)
  rw [← MappingClass.frobeniusatorLeftIso_eq_frameSlide D hD
    (MappingClass.frameDefect_eq_refl D hD)] at hm
  obtain ⟨n, hn, hl⟩ := hm l
  exact ⟨n, fun t => hn.1.2 (le_of_eq (by with_unfolding_all rfl)) [] t, hl⟩

end

end BordismPresentation.Push
