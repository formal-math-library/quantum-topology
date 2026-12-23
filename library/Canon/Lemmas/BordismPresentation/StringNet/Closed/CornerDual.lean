import Canon.Lemmas.BordismPresentation.StringNet.Normal.Sides
import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerThread
import Canon.Lemmas.StringNet.NegConvRotation
import Canon.Lemmas.StringNet.LoopUnit

/-!
# A strand between the arcs of cut-off corners

A leg with, possibly, the arc of a loop on either side is the product of one, two or three legs.
The identification of such a leg seen from the other side with the dual of the leg, used when
loops are added to coloured graphs, is the bundling of the opposite line into one leg.

## Main definitions and results

* `BordismPresentation.StringNets.crossBlock`: a leg with the arcs next to it.
* `BordismPresentation.StringNets.crossIso`: the dressed leg as this line.
* `BordismPresentation.StringNets.negConv_eq_toDual`: the leg seen from the other side.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous
open _root_.BordismPresentation.StringNet (lineObj opposite oppositeLine castLine turnOff)
open _root_.StringNet (pivotalEvaluation pivotalCoevaluation negConv nestPairing unitDualIso)

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The leg `a`, if it is present. -/
abbrev optLeg (a : C × Bool) (t : Bool) : List (C × Bool) :=
  bif t then [a] else []

/-- The colour of a loop that is present or is the unit. -/
abbrev cornerColour (A : C) (t : Bool) : C :=
  bif t then A else 𝟙_ C

/-- A leg with the arcs of a loop coloured `A` on its two sides, where they are present. -/
abbrev crossBlock (A : C) (s : Bool) (x : C × Bool) (t : Bool) : List (C × Bool) :=
  optLeg (A, false) s ++ ([x] ++ optLeg (A, true) t)

omit [Category.{v} C] [MonoidalCategory C] in
/-- A leg between two arcs seen from the other side. -/
theorem oppositeLine_crossBlock (A : C) (s t : Bool) (x : C × Bool) :
    oppositeLine (crossBlock A s x t) = crossBlock A t (opposite x) s := by
  cases s <;> cases t <;> rfl

/-- A value of two letters followed by a morphism out of one of them and an evaluation. -/
theorem bundleMate {ι : Type*} {o : ι → C} {a a' : ι} {T R : List ι} (u : 𝟙_ C ⟶ o a' ⊗ o a)
    (g : o a ⟶ listObj o T) (E : listObj o (T ++ R) ⟶ listObj o [])
    (h : R = [] ++ ([] ++ R)) (h' : a' :: a :: R = [] ++ ([a', a] ++ R))
    (k : a' :: a :: R = [a'] ++ ([a] ++ R)) (k' : a' :: (T ++ R) = [a'] ++ (T ++ R))
    (l : a' :: (T ++ R) = [a'] ++ ((T ++ R) ++ [])) (l' : [a'] = [a'] ++ ([] ++ [])) :
    inWord (o := o) [] R h h' (u ≫ o a' ◁ (ρ_ (o a)).inv : listObj o [] ⟶ listObj o [a', a]) ≫
        inWord [a'] R k k' ((ρ_ (o a)).hom ≫ g : listObj o [a] ⟶ listObj o T) ≫
          inWord [a'] [] l l' E =
      (λ_ _).inv ≫ u ▷ listObj o R ≫ (α_ _ _ _).hom ≫
        o a' ◁ (g ▷ listObj o R ≫ (appIso o T R).inv ≫ E) := by
  rw [show inWord (o := o) [a'] [] l l' E = onRight [a'] E by
    simp [inWord, onLeft_nil, onRight_comp, onRight_castIso]]
  simp only [inWord, castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id, onRight]
  simp only [onLeft, List.cons_append, List.nil_append, appIso_cons_hom, appIso_nil_hom,
    appIso_cons_inv, appIso_nil_inv, Category.assoc]
  monoidal

/-- Morphisms before three nested evaluations move into them. -/
theorem tensorHom_comp_nestPairing {Pj Aj Sj Pi Ai Si Pj' Aj' Sj' Pi' Ai' Si' : C}
    (a : Pj' ⟶ Pj) (b : Aj' ⟶ Aj)
    (c : Sj' ⟶ Sj) (d : Pi' ⟶ Pi) (e : Ai' ⟶ Ai) (f : Si' ⟶ Si) (i : Sj ⊗ Pi ⟶ 𝟙_ C)
    (m : Aj ⊗ Ai ⟶ 𝟙_ C) (o : Pj ⊗ Si ⟶ 𝟙_ C) :
    (((a ⊗ₘ b) ⊗ₘ c) ⊗ₘ ((d ⊗ₘ e) ⊗ₘ f)) ≫ nestPairing i m o =
      nestPairing ((c ⊗ₘ d) ≫ i) ((b ⊗ₘ e) ≫ m) ((a ⊗ₘ f) ≫ o) := by
  simp only [nestPairing, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ a ▷ (((Aj' ⊗ (Sj' ⊗ Pi')) ⊗ Ai') ⊗ Si') ⊗≫
        Pj ◁ (b ▷ (Sj' ⊗ Pi') ▷ Ai' ▷ Si') ⊗≫ Pj ◁ Aj ◁ (c ▷ Pi' ≫ Sj ◁ d) ▷ (Ai' ⊗ Si') ⊗≫
        Pj ◁ Aj ◁ ((Sj ⊗ Pi) ◁ (e ▷ Si' ≫ Ai ◁ f) ≫ i ▷ (Ai ⊗ Si)) ⊗≫
        Pj ◁ m ▷ Si ⊗≫ o := by monoidal
    _ = 𝟙 _ ⊗≫ a ▷ (((Aj' ⊗ (Sj' ⊗ Pi')) ⊗ Ai') ⊗ Si') ⊗≫
        Pj ◁ ((b ▷ (Sj' ⊗ Pi') ≫ Aj ◁ ((c ▷ Pi' ≫ Sj ◁ d) ≫ i)) ▷ (Ai' ⊗ Si')) ⊗≫
        Pj ◁ (Aj ◁ e ▷ Si') ⊗≫ Pj ◁ ((Aj ⊗ Ai) ◁ f ≫ m ▷ Si) ⊗≫ o := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ a ▷ (((Aj' ⊗ (Sj' ⊗ Pi')) ⊗ Ai') ⊗ Si') ⊗≫
        Pj ◁ (((Aj' ◁ ((c ▷ Pi' ≫ Sj ◁ d) ≫ i)) ≫ b ▷ 𝟙_ C) ▷ (Ai' ⊗ Si')) ⊗≫
        Pj ◁ (Aj ◁ e ▷ Si') ⊗≫ Pj ◁ m ▷ Si' ⊗≫ Pj ◁ f ⊗≫ o := by
      rw [← whisker_exchange b, whisker_exchange m f]
      monoidal
    _ = 𝟙 _ ⊗≫ (a ▷ (((Aj' ⊗ (Sj' ⊗ Pi')) ⊗ Ai') ⊗ Si') ≫
        Pj ◁ ((𝟙 _ ⊗≫ Aj' ◁ ((c ▷ Pi' ≫ Sj ◁ d) ≫ i) ▷ Ai' ⊗≫ (b ▷ Ai' ≫ Aj ◁ e) ≫ m) ▷ Si'))
          ⊗≫ Pj ◁ f ⊗≫ o := by monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

variable [RightRigidCategory C]

/-- An arc that arrives, as a line. -/
def dualColourIso (A : C) : ∀ s : Bool,
    ((cornerColour A s)ᘁ : C) ≅ lineObj (optLeg (A, false) s)
  | true => (ρ_ (Aᘁ : C)).symm
  | false => unitDualIso C

/-- An arc that leaves, as a line. -/
def colourIso (A : C) : ∀ t : Bool, cornerColour A t ≅ lineObj (optLeg (A, true) t)
  | true => (ρ_ A).symm
  | false => Iso.refl _

/-- A leg between loops as a line. -/
def crossIso (A : C) (s : Bool) (x : C × Bool) (t : Bool) :
    (((cornerColour A s)ᘁ : C) ⊗ lineLetter x) ⊗ cornerColour A t ≅
      lineObj (crossBlock A s x t) :=
  ((dualColourIso A s ⊗ᵢ (ρ_ (lineLetter x)).symm) ⊗ᵢ colourIso A t) ≪≫
    blockSplit (o := lineLetter) (optLeg (A, false) s) [x] (optLeg (A, true) t)

variable [PivotalCategoryB C]

/-- The evaluation that closes the dual of the product of a line against it is the nested
evaluation of the line. -/
theorem whiskerLeft_toDual_comp_pivotalEvaluation (T : List (C × Bool)) :
    lineObj T ◁ toDual T ≫ pivotalEvaluation (lineObj T) =
      (appIso lineLetter T (oppositeLine T)).inv ≫ linePairing.cap T := by
  have e : toDual T = (λ_ _).inv ≫ pivotalCoevaluation (lineObj T) ▷ lineObj (oppositeLine T) ≫
      (α_ _ _ _).hom ≫ ((lineObj T)ᘁ : C) ◁ ((appIso lineLetter T (oppositeLine T)).inv ≫
        linePairing.cap T) ≫ (ρ_ _).hom := by
    have key := bundleMate (o := lineLetter) (a := (lineObj T, true)) (a' := (lineObj T, false))
      (letterCoeval (lineObj T, true)) (𝟙 (lineObj T)) (linePairing.cap T)
      rfl rfl rfl rfl (by simp [revFlip]) rfl
    change linePairing.mate (A := [(lineObj T, true)]) (B := T) (bundle T).hom ≫ _ = _
    rw [LetterPairing.mate, cup_singleton]
    erw [Category.comp_id, id_whiskerRight, Category.id_comp] at key
    refine (congrArg (· ≫ (ρ_ ((lineObj T)ᘁ : C)).hom) (Eq.trans ?_ key)).trans ?_
    · rfl
    · erw [Category.assoc, Category.assoc, Category.assoc]
      rfl
  have z : lineObj T ◁ pivotalCoevaluation (lineObj T) ≫ (α_ _ _ _).inv ≫
      pivotalEvaluation (lineObj T) ▷ lineObj T = (ρ_ _).hom ≫ (λ_ _).inv :=
    @ExactPairing.coevaluation_evaluation C _ _ _ _ (PivotalCategoryB.leftDualPairing (lineObj T))
  rw [e]
  calc
    _ = 𝟙 _ ⊗≫ lineObj T ◁ pivotalCoevaluation (lineObj T) ▷ lineObj (oppositeLine T) ⊗≫
        ((lineObj T ⊗ ((lineObj T)ᘁ : C)) ◁ ((appIso lineLetter T (oppositeLine T)).inv ≫
          linePairing.cap T) ≫ pivotalEvaluation (lineObj T) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (lineObj T ◁ pivotalCoevaluation (lineObj T) ≫ (α_ _ _ _).inv ≫
          pivotalEvaluation (lineObj T) ▷ lineObj T) ▷ lineObj (oppositeLine T) ⊗≫
        ((appIso lineLetter T (oppositeLine T)).inv ≫ linePairing.cap T) := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [z]
      monoidal

/-- The nested evaluation of a line against its opposite, on the products. -/
def pairedCap (T : List (C × Bool)) : lineObj T ⊗ lineObj (revFlip opposite T) ⟶ 𝟙_ C :=
  (appIso lineLetter T (revFlip opposite T)).inv ≫ linePairing.cap T

/-- The nested evaluation of a concatenation. -/
theorem pairedCap_append (U V : List (C × Bool))
    (h : revFlip opposite V ++ revFlip opposite U = revFlip opposite (U ++ V)) :
    ((appIso lineLetter U V).inv ⊗ₘ
        ((appIso lineLetter (revFlip opposite V) (revFlip opposite U)).inv ≫
          (castIso lineLetter h).hom)) ≫ pairedCap (U ++ V) =
      _root_.StringNet.nestEval (pairedCap U) (pairedCap V) := by
  have hc : ∀ {A B A' B' : List (C × Bool)} (p : A = A') (q : B = B'),
      lineObj A ◁ (castIso lineLetter q).hom ≫ (appIso lineLetter A B').inv =
        (appIso lineLetter A B).inv ≫
          (castIso lineLetter (congrArg (A ++ ·) q)).hom := by
    intro A B A' B' p q
    subst q
    simp
  simp only [pairedCap, _root_.StringNet.nestEval, tensorHom_def', Category.assoc,
    linePairing.cap_append U V (by simp) (by simp)]
  rw [whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    reassoc_of% hc (rfl : U ++ V = U ++ V) h]
  simp only [inWord, Category.assoc, castIso_hom_trans_assoc]
  rw [show (castIso lineLetter (show (U ++ V) ++ (revFlip opposite V ++ revFlip opposite U) =
        U ++ ((V ++ revFlip opposite V) ++ revFlip opposite U) by simp)).hom =
      (castIso lineLetter (List.append_assoc U V _)).hom ≫
        (castIso lineLetter (congrArg (U ++ ·)
          (List.append_assoc V (revFlip opposite V) (revFlip opposite U)).symm)).hom from
      (castIso_hom_trans _ _ _).symm]
  rw [← whisker_exchange_assoc, Category.assoc,
    reassoc_of% appIso_inv_assoc (o := lineLetter) U V (revFlip opposite V ++ revFlip opposite U),
    ← reassoc_of% hc (rfl : U = U) (List.append_assoc V (revFlip opposite V)
      (revFlip opposite U)).symm]
  simp only [onRight, Iso.inv_hom_id_assoc, Category.assoc]
  have e : lineObj V ◁ (appIso lineLetter (revFlip opposite V) (revFlip opposite U)).inv ≫
      (appIso lineLetter V (revFlip opposite V ++ revFlip opposite U)).inv ≫
        (castIso lineLetter
          (List.append_assoc V (revFlip opposite V) (revFlip opposite U)).symm).hom =
      (α_ _ _ _).inv ≫ (appIso lineLetter V (revFlip opposite V)).inv ▷
          lineObj (revFlip opposite U) ≫
        (appIso lineLetter (V ++ revFlip opposite V) (revFlip opposite U)).inv := by
    rw [← cancel_epi (α_ _ _ _).hom, Iso.hom_inv_id_assoc, ← reassoc_of% appIso_inv_assoc]
    simp
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [Category.assoc]
  congr 1
  rw [reassoc_of% e]
  simp [onLeft]

/-- The nested evaluation of a line in three parts. -/
theorem pairedCap_block (U X T : List (C × Bool))
    (h : revFlip opposite T ++ (revFlip opposite X ++ revFlip opposite U) =
      revFlip opposite (U ++ (X ++ T))) :
    ((blockSplit (o := lineLetter) U X T).hom ⊗ₘ
        ((blockSplit (o := lineLetter) (revFlip opposite T) (revFlip opposite X)
          (revFlip opposite U)).hom ≫ (castIso lineLetter h).hom)) ≫
        pairedCap (U ++ (X ++ T)) =
      nestPairing (pairedCap T) (pairedCap X) (pairedCap U) := by
  have hk : revFlip opposite (X ++ T) ++ revFlip opposite U =
      revFlip opposite (U ++ (X ++ T)) := by simp
  have hm : revFlip opposite T ++ revFlip opposite X = revFlip opposite (X ++ T) := by simp
  have e : (blockSplit (o := lineLetter) (revFlip opposite T) (revFlip opposite X)
      (revFlip opposite U)).hom ≫ (castIso lineLetter h).hom =
      ((appIso lineLetter (revFlip opposite T) (revFlip opposite X)).inv ≫
          (castIso lineLetter hm).hom) ▷ lineObj (revFlip opposite U) ≫
        (appIso lineLetter (revFlip opposite (X ++ T)) (revFlip opposite U)).inv ≫
          (castIso lineLetter hk).hom := by
    have hd : ∀ {M M' L : List (C × Bool)} (p : M = M') (q : M' ++ revFlip opposite U = L),
        (castIso lineLetter p).hom ▷ lineObj (revFlip opposite U) ≫
            (appIso lineLetter M' _).inv ≫ (castIso lineLetter q).hom =
          (appIso lineLetter M _).inv ≫
            (castIso lineLetter ((congrArg (· ++ _) p).trans q)).hom := by
      intro M M' L p q
      subst p
      simp
    rw [comp_whiskerRight_assoc, hd hm hk,
      show (castIso lineLetter ((congrArg (· ++ revFlip opposite U) hm).trans hk)).hom =
        (castIso lineLetter (List.append_assoc _ _ _)).hom ≫ (castIso lineLetter h).hom from
        (castIso_hom_trans _ _ _).symm,
      reassoc_of% appIso_inv_assoc (o := lineLetter) (revFlip opposite T) (revFlip opposite X)
        (revFlip opposite U)]
    simp [blockSplit]
  have key := pairedCap_append U (X ++ T) hk
  have key' := pairedCap_append X T hm
  simp only [_root_.StringNet.nestEval] at key key'
  rw [e]
  calc
    _ = ((α_ (lineObj U) (lineObj X) (lineObj T)).hom ⊗ₘ
          𝟙 ((lineObj (revFlip opposite T) ⊗ lineObj (revFlip opposite X)) ⊗
            lineObj (revFlip opposite U))) ≫
        ((𝟙 (lineObj U) ⊗ₘ (appIso lineLetter X T).inv) ⊗ₘ
          (((appIso lineLetter (revFlip opposite T) (revFlip opposite X)).inv ≫
            (castIso lineLetter hm).hom) ⊗ₘ 𝟙 (lineObj (revFlip opposite U)))) ≫
        ((appIso lineLetter U (X ++ T)).inv ⊗ₘ
          ((appIso lineLetter (revFlip opposite (X ++ T)) (revFlip opposite U)).inv ≫
            (castIso lineLetter hk).hom)) ≫ pairedCap (U ++ (X ++ T)) := by
      rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
      simp [blockSplit]
    _ = 𝟙 _ ⊗≫ lineObj U ◁ (((appIso lineLetter X T).inv ⊗ₘ
          ((appIso lineLetter (revFlip opposite T) (revFlip opposite X)).inv ≫
            (castIso lineLetter hm).hom)) ≫ pairedCap (X ++ T)) ▷
              lineObj (revFlip opposite U) ⊗≫ pairedCap U := by
      rw [key]
      simp only [tensorHom_def]
      monoidal
    _ = _ := by
      rw [key']
      simp only [nestPairing]
      monoidal

/-- The evaluation of one leg against the opposite leg. -/
theorem pairedCap_singleton (a : C × Bool) :
    ((ρ_ (lineLetter a)).inv ⊗ₘ (ρ_ (lineLetter (opposite a))).inv) ≫ pairedCap [a] =
      letterEval a := by
  rw [pairedCap, cap_singleton]
  change ((ρ_ (lineLetter a)).inv ⊗ₘ (ρ_ (lineLetter (opposite a))).inv) ≫
    ((α_ _ _ _).hom ≫ lineLetter a ◁ (λ_ _).hom) ≫
      lineLetter a ◁ (ρ_ (lineLetter (opposite a))).hom ≫ letterEval a = _
  monoidal

/-- The evaluation of an empty line. -/
theorem pairedCap_nil : pairedCap ([] : List (C × Bool)) = (λ_ (𝟙_ C)).hom := by
  exact Category.comp_id _

/-- An arc that leaves against the arc seen from the other side. -/
theorem colourIso_comp_pairedCap (A : C) : ∀ t : Bool,
    ((colourIso A t).hom ⊗ₘ ((dualColourIso A t).hom ≫
        castLine (show optLeg (A, false) t = revFlip opposite (optLeg (A, true) t) by
          cases t <;> rfl))) ≫ pairedCap (optLeg (A, true) t) =
      pivotalEvaluation (cornerColour A t)
  | true => by
    refine (congrArg (fun z => ((ρ_ A).inv ⊗ₘ z) ≫ pairedCap [(A, true)])
      (Category.comp_id (ρ_ (Aᘁ : C)).inv)).trans ?_
    exact pairedCap_singleton (A, true)
  | false => by
    refine (congrArg (fun z => (𝟙 (𝟙_ C) ⊗ₘ z) ≫ pairedCap ([] : List (C × Bool)))
      (Category.comp_id (unitDualIso C).hom)).trans ?_
    rw [pairedCap_nil]
    erw [id_tensorHom, leftUnitor_naturality]
    exact _root_.StringNet.pivotalEvaluation_unit.symm

/-- An arc that arrives against the arc seen from the other side. -/
theorem dualColourIso_comp_pairedCap (A : C) : ∀ s : Bool,
    ((dualColourIso A s).hom ⊗ₘ ((colourIso A s).hom ≫
        castLine (show optLeg (A, true) s = revFlip opposite (optLeg (A, false) s) by
          cases s <;> rfl))) ≫ pairedCap (optLeg (A, false) s) =
      ε_ (cornerColour A s) ((cornerColour A s)ᘁ)
  | true => by
    refine (congrArg (fun z => ((ρ_ (Aᘁ : C)).inv ⊗ₘ z) ≫ pairedCap [(A, false)])
      (Category.comp_id (ρ_ A).inv)).trans ?_
    exact pairedCap_singleton (A, false)
  | false => by
    refine (congrArg (fun z => ((unitDualIso C).hom ⊗ₘ z) ≫ pairedCap ([] : List (C × Bool)))
      (Category.comp_id (𝟙 (𝟙_ C)))).trans ?_
    rw [pairedCap_nil]
    erw [tensorHom_id, unitors_equal]
    exact _root_.StringNet.unitDualIso_hom_whiskerRight_comp

/-- A leg between loops seen from the other side, bundled, is the identification `negConv`. -/
theorem negConv_eq_toDual (A : C) (s t : Bool) (X : C) :
    (crossIso A t (X, false) s).hom ≫ castLine (oppositeLine_crossBlock A s t (X, true)).symm ≫
        toDual (crossBlock A s (X, true) t) ≫ (crossIso A s (X, true) t).homᘁ =
      negConv (cornerColour A t) X (cornerColour A s) := by
  refine @Pivotal.RigidDuals.eq_of_whiskerLeft_comp_evaluation_eq C _ _ _
    ((((cornerColour A s)ᘁ : C) ⊗ lineLetter (X, true)) ⊗ cornerColour A t) _
    (PivotalCategoryB.leftDualPairing _) _ _ ?_
  refine Eq.trans ?_ (_root_.StringNet.negConv_whiskerLeft_comp_pivotalEvaluation _ X _).symm
  change (((cornerColour A s)ᘁ ⊗ lineLetter (X, true)) ⊗ cornerColour A t) ◁ _ ≫
    pivotalEvaluation (((cornerColour A s)ᘁ ⊗ lineLetter (X, true)) ⊗ cornerColour A t) = _
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← _root_.StringNet.whiskerRight_comp_pivotalEvaluation']
  simp only [whisker_exchange_assoc]
  rw [whiskerLeft_toDual_comp_pivotalEvaluation, ← colourIso_comp_pairedCap A t,
    ← dualColourIso_comp_pairedCap A s,
    show pivotalEvaluation X = _ from (pairedCap_singleton (X, true)).symm]
  refine Eq.trans ?_ (tensorHom_comp_nestPairing _ _ _ _ _ _ _ _ _)
  rw [← tensorHom_def_assoc]
  have hb := pairedCap_block (optLeg (A, false) s) [(X, true)] (optLeg (A, true) t)
    (by cases s <;> cases t <;> rfl)
  refine Eq.trans ?_ (congrArg _ hb)
  refine Eq.trans ?_ (tensorHom_comp_tensorHom_assoc _ _ _ _ _).symm
  cases s <;> cases t <;>
  · simp only [crossIso, Iso.trans_hom, tensorIso_hom, Iso.symm_hom, castLine, castIso,
      eqToIso.hom]
    erw [Category.comp_id, Category.comp_id, Category.comp_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
    rfl

end BordismPresentation.StringNets
