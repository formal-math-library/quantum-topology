/-
The loop move behind a standard component.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Bouquet.Comparison
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.LoopScan
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardReverse

/-!
# The loop move behind a standard component

A pair of the newest colour inserted behind the pairs of a component is a handle inserted at the
start of its surface, and one removed there is a handle removed.

## Main results

* `Push.componentState_loop_pushAt`, `Push.componentState_loop_pullAt`: the push and the pull of
  the loop move behind a component are `genus` and `lower` beside the rest of the state.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers)
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- A cell inserted in front of the cap, on the path of a component. -/
theorem componentInsert {L : List PUnit.{u + 1}} {p p' : Layers RibbonLayer [letter.{u}] L}
    (r : Layers RibbonLayer L []) (z : pathValue D p ⟶ pathValue D p') :
    (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
        (.cons (.of (.cup [])) (.nil [letter])) (p.append r)).hom ≫
      pathValue D (.cons (.of (.cup [])) (.nil [letter.{u}])) ◁
        ((p.evalAppend _ _ r).hom ≫ z ▷ pathValue D r ≫ (p'.evalAppend _ _ r).inv) ≫
      (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
        (.cons (.of (.cup [])) (.nil [letter])) (p'.append r)).inv =
    (Layer.of (RibbonLayer.cup ([] : List PUnit.{u + 1}))).eval (letterValue D)
        (fun g => layerValue D g) ◁
      ((p.evalAppend _ _ r).hom ≫ z ▷ pathValue D r ≫ (p'.evalAppend _ _ r).inv) :=
  evalAppend_single_whiskerLeft _ _

/-- Conjugates behind a layer at equal states are equal. -/
theorem stateCell_conjugate_heq {L L' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L')
    {a a' b b' : State L'} (ea : a = a') (eb : b = b') {z : a.value D ⟶ b.value D}
    {z' : a'.value D ⟶ b'.value D} (e : HEq z z') :
    HEq ((stateCell D f a).inv ≫ f.eval (letterValue D) (fun g => layerValue D g) ◁ z ≫
        (stateCell D f b).hom)
      ((stateCell D f a').inv ≫ f.eval (letterValue D) (fun g => layerValue D g) ◁ z' ≫
        (stateCell D f b').hom) := by
  subst ea eb
  rw [eq_of_heq e]

/-- A cell between casts of equal states is the cell. -/
theorem cast_conjugate_heq {L : List PUnit.{u + 1}} {a a' b b' : State L} (ea : a = a')
    (eb : b' = b) (z : a'.value D ⟶ b'.value D) :
    HEq (eqToHom (congrArg (fun s => State.value D s) ea) ≫ z ≫
      eqToHom (congrArg (fun s => State.value D s) eb)) z := by
  subst ea eb
  simp

/-- A cell carried to another state. -/
theorem conjugateCell_congr_state {L L' : List PUnit.{u + 1}} {p q : Layers RibbonLayer L L'}
    (m : pathValue D p ⟶ pathValue D q) {s s' : State L'} (e : s = s') :
    HEq (conjugateCell m s) (conjugateCell m s') := by
  subst e
  rfl

variable (h : D.RigidityLaw)

/-- A cell between rows of handles in a component is conjugated at the newest colour, behind the
cup. -/
theorem conjugateCell_componentMiddle {a b : ℕ}
    (z : pathValue D (handlesPath.{w, v, u₁, u} D h a) ⟶
      pathValue D (handlesPath.{w, v, u₁, u} D h b)) (t : State.{u} [])
    {P P' : Layers RibbonLayer [letter.{u}] [letter.{u}]} (y : pathValue D P ⟶ pathValue D P')
    {s₁ : State [letter.{u}]}
    (ea : scanPath (handlesPath.{w, v, u₁, u} D h a)
      (scanPath (.cons (.of (.cap [])) (.nil _)) t) = scanPath P s₁)
    (eb : scanPath (handlesPath.{w, v, u₁, u} D h b)
      (scanPath (.cons (.of (.cap [])) (.nil _)) t) = scanPath P' s₁)
    (hz : HEq (conjugateCell z (scanPath (.cons (.of (.cap [])) (.nil _)) t))
      (conjugateCell y s₁)) :
    HEq (conjugateCell (p := componentPath.{w, v, u₁, u} (D := D) h a)
        (q := componentPath.{w, v, u₁, u} (D := D) h b)
        ((Layer.of (RibbonLayer.cup ([] : List PUnit.{u + 1}))).eval (letterValue D)
            (fun g => layerValue D g) ◁
          ((Layers.evalAppend (letterValue D) (fun f => layerValue D f) (handlesPath D h a)
              (.cons (.of (.cap [])) (.nil []))).hom ≫ z ▷ _ ≫
            (Layers.evalAppend (letterValue D) (fun f => layerValue D f) (handlesPath D h b)
              (.cons (.of (.cap [])) (.nil []))).inv)) t)
      (conjugateCell (p := .cons (.of (.cup [])) P) (q := .cons (.of (.cup [])) P')
        ((Layer.of (RibbonLayer.cup ([] : List PUnit.{u + 1}))).eval (letterValue D)
          (fun g => layerValue D g) ◁ y) s₁) := by
  let Ca : Layers RibbonLayer [letter] ([] : List PUnit.{u + 1}) := .cons (.of (.cap [])) (.nil _)
  let H := handlesPath.{w, v, u₁, u} D h a
  let H' := handlesPath.{w, v, u₁, u} D h b
  refine (heq_of_eq (conjugateCell_cons (p := H.append Ca) (q := H'.append Ca) (.of (.cup [])) _
    t)).trans ?_
  exact (stateCell_conjugate_heq (.of (.cup [])) ((scanPath_append H Ca t).trans ea)
    ((scanPath_append H' Ca t).trans eb)
    (((heq_of_eq (conjugateCell_evalAppend z Ca t)).trans
      (cast_conjugate_heq (scanPath_append H Ca t) (scanPath_append H' Ca t).symm _)).trans
        hz)).trans (heq_of_eq (conjugateCell_cons _ _ s₁).symm)

/-- A cell between rows of handles read on components acts beside the rest of the state by the
cell which it matches. -/
theorem componentState_of_conjugate {a b : ℕ}
    {γ : MappingClass.surface D a ⟶ MappingClass.surface D b}
    {z : pathValue D (handlesPath.{w, v, u₁, u} D h a) ⟶
      pathValue D (handlesPath.{w, v, u₁, u} D h b)}
    (hγ : γ ≫ (componentPathIso.{w, v, u₁, u} D h b).hom =
      (componentPathIso.{w, v, u₁, u} D h a).hom ≫
        layerValue D (.cup ([] : List PUnit.{u + 1})) ◁ z ▷ layerValue D (.cap []))
    (t : State.{u} [])
    {T : (⟨t.count + 1, PUnit.unit,
        loops t.count a ++ t.pairs.map fun x => (x.1.succ, x.2.succ)⟩ : State.{u} []).value D ⟶
      (⟨t.count + 1, PUnit.unit,
        loops t.count b ++ t.pairs.map fun x => (x.1.succ, x.2.succ)⟩ : State.{u} []).value D}
    (hm : HEq (conjugateCell (p := componentPath.{w, v, u₁, u} (D := D) h a)
        (q := componentPath.{w, v, u₁, u} (D := D) h b)
        ((Layer.of (RibbonLayer.cup ([] : List PUnit.{u + 1}))).eval (letterValue D)
            (fun g => layerValue D g) ◁
          ((Layers.evalAppend (letterValue D) (fun f => layerValue D f) (handlesPath D h a)
              (.cons (.of (.cap [])) (.nil []))).hom ≫ z ▷ _ ≫
            (Layers.evalAppend (letterValue D) (fun f => layerValue D f) (handlesPath D h b)
              (.cons (.of (.cap [])) (.nil []))).inv)) t) T) :
    T ≫ (componentState D h b t).hom = (componentState D h a t).hom ≫ γ ▷ t.value D := by
  have hgen : γ ≫
      (eqToHom (MappingClass.sentence_closedComponent.{w, v, u₁, u} D b).symm ≫
        (closedPathIso h (closedComponentSentence.{u} b)).hom) =
      (eqToHom (MappingClass.sentence_closedComponent.{w, v, u₁, u} D a).symm ≫
        (closedPathIso h (closedComponentSentence.{u} a)).hom) ≫
      (Layer.of (RibbonLayer.cup ([] : List PUnit.{u + 1}))).eval (letterValue D)
          (fun g => layerValue D g) ◁
        ((Layers.evalAppend (letterValue D) (fun f => layerValue D f) (handlesPath D h a)
            (.cons (.of (.cap [])) (.nil []))).hom ≫
          z ▷ _ ≫
          (Layers.evalAppend (letterValue D) (fun f => layerValue D f) (handlesPath D h b)
            (.cons (.of (.cap [])) (.nil []))).inv) := by
    let Cu : Layers RibbonLayer ([] : List PUnit.{u + 1}) [letter] := .cons (.of (.cup [])) (.nil _)
    let Ca : Layers RibbonLayer [letter] ([] : List PUnit.{u + 1}) := .cons (.of (.cap [])) (.nil _)
    let H := handlesPath.{w, v, u₁, u} D h a
    let H' := handlesPath.{w, v, u₁, u} D h b
    have glue : ∀ {S S' P P' U U' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
        {γ : S ⟶ S'} {j : S ⟶ P} {j' : S' ⟶ P'} {m : P ⟶ P'} (E : P ≅ U) (E' : P' ≅ U')
        {z : U ⟶ U'},
        γ ≫ j' ≫ E'.hom = (j ≫ E.hom) ≫ z → m ≫ E'.hom = E.hom ≫ z → γ ≫ j' = j ≫ m := by
      intro S S' P P' U U' γ j j' m E E' z e₁ e₂
      rw [← cancel_mono E'.hom, Category.assoc, Category.assoc, e₁, e₂, Category.assoc]
    refine glue
      (Layers.evalAppend (letterValue D) (fun f => layerValue D f) Cu (H.append Ca) ≪≫
        whiskerRightIso (ρ_ _) _ ≪≫ whiskerLeftIso _
          (H.evalAppend _ _ Ca ≪≫ whiskerLeftIso _ (ρ_ _)))
      (Layers.evalAppend (letterValue D) (fun f => layerValue D f) Cu (H'.append Ca) ≪≫
        whiskerRightIso (ρ_ _) _ ≪≫ whiskerLeftIso _
          (H'.evalAppend _ _ Ca ≪≫ whiskerLeftIso _ (ρ_ _))) hγ ?_
    exact (congrArg (fun z => z ≫ _) (componentInsert Ca z).symm).trans
      (middleInsert _ _ _ _ _)
  have key : ∀ {S S' X P P' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      {a b a' b' : State.{u} []} (ea : a = a') (eb : b = b') {γ : S ⟶ S'} {j : S ⟶ P}
      {j' : S' ⟶ P'} {m : P ⟶ P'} (K : P ≫ X ≅ a.value D) (K' : P' ≫ X ≅ b.value D)
      (C : a'.value D ≅ S ≫ X) (C' : b'.value D ≅ S' ≫ X) {T : a'.value D ⟶ b'.value D},
      γ ≫ j' = j ≫ m →
      HEq (K.inv ≫ m ▷ X ≫ K'.hom) T →
      j ▷ X ≫ K.hom ≫ eqToHom (congrArg (fun s => State.value D s) ea) ≫ C.hom = 𝟙 _ →
      j' ▷ X ≫ K'.hom ≫ eqToHom (congrArg (fun s => State.value D s) eb) ≫ C'.hom = 𝟙 _ →
      T ≫ C'.hom = C.hom ≫ γ ▷ X := by
    intro S S' X P P' a b a' b' ea eb γ j j' m K K' C C' T hγ hT' hC hC'
    subst ea eb
    obtain rfl := eq_of_heq hT'
    simp only [eqToHom_refl, Category.id_comp] at hC hC'
    rw [← cancel_epi C.inv, Iso.inv_hom_id_assoc]
    have h0 : C.inv = j ▷ X ≫ K.hom := by
      rw [← cancel_mono C.hom, Iso.inv_hom_id, Category.assoc, hC]
    rw [h0]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, ← hγ, comp_whiskerRight_assoc, hC', Category.comp_id]
  have scan : ∀ n : ℕ,
      (eqToHom (MappingClass.sentence_closedComponent.{w, v, u₁, u} D n).symm ≫
        (closedPathIso h (closedComponentSentence.{u} n)).hom) ▷ t.value D ≫
        (pathCell D (componentPath.{w, v, u₁, u} h n) t).hom ≫
          eqToHom (congrArg (fun z => State.value D z) (scanPath_closedComponent D h n t)) ≫
            (componentState D h n t).hom = 𝟙 _ := by
    intro n
    have flip : ∀ {S S₁ P X : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit} (e : S = S₁)
        (c : S ⟶ P) (r : P ≫ X ⟶ S₁ ≫ X),
        c ▷ X ≫ r = eqToHom e ▷ X → (eqToHom e.symm ≫ c) ▷ X ≫ r = 𝟙 _ := by
      rintro S S₁ P X rfl c r hc
      simpa using hc
    exact flip _ _ _ (componentState_scan h n t)
  exact key (scanPath_closedComponent D h a t) (scanPath_closedComponent D h b t) _ _ _ _
    hgen hm (scan a) (scan b)

variable (hD : D.IsRibbon) (hN : IsHeadNatural D)
  (hP : ∀ q, Forest.HeadPentagon D.assoc (Forest.slots D.obj q))
  (ht : ∀ q, (Forest.ColourMap.transpose (m := D.mul) q).IsNatural D.assoc D.leftUnit)
  (hT : ∀ q, Forest.HeadTriangle D.assoc D.leftUnit D.rightUnit (Forest.slots D.obj q))
include hD hN hP ht hT

/-- **A loop inserted behind a component is a handle inserted at its start.** -/
theorem componentState_loop_pushAt (g : ℕ) (t : State.{u} []) :
    (TailMove.loop D (0 : Fin (t.count + 1))
        (loops t.count g ++ t.pairs.map fun x => (x.1.succ, x.2.succ))).pushAt.{w, v, u₁, u}
          rfl rfl ≫ (componentState D h (g + 1) t).hom =
      (componentState D h g t).hom ≫ StandardHandle.genus D g ▷ t.value D := by
  refine componentState_of_conjugate h (componentPathIso_genus h hD g) t ?_
  obtain ⟨q, ⟨⟩, ps⟩ := t
  let H := handlesPath.{w, v, u₁, u} D h g
  let s₀ : State [letter.{u}] :=
    ⟨q + 1, newestLetter q, ps.map fun x : Fin q × Fin q => (x.1.succ, x.2.succ)⟩
  have eH := scanPath_handles D h q g (ps.map fun x : Fin q × Fin q => (x.1.succ, x.2.succ))
  exact (conjugateCell_componentMiddle h (torusInsert.{w, v, u₁, u} D h g)
    (⟨q, PUnit.unit, ps⟩ : State.{u} []) (torusLoop D) (s₁ := ⟨q + 1, newestLetter q,
      loops q g ++ s₀.pairs⟩)
    eH ((scanPath_append pairPantsPath H s₀).trans (congrArg (scanPath pairPantsPath) eH))
    (((heq_of_eq (conjugateCell_evalAppend (p := .nil [letter]) (p' := pairPantsPath)
        (torusLoop.{w, v, u₁, u} D) H s₀)).trans (cast_conjugate_heq
          (scanPath_append (.nil [letter]) H s₀) (scanPath_append pairPantsPath H s₀).symm
          _)).trans (conjugateCell_congr_state _ eH))).trans
    (heq_of_eq (conjugateCell_cupTorusLoop hP ht hT hN _))

/-- **A loop removed behind a component is a handle removed at its start.** -/
theorem componentState_loop_pullAt (g : ℕ) (t : State.{u} []) :
    (TailMove.loop D (0 : Fin (t.count + 1))
        (loops t.count g ++ t.pairs.map fun x => (x.1.succ, x.2.succ))).pullAt.{w, v, u₁, u}
          rfl rfl ≫ (componentState D h g t).hom =
      (componentState D h (g + 1) t).hom ≫ StandardHandle.lower D g ▷ t.value D := by
  refine componentState_of_conjugate h (componentPathIso_lower h hD g) t ?_
  obtain ⟨q, ⟨⟩, ps⟩ := t
  let H := handlesPath.{w, v, u₁, u} D h g
  let s₀ : State [letter.{u}] :=
    ⟨q + 1, newestLetter q, ps.map fun x : Fin q × Fin q => (x.1.succ, x.2.succ)⟩
  have eH := scanPath_handles D h q g (ps.map fun x : Fin q × Fin q => (x.1.succ, x.2.succ))
  exact (conjugateCell_componentMiddle h (torusRemove.{w, v, u₁, u} D h g)
    (⟨q, PUnit.unit, ps⟩ : State.{u} []) (torusLoopClose D) (s₁ := ⟨q + 1, newestLetter q,
      loops q g ++ s₀.pairs⟩)
    ((scanPath_append pairPantsPath H s₀).trans (congrArg (scanPath pairPantsPath) eH)) eH
    (((heq_of_eq (conjugateCell_evalAppend (p := pairPantsPath) (p' := .nil [letter])
        (torusLoopClose.{w, v, u₁, u} D) H s₀)).trans (cast_conjugate_heq
          (scanPath_append pairPantsPath H s₀) (scanPath_append (.nil [letter]) H s₀).symm
          _)).trans (conjugateCell_congr_state _ eH))).trans
    (heq_of_eq (conjugateCell_cupTorusLoopClose hP ht hT hN _))

end BordismPresentation.Push
