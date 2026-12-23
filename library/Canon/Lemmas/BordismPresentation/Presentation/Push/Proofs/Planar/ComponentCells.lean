/-
Loops inserted in the path of a component and their values in front of a state.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.HandleCells

/-!
# Twists in the path of a component

The path of a component is the cup, its row of handles and the cap.  A cell of the row scans, in
front of a state without letters, to what the cup carries of its row value; carried to the
surface it is the cell of the surface that the cell of the path stands for.

## Main definitions

* `Push.componentCell`: a cell of the row of handles in the path of a component.

## Main results

* `Push.componentFront_unitPull`: row values on the surface.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (Layer Layers)
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Push

open MappingClass

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- A cell of a path in front of a further path. -/
def appendCell {L L' L'' : List PUnit.{u + 1}} {p : Layers RibbonLayer L L'}
    (m : pathValue D p ⟶ pathValue D p) (r : Layers RibbonLayer L' L'') :
    pathValue D (p.append r) ⟶ pathValue D (p.append r) :=
  (p.evalAppend _ _ r).hom ≫ m ▷ pathValue D r ≫ (p.evalAppend _ _ r).inv

/-- A cell in front of a further path is conjugated at the state which that scans to. -/
theorem conjugateCell_appendCell {L L' L'' : List PUnit.{u + 1}} {p : Layers RibbonLayer L L'}
    {m : pathValue D p ⟶ pathValue D p} (r : Layers RibbonLayer L' L'') {t : State L''}
    {s : State L'} (e : scanPath r t = s) {x : EndsAut D (scanPath p s)}
    (hx : conjugateCell m s = (endsHom D _ _ x).hom)
    (e' : scanPath (p.append r) t = scanPath p s) :
    conjugateCell (appendCell m r) t = (endsHom D _ _ (castEnds D e'.symm x)).hom := by
  subst e
  rw [endsHom_castEnds, ← hx]
  have key : ∀ {a b c : N.carrier} {PR : a ⟶ c} {P : a ⟶ b} {R : b ⟶ c} {d : N.carrier}
      {V : c ⟶ d} {W : b ⟶ d} {S S' : a ⟶ d} (ev : PR ≅ P ≫ R) (K : PR ≫ V ≅ S) (k : R ≫ V ≅ W)
      (pp : P ≫ W ≅ S') (E : S = S') (m : P ⟶ P),
      K.hom ≫ eqToHom E = ev.hom ▷ V ≫ (α_ P R V).hom ≫ P ◁ k.hom ≫ pp.hom →
      K.inv ≫ (ev.hom ≫ m ▷ R ≫ ev.inv) ▷ V ≫ K.hom =
        eqToHom E ≫ (pp.inv ≫ m ▷ W ≫ pp.hom) ≫ eqToHom E.symm := by
    intro a b c PR P R d V W S S' ev K k pp E m he
    subst E
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at he ⊢
    have hi : K.inv = pp.inv ≫ P ◁ k.inv ≫ (α_ P R V).inv ≫ ev.inv ▷ V := by
      have h' := congrArg Iso.inv (show K = whiskerRightIso ev V ≪≫ α_ P R V ≪≫
        whiskerLeftIso P k ≪≫ pp from Iso.ext he)
      simpa using h'
    rw [he, hi]
    simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
    rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc]
    simp
  exact key (p.evalAppend _ _ r) (pathCell D (p.append r) t) (pathCell D r t)
    (pathCell D p (scanPath r t)) (congrArg (fun z => State.value D z) e') m
    (by simpa using pathCell_append_of_eq p r t rfl e')

variable (h : D.RigidityLaw)

/-- A cell of the row of handles in the path of a component. -/
def componentCell (g : ℕ)
    (m : pathValue D (handlesPath.{w, v, u₁, u} D h g) ⟶
      pathValue D (handlesPath.{w, v, u₁, u} D h g)) :
    pathValue D (componentPath.{w, v, u₁, u} h g) ⟶ pathValue D (componentPath h g) :=
  Layer.eval (letterValue D) (fun f => layerValue D f) (.of (.cup [])) ◁
    appendCell m (.cons (.of (.cap [])) (.nil _))

variable {h} (he : HasEndsLaws.{w, v, u₁, u} D) {q : ℕ} {ps : List (Fin q × Fin q)} {g : ℕ}
  {m : pathValue D (handlesPath.{w, v, u₁, u} D h g) ⟶
    pathValue D (handlesPath.{w, v, u₁, u} D h g)}
  {x : Aut (row D.mul D.unit (0 : Fin (q + 1)) (newestEnds q g [letter.{u}]))}
include he

/-- A row value in the path of a component scans to what the cup carries of it. -/
theorem conjugateCell_componentCell (hx : HasRowValue ps h g m x) :
    conjugateCell (componentCell h g m) (⟨q, PUnit.unit, ps⟩ : State.{u} []) =
      (endsHom D _ _ (castEnds D (scanPath_closedComponent D h g ⟨q, PUnit.unit, ps⟩).symm
        (frontHom D ps g [] (unitPull D g x)))).hom := by
  have e : scanPath ((handlesPath.{w, v, u₁, u} D h g).append (.cons (.of (.cap [])) (.nil _)))
      (⟨q, PUnit.unit, ps⟩ : State.{u} []) = rowState ps g [letter] :=
    scanPath_handles_cap h q ps g
  have h₁ := conjugateCell_appendCell (p := handlesPath.{w, v, u₁, u} D h g)
    (.cons (.of (.cap [])) (.nil _)) (t := (⟨q, PUnit.unit, ps⟩ : State.{u} []))
    (s := rowState ps 0 [letter]) rfl hx
    (e.trans (scanPath_handles D h q g (olderPairs ps)).symm)
  refine (conjugateCell_cons_ends he (.of (.cup [])) e (h₁.trans
    (congrArg (fun y => Iso.hom (endsHom D _ _ y)) (castEnds_castEnds _ _ _)))).trans ?_
  exact congrArg (fun y => Iso.hom (endsHom D _ _ (castEnds D _ y))) (scanEnds_rowCup ps g x)

/-- **A row value on the surface of the component.** -/
theorem componentFront_unitPull (hx : HasRowValue ps h g m x) {z : Aut (surface D g)}
    (hz : eqToHom (sentence_closedComponent.{w, v, u₁, u} D g) ≫ z.hom ≫
        eqToHom (sentence_closedComponent.{w, v, u₁, u} D g).symm ≫
          (closedPathIso h (closedComponentSentence g)).hom =
      (closedPathIso h (closedComponentSentence g)).hom ≫ componentCell h g m) :
    componentFront h q g ps (unitPull D g x) =
      afterHom (surface D g) _ z := by
  refine Iso.ext ?_
  let t : State.{u} [] := ⟨q, PUnit.unit, ps⟩
  have hc := (conjugateCell_componentCell he hx).trans
    (endsHom_castEnds (scanPath_closedComponent D h g t).symm (frontHom D ps g [] (unitPull D g x)))
  have key : ∀ {a c : N.carrier} {A P S : a ⟶ a} {V : a ⟶ c} {W W' : a ⟶ c} (j : A ≅ P)
      (pc : P ≫ V ≅ W) (E : W = W') (C : W' ≅ S ≫ V) (eA : A = S) (m : P ⟶ P) (y : W' ⟶ W')
      (z : S ⟶ S),
      j.hom ▷ V ≫ pc.hom ≫ eqToHom E ≫ C.hom = eqToHom eA ▷ V →
      eqToHom eA ≫ z ≫ eqToHom eA.symm ≫ j.hom = j.hom ≫ m →
      pc.inv ≫ m ▷ V ≫ pc.hom = eqToHom E ≫ y ≫ eqToHom E.symm →
      C.inv ≫ y ≫ C.hom = z ▷ V := by
    intro a c A P S V W W' j pc E C eA m y z hC hm hy
    subst E eA
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, id_whiskerRight] at hC hm hy
    have hp : pc.hom ≫ C.hom = j.inv ▷ V := by
      rw [← cancel_epi (j.hom ▷ V), hC, hom_inv_whiskerRight]
    have hCi : C.inv ≫ pc.inv = j.hom ▷ V :=
      congrArg Iso.inv (show pc ≪≫ C = (whiskerRightIso j V).symm from Iso.ext hp)
    rw [← hy]
    simp only [Category.assoc]
    rw [reassoc_of% hCi, hp, ← comp_whiskerRight, ← comp_whiskerRight, ← Category.assoc, ← hm]
    simp
  exact key (closedPathIso h (closedComponentSentence g))
    (pathCell D (componentPath h g) t)
    (congrArg (fun s => State.value D s) (scanPath_closedComponent D h g t))
    (componentState D h g t) (sentence_closedComponent D g) (componentCell h g m) _ z.hom
    (componentState_scan h g t) hz hc

end BordismPresentation.Push
