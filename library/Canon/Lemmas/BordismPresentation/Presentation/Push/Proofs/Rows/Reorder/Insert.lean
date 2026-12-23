/-
A loop put in or taken out at a place of a component on states.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Reorder.Behind
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Reorder.Segments
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Reorder.Torus

/-!
# A loop at a place of a component

The torus put on behind the paths of `k` tori scans to a loop put in after `k` pairs, since the
layers of a torus in front keep the pairs or add one in front of them.  So a loop put in after
`k` pairs of a component is a handle inserted at that place; likewise a loop taken out.

## Main results

* `Push.componentState_insertRun`, `Push.componentState_removeRun`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (Layer Layers)
open BordismPresentation.StandardSquare (insertHandle removeHandle)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B]

/-- A cell of pairs scanned through a layer which keeps them. -/
theorem scanKeep_cell {W W₁ Q U : B} {ℓ : W ⟶ W₁} {O₁ : W₁ ⟶ Q} {O : W ⟶ Q} {X Y : Q ⟶ Q}
    {d : Q ⟶ U} (c : ℓ ≫ O₁ ≅ O ≫ 𝟙 Q) (k : X ⟶ Y) :
    ((α_ ℓ O₁ (X ≫ d)).symm ≪≫ whiskerRightIso c _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso O (λ_ (X ≫ d))).inv ≫ ℓ ◁ O₁ ◁ (k ▷ d) ≫
      ((α_ ℓ O₁ (Y ≫ d)).symm ≪≫ whiskerRightIso c _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso O (λ_ (Y ≫ d))).hom = O ◁ (k ▷ d) := by
  rw [Iso.inv_comp_eq]
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc _ = 𝟙 _ ⊗≫ ((ℓ ≫ O₁) ◁ (k ▷ d) ≫ c.hom ▷ (Y ≫ d)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A cell put in front of two portions is one put in front of the first. -/
theorem insert_portion {a : B} {P X Z Y : a ⟶ a} (η : 𝟙 a ⟶ P) (A : X ≅ Z ≫ Y) :
    (λ_ X).inv ≫ η ▷ X =
      A.hom ≫ ((λ_ Z).inv ≫ η ▷ Z) ▷ Y ≫ (whiskerLeftIso P A ≪≫ (α_ P Z Y).symm).inv := by
  dsimp [whiskerLeftIso]
  calc _ = 𝟙 _ ⊗≫ η ▷ X ⊗≫ P ◁ (A.hom ≫ A.inv) ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (η ▷ X ≫ P ◁ A.hom) ⊗≫ P ◁ A.inv ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A cell taken out in front of two portions is one taken out in front of the first. -/
theorem remove_portion {a : B} {P X Z Y : a ⟶ a} (η : P ⟶ 𝟙 a) (A : X ≅ Z ≫ Y) :
    η ▷ X ≫ (λ_ X).hom =
      (whiskerLeftIso P A ≪≫ (α_ P Z Y).symm).hom ≫ (η ▷ Z ≫ (λ_ Z).hom) ▷ Y ≫ A.inv := by
  dsimp [whiskerLeftIso]
  calc _ = 𝟙 _ ⊗≫ P ◁ (A.hom ≫ A.inv) ⊗≫ η ▷ X ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ A.hom ⊗≫ (P ◁ A.inv ≫ η ▷ X) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end Cells

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} (h : D.RigidityLaw) {q : ℕ}
  (ps : List (Fin q × Fin q))

/-- **A cell of the pairs of a component behind the three layers of a torus** is that cell behind
a further pair. -/
theorem conjugateCell_behindThree {g g' : ℕ}
    {m : pathValue D (handlesPath.{w, v, u₁, u} D h g) ⟶
      pathValue D (handlesPath.{w, v, u₁, u} D h g')}
    {κ : pairsRun D (loops q g) ⟶ pairsRun D (loops q g')}
    (hm : HEq (conjugateCell m (⟨q + 1, newestLetter.{u} q, olderPairs ps⟩ : State [letter.{u}]))
      (loopsCell.{w, v, u₁, u} [letter] ps κ)) :
    HEq (conjugateCell
        (p := handlesPath.{w, v, u₁, u} D h (g + 1)) (q := handlesPath.{w, v, u₁, u} D h (g' + 1))
        (behindThree D m) (⟨q + 1, newestLetter.{u} q, olderPairs ps⟩ : State [letter.{u}]))
      (loopsCell.{w, v, u₁, u} (g := g + 1) (g' := g' + 1) [letter] ps
        (Forest.pairAct D.mul (D.unit ≫ D.comul) (0 : Fin (q + 1)) 0 ◁ κ)) := by
  let s₀ : State [letter.{u}] := ⟨q + 1, newestLetter.{u} q, olderPairs ps⟩
  let f₁ : Layer RibbonLayer.{u} [letter] [letter, letter, letter] :=
    .cons letter (.of (.pair []))
  let f₂ : Layer RibbonLayer.{u} [letter, letter, letter] [letter, letter] :=
    .of (.pants [letter])
  let f₃ : Layer RibbonLayer.{u} [letter, letter] [letter] := .of (.pants [])
  have ea := scanPath_handles D h q g (olderPairs ps)
  have eb := scanPath_handles D h q g' (olderPairs ps)
  have e₃ := (stateCell_conjugate_heq f₃ ea eb hm).trans (heq_of_eq
    (scanKeep_cell (scanActCell D f₃ (constNest (0 : Fin (q + 1)) [letter]))
      ((pairsRunAppend D _ _).hom ≫ κ ▷ _ ≫ (pairsRunAppend D _ _).inv)))
  have e₂ := (stateCell_conjugate_heq f₂ (congrArg (scanState f₃) ea) (congrArg (scanState f₃) eb)
    e₃).trans (heq_of_eq
    (scanKeep_cell (scanActCell D f₂ (constNest (0 : Fin (q + 1)) [letter, letter]))
      ((pairsRunAppend D _ _).hom ≫ κ ▷ _ ≫ (pairsRunAppend D _ _).inv)))
  have last : ∀ {g g' : ℕ} (κ : pairsRun D (loops q g) ⟶ pairsRun D (loops q g')),
      (stateCell D f₁ ⟨q + 1, constNest 0 [letter, letter, letter],
            loops q g ++ olderPairs ps⟩).inv ≫
          f₁.eval (letterValue D) (fun f => layerValue D f) ◁
            loopsCell [letter, letter, letter] ps κ ≫
          (stateCell D f₁ ⟨q + 1, constNest 0 [letter, letter, letter],
            loops q g' ++ olderPairs ps⟩).hom =
        loopsCell (g := g + 1) (g' := g' + 1) [letter] ps
          (Forest.pairAct D.mul (D.unit ≫ D.comul) (0 : Fin (q + 1)) 0 ◁ κ) := by
    intro g g' κ
    refine (Iso.inv_comp_eq _).2 ?_
    refine (scanPair_cell (scanActCell D f₁
      (constNest (0 : Fin (q + 1)) [letter, letter, letter])) _).trans ?_
    refine congrArg (fun z => _ ≫ _ ◁ z ▷ _) ?_
    exact cons_portion (P := Forest.pairAct D.mul (D.unit ≫ D.comul) (0 : Fin (q + 1)) 0)
      (pairsRunAppend D _ _) (pairsRunAppend D _ _) κ
  have e₁ := (stateCell_conjugate_heq f₁ (congrArg (fun s => scanState f₂ (scanState f₃ s)) ea)
    (congrArg (fun s => scanState f₂ (scanState f₃ s)) eb) e₂).trans (heq_of_eq (last κ))
  let p := handlesPath.{w, v, u₁, u} D h g
  let p' := handlesPath.{w, v, u₁, u} D h g'
  refine (heq_of_eq ?_).trans e₁
  refine (conjugateCell_cons (p := .cons f₂ (.cons f₃ p)) (q := .cons f₂ (.cons f₃ p')) f₁ _
    s₀).trans (congrArg (fun z => _ ≫ _ ◁ z ≫ _) ?_)
  refine (conjugateCell_cons (p := .cons f₃ p) (q := .cons f₃ p') f₂ _ s₀).trans
    (congrArg (fun z => _ ≫ _ ◁ z ≫ _) ?_)
  exact conjugateCell_cons (p := p) (q := p') f₃ _ s₀

variable (hP : ∀ q, Forest.HeadPentagon D.assoc (Forest.slots D.obj q))
  (ht : ∀ q, (Forest.ColourMap.transpose (m := D.mul) q).IsNatural D.assoc D.leftUnit)
  (hT : ∀ q, Forest.HeadTriangle D.assoc D.leftUnit D.rightUnit (Forest.slots D.obj q))
  (hA : Forest.Respects (Forest.absorb D.mul D.leftUnit (q + 1) 0)
    ((Forest.cupCarries D.unit (Forest.act D.mul (q + 1) 0)).comp
      (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0))
    (Forest.Carries.id (Forest.act D.mul (q + 1) 0)))
  (hM : Forest.Respects (Forest.merge D.mul D.assoc (q + 1) 0)
    ((Forest.pass D.mul D.assoc D.braid (q + 1) 0 0).shift.comp
      (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0))
    ((Forest.pantsCarries D.mul (Forest.act D.mul (q + 1) 0)).comp
      (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)))
include hP ht hT hA hM

/-- The torus put in front scans to a loop put in first. -/
theorem conjugateCell_torusInsert (g : ℕ) : HEq (conjugateCell (torusInsert.{w, v, u₁, u} D h g)
      (⟨q + 1, newestLetter.{u} q, olderPairs ps⟩ : State [letter.{u}]))
    (loopsCell.{w, v, u₁, u} (g := g) (g' := g + 1) [letter] ps
      ((λ_ (pairsRun D (loops q g))).inv ≫ loopCell D 0 ▷ _)) := by
  let H := handlesPath.{w, v, u₁, u} D h g
  let s₀ : State [letter.{u}] := ⟨q + 1, newestLetter.{u} q, olderPairs ps⟩
  have eH := scanPath_handles D h q g (olderPairs ps)
  refine (((heq_of_eq (conjugateCell_evalAppend (p := .nil [letter]) (p' := pairPantsPath)
      (torusLoop.{w, v, u₁, u} D) H s₀)).trans (cast_conjugate_heq
        (scanPath_append (.nil [letter]) H s₀) (scanPath_append pairPantsPath H s₀).symm
        _)).trans (conjugateCell_congr_state _ eH)).trans (heq_of_eq ?_)
  exact (conjugateCell_torusLoop hP ht hT hA hM _).trans
    (congrArg (fun z => _ ◁ z ▷ _) (insert_portion (loopCell D (0 : Fin (q + 1)))
      (pairsRunAppend D _ _)))

/-- **The torus put on behind the paths of `k` tori scans to a loop put in after `k` pairs.** -/
theorem conjugateCell_insertPath : ∀ g k : ℕ,
    HEq (conjugateCell (insertPath.{w, v, u₁, u} D h g k)
        (⟨q + 1, newestLetter.{u} q, olderPairs ps⟩ : State [letter.{u}]))
      (loopsCell.{w, v, u₁, u} [letter] ps (insertRun D q g k))
  | g, 0 => conjugateCell_torusInsert h ps hP ht hT hA hM g
  | 0, _ + 1 => conjugateCell_torusInsert h ps hP ht hT hA hM 0
  | g + 1, k + 1 => conjugateCell_behindThree h ps (conjugateCell_insertPath g k)

/-- The torus taken off in front scans to a loop taken out first. -/
theorem conjugateCell_torusRemove (g : ℕ) : HEq (conjugateCell (torusRemove.{w, v, u₁, u} D h g)
      (⟨q + 1, newestLetter.{u} q, olderPairs ps⟩ : State [letter.{u}]))
    (loopsCell.{w, v, u₁, u} (g := g + 1) (g' := g) [letter] ps
      (unloopCell D 0 ▷ _ ≫ (λ_ (pairsRun D (loops q g))).hom)) := by
  let H := handlesPath.{w, v, u₁, u} D h g
  let s₀ : State [letter.{u}] := ⟨q + 1, newestLetter.{u} q, olderPairs ps⟩
  have eH := scanPath_handles D h q g (olderPairs ps)
  refine (((heq_of_eq (conjugateCell_evalAppend (p := pairPantsPath) (p' := .nil [letter])
      (torusLoopClose.{w, v, u₁, u} D) H s₀)).trans (cast_conjugate_heq
        (scanPath_append pairPantsPath H s₀) (scanPath_append (.nil [letter]) H s₀).symm
        _)).trans (conjugateCell_congr_state _ eH)).trans (heq_of_eq ?_)
  exact (conjugateCell_torusLoopClose hP ht hT hA hM _).trans
    (congrArg (fun z => _ ◁ z ▷ _) (remove_portion (unloopCell D (0 : Fin (q + 1)))
      (pairsRunAppend D _ _)))

/-- **The torus taken off behind the paths of `k` tori scans to a loop taken out after `k`
pairs.** -/
theorem conjugateCell_removePath : ∀ g k : ℕ,
    HEq (conjugateCell (removePath.{w, v, u₁, u} D h g k)
        (⟨q + 1, newestLetter.{u} q, olderPairs ps⟩ : State [letter.{u}]))
      (loopsCell.{w, v, u₁, u} [letter] ps (removeRun D q g k))
  | g, 0 => conjugateCell_torusRemove h ps hP ht hT hA hM g
  | 0, _ + 1 => conjugateCell_torusRemove h ps hP ht hT hA hM 0
  | g + 1, k + 1 => conjugateCell_behindThree h ps (conjugateCell_removePath g k)

omit hP ht hT hA hM

/-- A cell of the pairs behind the cap of the newest colour, read from the whole component. -/
theorem componentState_of_loopsCell {a b : ℕ}
    {γ : MappingClass.surface D a ⟶ MappingClass.surface D b}
    {z : pathValue D (handlesPath.{w, v, u₁, u} D h a) ⟶
      pathValue D (handlesPath.{w, v, u₁, u} D h b)}
    (hγ : γ ≫ (componentPathIso.{w, v, u₁, u} D h b).hom =
      (componentPathIso.{w, v, u₁, u} D h a).hom ≫
        layerValue D (.cup ([] : List PUnit.{u + 1})) ◁ z ▷ layerValue D (.cap []))
    {κ : pairsRun D (loops q a) ⟶ pairsRun D (loops q b)}
    (hz : HEq (conjugateCell z (⟨q + 1, newestLetter.{u} q, olderPairs ps⟩ : State [letter.{u}]))
      (loopsCell.{w, v, u₁, u} [letter] ps κ)) :
    loopsCell.{w, v, u₁, u} [] ps κ ≫
        (componentState D h b (⟨q, PUnit.unit, ps⟩ : State.{u} [])).hom =
      (componentState D h a (⟨q, PUnit.unit, ps⟩ : State.{u} [])).hom ≫
        γ ▷ (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D := by
  let t : State.{u} [] := ⟨q, PUnit.unit, ps⟩
  refine componentState_of_conjugate h hγ t ?_
  let Ca : Layers RibbonLayer [letter] ([] : List PUnit.{u + 1}) := .cons (.of (.cap [])) (.nil _)
  let H := handlesPath.{w, v, u₁, u} D h a
  let H' := handlesPath.{w, v, u₁, u} D h b
  let f : Layer RibbonLayer.{u} [] [letter] := .of (.cup [])
  refine (heq_of_eq (conjugateCell_cons (p := H.append Ca) (q := H'.append Ca) f _ t)).trans ?_
  exact (stateCell_conjugate_heq f
    ((scanPath_append H Ca t).trans (scanPath_handles D h q a (olderPairs ps)))
    ((scanPath_append H' Ca t).trans (scanPath_handles D h q b (olderPairs ps)))
    (((heq_of_eq (conjugateCell_evalAppend z Ca t)).trans
      (cast_conjugate_heq (scanPath_append H Ca t) (scanPath_append H' Ca t).symm _)).trans
        hz)).trans (heq_of_eq
    (scanKeep_cell (scanActCell D f (constNest (0 : Fin (q + 1)) [letter]))
      ((pairsRunAppend D _ _).hom ≫ κ ▷ _ ≫ (pairsRunAppend D _ _).inv)))

variable (hD : D.IsRibbon)
include hP ht hT hA hM hD

/-- **A loop put in after `k` pairs of a component is a handle inserted at that place.** -/
theorem componentState_insertRun (g k : ℕ) :
    loopsCell.{w, v, u₁, u} [] ps (insertRun D q g k) ≫
        (componentState D h (g + 1) (⟨q, PUnit.unit, ps⟩ : State.{u} [])).hom =
      (componentState D h g (⟨q, PUnit.unit, ps⟩ : State.{u} [])).hom ≫
        insertHandle D g k ▷ (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D :=
  componentState_of_loopsCell h ps (componentPathIso_insert h hD g k)
    (conjugateCell_insertPath h ps hP ht hT hA hM g k)

/-- **A loop taken out after `k` pairs of a component is a handle removed at that place.** -/
theorem componentState_removeRun (g k : ℕ) :
    loopsCell.{w, v, u₁, u} [] ps (removeRun D q g k) ≫
        (componentState D h g (⟨q, PUnit.unit, ps⟩ : State.{u} [])).hom =
      (componentState D h (g + 1) (⟨q, PUnit.unit, ps⟩ : State.{u} [])).hom ≫
        removeHandle D g k ▷ (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D :=
  componentState_of_loopsCell h ps (componentPathIso_remove h hD g k)
    (conjugateCell_removePath h ps hP ht hT hA hM g k)

end BordismPresentation.Push
