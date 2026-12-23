/-
Operators on windows of consecutive slots.
-/
import Canon.Lemmas.RibbonGraph.Eval.TensorList
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.SlotBraid

/-!
# Windows of slots

The product at the slots splits at every slot, and an operator on the product at consecutive
slots acts on the product at all slots beside the others.  Both agree with the concatenation of
lists of objects and are natural in the objects.

## Main definitions

* `FieldTheoryResults.Orbifold.slotsListIso`: the product at the slots as that of a list.
* `FieldTheoryResults.Orbifold.slotsSplit`: the product split after `g` slots.
* `FieldTheoryResults.Orbifold.windowOp`: an operator on the slots `a, …, a + g - 1`.

## Main results

* `FieldTheoryResults.Orbifold.slotsListIso_append`: the split is concatenation.
* `FieldTheoryResults.Orbifold.windowOp_natural`: naturality.
* `FieldTheoryResults.Orbifold.windowOp_id`: the identity.
-/

open CategoryTheory MonoidalCategory RibbonGraphB

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product at the slots as the product of a list. -/
def slotsListIso : ∀ {n : ℕ} (W : Fin n → C), tensorList (List.ofFn W) ≅ slotsObj W
  | 0, W => eqToIso (congrArg tensorList (List.ofFn_zero (f := W)))
  | _ + 1, W => eqToIso (congrArg tensorList List.ofFn_succ) ≪≫ tensorListCons (W 0) _ ≪≫
      whiskerLeftIso (W 0) (slotsListIso fun s => W s.succ)

/-- The product at the slots split after the first `g`. -/
def slotsSplit : ∀ (g m : ℕ) {n : ℕ} (h : m + g = n) (W : Fin n → C),
    slotsObj W ≅ slotsObj (fun j : Fin g => W ⟨j, by omega⟩) ⊗
      slotsObj (fun j : Fin m => W ⟨j + g, by omega⟩)
  | 0, _, _, rfl, W => (λ_ (slotsObj W)).symm
  | g + 1, m, _, rfl, W => whiskerLeftIso (W 0) (slotsSplit g m rfl fun s => W s.succ) ≪≫
      (α_ _ _ _).symm

/-- The split is natural. -/
theorem slotsSplit_natural : ∀ (g m : ℕ) {n : ℕ} (h : m + g = n) {W W' : Fin n → C}
    (u : ∀ s, W s ⟶ W' s),
    slotsMap u ≫ (slotsSplit g m h W').hom = (slotsSplit g m h W).hom ≫
      (slotsMap (fun j : Fin g => u ⟨j, by omega⟩) ⊗ₘ
        slotsMap (fun j : Fin m => u ⟨j + g, by omega⟩))
  | 0, m, _, rfl, W, W', u => by
    change slotsMap u ≫ (λ_ (slotsObj W')).inv = (λ_ (slotsObj W)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ slotsMap u)
    rw [id_tensorHom, leftUnitor_inv_naturality]
  | g + 1, m, _, rfl, W, W', u => by
    have ih := slotsSplit_natural g m rfl fun s => u s.succ
    change (u 0 ⊗ₘ slotsMap fun s => u s.succ) ≫
        W' 0 ◁ (slotsSplit g m rfl fun s => W' s.succ).hom ≫ (α_ _ _ _).inv =
      (W 0 ◁ (slotsSplit g m rfl fun s => W s.succ).hom ≫ (α_ _ _ _).inv) ≫
        ((u 0 ⊗ₘ slotsMap fun j : Fin g => u ⟨j + 1, _⟩) ⊗ₘ _)
    rw [Category.assoc, ← associator_inv_naturality, ← Category.assoc, ← Category.assoc,
      ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp]
    exact congrArg (fun z => (u 0 ⊗ₘ z) ≫ (α_ _ _ _).inv) ih

/-- **The split is the concatenation of lists.** -/
theorem slotsListIso_append : ∀ (g m : ℕ) {n : ℕ} (h : m + g = n) (W : Fin n → C)
    (e : List.ofFn (fun j : Fin g => W ⟨j, by omega⟩) ++
      List.ofFn (fun j : Fin m => W ⟨j + g, by omega⟩) = List.ofFn W),
    (tensorListAppend _ _).hom ≫ eqToHom (congrArg tensorList e) ≫ (slotsListIso W).hom =
      ((slotsListIso fun j : Fin g => W ⟨j, by omega⟩).hom ⊗ₘ
          (slotsListIso fun j : Fin m => W ⟨j + g, by omega⟩).hom) ≫
        (slotsSplit g m h W).inv
  | 0, m, _, rfl, W, e => by
    have key : ∀ {L M : List C} (hL : L = []) (e : L ++ M = M) {X : C} (f : tensorList M ⟶ X),
        (tensorListAppend L M).hom ≫ eqToHom (congrArg tensorList e) ≫ f =
          (eqToHom (congrArg tensorList hL) ⊗ₘ f) ≫ (λ_ X).hom := by
      intro L M hL e X f
      subst hL
      simp only [eqToHom_refl, Category.id_comp, tensorListAppend_nil_hom, id_tensorHom]
      exact (leftUnitor_naturality f).symm
    exact key List.ofFn_zero e (slotsListIso W).hom
  | g + 1, m, _, rfl, W, e => by
    let W₁ : Fin (m + g) → C := fun s => W (Fin.succ s)
    have e₁ : List.ofFn (fun j : Fin g => W₁ ⟨j, by omega⟩) ++
        List.ofFn (fun j : Fin m => W₁ ⟨j + g, by omega⟩) = List.ofFn W₁ := by
      rw [List.ofFn_succ, List.ofFn_succ (f := W)] at e
      exact List.tail_eq_of_cons_eq e
    have ih := slotsListIso_append g m rfl W₁ e₁
    have key : ∀ {x : C} {L L' M N N' : List C} (hL : L' = x :: L) (hN : N' = x :: N)
        (e : L ++ M = N) (e' : L' ++ M = N') {X Y Z : C} (f : tensorList L ⟶ X)
        (g : tensorList M ⟶ Y) (l : tensorList N ⟶ Z) (s : X ⊗ Y ⟶ Z),
        (tensorListAppend L M).hom ≫ eqToHom (congrArg tensorList e) ≫ l = (f ⊗ₘ g) ≫ s →
        (tensorListAppend L' M).hom ≫ eqToHom (congrArg tensorList e') ≫
            eqToHom (congrArg tensorList hN) ≫ (tensorListCons x N).hom ≫ x ◁ l =
          ((eqToHom (congrArg tensorList hL) ≫ (tensorListCons x L).hom ≫ x ◁ f) ⊗ₘ g) ≫
            (α_ x X Y).hom ≫ x ◁ s := by
      intro x L L' M N N' hL hN e e' X Y Z f g l s h
      subst hL hN e
      simp only [eqToHom_refl, Category.id_comp] at h ⊢
      rw [tensorListAppend_cons_hom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← MonoidalCategory.whiskerLeft_comp, h, MonoidalCategory.whiskerLeft_comp]
      simp [MonoidalCategory.tensorHom_def, ← whisker_exchange]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange,
        MonoidalCategory.whiskerLeft_comp_assoc]
    refine Eq.trans ?_ ((key ?_ ?_ e₁ e _ _ _ _ ih).trans ?_)
    pick_goal 2; · exact List.ofFn_succ
    pick_goal 2; · exact List.ofFn_succ
    · rfl
    · rfl

/-- **An operator on a window of slots**, beside the other slots. -/
def windowOp : ∀ (a g m : ℕ) {n : ℕ} (h : m + g + a = n) (W : Fin n → C),
    (slotsObj (fun j : Fin g => W ⟨j + a, by omega⟩) ⟶
      slotsObj (fun j : Fin g => W ⟨j + a, by omega⟩)) → (slotsObj W ⟶ slotsObj W)
  | 0, g, m, _, rfl, W, f => (slotsSplit g m rfl W).hom ≫ f ▷ _ ≫ (slotsSplit g m rfl W).inv
  | a + 1, g, m, _, rfl, W, f => W 0 ◁ windowOp a g m rfl (fun s => W s.succ) f

/-- The identity of a window is the identity. -/
theorem windowOp_id : ∀ (a g m : ℕ) {n : ℕ} (h : m + g + a = n) (W : Fin n → C),
    windowOp a g m h W (𝟙 _) = 𝟙 _
  | 0, g, m, _, rfl, W => by simp [windowOp]
  | a + 1, g, m, _, rfl, W => by
    change W 0 ◁ windowOp a g m rfl (fun s => W s.succ) (𝟙 _) = _
    rw [windowOp_id a g m rfl, MonoidalCategory.whiskerLeft_id]
    rfl

/-- **Natural operators on a window give natural operators.** -/
theorem windowOp_natural : ∀ (a g m : ℕ) {n : ℕ} (h : m + g + a = n) {W W' : Fin n → C}
    (u : ∀ s, W s ⟶ W' s)
    (f : slotsObj (fun j : Fin g => W ⟨j + a, by omega⟩) ⟶
      slotsObj (fun j : Fin g => W ⟨j + a, by omega⟩))
    (f' : slotsObj (fun j : Fin g => W' ⟨j + a, by omega⟩) ⟶
      slotsObj (fun j : Fin g => W' ⟨j + a, by omega⟩)),
    f ≫ slotsMap (fun j : Fin g => u ⟨j + a, by omega⟩) =
      slotsMap (fun j : Fin g => u ⟨j + a, by omega⟩) ≫ f' →
    windowOp a g m h W f ≫ slotsMap u = slotsMap u ≫ windowOp a g m h W' f'
  | 0, g, m, _, rfl, W, W', u, f, f', hf => by
    change ((slotsSplit g m rfl W).hom ≫ f ▷ _ ≫ (slotsSplit g m rfl W).inv) ≫ slotsMap u = _
    have hs := slotsSplit_natural g m rfl u
    rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at hs
    simp only [Category.assoc]
    rw [hs]
    change _ = slotsMap u ≫ (slotsSplit g m rfl W').hom ≫ f' ▷ _ ≫ (slotsSplit g m rfl W').inv
    rw [← Category.assoc (slotsMap u), slotsSplit_natural g m rfl u]
    simp only [Category.assoc, ← tensorHom_id]
    rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
      Category.comp_id]
    exact congrArg (fun z => _ ≫ (z ⊗ₘ _) ≫ _) hf
  | a + 1, g, m, _, rfl, W, W', u, f, f', hf => by
    change W 0 ◁ windowOp a g m rfl (fun s => W s.succ) f ≫ (u 0 ⊗ₘ slotsMap fun s => u s.succ) =
      (u 0 ⊗ₘ slotsMap fun s => u s.succ) ≫ W' 0 ◁ windowOp a g m rfl (fun s => W' s.succ) f'
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      windowOp_natural a g m rfl (fun s => u s.succ) f f' hf, Category.id_comp, Category.comp_id]
    rfl

end FieldTheoryResults.Orbifold

end
