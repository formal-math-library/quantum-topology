/-
Braids on slots with their own objects.
-/
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LoopCoupon.Insertion
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Braids on slots

The product of objects at slots is a functor of their family, additive and homogeneous at each
slot.  A word of a braid acts from the product of the exchanged family to that of the family,
naturally, as `SlotTrace` asks of an operator.

## Main definitions

* `FieldTheoryResults.Orbifold.slotsMap`, `slotsFunctor`: the product of morphisms at the slots.
* `FieldTheoryResults.Orbifold.slotCross`, `slotBraid`: a crossing and the braid of a word.

## Main results

* `FieldTheoryResults.Orbifold.slotBraid_naturality`: the braid of a word is natural in the objects.
* `FieldTheoryResults.Orbifold.slotsMap_update_add`, `slotsMap_update_smul`: linearity at each slot.
-/

open CategoryTheory MonoidalCategory
open Braid.BraidGroup (adjSwap)
open Braid (strandPerm)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product of morphisms at the slots. -/
def slotsMap : ∀ {n : ℕ} {a b : Fin n → C}, (∀ s, a s ⟶ b s) → (slotsObj a ⟶ slotsObj b)
  | 0, _, _, _ => 𝟙 _
  | _ + 1, _, _, g => g 0 ⊗ₘ slotsMap fun s => g s.succ

/-- Identities at the slots give the identity. -/
theorem slotsMap_id : ∀ {n : ℕ} (a : Fin n → C), slotsMap (fun s => 𝟙 (a s)) = 𝟙 (slotsObj a)
  | 0, _ => rfl
  | _ + 1, a => by rw [slotsMap, slotsMap_id]; exact id_tensorHom_id _ _

/-- Products compose slot by slot. -/
theorem slotsMap_comp : ∀ {n : ℕ} {a b c : Fin n → C} (g : ∀ s, a s ⟶ b s) (h : ∀ s, b s ⟶ c s),
    slotsMap g ≫ slotsMap h = slotsMap fun s => g s ≫ h s
  | 0, _, _, _, _, _ => Category.id_comp _
  | _ + 1, _, _, _, g, h => by
    rw [slotsMap, slotsMap, tensorHom_comp_tensorHom, slotsMap_comp]
    rfl

/-- **The product of the objects at the slots**, as a functor. -/
def slotsFunctor (n : ℕ) : (Fin n → C) ⥤ C where
  obj a := slotsObj a
  map g := slotsMap g
  map_id a := slotsMap_id a
  map_comp g h := (slotsMap_comp g h).symm

/-- A product of identifications is an identification. -/
theorem slotsMap_eqToHom {n : ℕ} {a b : Fin n → C} (h : ∀ s, a s = b s) :
    slotsMap (fun s => eqToHom (h s)) = eqToHom (congrArg slotsObj (funext h)) := by
  obtain rfl : a = b := funext h
  exact slotsMap_id a

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- The product is additive at each slot. -/
theorem slotsMap_update_add : ∀ {n : ℕ} {a b : Fin n → C} (g : ∀ s, a s ⟶ b s) (s : Fin n)
    (x y : a s ⟶ b s), slotsMap (Function.update g s (x + y)) =
      slotsMap (Function.update g s x) + slotsMap (Function.update g s y)
  | 0, _, _, _, s, _, _ => s.elim0
  | n + 1, a, b, g, s, x, y => by
    induction s using Fin.cases with
    | zero =>
      simp only [slotsMap, Function.update_self,
        Function.update_of_ne (Fin.succ_ne_zero _)]
      exact MonoidalPreadditive.add_tensor ..
    | succ s =>
      have e : ∀ z : a s.succ ⟶ b s.succ, (fun j : Fin n => Function.update g s.succ z j.succ) =
          Function.update (fun j => g j.succ) s z := fun z => by
        funext j
        by_cases hj : j = s
        · subst hj; simp
        · simp [hj]
      simp only [slotsMap, e, Function.update_of_ne (Fin.succ_ne_zero s).symm]
      rw [slotsMap_update_add]
      exact MonoidalPreadditive.tensor_add ..

variable {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]

/-- The product is homogeneous at each slot. -/
theorem slotsMap_update_smul : ∀ {n : ℕ} {a b : Fin n → C} (g : ∀ s, a s ⟶ b s) (s : Fin n)
    (c : k) (x : a s ⟶ b s), slotsMap (Function.update g s (c • x)) =
      c • slotsMap (Function.update g s x)
  | 0, _, _, _, s, _, _ => s.elim0
  | n + 1, a, b, g, s, c, x => by
    induction s using Fin.cases with
    | zero =>
      simp only [slotsMap, Function.update_self,
        Function.update_of_ne (Fin.succ_ne_zero _)]
      simp [MonoidalCategory.tensorHom_def]
    | succ s =>
      have e : ∀ z : a s.succ ⟶ b s.succ, (fun j : Fin n => Function.update g s.succ z j.succ) =
          Function.update (fun j => g j.succ) s z := fun z => by
        funext j
        by_cases hj : j = s
        · subst hj; simp
        · simp [hj]
      simp only [slotsMap, e, Function.update_of_ne (Fin.succ_ne_zero s).symm]
      rw [slotsMap_update_smul]
      simp [MonoidalCategory.tensorHom_def]

end Linear

variable [BraidedCategory C]

/-- The crossing of two objects: the braiding when `e` holds, otherwise the inverse one. -/
def cross (e : Bool) (X Y : C) : X ⊗ Y ⟶ Y ⊗ X :=
  bif e then (β_ X Y).hom else (β_ Y X).inv

/-- Crossings are natural. -/
theorem cross_naturality (e : Bool) {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ cross e X' Y' = cross e X Y ≫ (g ⊗ₘ f) := by
  cases e
  · exact BraidedCategory.braiding_inv_naturality f g
  · exact BraidedCategory.braiding_naturality f g

/-- The crossing of the first two of three objects nested to the right. -/
def headCross (e : Bool) (X Y Z : C) : X ⊗ (Y ⊗ Z) ⟶ Y ⊗ (X ⊗ Z) :=
  (α_ X Y Z).inv ≫ cross e X Y ▷ Z ≫ (α_ Y X Z).hom

/-- Crossings of the first two objects are natural. -/
theorem headCross_naturality (e : Bool) {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') :
    (f ⊗ₘ (g ⊗ₘ h)) ≫ headCross e X' Y' Z' = headCross e X Y Z ≫ (g ⊗ₘ (f ⊗ₘ h)) := by
  simp only [headCross, Category.assoc, ← tensorHom_id]
  rw [associator_inv_naturality_assoc, ← associator_naturality, tensorHom_comp_tensorHom_assoc,
    cross_naturality, Category.comp_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- The exchange beside a slot is the exchange among the others. -/
theorem adjSwap_succ_apply {m : ℕ} (i : ℕ) (hi : i < m) (s : Fin (m + 1)) :
    adjSwap (m + 2) ⟨i + 1, by omega⟩ s.succ = (adjSwap (m + 1) ⟨i, hi⟩ s).succ := by
  simp only [Braid.BraidGroup.adjSwap]
  rw [show (⟨i + 1, by omega⟩ : Fin (m + 2)) = (⟨i, by omega⟩ : Fin (m + 1)).succ from rfl,
    show (⟨i + 1 + 1, by omega⟩ : Fin (m + 2)) = (⟨i + 1, by omega⟩ : Fin (m + 1)).succ from rfl,
    (Fin.succ_injective (m + 1)).swap_apply]

/-- **A crossing of two neighbouring slots**: from the family exchanged there to the family. -/
def slotCross : ∀ {n : ℕ} (i : Fin (n - 1)) (_ : Bool) {a b : Fin n → C},
    (∀ s, b s = a (adjSwap n i s)) → (slotsObj b ⟶ slotsObj a)
  | 0, i, _, _, _, _ => i.elim0
  | 1, i, _, _, _, _ => i.elim0
  | n + 2, ⟨0, _⟩, e, a, b, h =>
    (eqToHom ((h 0).trans (congrArg a (Equiv.swap_apply_left _ _))) ⊗ₘ
      (eqToHom ((h (Fin.succ 0)).trans (congrArg a (Equiv.swap_apply_right _ _))) ⊗ₘ
        slotsMap fun s : Fin n => eqToHom ((h s.succ.succ).trans (congrArg a
          (Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))))) ≫
      headCross e (a (Fin.succ 0)) (a 0) (slotsObj fun s : Fin n => a s.succ.succ)
  | n + 2, ⟨i + 1, hi⟩, e, a, b, h =>
    eqToHom (h 0 |>.trans (congrArg a
      (Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))) ⊗ₘ
      slotCross (n := n + 1) ⟨i, by omega⟩ e (a := fun s => a s.succ) (b := fun s => b s.succ)
        fun s => h s.succ |>.trans (congrArg a (adjSwap_succ_apply i (by omega) s))

/-- **A crossing of slots is natural in the objects.** -/
theorem slotCross_naturality : ∀ {n : ℕ} (i : Fin (n - 1)) (e : Bool) {a b a' b' : Fin n → C}
    (h : ∀ s, b s = a (adjSwap n i s)) (h' : ∀ s, b' s = a' (adjSwap n i s))
    (g : ∀ s, a s ⟶ a' s) (g' : ∀ s, b s ⟶ b' s),
    (∀ s, g' s ≫ eqToHom (h' s) = eqToHom (h s) ≫ g (adjSwap n i s)) →
      slotsMap g' ≫ slotCross i e h' = slotCross i e h ≫ slotsMap g
  | 0, i, _, _, _, _, _, _, _, _, _, _ => i.elim0
  | 1, i, _, _, _, _, _, _, _, _, _, _ => i.elim0
  | n + 2, ⟨0, hi⟩, e, a, b, a', b', h, h', g, g', hg => by
    have key : ∀ (s t : Fin (n + 2)) (r : adjSwap (n + 2) ⟨0, hi⟩ s = t),
        g' s ≫ eqToHom (h' s |>.trans (congrArg a' r)) =
          eqToHom (h s |>.trans (congrArg a r)) ≫ g t := fun s t r => by
      subst r
      exact hg s
    simp only [slotCross]
    change (g' 0 ⊗ₘ (g' (Fin.succ 0) ⊗ₘ slotsMap fun s : Fin n => g' s.succ.succ)) ≫ _ =
      _ ≫ (g 0 ⊗ₘ (g (Fin.succ 0) ⊗ₘ slotsMap fun s : Fin n => g s.succ.succ))
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (headCross_naturality e (g (Fin.succ 0)) (g 0)
        (slotsMap fun s : Fin n => g s.succ.succ)).symm)).trans (Category.assoc _ _ _).symm).symm)
    refine congrArg (· ≫ headCross e _ _ _) ?_
    simp only [tensorHom_comp_tensorHom, slotsMap_comp]
    refine Eq.trans ?_ ((tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·) rfl
      ((tensorHom_comp_tensorHom _ _ _ _).trans
        (congrArg₂ (· ⊗ₘ ·) rfl (slotsMap_comp _ _))))).symm
    exact congrArg₂ (· ⊗ₘ ·) (key 0 (Fin.succ 0) (Equiv.swap_apply_left _ _))
      (congrArg₂ (· ⊗ₘ ·) (key (Fin.succ 0) 0 (Equiv.swap_apply_right _ _))
        (congrArg slotsMap (funext fun s => key s.succ.succ _
          (Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))))
  | n + 2, ⟨i + 1, hi⟩, e, a, b, a', b', h, h', g, g', hg => by
    have key : ∀ (s t : Fin (n + 2)) (r : adjSwap (n + 2) ⟨i + 1, hi⟩ s = t),
        g' s ≫ eqToHom (h' s |>.trans (congrArg a' r)) =
          eqToHom (h s |>.trans (congrArg a r)) ≫ g t := fun s t r => by
      subst r
      exact hg s
    simp only [slotCross]
    change (g' 0 ⊗ₘ slotsMap fun s : Fin (n + 1) => g' s.succ) ≫ _ =
      _ ≫ (g 0 ⊗ₘ slotsMap fun s : Fin (n + 1) => g s.succ)
    simp only [tensorHom_comp_tensorHom]
    exact congrArg₂ (· ⊗ₘ ·)
      (key 0 0 (Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
      (slotCross_naturality (n := n + 1) _ e _ _ (fun s => g s.succ) (fun s => g' s.succ)
        fun s => key s.succ _ (adjSwap_succ_apply i (by omega) s))

/-- **The braid of a word on the slots**, the last letter first, from the family exchanged along
it to the family. -/
def slotBraid {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (a : Fin n → C),
    slotsObj (fun s => a ((strandPerm w).symm s)) ⟶ slotsObj a
  | [], a => 𝟙 (slotsObj a)
  | x :: w, a => slotBraid w (fun s => a (adjSwap n x.1 s)) ≫ slotCross x.1 x.2 fun _ => rfl

/-- **The braid of a word is natural in the objects at the slots.** -/
theorem slotBraid_naturality {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) {a a' : Fin n → C}
    (g : ∀ s, a s ⟶ a' s),
    slotBraid w a ≫ slotsMap g = slotsMap (fun s => g ((strandPerm w).symm s)) ≫ slotBraid w a'
  | [], _, _, _ => (Category.id_comp _).trans (Category.comp_id _).symm
  | x :: w, a, a', g => by
    have h₁ := slotCross_naturality x.1 x.2 (a := a) (a' := a') (fun _ => rfl) (fun _ => rfl) g
      (fun s => g (adjSwap n x.1 s)) fun _ => (Category.comp_id _).trans (Category.id_comp _).symm
    have h₂ := slotBraid_naturality w fun s => g (adjSwap n x.1 s)
    exact (Category.assoc _ _ _).trans ((congrArg (slotBraid w _ ≫ ·) h₁.symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ slotCross x.1 x.2 fun _ => rfl) h₂).trans (Category.assoc _ _ _))))

end FieldTheoryResults.Orbifold

end
