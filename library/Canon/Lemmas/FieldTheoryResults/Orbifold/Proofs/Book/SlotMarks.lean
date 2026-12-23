/-
Closed braids with operators at one marked slot of each component.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.SlotWindow
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Operators at marked slots of a closed braid

Let every component of a closed braid have one marked slot and let an operator commute with the
beads at the other slots.  A bead carried round its component passes from behind the operator to
before it at the mark, and an idempotent that the operator absorbs at the marks may stand at every
slot.  So colours may be compared inside one object of which all of them are retracts, with no
naturality of the operator at the marked slots.

## Main definitions

* `FieldTheoryResults.Orbifold.IsSlotPlacement`: operators on the product at chosen slots placed in the
  product at all slots.
* `FieldTheoryResults.Orbifold.placeBeads`: one bead for each component at a chosen slot.
* `FieldTheoryResults.Orbifold.markMap`: the product of beads at the marks, as a multilinear map.

## Main results

* `FieldTheoryResults.Orbifold.windowOp_slotsMap`, `windowOp_comp`: products of morphisms in windows.
* `FieldTheoryResults.Orbifold.trace_move_marks`: beads move to the marks.
* `FieldTheoryResults.Orbifold.trace_spread_marks`: idempotents spread over the components.
* `FieldTheoryResults.Orbifold.trace_retract`: colours as retracts of one object.
-/

open CategoryTheory MonoidalCategory
open Braid (strandPerm)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Placement

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] {n r : ℕ} {g : Fin r → ℕ}

/-- **A placement** of `r` operators on products at chosen slots, the `i`-th at the slots
`slot i j`, in the product at all slots: linear in each operator, absorbing products of morphisms
at the chosen slots on both sides, and natural. -/
structure IsSlotPlacement (slot : ∀ i, Fin (g i) → Fin n)
    (op : ∀ W : Fin n → C,
      (∀ i, slotsObj (fun j => W (slot i j)) ⟶ slotsObj fun j => W (slot i j)) →
        (slotsObj W ⟶ slotsObj W)) : Prop where
  /-- placing is additive in each operator -/
  map_update_add : ∀ W f i x y, op W (Function.update f i (x + y)) =
    op W (Function.update f i x) + op W (Function.update f i y)
  /-- placing is homogeneous in each operator -/
  map_update_smul : ∀ W f i (c : k) x,
    op W (Function.update f i (c • x)) = c • op W (Function.update f i x)
  /-- morphisms at the chosen slots before the placed operators enter them -/
  map_left : ∀ W (u : ∀ s, W s ⟶ W s) f, (∀ s, (∀ i j, slot i j ≠ s) → u s = 𝟙 _) →
    slotsMap (a := W) (b := W) u ≫ op W f = op W fun i =>
      slotsMap (a := fun j => W (slot i j)) (b := fun j => W (slot i j))
        (fun j => u (slot i j)) ≫ f i
  /-- morphisms at the chosen slots after the placed operators enter them -/
  map_right : ∀ W (u : ∀ s, W s ⟶ W s) f, (∀ s, (∀ i j, slot i j ≠ s) → u s = 𝟙 _) →
    op W f ≫ slotsMap (a := W) (b := W) u = op W fun i =>
      f i ≫ slotsMap (a := fun j => W (slot i j)) (b := fun j => W (slot i j))
        fun j => u (slot i j)
  /-- placing is natural -/
  natural : ∀ {W W' : Fin n → C} (u : ∀ s, W s ⟶ W' s) f f',
    (∀ i, (f i ≫ slotsMap (a := fun j => W (slot i j)) (b := fun j => W' (slot i j))
        fun j => u (slot i j)) =
      (slotsMap (a := fun j => W (slot i j)) (b := fun j => W' (slot i j))
        fun j => u (slot i j)) ≫ f' i) →
      op W f ≫ slotsMap (a := W) (b := W') u = slotsMap (a := W) (b := W') u ≫ op W' f'

variable {k} [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Windows are additive. -/
theorem windowOp_add : ∀ (a g m : ℕ) {n : ℕ} (h : m + g + a = n) (W : Fin n → C)
    (f f' : slotsObj (fun j : Fin g => W ⟨j + a, by omega⟩) ⟶
      slotsObj (fun j : Fin g => W ⟨j + a, by omega⟩)),
    windowOp a g m h W (f + f') = windowOp a g m h W f + windowOp a g m h W f'
  | 0, g, m, _, rfl, W, f, f' => by simp [windowOp]
  | a + 1, g, m, _, rfl, W, f, f' => by
    change W 0 ◁ windowOp a g m rfl (fun s => W s.succ) (f + f') = _
    rw [windowOp_add a g m rfl (fun s => W s.succ), MonoidalPreadditive.whiskerLeft_add]
    rfl

/-- Windows are homogeneous. -/
theorem windowOp_smul : ∀ (a g m : ℕ) {n : ℕ} (h : m + g + a = n) (W : Fin n → C) (c : k)
    (f : slotsObj (fun j : Fin g => W ⟨j + a, by omega⟩) ⟶
      slotsObj (fun j : Fin g => W ⟨j + a, by omega⟩)),
    windowOp a g m h W (c • f) = c • windowOp a g m h W f
  | 0, g, m, _, rfl, W, c, f => by simp [windowOp]
  | a + 1, g, m, _, rfl, W, c, f => by
    change W 0 ◁ windowOp a g m rfl (fun s => W s.succ) (c • f) = _
    rw [windowOp_smul a g m rfl (fun s => W s.succ), MonoidalLinear.whiskerLeft_smul]
    rfl

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Windows are multiplicative. -/
theorem windowOp_comp : ∀ (a g m : ℕ) {n : ℕ} (h : m + g + a = n) (W : Fin n → C)
    (f f' : slotsObj (fun j : Fin g => W ⟨j + a, by omega⟩) ⟶
      slotsObj (fun j : Fin g => W ⟨j + a, by omega⟩)),
    windowOp a g m h W (f ≫ f') = windowOp a g m h W f ≫ windowOp a g m h W f'
  | 0, g, m, _, rfl, W, f, f' => by simp [windowOp]
  | a + 1, g, m, _, rfl, W, f, f' => by
    change W 0 ◁ windowOp a g m rfl (fun s => W s.succ) (f ≫ f') = _
    rw [windowOp_comp a g m rfl (fun s => W s.succ), MonoidalCategory.whiskerLeft_comp]
    rfl

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A window of a product of morphisms, identities outside it, is that product. -/
theorem windowOp_slotsMap : ∀ (a g m : ℕ) {n : ℕ} (h : m + g + a = n) (W : Fin n → C)
    (u : ∀ s, W s ⟶ W s),
    (∀ s, (∀ j : Fin g, (⟨j + a, by omega⟩ : Fin n) ≠ s) → u s = 𝟙 _) →
    windowOp a g m h W (slotsMap fun j : Fin g => u ⟨j + a, by omega⟩) = slotsMap u
  | 0, g, m, _, rfl, W, u, hu => by
    have hr : slotsMap (fun j : Fin m => u ⟨j + g, by omega⟩) = 𝟙 _ := by
      rw [← slotsMap_id]
      exact congrArg slotsMap (funext fun j => hu _ fun i e =>
        absurd (congrArg Fin.val e) (by simp; omega))
    change (slotsSplit g m rfl W).hom ≫ _ ▷ _ ≫ (slotsSplit g m rfl W).inv = _
    rw [← tensorHom_id, ← hr]
    exact (reassoc_of% (slotsSplit_natural g m rfl u).symm) _ |>.trans
      ((congrArg (slotsMap u ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))
  | a + 1, g, m, _, rfl, W, u, hu => by
    change W 0 ◁ windowOp a g m rfl (fun s => W s.succ)
      (slotsMap fun j : Fin g => (fun s : Fin (m + g + a) => u s.succ) ⟨j + a, by omega⟩) =
      u 0 ⊗ₘ slotsMap fun s : Fin (m + g + a) => u s.succ
    rw [windowOp_slotsMap a g m rfl (fun s => W s.succ) (fun s => u s.succ) fun s hs =>
      hu s.succ fun j e => hs j (Fin.ext (Nat.succ.inj (congrArg Fin.val e))),
      hu 0 fun j e => absurd (congrArg Fin.val e) (by simp), id_tensorHom]

end Placement

variable {n m : ℕ} {Z : C}

/-- One bead for each component at the slot `src` chosen for it, identities at the others. -/
def placeBeads (comp : Fin n → Fin m) (src : Fin m → Fin n) (a : Fin m → (Z ⟶ Z)) :
    Fin n → (Z ⟶ Z) :=
  fun s => if src (comp s) = s then a (comp s) else 𝟙 Z

variable (π : Equiv.Perm (Fin n)) (B : slotsObj (fun _ : Fin n => Z) ⟶ slotsObj fun _ => Z)
  (hB : ∀ y : Fin n → (Z ⟶ Z),
    B ≫ slotsMap (a := fun _ => Z) (b := fun _ => Z) y =
      slotsMap (a := fun _ => Z) (b := fun _ => Z) (fun s => y (π s)) ≫ B)
  {V : Type*} (tr : ∀ X : C, (X ⟶ X) → V)
  (htr : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (comp : Fin n → Fin m) (mark : Fin m → Fin n)

include hB htr in
/-- Beads behind everything pass in front of it one place further. -/
theorem trace_shift (Y : slotsObj (fun _ : Fin n => Z) ⟶ slotsObj fun _ => Z)
    (y : Fin n → (Z ⟶ Z)) :
    tr _ (B ≫ Y ≫ slotsMap (a := fun _ => Z) (b := fun _ => Z) fun s => y (π s)) =
      tr _ (B ≫ slotsMap (a := fun _ => Z) (b := fun _ => Z) y ≫ Y) := by
  rw [← Category.assoc B Y, htr, ← Category.assoc, ← hB, Category.assoc]

include hB htr in
/-- One bead behind everything passes in front of it one place further. -/
theorem trace_shift_update (Y : slotsObj (fun _ : Fin n => Z) ⟶ slotsObj fun _ => Z) (s : Fin n)
    (a : Z ⟶ Z) :
    tr _ (B ≫ Y ≫ slotsMap (a := fun _ => Z) (b := fun _ => Z)
        (Function.update (fun _ => 𝟙 Z) s a)) =
      tr _ (B ≫ slotsMap (a := fun _ => Z) (b := fun _ => Z)
        (Function.update (fun _ => 𝟙 Z) (π s) a) ≫ Y) := by
  rw [← trace_shift π B hB tr htr]
  congr 4
  funext r
  simp [Function.update_apply, π.injective.eq_iff]

variable (hπ : ∀ s, comp (π s) = comp s) (hmark : ∀ s, π.SameCycle s (mark (comp s)))

include hB htr hπ hmark in
/-- A bead behind an operator that commutes with it at the unmarked slots of its component
passes in front of it at the mark. -/
theorem trace_move_mark (G : slotsObj (fun _ : Fin n => Z) ⟶ slotsObj fun _ => Z) (j : Fin m)
    (a : Z ⟶ Z) (hG : ∀ s, comp s = j → mark j ≠ s →
      G ≫ slotsMap (a := fun _ => Z) (b := fun _ => Z) (Function.update (fun _ => 𝟙 Z) s a) =
        slotsMap (a := fun _ => Z) (b := fun _ => Z) (Function.update (fun _ => 𝟙 Z) s a) ≫ G)
    (s : Fin n) (hs : comp s = j) :
    tr _ (B ≫ G ≫ slotsMap (a := fun _ => Z) (b := fun _ => Z)
        (Function.update (fun _ => 𝟙 Z) s a)) =
      tr _ (B ≫ slotsMap (a := fun _ => Z) (b := fun _ => Z)
        (Function.update (fun _ => 𝟙 Z) (mark j) a) ≫ G) := by
  have key : ∀ (t : ℕ) (s : Fin n), comp s = j → 0 < t → (⇑π)^[t] s = mark j →
      tr _ (B ≫ G ≫ slotsMap (a := fun _ => Z) (b := fun _ => Z)
          (Function.update (fun _ => 𝟙 Z) s a)) =
        tr _ (B ≫ slotsMap (a := fun _ => Z) (b := fun _ => Z)
          (Function.update (fun _ => 𝟙 Z) (mark j) a) ≫ G) := by
    intro t
    induction t with
    | zero => exact fun _ _ h => absurd h (lt_irrefl 0)
    | succ t ih =>
      intro s hs _ ht
      rw [trace_shift_update π B hB tr htr]
      by_cases hm : mark j = π s
      · rw [hm]
      · have h0 : 0 < t := Nat.pos_of_ne_zero fun h => hm (by subst h; exact ht.symm)
        rw [← hG (π s) ((hπ s).trans hs) hm]
        exact ih (π s) ((hπ s).trans hs) h0 ht
  obtain ⟨t, h0, -, ht⟩ := (hmark s).exists_pow_eq''
  exact key t s hs h0 (by rw [← Equiv.Perm.coe_pow, ht, hs])

include hB htr hπ hmark in
/-- **Beads move to the marks**: beads, one for each component, behind an operator that commutes
with them at the unmarked slots stand before it at the marks. -/
theorem trace_move_marks (hm : ∀ j, comp (mark j) = j) (src : Fin m → Fin n)
    (hsrc : ∀ j, comp (src j) = j)
    (G : slotsObj (fun _ : Fin n => Z) ⟶ slotsObj fun _ => Z) (a : Fin m → (Z ⟶ Z))
    (hG : ∀ j s, comp s = j → mark j ≠ s →
      G ≫ slotsMap (a := fun _ => Z) (b := fun _ => Z)
          (Function.update (fun _ => 𝟙 Z) s (a j)) =
        slotsMap (a := fun _ => Z) (b := fun _ => Z)
          (Function.update (fun _ => 𝟙 Z) s (a j)) ≫ G) :
    tr _ (B ≫ G ≫ slotsMap (a := fun _ => Z) (b := fun _ => Z) (placeBeads comp src a)) =
      tr _ (B ≫ slotsMap (a := fun _ => Z) (b := fun _ => Z) (placeBeads comp mark a) ≫ G) := by
  classical
  let M (y : Fin n → (Z ⟶ Z)) := slotsMap (a := fun _ : Fin n => Z) (b := fun _ => Z) y
  let one (s : Fin n) (x : Z ⟶ Z) : Fin n → (Z ⟶ Z) := Function.update (fun _ => 𝟙 Z) s x
  let part (S : Finset (Fin m)) : Fin m → (Z ⟶ Z) := fun j => if j ∈ S then a j else 𝟙 Z
  have hMM : ∀ y y', M y ≫ M y' = M fun s => y s ≫ y' s := fun y y' => slotsMap_comp _ _
  have hins : ∀ (c : Fin m → Fin n), (∀ j, comp (c j) = j) → ∀ S j, j ∉ S →
      M (placeBeads comp c (part (insert j S))) =
          M (placeBeads comp c (part S)) ≫ M (one (c j) (a j))
      ∧ M (placeBeads comp c (part (insert j S))) =
          M (one (c j) (a j)) ≫ M (placeBeads comp c (part S)) := fun c hc S j hj => by
    constructor <;>
    · rw [hMM]
      refine congrArg M (funext fun s => ?_)
      by_cases e : s = c j
      · subst e; simp [placeBeads, part, one, hc, hj]
      · by_cases e' : c (comp s) = s
        · have : comp s ≠ j := fun h => e (h ▸ e').symm
          simp [placeBeads, part, one, e, e', this]
        · simp [placeBeads, one, e, e']
  suffices h : ∀ S (G : slotsObj (fun _ : Fin n => Z) ⟶ slotsObj fun _ => Z),
      (∀ j ∈ S, ∀ s, comp s = j → mark j ≠ s →
        G ≫ M (one s (a j)) = M (one s (a j)) ≫ G) →
      tr _ (B ≫ G ≫ M (placeBeads comp src (part S))) =
        tr _ (B ≫ M (placeBeads comp mark (part S)) ≫ G) by
    simpa [part, M] using h Finset.univ G fun j _ => hG j
  intro S
  induction S using Finset.induction with
  | empty =>
    intro G _
    have : ∀ c, M (placeBeads comp c (part ∅)) = 𝟙 _ := fun c =>
      (congrArg M (funext fun s => by simp [placeBeads, part])).trans (slotsMap_id _)
    rw [this, this, Category.comp_id, Category.id_comp]
  | @insert j S hj ih =>
    intro G hG
    have hdis : ∀ (c : Fin m → Fin n) s, comp s = j →
        M (placeBeads comp c (part S)) ≫ M (one s (a j)) =
          M (one s (a j)) ≫ M (placeBeads comp c (part S)) := fun c s hs => by
      rw [hMM, hMM]
      refine congrArg M (funext fun r => ?_)
      by_cases e : r = s
      · subst e; simp [placeBeads, part, one, hs, hj]
      · simp [one, e]
    rw [(hins src hsrc S j hj).1, (hins mark hm S j hj).1, ← Category.assoc G,
      trace_move_mark π B hB tr htr comp mark hπ hmark _ j (a j) (fun s hs hne => by
        rw [Category.assoc, hdis src s hs, ← Category.assoc,
          hG j (Finset.mem_insert_self j S) s hs hne, Category.assoc])
        (src j) (hsrc j), ← Category.assoc _ G,
      ih _ fun j' hj' s hs hne => ?_, Category.assoc]
    have hd : M (one (mark j) (a j)) ≫ M (one s (a j')) =
        M (one s (a j')) ≫ M (one (mark j) (a j)) := by
      rw [hMM, hMM]
      refine congrArg M (funext fun r => ?_)
      have : s ≠ mark j := fun e => hj (by rw [← hm j, ← e, hs]; exact hj')
      by_cases e : r = s
      · subst e; simp [one, this]
      · simp [one, e]
    change (M _ ≫ G) ≫ M _ = M _ ≫ M _ ≫ G
    rw [Category.assoc, hG j' (Finset.mem_insert_of_mem hj') s hs hne, ← Category.assoc, hd,
      Category.assoc]

include hB htr hπ hmark in
/-- **Idempotents spread over the components**: behind an operator that absorbs the idempotents
of the components at the marks and commutes with what avoids the marks, they may stand at every
slot. -/
theorem trace_spread_marks (e : Fin m → (Z ⟶ Z)) (he : ∀ j, e j ≫ e j = e j)
    (G : slotsObj (fun _ : Fin n => Z) ⟶ slotsObj fun _ => Z)
    (hl : slotsMap (a := fun _ => Z) (b := fun _ => Z) (placeBeads comp mark e) ≫ G = G)
    (hr : G ≫ slotsMap (a := fun _ => Z) (b := fun _ => Z) (placeBeads comp mark e) = G)
    (hc : ∀ y : Fin n → (Z ⟶ Z), (∀ s, y s = 𝟙 Z ∨ y s = e (comp s)) →
      (∀ s, mark (comp s) = s → y s = 𝟙 Z) →
      G ≫ slotsMap (a := fun _ => Z) (b := fun _ => Z) y =
        slotsMap (a := fun _ => Z) (b := fun _ => Z) y ≫ G) :
    tr _ (B ≫ G ≫ slotsMap (a := fun _ => Z) (b := fun _ => Z) fun s => e (comp s)) =
      tr _ (B ≫ G) := by
  classical
  let M (y : Fin n → (Z ⟶ Z)) := slotsMap (a := fun _ : Fin n => Z) (b := fun _ => Z) y
  have hMM : ∀ y y', M y ≫ M y' = M fun s => y s ≫ y' s := fun y y' => slotsMap_comp _ _
  let U (t : ℕ) : Fin n → (Z ⟶ Z) :=
    fun s => if ∃ i ≤ t, (⇑π)^[i] s = mark (comp s) then e (comp s) else 𝟙 Z
  have hU : ∀ t, tr _ (B ≫ M (U t) ≫ G) = tr _ (B ≫ G) := by
    intro t
    induction t with
    | zero =>
      have : U 0 = placeBeads comp mark e := funext fun s => by simp [U, placeBeads, eq_comm]
      rw [this, hl]
    | succ t ih =>
      rw [← trace_shift π B hB tr htr G (U t)] at ih
      refine Eq.trans ?_ ih
      let y : Fin n → (Z ⟶ Z) := fun s => if mark (comp s) = s then 𝟙 Z else U t (π s)
      have hy : G ≫ M y = M y ≫ G := hc y
        (fun s => by
          simp only [y, U, hπ]
          split_ifs <;> simp)
        fun s hs => if_pos hs
      have h₁ : M (U (t + 1)) = M y ≫ M (placeBeads comp mark e) := by
        rw [hMM]
        refine congrArg M (funext fun s => ?_)
        by_cases hs : mark (comp s) = s
        · simp only [U, y, placeBeads, if_pos hs, Category.id_comp]
          rw [if_pos ⟨0, Nat.zero_le _, by simpa using hs.symm⟩]
        · simp only [U, y, placeBeads, if_neg hs, hπ, Category.comp_id]
          refine if_congr ⟨?_, fun ⟨i, hi, h⟩ =>
            ⟨i + 1, Nat.succ_le_succ hi, by rwa [Function.iterate_succ_apply]⟩⟩ rfl rfl
          rintro ⟨_ | i, hi, h⟩
          · exact absurd h.symm hs
          · exact ⟨i, Nat.le_of_succ_le_succ hi, by rwa [Function.iterate_succ_apply] at h⟩
      have h₂ : M (placeBeads comp mark e) ≫ M (fun s => U t (π s)) =
          M (placeBeads comp mark e) ≫ M y := by
        rw [hMM, hMM]
        refine congrArg M (funext fun s => ?_)
        by_cases hs : mark (comp s) = s
        · simp only [U, y, placeBeads, if_pos hs, hπ, Category.comp_id]
          split_ifs <;> simp [he]
        · simp [y, placeBeads, hs]
      have h₃ : G ≫ M (fun s => U t (π s)) = M (U (t + 1)) ≫ G := by
        rw [h₁, Category.assoc, hl, ← hy, ← hr, Category.assoc, h₂, Category.assoc]
      exact congrArg (fun f => tr _ (B ≫ f)) h₃.symm
  have hall : M (U (orderOf π)) = M fun s => e (comp s) := congrArg M (funext fun s => by
    obtain ⟨i, hi, h⟩ := (hmark s).exists_pow_eq'
    exact if_pos ⟨i, hi.le, by rw [← Equiv.Perm.coe_pow, h]⟩)
  refine Eq.trans ?_ (hU (orderOf π))
  rw [hall]
  exact (congrArg (fun y => tr _ (B ≫ G ≫ M y)) (funext fun s => congrArg e (hπ s).symm)).trans
    (trace_shift π B hB tr htr G fun s => e (comp s))

omit [MonoidalCategory C] in
/-- Beads placed after a change at one component. -/
theorem placeBeads_update (src : Fin m → Fin n) (hsrc : ∀ j, comp (src j) = j)
    (a : Fin m → (Z ⟶ Z)) (j : Fin m) (x : Z ⟶ Z) :
    placeBeads comp src (Function.update a j x) =
      Function.update (placeBeads comp src a) (src j) x := by
  funext s
  by_cases e : s = src j
  · subst e; simp [placeBeads, hsrc]
  · by_cases e' : src (comp s) = s
    · have : comp s ≠ j := fun h => e (h ▸ e').symm
      simp [placeBeads, e, e', this]
    · simp [placeBeads, e, e']

section Linear

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- **The product of beads at the marks**, linear in the bead of each component. -/
def markMap (hm : ∀ j, comp (mark j) = j) :
    MultilinearMap k (fun _ : Fin m => Z ⟶ Z)
      (slotsObj (C := C) (fun _ : Fin n => Z) ⟶ slotsObj (C := C) fun _ : Fin n => Z) where
  toFun a := slotsMap (a := fun _ => Z) (b := fun _ => Z) (placeBeads comp mark a)
  map_update_add' {inst} a j x y := by
    cases Subsingleton.elim inst (instDecidableEqFin m)
    let M (y : Fin n → (Z ⟶ Z)) := slotsMap (a := fun _ : Fin n => Z) (b := fun _ => Z) y
    have e := fun z => congrArg M (placeBeads_update comp mark hm a j z)
    exact (e (x + y)).trans ((slotsMap_update_add (a := fun _ => Z) (b := fun _ => Z) _ (mark j) x
      y).trans (congrArg₂ (· + ·) (e x).symm (e y).symm))
  map_update_smul' {inst} a j c x := by
    cases Subsingleton.elim inst (instDecidableEqFin m)
    let M (y : Fin n → (Z ⟶ Z)) := slotsMap (a := fun _ : Fin n => Z) (b := fun _ => Z) y
    have e := fun z => congrArg M (placeBeads_update comp mark hm a j z)
    exact (e (c • x)).trans ((slotsMap_update_smul (a := fun _ => Z) (b := fun _ => Z) _ (mark j)
      c x).trans (congrArg (c • ·) (e x).symm))

end Linear

section Braid

variable [BraidedCategory C] (w : List (Fin (n - 1) × Bool))
  (hw : ∀ s, comp ((strandPerm w).symm s) = comp s)

include htr in
/-- **Colours as retracts of one object**: the trace of the braid and an operator at colours of
the components that are retracts of `Z` is that on `Z`, with the idempotents at every slot
behind an operator that restricts to the given one. -/
theorem trace_retract {x : Fin m → C} (i : ∀ j, x j ⟶ Z) (r : ∀ j, Z ⟶ x j)
    (hir : ∀ j, i j ≫ r j = 𝟙 _)
    (G : slotsObj (fun _ : Fin n => Z) ⟶ slotsObj fun _ => Z)
    (G' : slotsObj (fun s => x (comp s)) ⟶ slotsObj fun s => x (comp s))
    (hG : (G ≫ slotsMap (a := fun _ => Z) (b := fun s => x (comp s)) fun s => r (comp s)) =
      (slotsMap (a := fun _ => Z) (b := fun s => x (comp s)) fun s => r (comp s)) ≫ G') :
    tr _ (eqToHom (congrArg slotsObj (funext fun s => congrArg x (hw s).symm)) ≫
        slotBraid w (fun s => x (comp s)) ≫ G') =
      tr _ (slotBraid w (fun _ => Z) ≫ G ≫
        slotsMap (a := fun _ => Z) (b := fun _ => Z) fun s => r (comp s) ≫ i (comp s)) := by
  let ρ := slotsMap (a := fun _ => Z) (b := fun s => x (comp s)) fun s => r (comp s)
  let ι := slotsMap (a := fun s => x (comp s)) (b := fun _ => Z) fun s => i (comp s)
  have hι : ι ≫ ρ = 𝟙 _ := (slotsMap_comp _ _).trans
    ((congrArg slotsMap (funext fun s => hir _)).trans (slotsMap_id _))
  have hmove : ρ ≫ eqToHom (congrArg slotsObj (funext fun s => congrArg x (hw s).symm)) ≫
      slotBraid w (fun s => x (comp s)) = slotBraid w (fun _ => Z) ≫ ρ := by
    refine Eq.trans ?_ (slotBraid_naturality w (a := fun _ => Z) fun s => r (comp s)).symm
    rw [← Category.assoc]
    refine congrArg (· ≫ _) ?_
    rw [← slotsMap_eqToHom fun s => congrArg x (hw s).symm, slotsMap_comp]
    refine congrArg slotsMap (funext fun s => ?_)
    have h : ∀ {p q : Fin m} (h : p = q), r p ≫ eqToHom (congrArg x h) = r q := fun h => by
      subst h; exact Category.comp_id _
    exact h (hw s).symm
  let Q := eqToHom (congrArg slotsObj (funext fun s => congrArg x (hw s).symm)) ≫
    slotBraid w (fun s => x (comp s)) ≫ G'
  calc tr _ Q = tr _ ((Q ≫ ι) ≫ ρ) := by rw [Category.assoc, hι, Category.comp_id]
    _ = tr _ (ρ ≫ Q ≫ ι) := htr _ _
    _ = _ := by
      refine congrArg (tr _) ?_
      simp only [Q, Category.assoc]
      rw [reassoc_of% hmove, ← reassoc_of% hG]
      exact congrArg (fun z => _ ≫ G ≫ z) (slotsMap_comp _ _)

end Braid

end FieldTheoryResults.Orbifold

end
