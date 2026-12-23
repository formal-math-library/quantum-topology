import Canon.CobordismProgram.Chains.Proofs.Basic

/-!
# Slots of chains

A chain is determined by its first side, its components and the numbers of components up to each
cut.  Every walk between outer slabs is the total of a chain with one component in each slot.

## Main definitions

* `CobordismProgram.Chains.IsSlotwise c`: each slot of `c` has one component.

## Main results

* `CobordismProgram.Chains.Chain.ext_of_atoms`: what determines a chain.
* `CobordismProgram.Chains.exists_slotwise`: chains with one component in each slot.
-/

open CategoryTheory Opposite
open CobordismLow.DimensionOne.Lists

namespace CobordismProgram.Chains

variable {k n : ℕ} {q : (Fin 2 → SimplexCategory)ᵒᵖ}

/-- A side is determined by its slab. -/
theorem Walks.slab_injective {a b : Walks k} (h : a.slab = b.slab) : a = b := by
  obtain ⟨_ | _⟩ := a <;> obtain ⟨_ | _⟩ := b <;> simp [Walks.slab] at h ⊢

/-- Equalities of sides have no crossings. -/
@[simp]
theorem Walks.val_eqToHom {a b : Walks k} (h : a = b) : (eqToHom h).1 = [] := by
  subst h
  rfl

/-- The first slab of a walk is determined by its crossings and its last slab. -/
theorem walk_left_unique {a a' b : ℕ} {l : List (Crossing k Unit)} (h : Walk a l b)
    (h' : Walk a' l b) : a = a' := by
  cases l with
  | nil => exact (walk_nil.1 h).trans (walk_nil.1 h').symm
  | cons p l => exact (walk_cons.1 h).1.symm.trans (walk_cons.1 h').1

/-- Crossings of a part are those of its two halves. -/
theorem val_map_trans (c : ComposableArrows (Walks k) n) {i j l : Fin (n + 1)} (hij : i ≤ j)
    (hjl : j ≤ l) :
    (c.map (homOfLE (hij.trans hjl))).1 = (c.map (homOfLE hjl)).1 ++ (c.map (homOfLE hij)).1 := by
  rw [← homOfLE_comp hij hjl, c.map_comp]
  rfl

/-- The components of a part are those of its two halves. -/
theorem split_map_trans (c : ComposableArrows (Walks k) n) {i j l : Fin (n + 1)} (hij : i ≤ j)
    (hjl : j ≤ l) : split (c.map (homOfLE (hij.trans hjl))).1 =
      split (c.map (homOfLE hjl)).1 ++ split (c.map (homOfLE hij)).1 := by
  rw [← homOfLE_comp hij hjl, c.map_comp]
  exact split_comp _ _

/-- The crossings of a walk are those of its components. -/
theorem flatten_split {a b : Walks k} (f : a ⟶ b) : (split f.1).flatten = f.1 :=
  flatten_cutAfter _ _

/-- Chains with the same first side and the same crossings up to each cut are equal. -/
theorem Chain.ext_of_val {c c' : Chain q} (h₀ : (c.obj 0).top = (c'.obj 0).top)
    (h : ∀ i, (c.map (homOfLE (Fin.zero_le i))).1 = (c'.map (homOfLE (Fin.zero_le i))).1) :
    c = c' := by
  have hobj : ∀ i, c.obj i = c'.obj i := fun i ↦ by
    have h' := (c'.map (homOfLE (Fin.zero_le i))).2
    rw [← h i, show (c'.obj 0).slab = (c.obj 0).slab by simp [Walks.slab, h₀]] at h'
    exact Walks.slab_injective (walk_left_unique (c.map (homOfLE (Fin.zero_le i))).2 h')
  refine CategoryTheory.Functor.ext hobj fun i j f ↦ Walks.hom_ext ?_
  rw [Walks.val_comp, Walks.val_comp, Walks.val_eqToHom, Walks.val_eqToHom, List.nil_append,
    List.append_nil, show f = homOfLE f.le from Subsingleton.elim _ _]
  refine List.append_cancel_right (bs := (c.map (homOfLE (Fin.zero_le i))).1) ?_
  calc _ = (c.map (homOfLE (Fin.zero_le j))).1 := (val_map_trans c _ f.le).symm
    _ = (c'.map (homOfLE (Fin.zero_le j))).1 := h j
    _ = _ := by rw [h i]; exact val_map_trans c' _ f.le

/-- Chains with the same first side, components and numbers of components up to each cut are
equal. -/
theorem Chain.ext_of_atoms {c c' : Chain q} (h₀ : (c.obj 0).top = (c'.obj 0).top)
    (h : atoms c = atoms c')
    (hlen : ∀ i, (split (c.map (homOfLE (Fin.zero_le i))).1).length =
      (split (c'.map (homOfLE (Fin.zero_le i))).1).length) : c = c' := by
  refine Chain.ext_of_val h₀ fun i ↦ ?_
  rw [← flatten_split (c.map _), ← flatten_split (c'.map _)]
  have e := (split_map_trans c (Fin.zero_le i) (Fin.le_last i)).symm.trans
    (h.trans (split_map_trans c' (Fin.zero_le i) (Fin.le_last i)))
  exact congrArg List.flatten (List.append_inj' e (hlen i)).2

/-- Each slot has one component. -/
def IsSlotwise (c : ComposableArrows (Walks k) n) : Prop :=
  ∀ i : Fin n, (split (c.map (homOfLE (Fin.castSucc_lt_succ (i := i)).le)).1).length = 1

/-- In a chain with one component in each slot a part has as many components as slots. -/
theorem IsSlotwise.length_split {c : ComposableArrows (Walks k) n} (h : IsSlotwise c)
    {i j : Fin (n + 1)} (hij : i ≤ j) :
    (split (c.map (homOfLE hij)).1).length + (i : ℕ) = j := by
  induction j using Fin.induction with
  | zero =>
    obtain rfl : i = 0 := le_antisymm hij (Fin.zero_le i)
    rw [show homOfLE hij = 𝟙 _ from Subsingleton.elim _ _, c.map_id, Walks.val_id]
    rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rw [show homOfLE hij = 𝟙 _ from Subsingleton.elim _ _, c.map_id, Walks.val_id]
      simp [split, cutAfter]
    · have hij' : i ≤ j.castSucc := Fin.le_castSucc_iff.2 hlt
      rw [split_map_trans c hij' (Fin.castSucc_lt_succ (i := j)).le, List.length_append, h j,
        add_assoc, ih hij', Fin.val_castSucc, Fin.val_succ, add_comm]

/-- A walk is the total of a chain with one component in each slot. -/
theorem exists_slotwise : ∀ (n : ℕ) {a b : Walks k} (w : a ⟶ b), (split w.1).length = n →
    ∃ c : ComposableArrows (Walks k) n, c.obj 0 = a ∧ c.obj (Fin.last n) = b ∧
      (c.map (homOfLE (Fin.zero_le (Fin.last n)))).1 = w.1 ∧ IsSlotwise c
  | 0, a, b, w, h => by
    have hnil : w.1 = [] := by
      rw [← flatten_split w, List.length_eq_zero_iff.1 h, List.flatten_nil]
    refine ⟨ComposableArrows.mk₀ a, rfl, ?_, hnil.symm ▸ rfl, fun i ↦ i.elim0⟩
    have hw := w.2
    rw [hnil, walk_nil] at hw
    exact (Walks.slab_injective hw).symm
  | n + 1, a, b, w, h => by
    obtain ⟨A, l, hA⟩ : ∃ A l, split w.1 = A ++ [l] := by
      rcases List.eq_nil_or_concat (split w.1) with e | ⟨A, l, e⟩
      · simp [e] at h
      · exact ⟨A, l, by rw [e, List.concat_eq_append]⟩
    have hl : IsList l := isList_of_mem_split b.isEnd_slab a.isEnd_slab w.2 (by simp [hA])
    have hval : w.1 = A.flatten ++ l := by rw [← flatten_split w, hA]; simp
    obtain ⟨m, hpre, hlast⟩ := walk_append.1 (hval ▸ w.2 : Walk b.slab (A.flatten ++ l) a.slab)
    obtain ⟨⟨u, v, hu, -, huv⟩, hsingle⟩ := hl
    have hm : IsEnd k m := by
      cases l with
      | nil => simp [split, cutAfter] at hsingle
      | cons p l => exact (((walk_cons.1 hlast).1.symm.trans (walk_cons.1 huv).1) ▸ hu :)
    obtain ⟨mid, rfl⟩ : ∃ mid : Walks k, mid.slab = m := by
      rcases hm with rfl | rfl
      · exact ⟨⟨false⟩, rfl⟩
      · exact ⟨⟨true⟩, rfl⟩
    have hsplit : split A.flatten = A := by
      have e := split_append hpre mid.isEnd_slab l
      rw [← hval, hA, hsingle] at e
      exact (List.append_cancel_right e).symm
    obtain ⟨c, hc₀, hc₁, hc, hslot⟩ := exists_slotwise n (⟨A.flatten, hpre⟩ : mid ⟶ b) (by
      change (split A.flatten).length = n
      rw [hsplit]
      simpa [hA] using h)
    let f : a ⟶ c.obj 0 := ⟨l, hc₀ ▸ hlast⟩
    refine ⟨c.precomp f, rfl, hc₁, ?_, fun i ↦ ?_⟩
    · cases n with
      | zero =>
        change f.1 = w.1
        change (c.map (homOfLE (Fin.zero_le 0))).1 = A.flatten at hc
        rw [show homOfLE (Fin.zero_le (0 : Fin 1)) = 𝟙 _ from Subsingleton.elim _ _, c.map_id,
          Walks.val_id] at hc
        rw [hval, ← hc]
        rfl
      | succ n =>
        change (f ≫ c.map (homOfLE (Fin.zero_le (Fin.last (n + 1))))).1 = w.1
        rw [Walks.val_comp, hc, hval]
    · induction i using Fin.cases with
      | zero =>
        change (split f.1).length = 1
        rw [show f.1 = l from rfl, hsingle]
        rfl
      | succ i => exact hslot i

end CobordismProgram.Chains
