/-
Products of the cyclic permutations of disjoint words.
-/
import Mathlib.GroupTheory.Perm.List
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Products of cyclic permutations of words

For a list of words without a common letter the product of their `List.formPerm` acts on each
word by its cyclic shift and fixes every other letter.  These are the rules for reading off the
next slot and the opposite slot in a surface made of discs, whose words are the cyclic orders of
the slots and the two ends of every edge.

* `ChainFactorization.prod_formPerm_apply_of_mem`: the value on a letter of a word.
* `ChainFactorization.prod_formPerm_apply_of_notMem`: every other letter is fixed.
* `ChainFactorization.prod_formPerm_perm`: the order of the words does not matter.
* `ChainFactorization.prod_formPerm_map_apply`: renaming the letters carries the product along.
* `ChainFactorization.sameCycle_map_iff`: transport of cycles along a map on a finite stable set.
-/

namespace ChainFactorization

open List Equiv

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
/-- A product of permutations fixing `x` fixes `x`. -/
theorem prod_apply_eq_self {fs : List (Perm α)} {x : α} (h : ∀ f ∈ fs, f x = x) :
    fs.prod x = x := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [prod_cons, Perm.mul_apply, ih fun g hg => h g (mem_cons_of_mem f hg)]
    exact h f mem_cons_self

/-- A letter of no word is fixed by the product of the cyclic permutations of the words. -/
theorem prod_formPerm_apply_of_notMem {ws : List (List α)} {x : α} (h : x ∉ ws.flatten) :
    (ws.map formPerm).prod x = x := by
  refine prod_apply_eq_self fun f hf => ?_
  obtain ⟨w, hw, rfl⟩ := mem_map.1 hf
  exact formPerm_apply_of_notMem fun hx => h (mem_flatten.2 ⟨w, hw, hx⟩)

/-- The product of the cyclic permutations of disjoint words acts on a letter of a word by the
cyclic permutation of that word. -/
theorem prod_formPerm_apply_of_mem {ws : List (List α)} (h : ws.flatten.Nodup) {w : List α}
    (hw : w ∈ ws) {x : α} (hx : x ∈ w) :
    (ws.map formPerm).prod x = w.formPerm x := by
  obtain ⟨pre, post, rfl⟩ := append_of_mem hw
  rw [flatten_append, flatten_cons, nodup_append] at h
  obtain ⟨-, hpost, hpre⟩ := h
  rw [nodup_append] at hpost
  obtain ⟨-, -, hpost⟩ := hpost
  rw [map_append, map_cons, prod_append, prod_cons, Perm.mul_apply, Perm.mul_apply,
    prod_formPerm_apply_of_notMem fun hxp => hpost x hx x hxp rfl,
    prod_formPerm_apply_of_notMem fun hxp =>
      hpre _ hxp _ (mem_append_left _ (formPerm_apply_mem_of_mem hx)) rfl]

/-- The product of the cyclic permutations of disjoint words maps each word to itself. -/
theorem prod_formPerm_apply_mem {ws : List (List α)} (h : ws.flatten.Nodup) {w : List α}
    (hw : w ∈ ws) {x : α} (hx : x ∈ w) : (ws.map formPerm).prod x ∈ w := by
  rw [prod_formPerm_apply_of_mem h hw hx]
  exact formPerm_apply_mem_of_mem hx

/-- The inverse of the product of the cyclic permutations of disjoint words acts on a letter of a
word by the inverse cyclic permutation of that word. -/
theorem prod_formPerm_symm_apply_of_mem {ws : List (List α)} (h : ws.flatten.Nodup) {w : List α}
    (hw : w ∈ ws) {x : α} (hx : x ∈ w) :
    (ws.map formPerm).prod.symm x = w.formPerm.symm x := by
  have hy : w.formPerm.symm x ∈ w := by
    apply mem_of_formPerm_apply_mem
    rwa [apply_symm_apply]
  rw [symm_apply_eq, prod_formPerm_apply_of_mem h hw hy, apply_symm_apply]

/-- The product of the cyclic permutations of disjoint words does not depend on the order of the
words. -/
theorem prod_formPerm_perm {ws ws' : List (List α)} (p : ws.Perm ws') (h : ws.flatten.Nodup) :
    (ws.map formPerm).prod = (ws'.map formPerm).prod := by
  have h' : ws'.flatten.Nodup := p.flatten.nodup_iff.1 h
  ext x
  by_cases hx : x ∈ ws.flatten
  · obtain ⟨w, hw, hxw⟩ := mem_flatten.1 hx
    rw [prod_formPerm_apply_of_mem h hw hxw, prod_formPerm_apply_of_mem h' (p.mem_iff.1 hw) hxw]
  · rw [prod_formPerm_apply_of_notMem hx,
      prod_formPerm_apply_of_notMem fun hx' => hx (p.flatten.mem_iff.2 hx')]

/-- Rotating one of the words does not change the product of their cyclic permutations. -/
theorem prod_formPerm_rotate (pre post : List (List α)) (a : α) (w : List α) (h : (a :: w).Nodup) :
    ((pre ++ (w ++ [a]) :: post).map formPerm).prod =
      ((pre ++ (a :: w) :: post).map formPerm).prod := by
  have hr : formPerm (w ++ [a]) = formPerm (a :: w) := by
    simpa using formPerm_rotate_one (a :: w) h
  simp [hr]

/-- Renaming the letters of a word by an injective map carries its cyclic permutation along. -/
theorem formPerm_map_apply {f : α → β} (hf : Function.Injective f) (w : List α) (x : α) :
    (w.map f).formPerm (f x) = f (w.formPerm x) := by
  induction w using List.twoStepInduction generalizing x with
  | nil => simp
  | singleton a => simp
  | cons_cons a b w _ ih =>
    simp only [map_cons, formPerm_cons_cons, Perm.mul_apply] at ih ⊢
    rw [ih, hf.swap_apply]

/-- Renaming the letters of all words by an injective map carries the product of their cyclic
permutations along. -/
theorem prod_formPerm_map_apply {f : α → β} (hf : Function.Injective f) (ws : List (List α))
    (x : α) :
    ((ws.map (map f)).map formPerm).prod (f x) = f ((ws.map formPerm).prod x) := by
  induction ws generalizing x with
  | nil => rfl
  | cons w ws ih =>
    rw [map_cons, map_cons, prod_cons, Perm.mul_apply, ih, formPerm_map_apply hf, map_cons,
      prod_cons, Perm.mul_apply]

omit [DecidableEq α] [DecidableEq β] in
/-- If `τ` acts on the image of a finite set `s` as `σ` does on `s`, and `σ` keeps `s`, the cycles
of `σ` in `s` are carried to those of `τ`. -/
theorem sameCycle_map_iff {s : Set α} (hs : s.Finite) {f : α → β} (hf : Function.Injective f)
    {σ : Perm α} {τ : Perm β} (hσ : Set.MapsTo σ s s) (h : ∀ x ∈ s, τ (f x) = f (σ x))
    {x y : α} (hx : x ∈ s) : τ.SameCycle (f x) (f y) ↔ σ.SameCycle x y := by
  have hsurj : Set.SurjOn σ s s :=
    ((hs.injOn_iff_bijOn_of_mapsTo hσ).1 σ.injective.injOn).surjOn
  have hinv : ∀ z ∈ s, σ⁻¹ z ∈ s ∧ τ⁻¹ (f z) = f (σ⁻¹ z) := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hsurj hz
    rw [Perm.inv_def, Perm.inv_def, symm_apply_apply, symm_apply_eq, h w hw]
    exact ⟨hw, rfl⟩
  have key : ∀ (i : ℤ) z, z ∈ s → (τ ^ i) (f z) = f ((σ ^ i) z) := by
    intro i
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih =>
      intro z hz
      rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply, h z hz, ih _ (hσ hz)]
    | pred i ih =>
      intro z hz
      rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply, (hinv z hz).2,
        ih _ (hinv z hz).1]
  exact exists_congr fun i => by rw [key i x hx, hf.eq_iff]

end ChainFactorization
