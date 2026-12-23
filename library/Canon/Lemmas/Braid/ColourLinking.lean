/-
Linking numbers of the components of a closed braid from the crossings between two colours.
-/
import Canon.Lemmas.Braid.StrandColours
import Canon.Lemmas.ReshetikhinTuraev.ClosedBraidLinking

/-!
# Linking numbers of a closed braid from coloured strands

Colours of the strands of a braid word that do not change from the top to the bottom are constant
on the components of the closure.  If different components have different colours, the linking
number of two components is half the signed number of crossings between their colours.

## Main results

* `Braid.colour_eq_of_sameCycle`: the colours are constant on the components.
* `Braid.IsClosedBraidFrom.two_mul_linkingNumber`: the linking numbers of a closed braid.
-/

open scoped Manifold

namespace Braid

variable {C : Type*} {n : ℕ}

/-- A strand keeps its colour: the position in which it ends has the colour of the position in
which it starts. -/
theorem coloursAfter_strandPerm (w : List (Fin (n - 1) × Bool)) (col : ℕ → C) (k : Fin n) :
    coloursAfter col (w.map fun x => (x.1.val, x.2)) (strandPerm w k) = col k := by
  induction w generalizing col k with
  | nil => rfl
  | cons l w ih =>
    rw [List.map_cons, coloursAfter, strandPerm_cons, Equiv.Perm.mul_apply, ih,
      Function.comp_apply, adjSwap_val, ← Equiv.swap_apply_def, Equiv.swap_apply_self]

/-- If the positions have the same colours at the bottom of a word as at the top, then strands on
one component of the closure have the same colour. -/
theorem colour_eq_of_sameCycle {w : List (Fin (n - 1) × Bool)} {col : ℕ → C}
    (h : coloursAfter col (w.map fun x => (x.1.val, x.2)) = col) {k l : Fin n}
    (hkl : (strandPerm w).SameCycle k l) : col k = col l := by
  obtain ⟨i, rfl⟩ := hkl.exists_nat_pow_eq
  clear hkl
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 := coloursAfter_strandPerm w col ((strandPerm w ^ i) k)
    rw [h] at h1
    rw [pow_succ', Equiv.Perm.mul_apply, h1, ih]

variable [DecidableEq C]

/-- For two different colours `c`, `d` and two different points `x`, `y`, the pairs of points of
the colours `c`, `d` among `(x, y)` and `(y, x)`: there is one exactly if `x` and `y` have the two
colours. -/
theorem sum_sum_ite_pair {A : Type*} [Fintype A] [DecidableEq A] {c d : C} (hcd : c ≠ d)
    (col : A → C) {x y : A} (hxy : x ≠ y) (ε : ℤ) :
    (∑ a, ∑ b, if col a = c ∧ col b = d then
      (if (a = x ∧ b = y) ∨ (a = y ∧ b = x) then ε else 0) else 0) =
      if (col x = c ∧ col y = d) ∨ (col x = d ∧ col y = c) then ε else 0 := by
  have h : ∀ a b, (if col a = c ∧ col b = d then
      (if (a = x ∧ b = y) ∨ (a = y ∧ b = x) then ε else 0) else 0) =
      (if a = x then (if b = y then (if col x = c ∧ col y = d then ε else 0) else 0) else 0) +
        (if a = y then (if b = x then (if col y = c ∧ col x = d then ε else 0) else 0) else 0) := by
    intro a b
    by_cases h1 : a = x
    · subst h1
      by_cases h2 : b = y
      · subst h2
        simp [hxy]
      · simp [h2, hxy]
    · by_cases h2 : a = y
      · subst h2
        by_cases h3 : b = x
        · subst h3
          simp [h1]
        · simp [h1, h3]
      · simp [h1, h2]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const_zero, Finset.sum_ite_irrel]
  by_cases h1 : col x = c ∧ col y = d
  · have h2 : ¬(col y = c ∧ col x = d) := fun h2 => hcd (h1.1.symm.trans h2.2)
    rw [if_pos h1, if_neg h2, if_pos (Or.inl h1), add_zero]
  · rw [if_neg h1, zero_add]
    exact if_congr (by rw [or_iff_right h1, and_comm]) rfl rfl

/-- The signed number of crossings between two colours, as a sum over the pairs of strands. -/
theorem sum_sum_crossingAux {c d : C} (hcd : c ≠ d) (col : Fin n → C) :
    ∀ (w : List (Fin (n - 1) × Bool)) (p : Equiv.Perm (Fin n)) (col' : ℕ → C),
      (∀ k : Fin n, col' k = col (p k)) →
      (∑ a, ∑ b, if col a = c ∧ col b = d then ReshetikhinTuraev.crossingAux w p a b else 0) =
        colourCrossings c d col' (w.map fun x => (x.1.val, x.2))
  | [], p, col', h => by simp [ReshetikhinTuraev.crossingAux, colourCrossings]
  | l :: w, p, col', h => by
    have hl := l.1.isLt
    have hne : p ⟨l.1.val, by omega⟩ ≠ p ⟨l.1.val + 1, by omega⟩ := fun hh => by
      simpa [Fin.ext_iff] using p.injective hh
    have ih := sum_sum_crossingAux hcd col w (p * BraidGroup.adjSwap n l.1)
      (col' ∘ Equiv.swap l.1.val (l.1.val + 1)) fun k => by
        rw [Function.comp_apply, Equiv.Perm.mul_apply, ← h, adjSwap_val, Equiv.swap_apply_def]
    rw [List.map_cons, colourCrossings, ← ih, h ⟨l.1.val, by omega⟩, h ⟨l.1.val + 1, by omega⟩,
      ← sum_sum_ite_pair hcd col hne, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ReshetikhinTuraev.crossingAux]
    split_ifs <;> simp

/-- **The linking numbers of a closed braid from coloured strands.**  Let `L` be the closed braid
of the word `w`, and let two strands have the same colour exactly if they lie on one component.
Then twice the linking number of two components is the signed number of crossings between their
colours. -/
theorem IsClosedBraidFrom.two_mul_linkingNumber {m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraidFrom w f L) {col : ℕ → C}
    (hcol : ∀ k l : Fin n, col k = col l ↔ (strandPerm w).SameCycle k l) {a b : Fin m}
    (hab : a ≠ b) :
    2 * L.linkingNumber a b =
      colourCrossings (col (f a)) (col (f b)) col (w.map fun x => (x.1.val, x.2)) := by
  have hne : col (f a) ≠ col (f b) := fun hh => by
    obtain ⟨c, -, hc⟩ := h.1 (f a)
    rw [hcol] at hh
    exact hab ((hc a (Equiv.Perm.SameCycle.refl _ _)).trans (hc b hh.symm).symm)
  rw [ReshetikhinTuraev.linkingNumber_eq_linkingMatrix h hab,
    ReshetikhinTuraev.two_mul_linkingMatrix,
    ← sum_sum_crossingAux hne (fun k => col k) w 1 col fun k => rfl]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  refine if_congr ?_ rfl rfl
  rw [ReshetikhinTuraev.Component.mk_eq_mk_iff, ReshetikhinTuraev.Component.mk_eq_mk_iff, hcol,
    hcol]

end Braid
