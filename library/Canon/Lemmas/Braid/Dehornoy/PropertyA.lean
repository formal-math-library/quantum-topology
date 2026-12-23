import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.FreeGroup.Artin

/-!
# Property A: braids of `σ`-positive words are not trivial

A word in the letters `σ_j^{±1}` is `σ_i`-positive when it contains the letter `σ_i`, does not
contain `σ_i⁻¹`, and contains no letter `σ_j^{±1}` with `j < i`. This file proves that such a
word does not represent the trivial braid (`Braid.BraidGroup.mk_mk_ne_one_of_pos`), which is the
acyclicity property (Property A) behind the Dehornoy ordering.

The proof is Larue's: in Artin's action on the free group on `x_0, x_1, …`, the braid of a
`σ_i`-positive word maps `x_i` to an element whose reduced word ends with `x_i⁻¹`
(`Braid.getLast?_toWord_prod_artinLetter`), whereas the trivial braid fixes `x_i`.

Words are lists of letters; a letter is a pair of an index and a flag, where `true` marks a
generator and `false` the inverse of one, as for `FreeGroup.mk`.

## Artin's action of the braid groups on a free group

The file starts with the action. The free group on the generators `x_0, x_1, …` carries the
Artin automorphisms `Braid.artinAut i`, which map `x_i` to `x_i x_{i+1} x_i⁻¹` and `x_{i+1}` to
`x_i` and fix the other generators. They satisfy far commutation and the braid relation, hence
define an action `Braid.BraidGroup.artinAction n` of the braid group on `n` strands for every
`n`, in which the generator `σ i` acts by `artinAut i`.

## The positive cone, on words

The file ends with the consequences of Property A for `σ`-positive words, without naming any
notion: the concatenation of a `σ_i`-positive and a `σ_j`-positive word is `σ_k`-positive for the
smaller `k` of `i` and `j`, so that the braids of `σ`-positive words are closed under product,
none of them is trivial, and a braid and its inverse are never both represented by `σ`-positive
words.
-/

namespace Braid

open FreeGroup

/-- The Artin automorphism of the free group on `x_0, x_1, …` attached to the index `i`: it maps
`x_i` to `x_i x_{i+1} x_i⁻¹` and `x_{i+1}` to `x_i`, and fixes the other generators. -/
def artinAut (i : ℕ) : MulAut (FreeGroup ℕ) :=
  artinEquiv i (i + 1) i.succ_ne_self.symm

/-- The Artin automorphism of the index `i` is the Artin endomorphism of `x_i`, `x_{i+1}`. -/
theorem artinAut_apply (i : ℕ) (g : FreeGroup ℕ) : artinAut i g = artinHom i (i + 1) g :=
  rfl

/-- Far commutation of the Artin automorphisms. -/
theorem artinAut_comm {i j : ℕ} (h : i + 2 ≤ j) :
    artinAut i * artinAut j = artinAut j * artinAut i := by
  ext g : 1
  exact DFunLike.congr_fun (artinHom_comm (a := i) (b := i + 1) (c := j) (d := j + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) g

/-- The braid relation between the Artin automorphisms of neighbouring indices. -/
theorem artinAut_braid (i : ℕ) :
    artinAut i * artinAut (i + 1) * artinAut i =
      artinAut (i + 1) * artinAut i * artinAut (i + 1) := by
  ext g : 1
  exact DFunLike.congr_fun (artinHom_braid (a := i) (b := i + 1) (c := i + 1 + 1)
    (by omega) (by omega) (by omega)) g

namespace BraidGroup

/-- Artin's action of the braid group on `n` strands on the free group on `x_0, x_1, …`: the
generator `σ i` acts by `x_i ↦ x_i x_{i+1} x_i⁻¹`, `x_{i+1} ↦ x_i`. -/
def artinAction (n : ℕ) : BraidGroup n →* MulAut (FreeGroup ℕ) :=
  lift (fun i => artinAut i.val) (fun _ _ h => artinAut_comm h)
    (fun i _ h => h ▸ artinAut_braid i.val)

/-- In Artin's action the generator `σ i` acts by the Artin automorphism of the index `i`. -/
@[simp]
theorem artinAction_σ {n : ℕ} (i : Fin (n - 1)) : artinAction n (σ i) = artinAut i.val :=
  lift_σ _ _ _ i

end BraidGroup

end Braid

namespace Braid

open FreeGroup

/-- The automorphism by which a letter acts in Artin's action: the Artin automorphism of its
index for a positive letter, and the inverse for a negative letter. -/
def artinLetter (l : ℕ × Bool) : MulAut (FreeGroup ℕ) :=
  cond l.2 (artinAut l.1) (artinAut l.1)⁻¹

/-- A letter of index larger than `i` fixes the generator `x_i`. -/
theorem artinLetter_apply_of {i : ℕ} {l : ℕ × Bool} (h : i < l.1) :
    artinLetter l (of i) = of i := by
  obtain ⟨j, _ | _⟩ := l
  · exact artinInvHom_of_ne (Nat.ne_of_lt h) (by simp only at h; omega)
  · exact artinHom_of_ne (Nat.ne_of_lt h) (by simp only at h; omega)

/-- A word all of whose letters have index larger than `i` fixes the generator `x_i`. -/
theorem prod_artinLetter_apply_of {i : ℕ} {w : List (ℕ × Bool)} (h : ∀ l ∈ w, i < l.1) :
    (w.map artinLetter).prod (of i) = of i := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [List.map_cons, List.prod_cons, MulAut.mul_apply,
      ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl'),
      artinLetter_apply_of (h l List.mem_cons_self)]

/-- A letter of index larger than `i` preserves the set of the elements whose reduced word ends
with `x_i⁻¹`. -/
theorem getLast?_toWord_artinLetter_of_lt {i : ℕ} {l : ℕ × Bool} (h : i < l.1)
    {g : FreeGroup ℕ} (hg : (toWord g).getLast? = some (i, false)) :
    (toWord (artinLetter l g)).getLast? = some (i, false) := by
  obtain ⟨j, _ | _⟩ := l
  · exact getLast?_toWord_artinInvHom_of_ne j.succ_ne_self.symm (Nat.ne_of_lt h)
      (by simp only at h; omega) hg
  · exact getLast?_toWord_artinHom_of_ne j.succ_ne_self.symm (Nat.ne_of_lt h)
      (by simp only at h; omega) hg

/-- **Larue's theorem.** A `σ_i`-positive word maps the generator `x_i` to an element whose
reduced word ends with `x_i⁻¹`. -/
theorem getLast?_toWord_prod_artinLetter {i : ℕ} {w : List (ℕ × Bool)}
    (hge : ∀ l ∈ w, i ≤ l.1) (hpos : (i, true) ∈ w) (hneg : (i, false) ∉ w) :
    (toWord ((w.map artinLetter).prod (of i))).getLast? = some (i, false) := by
  induction w with
  | nil => simp at hpos
  | cons l w ih =>
    have hge' : ∀ l' ∈ w, i ≤ l'.1 := fun l' hl' => hge l' (List.mem_cons_of_mem _ hl')
    have hneg' : (i, false) ∉ w := fun h => hneg (List.mem_cons_of_mem _ h)
    rw [List.map_cons, List.prod_cons, MulAut.mul_apply]
    by_cases hw : (i, true) ∈ w
    · have h1 := ih hge' hw hneg'
      rcases Nat.eq_or_lt_of_le (hge l List.mem_cons_self) with hl | hl
      · obtain ⟨j, e⟩ := l
        obtain rfl : i = j := hl
        cases e
        · exact absurd List.mem_cons_self hneg
        · exact getLast?_toWord_artinHom i.succ_ne_self.symm h1
      · exact getLast?_toWord_artinLetter_of_lt hl h1
    · obtain rfl : (i, true) = l := by
        rcases List.mem_cons.1 hpos with h | h
        · exact h
        · exact absurd h hw
      have h2 : ∀ l' ∈ w, i < l'.1 := by
        intro l' hl'
        rcases Nat.eq_or_lt_of_le (hge' l' hl') with h | h
        · obtain ⟨j, e⟩ := l'
          obtain rfl : i = j := h
          cases e
          · exact absurd hl' hneg'
          · exact absurd hl' hw
        · exact h
      rw [prod_artinLetter_apply_of h2]
      have h3 : toWord (artinLetter (i, true) (of i)) = [(i, true), (i + 1, true), (i, false)] :=
        toWord_artinHom_of_left i.succ_ne_self.symm
      rw [h3]
      rfl

/-- A `σ_i`-positive word does not act trivially in Artin's action. -/
theorem prod_artinLetter_ne_one {i : ℕ} {w : List (ℕ × Bool)}
    (hge : ∀ l ∈ w, i ≤ l.1) (hpos : (i, true) ∈ w) (hneg : (i, false) ∉ w) :
    (w.map artinLetter).prod ≠ 1 := by
  intro h
  have h1 := getLast?_toWord_prod_artinLetter hge hpos hneg
  rw [h, MulAut.one_apply, toWord_of] at h1
  simp at h1

namespace BraidGroup

variable {n : ℕ}

/-- Artin's action of the braid represented by a word is the product of the actions of its
letters. -/
theorem artinAction_mk_mk (w : List (Fin (n - 1) × Bool)) :
    artinAction n (mk n (FreeGroup.mk w)) =
      ((w.map fun l => (l.1.val, l.2)).map artinLetter).prod := by
  induction w with
  | nil => exact _root_.map_one _
  | cons l w ih =>
    have h1 : (FreeGroup.mk (l :: w) : FreeGroup (Fin (n - 1))) =
        FreeGroup.mk [l] * FreeGroup.mk w := rfl
    rw [h1, _root_.map_mul, _root_.map_mul, ih, List.map_cons, List.map_cons, List.prod_cons]
    congr 1

/-- A braid represented by a `σ_i`-positive word does not act trivially in Artin's action. -/
theorem artinAction_mk_mk_ne_one_of_pos {i : Fin (n - 1)} {w : List (Fin (n - 1) × Bool)}
    (hge : ∀ l ∈ w, i ≤ l.1) (hpos : (i, true) ∈ w) (hneg : (i, false) ∉ w) :
    artinAction n (mk n (FreeGroup.mk w)) ≠ 1 := by
  rw [artinAction_mk_mk]
  refine prod_artinLetter_ne_one (i := i.val) ?_ ?_ ?_
  · intro l hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact hge l' hl'
  · exact List.mem_map.2 ⟨(i, true), hpos, rfl⟩
  · intro hl
    obtain ⟨⟨j, e⟩, hl', h2⟩ := List.mem_map.1 hl
    simp only [Prod.mk.injEq] at h2
    obtain ⟨h3, rfl⟩ := h2
    obtain rfl : j = i := Fin.ext h3
    exact hneg hl'

/-- **Property A.** A `σ_i`-positive word, that is a word that contains the letter `σ_i`, does
not contain `σ_i⁻¹` and contains no letter of smaller index, does not represent the trivial
braid. -/
theorem mk_mk_ne_one_of_pos {i : Fin (n - 1)} {w : List (Fin (n - 1) × Bool)}
    (hge : ∀ l ∈ w, i ≤ l.1) (hpos : (i, true) ∈ w) (hneg : (i, false) ∉ w) :
    mk n (FreeGroup.mk w) ≠ 1 := by
  intro h
  refine artinAction_mk_mk_ne_one_of_pos hge hpos hneg ?_
  rw [h, _root_.map_one]

end BraidGroup

end Braid

namespace Braid

namespace BraidGroup

variable {n : ℕ}

/-- The concatenation of a `σ_i`-positive word and a `σ_j`-positive word is `σ_k`-positive, where
`k` is the smaller of `i` and `j`. -/
theorem exists_pos_append {i j : Fin (n - 1)} {w w' : List (Fin (n - 1) × Bool)}
    (hpos : (i, true) ∈ w) (hneg : (i, false) ∉ w) (hge : ∀ p ∈ w, i ≤ p.1)
    (hpos' : (j, true) ∈ w') (hneg' : (j, false) ∉ w') (hge' : ∀ p ∈ w', j ≤ p.1) :
    ∃ k : Fin (n - 1), (k, true) ∈ w ++ w' ∧ (k, false) ∉ w ++ w' ∧ ∀ p ∈ w ++ w', k ≤ p.1 := by
  rcases lt_trichotomy i j with h | h | h
  · refine ⟨i, List.mem_append_left _ hpos, ?_, ?_⟩
    · intro hm
      rcases List.mem_append.1 hm with hm | hm
      · exact hneg hm
      · exact absurd (hge' _ hm) (not_le.2 h)
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hge p hp
      · exact h.le.trans (hge' p hp)
  · subst h
    refine ⟨i, List.mem_append_left _ hpos, ?_, ?_⟩
    · intro hm
      rcases List.mem_append.1 hm with hm | hm
      · exact hneg hm
      · exact hneg' hm
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hge p hp
      · exact hge' p hp
  · refine ⟨j, List.mem_append_right _ hpos', ?_, ?_⟩
    · intro hm
      rcases List.mem_append.1 hm with hm | hm
      · exact absurd (hge _ hm) (not_le.2 h)
      · exact hneg' hm
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact h.le.trans (hge p hp)
      · exact hge' p hp

/-- The braid of the concatenation of two words is the product of their braids. -/
theorem mk_mk_append (w w' : List (Fin (n - 1) × Bool)) :
    mk n (FreeGroup.mk (w ++ w')) = mk n (FreeGroup.mk w) * mk n (FreeGroup.mk w') := by
  rw [← map_mul, FreeGroup.mul_mk]

/-- The braid of the formal inverse of a word is the inverse of its braid. -/
theorem mk_mk_invRev (w : List (Fin (n - 1) × Bool)) :
    mk n (FreeGroup.mk (FreeGroup.invRev w)) = (mk n (FreeGroup.mk w))⁻¹ := by
  rw [← map_inv, FreeGroup.inv_mk]

/-- The braids of a `σ_i`-positive word and of a `σ_j`-positive word are not inverse to each
other. In particular a braid and its inverse are never both represented by `σ`-positive words. -/
theorem mk_mk_mul_mk_mk_ne_one {i j : Fin (n - 1)} {w w' : List (Fin (n - 1) × Bool)}
    (hpos : (i, true) ∈ w) (hneg : (i, false) ∉ w) (hge : ∀ p ∈ w, i ≤ p.1)
    (hpos' : (j, true) ∈ w') (hneg' : (j, false) ∉ w') (hge' : ∀ p ∈ w', j ≤ p.1) :
    mk n (FreeGroup.mk w) * mk n (FreeGroup.mk w') ≠ 1 := by
  obtain ⟨k, h1, h2, h3⟩ := exists_pos_append hpos hneg hge hpos' hneg' hge'
  rw [← mk_mk_append]
  exact mk_mk_ne_one_of_pos h3 h1 h2

end BraidGroup

end Braid
