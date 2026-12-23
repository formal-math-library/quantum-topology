import Canon.Braid.Dehornoy
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Braid.Dehornoy.SigmaWord
import Canon.Lemmas.Braid.Dehornoy.BiInvariant
import Canon.Lemmas.Braid.Dehornoy.Comparison
import Canon.Lemmas.Braid.Dehornoy.ShortestThree
import Canon.Lemmas.Braid.Garside
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Group

/-!
# Tests for the Dehornoy ordering

Examples and non-examples of `σ_i`-positive words, the first `σ`-positive and `σ`-negative
braids, and the properties of the Dehornoy ordering: it is irreflexive, transitive and invariant
under multiplication on the left, any two braids are comparable, its positive elements are the
`σ`-positive braids, it is the only left-ordering in which the braids `β₀ σ_i β₁` are positive,
the last generator is its least positive element, on two strands it is the order of the
exponents, it is not Archimedean, and from three strands on it is not invariant under
multiplication on the right. For every index `i` the braids with a word in the generators
of index at least `i` form a subgroup that is convex for the ordering, and the `σ_j`-positive
braids for even `j` with the `σ_j`-negative braids for odd `j` form another positive cone. From
two strands on every braid lies between two consecutive powers of the full twist `Δ ^ 2`, and
conjugation moves it by at most one such power. On three strands a conjugate of the `σ`-positive
braid `σ_0² σ_1⁻²` is `σ`-negative, and on four strands the `σ`-positive braid
`σ_0 σ_1 σ_2⁻¹ σ_1 σ_0⁻¹` has no `σ_i`-positive word among its shortest words, whereas on two
and on three strands every braid has a shortest word that is empty, `σ_i`-positive or the formal
inverse of a `σ_i`-positive word.
-/

namespace Braid

namespace DehornoySanity

open BraidGroup

variable {n : ℕ}

/-! ### `σ_i`-positive words -/

/-- On three strands the word `σ_0 σ_1⁻¹` is `σ_0`-positive. -/
theorem isSigmaPositiveWord_zero_three :
    IsSigmaPositiveWord (n := 3) 0 [(0, true), (1, false)] := by
  decide

/-- On three strands the word `σ_1⁻² σ_0 σ_1` is `σ_0`-positive. -/
theorem isSigmaPositiveWord_zero_three' :
    IsSigmaPositiveWord (n := 3) 0 [(1, false), (1, false), (0, true), (1, true)] := by
  decide

/-- On four strands the word `σ_2⁻¹ σ_1 σ_2 σ_1 σ_2⁻¹` is `σ_1`-positive. -/
theorem isSigmaPositiveWord_one_four :
    IsSigmaPositiveWord (n := 4) 1 [(2, false), (1, true), (2, true), (1, true), (2, false)] := by
  decide

/-- The one-letter word `σ_i` is `σ_i`-positive. -/
theorem isSigmaPositiveWord_singleton (i : Fin (n - 1)) : IsSigmaPositiveWord i [(i, true)] := by
  refine ⟨List.mem_singleton.2 rfl, ?_, ?_⟩
  · simp
  · intro p hp
    rw [List.mem_singleton.1 hp]

/-- The empty word is not `σ_i`-positive. -/
theorem not_isSigmaPositiveWord_nil (i : Fin (n - 1)) : ¬IsSigmaPositiveWord i [] :=
  fun h => List.not_mem_nil h.1

/-- On three strands the empty word is not `σ_0`-positive. -/
theorem not_isSigmaPositiveWord_nil_three : ¬IsSigmaPositiveWord (n := 3) 0 [] := by
  decide

/-- A word in which `σ_0` and `σ_0⁻¹` both occur is not `σ_0`-positive. -/
theorem not_isSigmaPositiveWord_of_both :
    ¬IsSigmaPositiveWord (n := 3) 0 [(0, true), (1, true), (0, false)] := by
  decide

/-- The one-letter word `σ_0⁻¹` is not `σ_0`-positive. -/
theorem not_isSigmaPositiveWord_inv : ¬IsSigmaPositiveWord (n := 3) 0 [(0, false)] := by
  decide

/-- A word in which a letter of smaller index occurs is not `σ_1`-positive. -/
theorem not_isSigmaPositiveWord_of_smaller :
    ¬IsSigmaPositiveWord (n := 3) 1 [(0, true), (1, true)] := by
  decide

/-- A word in which the letter `σ_0` does not occur is not `σ_0`-positive. -/
theorem not_isSigmaPositiveWord_of_absent :
    ¬IsSigmaPositiveWord (n := 3) 0 [(1, true), (1, true)] := by
  decide

/-- The word `σ_0² σ_1⁻¹ σ_0⁻¹` on three strands is `σ_i`-positive for no `i`, and so is its
formal inverse. -/
theorem not_isSigmaPositiveWord_example :
    ∀ i : Fin (3 - 1),
      ¬IsSigmaPositiveWord i [(0, true), (0, true), (1, false), (0, false)] ∧
        ¬IsSigmaPositiveWord i
          (FreeGroup.invRev [(0, true), (0, true), (1, false), (0, false)]) := by
  decide

/-- The formal inverse of the word `σ_1⁻¹ σ_0⁻¹ σ_1²` on three strands is `σ_0`-positive. -/
theorem isSigmaPositiveWord_invRev_example :
    IsSigmaPositiveWord (n := 3) 0
      (FreeGroup.invRev [(1, false), (0, false), (1, true), (1, true)]) := by
  decide

/-- A word in letters of index larger than `i`, followed by the letter `σ_i`, is
`σ_i`-positive. -/
theorem isSigmaPositiveWord_append_singleton {i : Fin (n - 1)}
    {u : List (Fin (n - 1) × Bool)} (hu : ∀ p ∈ u, i < p.1) :
    IsSigmaPositiveWord i (u ++ [(i, true)]) := by
  refine ⟨List.mem_append_right _ (List.mem_singleton.2 rfl), ?_, ?_⟩
  · intro h
    rcases List.mem_append.1 h with h | h
    · exact lt_irrefl i (hu _ h)
    · simp at h
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact (hu p hp).le
    · rw [List.mem_singleton.1 hp]

/-- A word is `σ_i`-positive for at most one index `i`. -/
theorem isSigmaPositiveWord_index_unique {i j : Fin (n - 1)} {w : List (Fin (n - 1) × Bool)}
    (hi : IsSigmaPositiveWord i w) (hj : IsSigmaPositiveWord j w) : i = j :=
  le_antisymm (hi.2.2 _ hj.1) (hj.2.2 _ hi.1)

/-- A word is `σ_i`-positive exactly when it is not empty, `i` is the least index of its
letters, and every letter of index `i` is a generator and not the inverse of one. -/
theorem isSigmaPositiveWord_iff_least (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    IsSigmaPositiveWord i w ↔
      w ≠ [] ∧ (∃ p ∈ w, p.1 = i) ∧ (∀ p ∈ w, i ≤ p.1) ∧ ∀ p ∈ w, p.1 = i → p.2 = true := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨List.ne_nil_of_mem h1, ⟨_, h1, rfl⟩, h3, ?_⟩
    rintro ⟨j, b⟩ hp rfl
    cases b
    · exact absurd hp h2
    · rfl
  · rintro ⟨_, ⟨⟨j, b⟩, hp, rfl⟩, h3, h4⟩
    have hb : b = true := h4 _ hp rfl
    subst hb
    exact ⟨hp, fun h => Bool.false_ne_true (h4 _ h rfl), h3⟩

/-- The concatenation of two `σ_i`-positive words is `σ_i`-positive. -/
theorem isSigmaPositiveWord_append {i : Fin (n - 1)} {u v : List (Fin (n - 1) × Bool)}
    (hu : IsSigmaPositiveWord i u) (hv : IsSigmaPositiveWord i v) :
    IsSigmaPositiveWord i (u ++ v) := by
  refine ⟨List.mem_append_left _ hu.1, ?_, ?_⟩
  · intro h
    rcases List.mem_append.1 h with h | h
    · exact hu.2.1 h
    · exact hv.2.1 h
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hu.2.2 p hp
    · exact hv.2.2 p hp

/-- The concatenation of a `σ_i`-positive word and a `σ_j`-positive word with `i < j` is
`σ_i`-positive, in both orders. -/
theorem isSigmaPositiveWord_append_of_lt {i j : Fin (n - 1)} {u v : List (Fin (n - 1) × Bool)}
    (hij : i < j) (hu : IsSigmaPositiveWord i u) (hv : IsSigmaPositiveWord j v) :
    IsSigmaPositiveWord i (u ++ v) ∧ IsSigmaPositiveWord i (v ++ u) := by
  have h1 : (i, false) ∉ v := fun h => absurd (hv.2.2 _ h) (not_le.2 hij)
  have h2 : ∀ p ∈ v, i ≤ p.1 := fun p hp => le_trans (le_of_lt hij) (hv.2.2 p hp)
  refine ⟨⟨List.mem_append_left _ hu.1, ?_, ?_⟩, ⟨List.mem_append_right _ hu.1, ?_, ?_⟩⟩
  · intro h
    rcases List.mem_append.1 h with h | h
    · exact hu.2.1 h
    · exact h1 h
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hu.2.2 p hp
    · exact h2 p hp
  · intro h
    rcases List.mem_append.1 h with h | h
    · exact h1 h
    · exact hu.2.1 h
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact h2 p hp
    · exact hu.2.2 p hp

/-- A `σ_i`-positive word has the shape `β₀ σ_i β₁ σ_i ⋯ σ_i β_k` with `k ≥ 1`, where the words
`β₀, …, β_k` only have letters of index larger than `i`; and conversely. -/
theorem isSigmaPositiveWord_iff_blocks (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    IsSigmaPositiveWord i w ↔
      ∃ (b : List (Fin (n - 1) × Bool)) (bs : List (List (Fin (n - 1) × Bool))),
        bs ≠ [] ∧ (∀ p ∈ b, i < p.1) ∧ (∀ c ∈ bs, ∀ p ∈ c, i < p.1) ∧
          w = b ++ (bs.map fun c => (i, true) :: c).flatten := by
  constructor
  · intro h
    induction w with
    | nil => exact absurd h (not_isSigmaPositiveWord_nil i)
    | cons l w ih =>
      obtain ⟨h1, h2, h3⟩ := h
      have h2' : (i, false) ∉ w := fun h => h2 (List.mem_cons_of_mem _ h)
      have h3' : ∀ p ∈ w, i ≤ p.1 := fun p hp => h3 p (List.mem_cons_of_mem _ hp)
      by_cases hw : (i, true) ∈ w
      · obtain ⟨b, bs, hbs, hb, hbs', rfl⟩ := ih ⟨hw, h2', h3'⟩
        rcases eq_or_lt_of_le (h3 l List.mem_cons_self) with hl | hl
        · obtain ⟨j, e⟩ := l
          obtain rfl : i = j := hl
          cases e
          · exact absurd List.mem_cons_self h2
          · refine ⟨[], b :: bs, List.cons_ne_nil _ _, by simp, ?_, ?_⟩
            · intro c hc
              rcases List.mem_cons.1 hc with rfl | hc
              · exact hb
              · exact hbs' c hc
            · simp
        · refine ⟨l :: b, bs, hbs, ?_, hbs', by simp⟩
          intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact hl
          · exact hb p hp
      · have hl : l = (i, true) := by
          rcases List.mem_cons.1 h1 with h | h
          · exact h.symm
          · exact absurd h hw
        subst hl
        refine ⟨[], [w], List.cons_ne_nil _ _, by simp, ?_, by simp⟩
        intro c hc p hp
        rw [List.mem_singleton.1 hc] at hp
        rcases eq_or_lt_of_le (h3' p hp) with hpi | hpi
        · obtain ⟨j, e⟩ := p
          obtain rfl : i = j := hpi
          cases e
          · exact absurd hp h2'
          · exact absurd hp hw
        · exact hpi
  · rintro ⟨b, bs, hbs, hb, hbs', rfl⟩
    obtain ⟨c, bs', rfl⟩ := List.exists_cons_of_ne_nil hbs
    refine ⟨?_, ?_, ?_⟩
    · simp
    · intro h
      rcases List.mem_append.1 h with h | h
      · exact absurd (hb _ h) (lt_irrefl i)
      · obtain ⟨l, hl, hl'⟩ := List.mem_flatten.1 h
        obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hl
        rcases List.mem_cons.1 hl' with h' | h'
        · simp at h'
        · exact absurd (hbs' c' hc' _ h') (lt_irrefl i)
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact le_of_lt (hb p hp)
      · obtain ⟨l, hl, hl'⟩ := List.mem_flatten.1 hp
        obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hl
        rcases List.mem_cons.1 hl' with rfl | h'
        · exact le_refl i
        · exact le_of_lt (hbs' c' hc' p h')

/-- A `σ_i`-positive word for the last index `i` consists of letters `σ_i` only. -/
theorem eq_replicate_of_isSigmaPositiveWord_last {i : Fin (n - 1)}
    (hi : ∀ j : Fin (n - 1), j ≤ i) {w : List (Fin (n - 1) × Bool)}
    (hw : IsSigmaPositiveWord i w) : ∃ k : ℕ, 0 < k ∧ w = List.replicate k (i, true) := by
  have hall : ∀ p ∈ w, p = (i, true) := by
    rintro ⟨k, b⟩ hp
    obtain rfl : k = i := le_antisymm (hi k) (hw.2.2 _ hp)
    cases b
    · exact absurd hp hw.2.1
    · rfl
  exact ⟨w.length, List.length_pos_of_mem hw.1, List.eq_replicate_of_mem hall⟩

/-! ### `σ`-positive and `σ`-negative braids -/

/-- A braid is `σ`-positive exactly when, for some index `i`, it is the image of a `σ_i`-positive
word under the word map `Braid.BraidGroup.mk` of the presentation. -/
theorem isSigmaPositive_iff_exists_mk (β : BraidGroup n) :
    β.IsSigmaPositive ↔ ∃ (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)),
      IsSigmaPositiveWord i w ∧ mk n (FreeGroup.mk w) = β := by
  simp only [IsSigmaPositive, mk_mk_eq_prod]

/-- The Artin generators are `σ`-positive. -/
theorem isSigmaPositive_σ (i : Fin (n - 1)) : (σ i : BraidGroup n).IsSigmaPositive :=
  (isSigmaPositive_iff_exists_mk _).2
    ⟨i, [(i, true)], isSigmaPositiveWord_singleton i, mk_mk_singleton_true i⟩

/-- The generator of the braid group on two strands is `σ`-positive. -/
theorem isSigmaPositive_σ_two : (σ 0 : BraidGroup 2).IsSigmaPositive :=
  isSigmaPositive_σ 0

/-- The inverses of the Artin generators are `σ`-negative. -/
theorem isSigmaNegative_σ_inv (i : Fin (n - 1)) : ((σ i)⁻¹ : BraidGroup n).IsSigmaNegative := by
  rw [IsSigmaNegative, inv_inv]
  exact isSigmaPositive_σ i

/-- On three strands the braid `σ_0 σ_1⁻¹` is `σ`-positive. -/
theorem isSigmaPositive_σ_mul_σ_inv : (σ 0 * (σ 1)⁻¹ : BraidGroup 3).IsSigmaPositive :=
  (isSigmaPositive_iff_exists_mk _).2
    ⟨0, [(0, true), (1, false)], isSigmaPositiveWord_zero_three, by
      rw [mk_mk_cons_true, mk_mk_singleton_false]⟩

/-- The cube of the half twist `σ_1 σ_0 σ_1` on three strands is the braid of the word
`σ_1 σ_1 σ_0 σ_1 σ_1 σ_1 σ_0 σ_1 σ_1`, a `σ_0`-positive word with two letters `σ_0`; so it is
`σ`-positive. -/
theorem isSigmaPositive_halfTwist_cube :
    ((σ 1 * σ 0 * σ 1) ^ 3 : BraidGroup 3) =
        σ 1 * σ 1 * σ 0 * σ 1 * σ 1 * σ 1 * σ 0 * σ 1 * σ 1 ∧
      IsSigmaPositiveWord (n := 3) 0 [(1, true), (1, true), (0, true), (1, true), (1, true),
        (1, true), (0, true), (1, true), (1, true)] ∧
        ((σ 1 * σ 0 * σ 1) ^ 3 : BraidGroup 3).IsSigmaPositive := by
  have h : (σ 0 * σ 1 * σ 0 : BraidGroup 3) = σ 1 * σ 0 * σ 1 := σ_braid (by decide)
  have h1 : (σ 1 * σ 0 * σ 1 * σ 1 : BraidGroup 3) = σ 0 * (σ 1 * σ 0 * σ 1) :=
    calc (σ 1 * σ 0 * σ 1 * σ 1 : BraidGroup 3) = σ 0 * σ 1 * σ 0 * σ 1 := by rw [h]
      _ = σ 0 * (σ 1 * σ 0 * σ 1) := by simp only [mul_assoc]
  have h2 : (σ 1 * σ 0 * σ 1 * σ 0 : BraidGroup 3) = σ 1 * (σ 1 * σ 0 * σ 1) :=
    calc (σ 1 * σ 0 * σ 1 * σ 0 : BraidGroup 3) = σ 1 * (σ 0 * σ 1 * σ 0) := by
          simp only [mul_assoc]
      _ = σ 1 * (σ 1 * σ 0 * σ 1) := by rw [h]
  have e : ((σ 1 * σ 0 * σ 1) ^ 3 : BraidGroup 3) =
      σ 1 * σ 1 * σ 0 * σ 1 * σ 1 * σ 1 * σ 0 * σ 1 * σ 1 := by
    have e1 : (σ 1 * σ 1 * σ 0 * σ 1 * σ 1 * σ 1 * σ 0 * σ 1 * σ 1 : BraidGroup 3) =
        σ 1 * (σ 1 * σ 0 * σ 1 * σ 1) * (σ 1 * σ 0 * σ 1 * σ 1) := by group
    rw [e1, h1]
    have e2 : (σ 1 * (σ 0 * (σ 1 * σ 0 * σ 1)) * (σ 0 * (σ 1 * σ 0 * σ 1)) : BraidGroup 3) =
        σ 1 * σ 0 * (σ 1 * σ 0 * σ 1 * σ 0) * (σ 1 * σ 0 * σ 1) := by group
    rw [e2, h2]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  refine ⟨e, by decide, ?_⟩
  rw [e]
  exact ⟨0, [(1, true), (1, true), (0, true), (1, true), (1, true), (1, true), (0, true),
    (1, true), (1, true)], by decide, by simp [mul_assoc]⟩

/-- A product of `σ`-positive braids is `σ`-positive. -/
theorem isSigmaPositive_mul {β γ : BraidGroup n} (hβ : β.IsSigmaPositive)
    (hγ : γ.IsSigmaPositive) : (β * γ).IsSigmaPositive := by
  obtain ⟨i, u, hu, rfl⟩ := (isSigmaPositive_iff_exists_mk _).1 hβ
  obtain ⟨j, v, hv, rfl⟩ := (isSigmaPositive_iff_exists_mk _).1 hγ
  rw [← mk_mk_append, isSigmaPositive_iff_exists_mk]
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact ⟨i, u ++ v, (isSigmaPositiveWord_append_of_lt hij hu hv).1, rfl⟩
  · exact ⟨i, u ++ v, isSigmaPositiveWord_append hu hv, rfl⟩
  · exact ⟨j, u ++ v, (isSigmaPositiveWord_append_of_lt hij hv hu).2, rfl⟩

/-- The trivial braid is not `σ`-positive. -/
theorem not_isSigmaPositive_one : ¬(1 : BraidGroup n).IsSigmaPositive := by
  rw [isSigmaPositive_iff_exists_mk]
  rintro ⟨i, w, hw, h⟩
  exact mk_mk_ne_one_of_pos hw.2.2 hw.1 hw.2.1 h

/-- The trivial braid is not `σ`-negative. -/
theorem not_isSigmaNegative_one : ¬(1 : BraidGroup n).IsSigmaNegative := by
  rw [IsSigmaNegative, inv_one]
  exact not_isSigmaPositive_one

/-- The trivial braid on two strands is not `σ`-negative. -/
theorem not_isSigmaNegative_one_two : ¬(1 : BraidGroup 2).IsSigmaNegative :=
  not_isSigmaNegative_one

/-- A braid is not both `σ`-positive and `σ`-negative. -/
theorem not_isSigmaNegative_of_isSigmaPositive {β : BraidGroup n} (hβ : β.IsSigmaPositive) :
    ¬β.IsSigmaNegative := by
  intro h
  have h1 := isSigmaPositive_mul hβ h
  rw [mul_inv_cancel] at h1
  exact not_isSigmaPositive_one h1

/-- The inverse of an Artin generator is not `σ`-positive. -/
theorem not_isSigmaPositive_σ_inv (i : Fin (n - 1)) : ¬((σ i)⁻¹ : BraidGroup n).IsSigmaPositive :=
  fun h => not_isSigmaNegative_of_isSigmaPositive h (isSigmaNegative_σ_inv i)

/-- An Artin generator is not `σ`-negative. -/
theorem not_isSigmaNegative_σ (i : Fin (n - 1)) : ¬(σ i : BraidGroup n).IsSigmaNegative :=
  not_isSigmaNegative_of_isSigmaPositive (isSigmaPositive_σ i)

/-- The braid group on one strand has no `σ`-positive braid. -/
theorem not_isSigmaPositive_one_strand (β : BraidGroup 1) : ¬β.IsSigmaPositive := by
  rintro ⟨i, -⟩
  exact i.elim0

/-- A braid is `σ`-negative exactly when, for some `i`, it is represented by a word in which
`σ_i⁻¹` occurs, `σ_i` does not, and every letter has index at least `i`. -/
theorem isSigmaNegative_iff (β : BraidGroup n) :
    β.IsSigmaNegative ↔ ∃ (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)),
      (i, false) ∈ w ∧ (i, true) ∉ w ∧ (∀ p ∈ w, i ≤ p.1) ∧ mk n (FreeGroup.mk w) = β := by
  have key : ∀ (i : Fin (n - 1)) (b : Bool) (w : List (Fin (n - 1) × Bool)),
      (i, b) ∈ FreeGroup.invRev w ↔ (i, !b) ∈ w := by
    intro i b w
    rw [FreeGroup.invRev, List.mem_reverse, List.mem_map]
    constructor
    · rintro ⟨⟨j, c⟩, hp, h⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa using hp
    · intro h
      exact ⟨(i, !b), h, by simp⟩
  have key' : ∀ (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)),
      (∀ p ∈ FreeGroup.invRev w, i ≤ p.1) ↔ ∀ p ∈ w, i ≤ p.1 := by
    intro i w
    constructor
    · rintro h ⟨j, b⟩ hp
      exact h (j, !b) ((key j (!b) w).2 (by simpa using hp))
    · rintro h ⟨j, b⟩ hp
      exact h (j, !b) ((key j b w).1 hp)
  rw [IsSigmaNegative, isSigmaPositive_iff_exists_mk]
  constructor
  · rintro ⟨i, w, ⟨h1, h2, h3⟩, h⟩
    refine ⟨i, FreeGroup.invRev w, (key i false _).2 (by simpa using h1),
      fun h' => h2 (by simpa using (key i true _).1 h'), (key' i _).2 h3, ?_⟩
    rw [mk_mk_invRev, h, inv_inv]
  · rintro ⟨i, w, h1, h2, h3, h⟩
    refine ⟨i, FreeGroup.invRev w, ⟨(key i true _).2 (by simpa using h1),
      fun h' => h2 (by simpa using (key i false _).1 h'), (key' i _).2 h3⟩, ?_⟩
    rw [mk_mk_invRev, h]

/-- In Artin's action of the braid group on the free group on `x_0, x_1, …` the generator `σ j`
maps `x_j` to `x_j x_{j+1} x_j⁻¹` and `x_{j+1}` to `x_j`, and the braid of a `σ_i`-positive word
maps `x_i` to an element whose reduced word ends with `x_i⁻¹` (Larue); the trivial braid fixes
`x_i`, so the braid of a `σ_i`-positive word is not trivial. -/
theorem getLast?_toWord_artinAction_of_isSigmaPositiveWord {i : Fin (n - 1)}
    {w : List (Fin (n - 1) × Bool)} (hw : IsSigmaPositiveWord i w) :
    (∀ j : Fin (n - 1),
      artinAction n (σ j) (FreeGroup.of j.val) =
          FreeGroup.of j.val * FreeGroup.of (j.val + 1) * (FreeGroup.of j.val)⁻¹ ∧
        artinAction n (σ j) (FreeGroup.of (j.val + 1)) = FreeGroup.of j.val) ∧
      (FreeGroup.toWord
        (artinAction n (mk n (FreeGroup.mk w)) (FreeGroup.of i.val))).getLast? =
          some (i.val, false) ∧
      mk n (FreeGroup.mk w) ≠ 1 := by
  refine ⟨fun j => ?_, ?_, mk_mk_ne_one_of_pos hw.2.2 hw.1 hw.2.1⟩
  · rw [artinAction_σ, artinAut_apply, artinAut_apply]
    exact ⟨FreeGroup.artinHom_of_left, FreeGroup.artinHom_of_right j.val.succ_ne_self.symm⟩
  · rw [artinAction_mk_mk]
    refine getLast?_toWord_prod_artinLetter (i := i.val) ?_ ?_ ?_
    · intro l hl
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
      exact hw.2.2 l' hl'
    · exact List.mem_map.2 ⟨(i, true), hw.1, rfl⟩
    · intro hl
      obtain ⟨⟨j, e⟩, hl', h2⟩ := List.mem_map.1 hl
      simp only [Prod.mk.injEq] at h2
      obtain ⟨h3, rfl⟩ := h2
      obtain rfl : j = i := Fin.ext h3
      exact hw.2.1 hl'

/-- On three strands the words `σ_0² σ_1⁻¹ σ_0⁻¹` and `σ_1⁻¹ σ_0⁻¹ σ_1²` represent the same
braid. -/
theorem example_braid_eq :
    (σ 0 * σ 0 * (σ 1)⁻¹ * (σ 0)⁻¹ : BraidGroup 3) = (σ 1)⁻¹ * (σ 0)⁻¹ * σ 1 * σ 1 := by
  have h : (σ 0 * σ 1 * σ 0 : BraidGroup 3) = σ 1 * σ 0 * σ 1 := σ_braid rfl
  have h1 : (σ 0 * σ 1 * σ 0 * σ 0 : BraidGroup 3) = σ 1 * σ 1 * σ 0 * σ 1 := by
    calc (σ 0 * σ 1 * σ 0 * σ 0 : BraidGroup 3) = σ 1 * σ 0 * σ 1 * σ 0 := by rw [h]
      _ = σ 1 * (σ 0 * σ 1 * σ 0) := by group
      _ = σ 1 * (σ 1 * σ 0 * σ 1) := by rw [h]
      _ = σ 1 * σ 1 * σ 0 * σ 1 := by group
  calc (σ 0 * σ 0 * (σ 1)⁻¹ * (σ 0)⁻¹ : BraidGroup 3)
      = (σ 1)⁻¹ * (σ 0)⁻¹ * (σ 0 * σ 1 * σ 0 * σ 0) * (σ 1)⁻¹ * (σ 0)⁻¹ := by group
    _ = (σ 1)⁻¹ * (σ 0)⁻¹ * (σ 1 * σ 1 * σ 0 * σ 1) * (σ 1)⁻¹ * (σ 0)⁻¹ := by rw [h1]
    _ = (σ 1)⁻¹ * (σ 0)⁻¹ * σ 1 * σ 1 := by group

/-- On three strands the braid `σ_0² σ_1⁻¹ σ_0⁻¹` is `σ`-negative, although the word that
defines it is neither `σ_i`-positive nor the inverse of a `σ_i`-positive word. -/
theorem isSigmaNegative_example :
    (σ 0 * σ 0 * (σ 1)⁻¹ * (σ 0)⁻¹ : BraidGroup 3).IsSigmaNegative := by
  rw [example_braid_eq, isSigmaNegative_iff]
  refine ⟨0, [(1, false), (0, false), (1, true), (1, true)], by decide, by decide, by decide,
    ?_⟩
  rw [mk_mk_cons_false, mk_mk_cons_false, mk_mk_cons_true, mk_mk_singleton_true]
  group

/-- `σ`-positivity is not invariant under conjugation: on three strands `σ_0 σ_1⁻¹` is
`σ`-positive, but its conjugate by `σ_0 σ_1 σ_0` is not. -/
theorem not_isSigmaPositive_conj :
    ¬((σ 0 * σ 1 * σ 0) * (σ 0 * (σ 1)⁻¹) * (σ 0 * σ 1 * σ 0)⁻¹ :
      BraidGroup 3).IsSigmaPositive := by
  rw [BiInvariantOrder.braid_conj_eq_inv (σ_braid rfl)]
  exact not_isSigmaNegative_of_isSigmaPositive isSigmaPositive_σ_mul_σ_inv

/-- On three strands the conjugate of `σ_0² σ_1⁻²` by `σ_1 σ_0² σ_1` is the braid
`σ_1⁻¹ σ_0⁻¹ σ_1³ σ_0⁻¹ σ_1 σ_0⁻¹`. -/
theorem conj_example_braid_eq :
    ((σ 1 * σ 0 ^ 2 * σ 1)⁻¹ * (σ 0 ^ 2 * (σ 1)⁻¹ ^ 2) * (σ 1 * σ 0 ^ 2 * σ 1) : BraidGroup 3) =
      (σ 1)⁻¹ * (σ 0)⁻¹ * σ 1 ^ 3 * (σ 0)⁻¹ * σ 1 * (σ 0)⁻¹ := by
  have h : (σ 0 * σ 1 * σ 0 : BraidGroup 3) = σ 1 * σ 0 * σ 1 := σ_braid rfl
  have k : ((σ 1)⁻¹ * σ 0 * σ 1 : BraidGroup 3) = σ 0 * σ 1 * (σ 0)⁻¹ := by
    calc ((σ 1)⁻¹ * σ 0 * σ 1 : BraidGroup 3)
        = (σ 1)⁻¹ * (σ 0 * σ 1 * σ 0) * (σ 0)⁻¹ := by group
      _ = (σ 1)⁻¹ * (σ 1 * σ 0 * σ 1) * (σ 0)⁻¹ := by rw [h]
      _ = σ 0 * σ 1 * (σ 0)⁻¹ := by group
  have key : ((σ 1 * σ 0 * σ 0 * σ 1)⁻¹ * (σ 0 * σ 0 * (σ 1)⁻¹ * (σ 1)⁻¹) *
      (σ 1 * σ 0 * σ 0 * σ 1) : BraidGroup 3) =
        (σ 1)⁻¹ * (σ 0)⁻¹ * σ 1 * σ 1 * σ 1 * (σ 0)⁻¹ * σ 1 * (σ 0)⁻¹ := by
    calc ((σ 1 * σ 0 * σ 0 * σ 1)⁻¹ * (σ 0 * σ 0 * (σ 1)⁻¹ * (σ 1)⁻¹) *
          (σ 1 * σ 0 * σ 0 * σ 1) : BraidGroup 3)
        = (σ 1)⁻¹ * (σ 0)⁻¹ * (σ 0)⁻¹ * (σ 1)⁻¹ * σ 0 * σ 0 *
            (((σ 1)⁻¹ * σ 0 * σ 1) * ((σ 1)⁻¹ * σ 0 * σ 1)) := by group
      _ = (σ 1)⁻¹ * (σ 0)⁻¹ * (σ 0)⁻¹ * (σ 1)⁻¹ * σ 0 * σ 0 *
            ((σ 0 * σ 1 * (σ 0)⁻¹) * (σ 0 * σ 1 * (σ 0)⁻¹)) := by rw [k]
      _ = (σ 1)⁻¹ * (σ 0)⁻¹ * (σ 0)⁻¹ * (((σ 1)⁻¹ * σ 0 * σ 1) * ((σ 1)⁻¹ * σ 0 * σ 1) *
            ((σ 1)⁻¹ * σ 0 * σ 1)) * σ 1 * (σ 0)⁻¹ := by group
      _ = (σ 1)⁻¹ * (σ 0)⁻¹ * (σ 0)⁻¹ * ((σ 0 * σ 1 * (σ 0)⁻¹) * (σ 0 * σ 1 * (σ 0)⁻¹) *
            (σ 0 * σ 1 * (σ 0)⁻¹)) * σ 1 * (σ 0)⁻¹ := by rw [k]
      _ = (σ 1)⁻¹ * (σ 0)⁻¹ * σ 1 * σ 1 * σ 1 * (σ 0)⁻¹ * σ 1 * (σ 0)⁻¹ := by group
  simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using key

/-- The word `σ_1⁻¹ σ_0⁻¹ σ_1³ σ_0⁻¹ σ_1 σ_0⁻¹` on three strands is `σ_i`-positive for no `i`,
its formal inverse is `σ_0`-positive, and it represents the conjugate of `σ_0² σ_1⁻²` by
`σ_1 σ_0² σ_1`. -/
theorem not_isSigmaPositiveWord_conj_example (w : List (Fin (3 - 1) × Bool))
    (hw : w = [(1, false), (0, false), (1, true), (1, true), (1, true), (0, false), (1, true),
      (0, false)]) :
    (∀ i, ¬IsSigmaPositiveWord i w) ∧ IsSigmaPositiveWord 0 (FreeGroup.invRev w) ∧
      mk 3 (FreeGroup.mk w) =
        (σ 1 * σ 0 ^ 2 * σ 1)⁻¹ * (σ 0 ^ 2 * (σ 1)⁻¹ ^ 2) * (σ 1 * σ 0 ^ 2 * σ 1) := by
  subst hw
  refine ⟨by decide, by decide, ?_⟩
  rw [conj_example_braid_eq, mk_mk_cons_false, mk_mk_cons_false, mk_mk_cons_true,
    mk_mk_cons_true, mk_mk_cons_true, mk_mk_cons_false, mk_mk_cons_true, mk_mk_singleton_false]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

/-- `σ`-positivity is not invariant under conjugation: on three strands the braid `σ_0² σ_1⁻²`
is `σ`-positive, its conjugate by `σ_1 σ_0² σ_1` is the braid `σ_1⁻¹ σ_0⁻¹ σ_1³ σ_0⁻¹ σ_1 σ_0⁻¹`,
and this braid is `σ`-negative. -/
theorem isSigmaNegative_conj_example :
    (σ 0 ^ 2 * (σ 1)⁻¹ ^ 2 : BraidGroup 3).IsSigmaPositive ∧
      ((σ 1 * σ 0 ^ 2 * σ 1)⁻¹ * (σ 0 ^ 2 * (σ 1)⁻¹ ^ 2) * (σ 1 * σ 0 ^ 2 * σ 1) : BraidGroup 3) =
        (σ 1)⁻¹ * (σ 0)⁻¹ * σ 1 ^ 3 * (σ 0)⁻¹ * σ 1 * (σ 0)⁻¹ ∧
      ((σ 1)⁻¹ * (σ 0)⁻¹ * σ 1 ^ 3 * (σ 0)⁻¹ * σ 1 * (σ 0)⁻¹ : BraidGroup 3).IsSigmaNegative := by
  have h := not_isSigmaPositiveWord_conj_example _ rfl
  refine ⟨?_, conj_example_braid_eq, ?_⟩
  · refine (isSigmaPositive_iff_exists_mk _).2
      ⟨0, [(0, true), (0, true), (1, false), (1, false)], by decide, ?_⟩
    rw [mk_mk_cons_true, mk_mk_cons_true, mk_mk_cons_false, mk_mk_singleton_false]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  · rw [IsSigmaNegative, ← conj_example_braid_eq, ← h.2.2, ← mk_mk_invRev]
    exact (isSigmaPositive_iff_exists_mk _).2 ⟨0, _, h.2.1, rfl⟩

/-- The comparison property: every braid is trivial, `σ`-positive or `σ`-negative. -/
theorem eq_one_or_isSigmaPositive_or_isSigmaNegative (β : BraidGroup n) :
    β = 1 ∨ β.IsSigmaPositive ∨ β.IsSigmaNegative := by
  rcases eq_one_or_exists_pos β with h | ⟨i, w, h1, h2, h3, h⟩ | ⟨i, w, h1, h2, h3, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ((isSigmaPositive_iff_exists_mk _).2 ⟨i, w, ⟨h1, h2, h3⟩, h⟩))
  · exact Or.inr (Or.inr ((isSigmaPositive_iff_exists_mk _).2 ⟨i, w, ⟨h1, h2, h3⟩, h⟩))

/-- Every braid on three strands is a power of `σ_1`, or is represented by a `σ_0`-positive word,
or is the inverse of a braid represented by a `σ_0`-positive word. -/
theorem eq_zpow_or_exists_isSigmaPositiveWord_three (β : BraidGroup 3) :
    (∃ k : ℤ, β = σ 1 ^ k) ∨
      (∃ w, IsSigmaPositiveWord 0 w ∧ mk 3 (FreeGroup.mk w) = β) ∨
        ∃ w, IsSigmaPositiveWord 0 w ∧ mk 3 (FreeGroup.mk w) = β⁻¹ := by
  have hlast : ∀ j : Fin (3 - 1), j ≤ 1 := by decide
  have hcases : ∀ i : Fin (3 - 1), i = 0 ∨ i = 1 := by decide
  rcases eq_one_or_isSigmaPositive_or_isSigmaNegative β with h | h | h
  · exact Or.inl ⟨0, by rw [h, zpow_zero]⟩
  all_goals obtain ⟨i, w, hw, h⟩ := (isSigmaPositive_iff_exists_mk _).1 h
  · rcases hcases i with rfl | rfl
    · exact Or.inr (Or.inl ⟨w, hw, h⟩)
    · obtain ⟨k, -, rfl⟩ := eq_replicate_of_isSigmaPositiveWord_last hlast hw
      exact Or.inl ⟨k, by rw [← h, mk_mk_replicate_true, zpow_natCast]⟩
  · rcases hcases i with rfl | rfl
    · exact Or.inr (Or.inr ⟨w, hw, h⟩)
    · obtain ⟨k, -, rfl⟩ := eq_replicate_of_isSigmaPositiveWord_last hlast hw
      refine Or.inl ⟨-(k : ℤ), ?_⟩
      rw [zpow_neg, zpow_natCast, ← mk_mk_replicate_true, h, inv_inv]

/-- The positive powers of an Artin generator are `σ`-positive. -/
theorem isSigmaPositive_σ_pow (i : Fin (n - 1)) {k : ℕ} (hk : 0 < k) :
    (σ i ^ k : BraidGroup n).IsSigmaPositive := by
  refine (isSigmaPositive_iff_exists_mk _).2
    ⟨i, List.replicate k (i, true), ⟨?_, ?_, ?_⟩, mk_mk_replicate_true i k⟩
  · exact List.mem_replicate.2 ⟨hk.ne', rfl⟩
  · intro h
    simpa using (List.mem_replicate.1 h).2
  · intro p hp
    rw [(List.mem_replicate.1 hp).2]

/-- On two strands the power `σ_0 ^ k` is `σ`-positive exactly when the exponent `k` is
positive. -/
theorem isSigmaPositive_zpow_two (k : ℤ) :
    (σ 0 ^ k : BraidGroup 2).IsSigmaPositive ↔ 0 < k := by
  constructor
  · intro h
    by_contra hk
    rcases eq_or_lt_of_le (not_lt.1 hk) with rfl | hk
    · rw [zpow_zero] at h
      exact not_isSigmaPositive_one h
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨k.natAbs, by omega⟩
      refine not_isSigmaNegative_of_isSigmaPositive h ?_
      rw [IsSigmaNegative, zpow_neg, inv_inv, zpow_natCast]
      exact isSigmaPositive_σ_pow 0 (by omega)
  · intro hk
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, by omega⟩
    rw [zpow_natCast]
    exact isSigmaPositive_σ_pow 0 (by omega)

/-! ### The Dehornoy ordering -/

/-- The braids above the trivial braid are the `σ`-positive braids. -/
theorem dehornoyLT_one_left_iff (β : BraidGroup n) : DehornoyLT 1 β ↔ β.IsSigmaPositive := by
  rw [DehornoyLT, inv_one, one_mul]

/-- The braids below the trivial braid are the `σ`-negative braids. -/
theorem dehornoyLT_one_right_iff (β : BraidGroup n) : DehornoyLT β 1 ↔ β.IsSigmaNegative := by
  rw [DehornoyLT, mul_one, IsSigmaNegative]

/-- The Artin generators are above the trivial braid. -/
theorem dehornoyLT_one_σ (i : Fin (n - 1)) : DehornoyLT 1 (σ i : BraidGroup n) :=
  (dehornoyLT_one_left_iff _).2 (isSigmaPositive_σ i)

/-- On two strands the generator is above the trivial braid. -/
theorem dehornoyLT_one_σ_two : DehornoyLT 1 (σ 0 : BraidGroup 2) :=
  dehornoyLT_one_σ 0

/-- On three strands the braid `σ_0² σ_1⁻¹ σ_0⁻¹` is below the trivial braid. -/
theorem dehornoyLT_example : DehornoyLT (σ 0 * σ 0 * (σ 1)⁻¹ * (σ 0)⁻¹ : BraidGroup 3) 1 :=
  (dehornoyLT_one_right_iff _).2 isSigmaNegative_example

/-- The Dehornoy ordering is irreflexive. -/
theorem not_dehornoyLT_self (β : BraidGroup n) : ¬DehornoyLT β β := by
  rw [DehornoyLT, inv_mul_cancel]
  exact not_isSigmaPositive_one

/-- The Dehornoy ordering is transitive. -/
theorem dehornoyLT_trans {α β γ : BraidGroup n} (h1 : DehornoyLT α β) (h2 : DehornoyLT β γ) :
    DehornoyLT α γ := by
  have h := isSigmaPositive_mul h1 h2
  rwa [mul_assoc, mul_inv_cancel_left] at h

/-- The Dehornoy ordering is asymmetric. -/
theorem not_dehornoyLT_of_dehornoyLT {α β : BraidGroup n} (h : DehornoyLT α β) :
    ¬DehornoyLT β α :=
  fun h' => not_dehornoyLT_self α (dehornoyLT_trans h h')

/-- The Dehornoy ordering is invariant under multiplication on the left. -/
theorem dehornoyLT_mul_left (α : BraidGroup n) {β β' : BraidGroup n} (h : DehornoyLT β β') :
    DehornoyLT (α * β) (α * β') := by
  rw [DehornoyLT] at h ⊢
  rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Any two braids are comparable in the Dehornoy ordering. -/
theorem dehornoyLT_or_eq_or_dehornoyLT (β β' : BraidGroup n) :
    DehornoyLT β β' ∨ β = β' ∨ DehornoyLT β' β := by
  rcases eq_one_or_isSigmaPositive_or_isSigmaNegative (β⁻¹ * β') with h | h | h
  · exact Or.inr (Or.inl (inv_mul_eq_one.1 h))
  · exact Or.inl h
  · refine Or.inr (Or.inr ?_)
    rw [IsSigmaNegative, mul_inv_rev, inv_inv] at h
    exact h

/-- The Dehornoy ordering is the only left-ordering of the braid group in which the braids
`β₀ σ_i β₁` are positive, where `β₀` and `β₁` are given by words in the generators of index
larger than `i` and their inverses: a strict total order that is invariant under multiplication
on the left and puts these braids above the trivial braid is the Dehornoy ordering. -/
theorem eq_dehornoyLT_of_forall_lt {lt : BraidGroup n → BraidGroup n → Prop}
    (hlt : IsStrictTotalOrder (BraidGroup n) lt)
    (hleft : ∀ α β β' : BraidGroup n, lt β β' → lt (α * β) (α * β'))
    (hpos : ∀ (i : Fin (n - 1)) (u v : List (Fin (n - 1) × Bool)),
      (∀ p ∈ u, i < p.1) → (∀ p ∈ v, i < p.1) →
        lt 1 ((u.map fun p => cond p.2 (σ p.1) (σ p.1)⁻¹).prod * σ i *
          (v.map fun p => cond p.2 (σ p.1) (σ p.1)⁻¹).prod))
    (β β' : BraidGroup n) : lt β β' ↔ DehornoyLT β β' := by
  have key : ∀ (i : Fin (n - 1)) (bs : List (List (Fin (n - 1) × Bool))), bs ≠ [] →
      (∀ c ∈ bs, ∀ p ∈ c, i < p.1) → ∀ b : List (Fin (n - 1) × Bool), (∀ p ∈ b, i < p.1) →
        lt 1 ((b ++ (bs.map fun c => (i, true) :: c).flatten).map
          fun p => cond p.2 (σ p.1) (σ p.1)⁻¹).prod := by
    intro i bs
    induction bs with
    | nil => exact fun h => absurd rfl h
    | cons c bs ih =>
      intro _ hbs b hb
      have hc : ∀ p ∈ c, i < p.1 := hbs c List.mem_cons_self
      have h1 := hpos i b c hb hc
      rcases eq_or_ne bs [] with rfl | hne
      · simpa [mul_assoc] using h1
      · have h2 := ih hne (fun c' hc' => hbs c' (List.mem_cons_of_mem _ hc')) [] (by simp)
        have h3 := hleft ((b.map fun p => cond p.2 (σ p.1) (σ p.1)⁻¹).prod * σ i *
          (c.map fun p => cond p.2 (σ p.1) (σ p.1)⁻¹).prod) _ _ h2
        rw [mul_one] at h3
        have h4 := hlt.trans _ _ _ h1 h3
        simpa [mul_assoc] using h4
  have pos : ∀ γ : BraidGroup n, γ.IsSigmaPositive → lt 1 γ := by
    rintro γ ⟨i, w, hw, rfl⟩
    obtain ⟨b, bs, hbs, hb, hbs', rfl⟩ := (isSigmaPositiveWord_iff_blocks i w).1 hw
    exact key i bs hbs hbs' b hb
  have of_dehornoy : ∀ γ γ' : BraidGroup n, DehornoyLT γ γ' → lt γ γ' := by
    intro γ γ' h
    have h' := hleft γ _ _ (pos _ h)
    rwa [mul_one, mul_inv_cancel_left] at h'
  refine ⟨fun h => ?_, of_dehornoy β β'⟩
  rcases dehornoyLT_or_eq_or_dehornoyLT β β' with h' | rfl | h'
  · exact h'
  · exact absurd h (hlt.irrefl β)
  · exact absurd (hlt.trans _ _ _ h (of_dehornoy _ _ h')) (hlt.irrefl β)

/-- On two strands the Dehornoy ordering of the powers of the generator is the order of the
exponents. -/
theorem dehornoyLT_zpow_two (a b : ℤ) :
    DehornoyLT (σ 0 ^ a : BraidGroup 2) (σ 0 ^ b) ↔ a < b := by
  rw [DehornoyLT, ← zpow_neg, ← zpow_add, isSigmaPositive_zpow_two]
  omega

/-- The generators decrease: `σ j` is below `σ i` when `i < j`. -/
theorem dehornoyLT_σ_σ {i j : Fin (n - 1)} (hij : i < j) :
    DehornoyLT (σ j : BraidGroup n) (σ i) := by
  refine (isSigmaPositive_iff_exists_mk _).2 ⟨i, [(j, false), (i, true)], ⟨by simp, ?_, ?_⟩, ?_⟩
  · simp [Fin.ne_of_lt hij]
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact le_of_lt hij
    · rw [List.mem_singleton.1 hp]
  · rw [mk_mk_cons_false, mk_mk_singleton_true]

/-- On three strands all powers of `σ_1` are below `σ_0`: the ordering is not Archimedean. -/
theorem dehornoyLT_pow_σ (k : ℕ) : DehornoyLT ((σ 1) ^ k : BraidGroup 3) (σ 0) := by
  refine (isSigmaPositive_iff_exists_mk _).2
    ⟨0, List.replicate k (1, false) ++ [(0, true)], ⟨by simp, ?_, ?_⟩, ?_⟩
  · simp
  · intro p hp
    exact Fin.zero_le _
  · rw [mk_mk_append, mk_mk_singleton_true, mk_mk_replicate_false]

/-- On three strands the Dehornoy ordering is not invariant under multiplication on the right:
`1` is below `σ_0 σ_1⁻¹`, but after multiplication by `σ_0 σ_1 σ_0` on the right the order is
reversed. -/
theorem not_dehornoyLT_mul_right :
    DehornoyLT (1 : BraidGroup 3) (σ 0 * (σ 1)⁻¹) ∧
      ¬DehornoyLT ((1 : BraidGroup 3) * (σ 0 * σ 1 * σ 0)⁻¹)
        (σ 0 * (σ 1)⁻¹ * (σ 0 * σ 1 * σ 0)⁻¹) := by
  refine ⟨(dehornoyLT_one_left_iff _).2 isSigmaPositive_σ_mul_σ_inv, ?_⟩
  have h : ((1 : BraidGroup 3) * (σ 0 * σ 1 * σ 0)⁻¹)⁻¹ * (σ 0 * (σ 1)⁻¹ * (σ 0 * σ 1 * σ 0)⁻¹) =
      (σ 0 * σ 1 * σ 0) * (σ 0 * (σ 1)⁻¹) * (σ 0 * σ 1 * σ 0)⁻¹ := by group
  rw [DehornoyLT, h]
  exact not_isSigmaPositive_conj

/-- A left-invariant test that separates the ordering from its right-invariant mirror: on three
strands `σ_0 σ_1 σ_0` is below `σ_0 σ_1 σ_0 σ_0 σ_1⁻¹`. -/
theorem dehornoyLT_garside_mul :
    DehornoyLT (σ 0 * σ 1 * σ 0 : BraidGroup 3) (σ 0 * σ 1 * σ 0 * (σ 0 * (σ 1)⁻¹)) := by
  have h := dehornoyLT_mul_left (σ 0 * σ 1 * σ 0 : BraidGroup 3)
    ((dehornoyLT_one_left_iff _).2 isSigmaPositive_σ_mul_σ_inv)
  rwa [mul_one] at h

/-- The last generator is the least element above the trivial braid. -/
theorem dehornoyLT_σ_last {i : Fin (n - 1)} (hi : ∀ j : Fin (n - 1), j ≤ i) {β : BraidGroup n}
    (hβ : DehornoyLT 1 β) : β = σ i ∨ DehornoyLT (σ i) β := by
  rw [dehornoyLT_one_left_iff] at hβ
  obtain ⟨j, w, hw, rfl⟩ := (isSigmaPositive_iff_exists_mk _).1 hβ
  rcases eq_or_lt_of_le (hi j) with rfl | hj
  · obtain ⟨k, hk, rfl⟩ := eq_replicate_of_isSigmaPositiveWord_last hi hw
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    cases k with
    | zero => exact Or.inl (mk_mk_singleton_true j)
    | succ k =>
      refine Or.inr ?_
      rw [DehornoyLT, List.replicate_succ, mk_mk_cons_true, inv_mul_cancel_left,
        mk_mk_replicate_true]
      exact isSigmaPositive_σ_pow j (Nat.succ_pos k)
  · refine Or.inr ((isSigmaPositive_iff_exists_mk _).2
      ⟨j, (i, false) :: w, ⟨List.mem_cons_of_mem _ hw.1, ?_, ?_⟩, ?_⟩)
    · intro h
      rcases List.mem_cons.1 h with h | h
      · simp only [Prod.mk.injEq] at h
        exact absurd h.1 (ne_of_lt hj)
      · exact hw.2.1 h
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact le_of_lt hj
      · exact hw.2.2 p hp
    · rw [mk_mk_cons_false]

/-! ### Convex subgroups -/

/-- The letters of the formal inverse of a word have the indices of the letters of the word. -/
theorem forall_le_invRev {i : Fin (n - 1)} {w : List (Fin (n - 1) × Bool)}
    (hw : ∀ p ∈ w, i ≤ p.1) : ∀ p ∈ FreeGroup.invRev w, i ≤ p.1 := by
  intro p hp
  rw [FreeGroup.invRev, List.mem_reverse, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact hw q hq

/-- A `σ_j`-positive word stays `σ_j`-positive when a word in letters of index larger than `j`
is written after it or before it. -/
theorem isSigmaPositiveWord_append_of_forall_lt {j : Fin (n - 1)}
    {u v : List (Fin (n - 1) × Bool)} (hu : IsSigmaPositiveWord j u) (hv : ∀ p ∈ v, j < p.1) :
    IsSigmaPositiveWord j (u ++ v) ∧ IsSigmaPositiveWord j (v ++ u) := by
  have h1 : (j, false) ∉ v := fun h => lt_irrefl j (hv _ h)
  have h2 : ∀ p ∈ v, j ≤ p.1 := fun p hp => (hv p hp).le
  exact ⟨⟨List.mem_append_left _ hu.1, fun h => (List.mem_append.1 h).elim hu.2.1 h1,
      fun p hp => (List.mem_append.1 hp).elim (hu.2.2 p) (h2 p)⟩,
    ⟨List.mem_append_right _ hu.1, fun h => (List.mem_append.1 h).elim h1 hu.2.1,
      fun p hp => (List.mem_append.1 hp).elim (h2 p) (hu.2.2 p)⟩⟩

/-- If a braid has a `σ_j`-positive word and a word in letters of index at least `i`, then
`i ≤ j`: otherwise the first word followed by the formal inverse of the second would be a
`σ_j`-positive word of the trivial braid. -/
theorem le_of_isSigmaPositiveWord_of_forall_le {i j : Fin (n - 1)}
    {u w : List (Fin (n - 1) × Bool)} (hu : IsSigmaPositiveWord j u) (hw : ∀ p ∈ w, i ≤ p.1)
    (h : mk n (FreeGroup.mk u) = mk n (FreeGroup.mk w)) : i ≤ j := by
  by_contra hij
  have h1 := (isSigmaPositiveWord_append_of_forall_lt hu
    fun p hp => lt_of_lt_of_le (not_le.1 hij) (forall_le_invRev hw p hp)).1
  refine mk_mk_ne_one_of_pos h1.2.2 h1.1 h1.2.1 ?_
  rw [mk_mk_append, mk_mk_invRev, h, mul_inv_cancel]

/-- A braid is `σ_j`-positive for at most one index `j`. -/
theorem isSigmaPositive_index_unique {j k : Fin (n - 1)} {u v : List (Fin (n - 1) × Bool)}
    (hu : IsSigmaPositiveWord j u) (hv : IsSigmaPositiveWord k v)
    (h : mk n (FreeGroup.mk u) = mk n (FreeGroup.mk v)) : j = k :=
  le_antisymm (le_of_isSigmaPositiveWord_of_forall_le hv hu.2.2 h.symm)
    (le_of_isSigmaPositiveWord_of_forall_le hu hv.2.2 h)

/-- The braids with a word in letters of index at least `i` are the trivial braid, the braids
that are `σ_j`-positive for some `j ≥ i` and the inverses of these. -/
theorem exists_word_ge_iff (i : Fin (n - 1)) (β : BraidGroup n) :
    (∃ w : List (Fin (n - 1) × Bool), (∀ p ∈ w, i ≤ p.1) ∧ mk n (FreeGroup.mk w) = β) ↔
      β = 1 ∨ (∃ j, i ≤ j ∧ ∃ w, IsSigmaPositiveWord j w ∧ mk n (FreeGroup.mk w) = β) ∨
        ∃ j, i ≤ j ∧ ∃ w, IsSigmaPositiveWord j w ∧ mk n (FreeGroup.mk w) = β⁻¹ := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases eq_one_or_isSigmaPositive_or_isSigmaNegative (mk n (FreeGroup.mk w)) with h | h | h
    · exact Or.inl h
    · obtain ⟨j, u, hu, h⟩ := (isSigmaPositive_iff_exists_mk _).1 h
      exact Or.inr (Or.inl ⟨j, le_of_isSigmaPositiveWord_of_forall_le hu hw h, u, hu, h⟩)
    · obtain ⟨j, u, hu, h⟩ := (isSigmaPositive_iff_exists_mk _).1 h
      refine Or.inr (Or.inr ⟨j, ?_, u, hu, h⟩)
      exact le_of_isSigmaPositiveWord_of_forall_le hu (forall_le_invRev hw)
        (h.trans (mk_mk_invRev w).symm)
  · rintro (rfl | ⟨j, hij, w, hw, rfl⟩ | ⟨j, hij, w, hw, h⟩)
    · exact ⟨[], fun _ hp => absurd hp List.not_mem_nil, mk_mk_nil⟩
    · exact ⟨w, fun p hp => hij.trans (hw.2.2 p hp), rfl⟩
    · exact ⟨FreeGroup.invRev w, forall_le_invRev fun p hp => hij.trans (hw.2.2 p hp), by
        rw [mk_mk_invRev, h, inv_inv]⟩

/-- The braids with a word in letters of index at least `i` are closed under product. -/
theorem exists_word_ge_mul {i : Fin (n - 1)} {β γ : BraidGroup n}
    (hβ : ∃ w : List (Fin (n - 1) × Bool), (∀ p ∈ w, i ≤ p.1) ∧ mk n (FreeGroup.mk w) = β)
    (hγ : ∃ w : List (Fin (n - 1) × Bool), (∀ p ∈ w, i ≤ p.1) ∧ mk n (FreeGroup.mk w) = γ) :
    ∃ w : List (Fin (n - 1) × Bool), (∀ p ∈ w, i ≤ p.1) ∧ mk n (FreeGroup.mk w) = β * γ := by
  obtain ⟨u, hu, rfl⟩ := hβ
  obtain ⟨v, hv, rfl⟩ := hγ
  exact ⟨u ++ v, fun p hp => (List.mem_append.1 hp).elim (hu p) (hv p), mk_mk_append u v⟩

/-- The braids with a word in letters of index at least `i` are closed under inverse. -/
theorem exists_word_ge_inv {i : Fin (n - 1)} {β : BraidGroup n}
    (hβ : ∃ w : List (Fin (n - 1) × Bool), (∀ p ∈ w, i ≤ p.1) ∧ mk n (FreeGroup.mk w) = β) :
    ∃ w : List (Fin (n - 1) × Bool), (∀ p ∈ w, i ≤ p.1) ∧ mk n (FreeGroup.mk w) = β⁻¹ := by
  obtain ⟨u, hu, rfl⟩ := hβ
  exact ⟨FreeGroup.invRev u, forall_le_invRev hu, mk_mk_invRev u⟩

/-- The braids with a word in letters of index at least `i` are convex for the Dehornoy
ordering: a braid between two of them is one of them. -/
theorem dehornoyLT_convex {i : Fin (n - 1)} {α β γ : BraidGroup n}
    (hα : ∃ w : List (Fin (n - 1) × Bool), (∀ p ∈ w, i ≤ p.1) ∧ mk n (FreeGroup.mk w) = α)
    (hγ : ∃ w : List (Fin (n - 1) × Bool), (∀ p ∈ w, i ≤ p.1) ∧ mk n (FreeGroup.mk w) = γ)
    (h1 : DehornoyLT α β) (h2 : DehornoyLT β γ) :
    ∃ w : List (Fin (n - 1) × Bool), (∀ p ∈ w, i ≤ p.1) ∧ mk n (FreeGroup.mk w) = β := by
  obtain ⟨j, u, hu, h⟩ := (isSigmaPositive_iff_exists_mk _).1 h1
  obtain ⟨w, hw, hwe⟩ := exists_word_ge_mul (exists_word_ge_inv hα) hγ
  by_cases hij : i ≤ j
  · have h3 := exists_word_ge_mul hα ⟨u, fun p hp => hij.trans (hu.2.2 p hp), h⟩
    rwa [mul_inv_cancel_left] at h3
  · have h3 := (isSigmaPositiveWord_append_of_forall_lt hu
      fun p hp => lt_of_lt_of_le (not_le.1 hij) (forall_le_invRev hw p hp)).2
    refine absurd ((isSigmaPositive_iff_exists_mk ((β⁻¹ * γ)⁻¹)).2
      ⟨j, FreeGroup.invRev w ++ u, h3, ?_⟩) (not_isSigmaNegative_of_isSigmaPositive h2)
    rw [mk_mk_append, mk_mk_invRev, hwe, h]
    group

/-- For every index `i` the trivial braid, the braids that are `σ_j`-positive for some `j ≥ i`
and the inverses of these form a subgroup of the braid group, and this subgroup is convex for
the Dehornoy ordering. -/
theorem exists_convex_subgroup (i : Fin (n - 1)) :
    ∃ H : Subgroup (BraidGroup n),
      (∀ β : BraidGroup n, β ∈ H ↔
        β = 1 ∨ (∃ j, i ≤ j ∧ ∃ w, IsSigmaPositiveWord j w ∧ mk n (FreeGroup.mk w) = β) ∨
          ∃ j, i ≤ j ∧ ∃ w, IsSigmaPositiveWord j w ∧ mk n (FreeGroup.mk w) = β⁻¹) ∧
        ∀ α β γ : BraidGroup n, α ∈ H → γ ∈ H → DehornoyLT α β → DehornoyLT β γ → β ∈ H :=
  ⟨{ carrier := {β | ∃ w : List (Fin (n - 1) × Bool),
        (∀ p ∈ w, i ≤ p.1) ∧ mk n (FreeGroup.mk w) = β}
     mul_mem' := exists_word_ge_mul
     one_mem' := ⟨[], fun _ hp => absurd hp List.not_mem_nil, mk_mk_nil⟩
     inv_mem' := exists_word_ge_inv },
    fun β => exists_word_ge_iff i β, fun _ _ _ hα hγ => dehornoyLT_convex hα hγ⟩

/-- For the first index the convex subgroup is the whole braid group: every braid has a word in
letters of index at least `0`. -/
theorem exists_word_ge_zero (β : BraidGroup 3) :
    ∃ w : List (Fin (3 - 1) × Bool), (∀ p ∈ w, 0 ≤ p.1) ∧ mk 3 (FreeGroup.mk w) = β := by
  obtain ⟨g, rfl⟩ := mk_surjective 3 β
  obtain ⟨w, rfl⟩ := Quot.exists_rep g
  exact ⟨w, fun p _ => Fin.zero_le _, rfl⟩

/-- On three strands the generator `σ_0` has no word in letters of index at least `1`: the
convex subgroup for the index `1` is a proper subgroup. -/
theorem not_exists_word_ge_one_σ_zero :
    ¬∃ w : List (Fin (3 - 1) × Bool), (∀ p ∈ w, 1 ≤ p.1) ∧ mk 3 (FreeGroup.mk w) = σ 0 := by
  rintro ⟨w, hw, h⟩
  have h1 := le_of_isSigmaPositiveWord_of_forall_le (isSigmaPositiveWord_singleton 0) hw
    ((mk_mk_singleton_true 0).trans h.symm)
  exact absurd h1 (by decide)

/-- The product, in either order, of a braid with a `σ_j`-positive word and a braid with a word
in letters of index larger than `j` has a `σ_j`-positive word. -/
theorem exists_isSigmaPositiveWord_mul_of_lt {j k : Fin (n - 1)} (hjk : j < k)
    {β γ : BraidGroup n} (hβ : ∃ w, IsSigmaPositiveWord j w ∧ mk n (FreeGroup.mk w) = β)
    (hγ : ∃ w : List (Fin (n - 1) × Bool), (∀ p ∈ w, k ≤ p.1) ∧ mk n (FreeGroup.mk w) = γ) :
    (∃ w, IsSigmaPositiveWord j w ∧ mk n (FreeGroup.mk w) = β * γ) ∧
      ∃ w, IsSigmaPositiveWord j w ∧ mk n (FreeGroup.mk w) = γ * β := by
  obtain ⟨u, hu, rfl⟩ := hβ
  obtain ⟨v, hv, rfl⟩ := hγ
  have h := isSigmaPositiveWord_append_of_forall_lt hu fun p hp => lt_of_lt_of_le hjk (hv p hp)
  exact ⟨⟨u ++ v, h.1, mk_mk_append u v⟩, ⟨v ++ u, h.2, mk_mk_append v u⟩⟩

/-- The braids that are `σ_j`-positive for an even index `j` or `σ_j`-negative for an odd
index `j` form a positive cone: their set is closed under product, does not contain the trivial
braid, and contains every non-trivial braid or its inverse. This is the cone of the
Dubrovina–Dubrovin ordering; the indices start at `0`, so that the even indices are the odd
indices of a numbering from `1` (Clay and Rolfsen, Problem 10.23). -/
theorem exists_dubrovinaDubrovin_cone (n : ℕ) :
    ∃ P : Set (BraidGroup n),
      (∀ β, β ∈ P ↔ ∃ (j : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)),
        IsSigmaPositiveWord j w ∧ (Even j.val ∧ mk n (FreeGroup.mk w) = β ∨
          Odd j.val ∧ mk n (FreeGroup.mk w) = β⁻¹)) ∧
      (∀ β ∈ P, ∀ γ ∈ P, β * γ ∈ P) ∧ (1 : BraidGroup n) ∉ P ∧
        ∀ β : BraidGroup n, β ≠ 1 → β ∈ P ∨ β⁻¹ ∈ P := by
  refine ⟨{β | ∃ (j : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)),
    IsSigmaPositiveWord j w ∧ (Even j.val ∧ mk n (FreeGroup.mk w) = β ∨
      Odd j.val ∧ mk n (FreeGroup.mk w) = β⁻¹)}, fun β => Iff.rfl, ?_, ?_, ?_⟩
  · rintro β ⟨j, u, hu, hβ⟩ γ ⟨k, v, hv, hγ⟩
    have Sβ : ∃ w : List (Fin (n - 1) × Bool), (∀ p ∈ w, j ≤ p.1) ∧ mk n (FreeGroup.mk w) = β := by
      rcases hβ with ⟨-, h⟩ | ⟨-, h⟩
      · exact ⟨u, hu.2.2, h⟩
      · have h1 := exists_word_ge_inv ⟨u, hu.2.2, h⟩
        rwa [inv_inv] at h1
    have Sγ : ∃ w : List (Fin (n - 1) × Bool), (∀ p ∈ w, k ≤ p.1) ∧ mk n (FreeGroup.mk w) = γ := by
      rcases hγ with ⟨-, h⟩ | ⟨-, h⟩
      · exact ⟨v, hv.2.2, h⟩
      · have h1 := exists_word_ge_inv ⟨v, hv.2.2, h⟩
        rwa [inv_inv] at h1
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · rcases hβ with ⟨he, h⟩ | ⟨ho, h⟩
      · obtain ⟨w, hw, hw'⟩ := (exists_isSigmaPositiveWord_mul_of_lt hjk ⟨u, hu, h⟩ Sγ).1
        exact ⟨j, w, hw, Or.inl ⟨he, hw'⟩⟩
      · obtain ⟨w, hw, hw'⟩ :=
          (exists_isSigmaPositiveWord_mul_of_lt hjk ⟨u, hu, h⟩ (exists_word_ge_inv Sγ)).2
        exact ⟨j, w, hw, Or.inr ⟨ho, by rw [hw', mul_inv_rev]⟩⟩
    · rcases hβ with ⟨he, h⟩ | ⟨ho, h⟩ <;> rcases hγ with ⟨he', h'⟩ | ⟨ho', h'⟩
      · exact ⟨j, u ++ v, isSigmaPositiveWord_append hu hv,
          Or.inl ⟨he, by rw [mk_mk_append, h, h']⟩⟩
      · exact absurd he (Nat.not_even_iff_odd.2 ho')
      · exact absurd he' (Nat.not_even_iff_odd.2 ho)
      · exact ⟨j, v ++ u, isSigmaPositiveWord_append hv hu,
          Or.inr ⟨ho, by rw [mk_mk_append, h, h', mul_inv_rev]⟩⟩
    · rcases hγ with ⟨he, h⟩ | ⟨ho, h⟩
      · obtain ⟨w, hw, hw'⟩ := (exists_isSigmaPositiveWord_mul_of_lt hjk ⟨v, hv, h⟩ Sβ).2
        exact ⟨k, w, hw, Or.inl ⟨he, hw'⟩⟩
      · obtain ⟨w, hw, hw'⟩ :=
          (exists_isSigmaPositiveWord_mul_of_lt hjk ⟨v, hv, h⟩ (exists_word_ge_inv Sβ)).1
        exact ⟨k, w, hw, Or.inr ⟨ho, by rw [hw', mul_inv_rev]⟩⟩
  · rintro ⟨j, w, hw, ⟨-, h⟩ | ⟨-, h⟩⟩
    · exact not_isSigmaPositive_one ((isSigmaPositive_iff_exists_mk _).2 ⟨j, w, hw, h⟩)
    · exact not_isSigmaPositive_one
        ((isSigmaPositive_iff_exists_mk _).2 ⟨j, w, hw, h.trans inv_one⟩)
  · intro β hβ
    rcases eq_one_or_isSigmaPositive_or_isSigmaNegative β with h | h | h
    · exact absurd h hβ
    · obtain ⟨j, w, hw, h⟩ := (isSigmaPositive_iff_exists_mk _).1 h
      rcases Nat.even_or_odd j.val with he | ho
      · exact Or.inl ⟨j, w, hw, Or.inl ⟨he, h⟩⟩
      · exact Or.inr ⟨j, w, hw, Or.inr ⟨ho, by rw [h, inv_inv]⟩⟩
    · obtain ⟨j, w, hw, h⟩ := (isSigmaPositive_iff_exists_mk _).1 h
      rcases Nat.even_or_odd j.val with he | ho
      · exact Or.inr ⟨j, w, hw, Or.inl ⟨he, h⟩⟩
      · exact Or.inl ⟨j, w, hw, Or.inr ⟨ho, h⟩⟩

/-! ### A braid on four strands and its shortest words -/

/-- On four strands the words `σ_0 σ_1 σ_2⁻¹ σ_1 σ_0⁻¹` and `σ_1⁻¹ σ_2⁻¹ σ_0 σ_1⁻¹ σ_0 σ_2 σ_1`
represent the same braid. -/
theorem example_four_braid_eq :
    (σ 0 * σ 1 * (σ 2)⁻¹ * σ 1 * (σ 0)⁻¹ : BraidGroup 4) =
      (σ 1)⁻¹ * (σ 2)⁻¹ * σ 0 * (σ 1)⁻¹ * σ 0 * σ 2 * σ 1 := by
  have h01 : (σ 0 * σ 1 * σ 0 : BraidGroup 4) = σ 1 * σ 0 * σ 1 := σ_braid rfl
  have h12 : (σ 1 * σ 2 * σ 1 : BraidGroup 4) = σ 2 * σ 1 * σ 2 := σ_braid rfl
  have h02 : (σ 0 * σ 2 : BraidGroup 4) = σ 2 * σ 0 := σ_comm (by decide)
  have k1 : ((σ 1)⁻¹ * σ 0 * σ 1 : BraidGroup 4) = σ 0 * σ 1 * (σ 0)⁻¹ := by
    calc ((σ 1)⁻¹ * σ 0 * σ 1 : BraidGroup 4)
        = (σ 1)⁻¹ * (σ 0 * σ 1 * σ 0) * (σ 0)⁻¹ := by group
      _ = (σ 1)⁻¹ * (σ 1 * σ 0 * σ 1) * (σ 0)⁻¹ := by rw [h01]
      _ = σ 0 * σ 1 * (σ 0)⁻¹ := by group
  have k2 : ((σ 2)⁻¹ * (σ 1)⁻¹ * σ 2 : BraidGroup 4) = σ 1 * (σ 2)⁻¹ * (σ 1)⁻¹ := by
    calc ((σ 2)⁻¹ * (σ 1)⁻¹ * σ 2 : BraidGroup 4)
        = (σ 2)⁻¹ * (σ 1)⁻¹ * (σ 2 * σ 1 * σ 2) * (σ 2)⁻¹ * (σ 1)⁻¹ := by group
      _ = (σ 2)⁻¹ * (σ 1)⁻¹ * (σ 1 * σ 2 * σ 1) * (σ 2)⁻¹ * (σ 1)⁻¹ := by rw [h12]
      _ = σ 1 * (σ 2)⁻¹ * (σ 1)⁻¹ := by group
  have k3 : ((σ 2)⁻¹ * σ 0 : BraidGroup 4) = σ 0 * (σ 2)⁻¹ := by
    calc ((σ 2)⁻¹ * σ 0 : BraidGroup 4) = (σ 2)⁻¹ * (σ 0 * σ 2) * (σ 2)⁻¹ := by group
      _ = (σ 2)⁻¹ * (σ 2 * σ 0) * (σ 2)⁻¹ := by rw [h02]
      _ = σ 0 * (σ 2)⁻¹ := by group
  have k4 : ((σ 0)⁻¹ * (σ 2)⁻¹ : BraidGroup 4) = (σ 2)⁻¹ * (σ 0)⁻¹ := by
    calc ((σ 0)⁻¹ * (σ 2)⁻¹ : BraidGroup 4) = (σ 2 * σ 0)⁻¹ := by group
      _ = (σ 0 * σ 2)⁻¹ := by rw [h02]
      _ = (σ 2)⁻¹ * (σ 0)⁻¹ := by group
  symm
  calc ((σ 1)⁻¹ * (σ 2)⁻¹ * σ 0 * (σ 1)⁻¹ * σ 0 * σ 2 * σ 1 : BraidGroup 4)
      = (σ 1)⁻¹ * ((σ 2)⁻¹ * σ 0) * (σ 1)⁻¹ * (σ 0 * σ 2) * σ 1 := by group
    _ = (σ 1)⁻¹ * (σ 0 * (σ 2)⁻¹) * (σ 1)⁻¹ * (σ 2 * σ 0) * σ 1 := by rw [k3, h02]
    _ = (σ 1)⁻¹ * σ 0 * ((σ 2)⁻¹ * (σ 1)⁻¹ * σ 2) * σ 0 * σ 1 := by group
    _ = (σ 1)⁻¹ * σ 0 * (σ 1 * (σ 2)⁻¹ * (σ 1)⁻¹) * σ 0 * σ 1 := by rw [k2]
    _ = ((σ 1)⁻¹ * σ 0 * σ 1) * (σ 2)⁻¹ * ((σ 1)⁻¹ * σ 0 * σ 1) := by group
    _ = (σ 0 * σ 1 * (σ 0)⁻¹) * (σ 2)⁻¹ * (σ 0 * σ 1 * (σ 0)⁻¹) := by rw [k1]
    _ = σ 0 * σ 1 * ((σ 0)⁻¹ * (σ 2)⁻¹) * σ 0 * σ 1 * (σ 0)⁻¹ := by group
    _ = σ 0 * σ 1 * ((σ 2)⁻¹ * (σ 0)⁻¹) * σ 0 * σ 1 * (σ 0)⁻¹ := by rw [k4]
    _ = σ 0 * σ 1 * (σ 2)⁻¹ * σ 1 * (σ 0)⁻¹ := by group

/-- On four strands the word `σ_0 σ_1 σ_2⁻¹ σ_1 σ_0⁻¹` is `σ_i`-positive for no `i`, and so is
its formal inverse; the word `σ_1⁻¹ σ_2⁻¹ σ_0 σ_1⁻¹ σ_0 σ_2 σ_1` is `σ_0`-positive, and the two
words represent the same braid. -/
theorem isSigmaPositiveWord_example_four (w₁ w₂ : List (Fin (4 - 1) × Bool))
    (h₁ : w₁ = [(0, true), (1, true), (2, false), (1, true), (0, false)])
    (h₂ : w₂ = [(1, false), (2, false), (0, true), (1, false), (0, true), (2, true), (1, true)]) :
    (∀ i, ¬IsSigmaPositiveWord i w₁ ∧ ¬IsSigmaPositiveWord i (FreeGroup.invRev w₁)) ∧
      IsSigmaPositiveWord 0 w₂ ∧ mk 4 (FreeGroup.mk w₁) = mk 4 (FreeGroup.mk w₂) := by
  subst h₁ h₂
  refine ⟨by decide, by decide, ?_⟩
  rw [mk_mk_cons_true, mk_mk_cons_true, mk_mk_cons_false, mk_mk_cons_true, mk_mk_singleton_false,
    mk_mk_cons_false, mk_mk_cons_false, mk_mk_cons_true, mk_mk_cons_false, mk_mk_cons_true,
    mk_mk_cons_true, mk_mk_singleton_true]
  simpa only [mul_assoc] using example_four_braid_eq

/-- On four strands the braid `σ_0 σ_1 σ_2⁻¹ σ_1 σ_0⁻¹` is `σ`-positive and not `σ`-negative,
although the word that defines it is neither `σ_i`-positive nor the inverse of a `σ_i`-positive
word. -/
theorem isSigmaPositive_example_four :
    (σ 0 * σ 1 * (σ 2)⁻¹ * σ 1 * (σ 0)⁻¹ : BraidGroup 4).IsSigmaPositive ∧
      ¬(σ 0 * σ 1 * (σ 2)⁻¹ * σ 1 * (σ 0)⁻¹ : BraidGroup 4).IsSigmaNegative := by
  have h4 := isSigmaPositiveWord_example_four _ _ rfl rfl
  have h : (σ 0 * σ 1 * (σ 2)⁻¹ * σ 1 * (σ 0)⁻¹ : BraidGroup 4).IsSigmaPositive := by
    refine (isSigmaPositive_iff_exists_mk _).2 ⟨0, _, h4.2.1, ?_⟩
    rw [← h4.2.2, mk_mk_cons_true, mk_mk_cons_true, mk_mk_cons_false, mk_mk_cons_true,
      mk_mk_singleton_false]
    simp only [mul_assoc]
  exact ⟨h, not_isSigmaNegative_of_isSigmaPositive h⟩

/-- On four strands every word with at most five letters that represents the braid
`σ_0 σ_1 σ_2⁻¹ σ_1 σ_0⁻¹` has exactly five letters, and it is neither `σ_i`-positive nor the
formal inverse of a `σ_i`-positive word: the shortest words of this braid are not among the
words that show it to be `σ`-positive. -/
theorem length_eq_five_and_not_isSigmaPositiveWord (i : Fin (4 - 1))
    {w : List (Fin (4 - 1) × Bool)} (hw : w.length ≤ 5)
    (h : mk 4 (FreeGroup.mk w) = σ 0 * σ 1 * (σ 2)⁻¹ * σ 1 * (σ 0)⁻¹) :
    w.length = 5 ∧ ¬IsSigmaPositiveWord i w ∧ ¬IsSigmaPositiveWord i (FreeGroup.invRev w) := by
  -- the braid group acts on `Fin 4 × ZMod 3`: the generator `σ j` exchanges the positions `j`
  -- and `j + 1` and adds one to the counter of the strand that leaves position `j`
  let f : Fin (4 - 1) → Equiv.Perm (Fin 4 × ZMod 3) := fun j =>
    Equiv.prodShear (Equiv.swap (j.castSucc : Fin 4) j.succ)
      fun k => if k = j.castSucc then Equiv.addRight 1 else Equiv.refl _
  have hcomm : ∀ j k : Fin (4 - 1), j.val + 2 ≤ k.val → f j * f k = f k * f j := by
    decide +kernel
  have hbraid : ∀ j k : Fin (4 - 1), j.val + 1 = k.val →
      f j * f k * f j = f k * f j * f k := by
    decide +kernel
  have key := congrArg (lift f hcomm hbraid) h
  rw [lift_mk, FreeGroup.lift_mk] at key
  simp only [map_mul, map_inv, lift_σ] at key
  -- no word with at most four letters acts as the braid on the first and the last position
  have short : ∀ w : List (Fin (4 - 1) × Bool), w.length ≤ 4 →
      ¬((w.map fun x => cond x.2 (f x.1) (f x.1)⁻¹).prod (0, 0) =
          (f 0 * f 1 * (f 2)⁻¹ * f 1 * (f 0)⁻¹) (0, 0) ∧
        (w.map fun x => cond x.2 (f x.1) (f x.1)⁻¹).prod (3, 0) =
          (f 0 * f 1 * (f 2)⁻¹ * f 1 * (f 0)⁻¹) (3, 0)) := by
    intro w hw
    match w, hw with
    | [], _ => decide +kernel
    | [a], _ => revert a; decide +kernel
    | [a, b], _ => revert a b; decide +kernel
    | [a, b, c], _ => revert a b c; decide +kernel
    | [a, b, c, d], _ => revert a b c d; decide +kernel
    | a :: b :: c :: d :: e :: t, hw => simp at hw
  -- no `σ_0`-positive word with five letters acts as the braid on the first and the third
  have long : ∀ a b c d e : Fin (4 - 1) × Bool, IsSigmaPositiveWord 0 [a, b, c, d, e] →
      ¬(([a, b, c, d, e].map fun x => cond x.2 (f x.1) (f x.1)⁻¹).prod (0, 0) =
          (f 0 * f 1 * (f 2)⁻¹ * f 1 * (f 0)⁻¹) (0, 0) ∧
        ([a, b, c, d, e].map fun x => cond x.2 (f x.1) (f x.1)⁻¹).prod (2, 0) =
          (f 0 * f 1 * (f 2)⁻¹ * f 1 * (f 0)⁻¹) (2, 0)) := by
    decide +kernel
  have hlen : w.length = 5 := by
    by_contra hne
    exact short w (by omega) ⟨by rw [key], by rw [key]⟩
  have hpos := isSigmaPositive_example_four.1
  refine ⟨hlen, fun hi => ?_, fun hi => not_isSigmaNegative_of_isSigmaPositive hpos ?_⟩
  · -- the index is `0`, as the braid is `σ_0`-positive
    have h0 : i = 0 := by
      have h4 := isSigmaPositiveWord_example_four _ _ rfl rfl
      refine isSigmaPositive_index_unique hi h4.2.1 ?_
      rw [h, ← h4.2.2, mk_mk_cons_true, mk_mk_cons_true, mk_mk_cons_false, mk_mk_cons_true,
        mk_mk_singleton_false]
      simp only [mul_assoc]
    subst h0
    obtain ⟨a, b, c, d, e, rfl⟩ : ∃ a b c d e, w = [a, b, c, d, e] := by
      match w, hlen with
      | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
    exact long a b c d e hi ⟨by rw [key], by rw [key]⟩
  · rw [IsSigmaNegative, ← h, ← mk_mk_invRev]
    exact (isSigmaPositive_iff_exists_mk _).2 ⟨i, _, hi, rfl⟩

/-- On two strands every braid has a word that is at once shortest among its words and
`σ`-consistent: it is empty, or `σ_0`-positive, or the formal inverse of a `σ_0`-positive
word. -/
theorem exists_shortest_isSigmaPositiveWord_two (β : BraidGroup 2) :
    ∃ w : List (Fin (2 - 1) × Bool), mk 2 (FreeGroup.mk w) = β ∧
      (∀ w' : List (Fin (2 - 1) × Bool), mk 2 (FreeGroup.mk w') = β → w.length ≤ w'.length) ∧
      (w = [] ∨ (∃ i, IsSigmaPositiveWord i w) ∨
        ∃ i, IsSigmaPositiveWord i (FreeGroup.invRev w)) :=
  exists_shortest_consistent_word_two β

/-- On three strands every braid has a word that is at once shortest among its words and
`σ`-consistent: it is empty, or `σ_i`-positive for some `i`, or the formal inverse of a
`σ_i`-positive word. On four strands this fails for the braid `σ_0 σ_1 σ_2⁻¹ σ_1 σ_0⁻¹`. -/
theorem exists_shortest_isSigmaPositiveWord_three (β : BraidGroup 3) :
    ∃ w : List (Fin (3 - 1) × Bool), mk 3 (FreeGroup.mk w) = β ∧
      (∀ w' : List (Fin (3 - 1) × Bool), mk 3 (FreeGroup.mk w') = β → w.length ≤ w'.length) ∧
      (w = [] ∨ (∃ i, IsSigmaPositiveWord i w) ∨
        ∃ i, IsSigmaPositiveWord i (FreeGroup.invRev w)) :=
  exists_shortest_consistent_word_three β

/-! ### Powers of the full twist -/

/-- A positive braid, that is, a product of Artin generators, is trivial or `σ`-positive. -/
theorem eq_one_or_isSigmaPositive_of_mem_positiveSubmonoid {β : BraidGroup n}
    (hβ : β ∈ Submonoid.closure (Set.range (σ : Fin (n - 1) → BraidGroup n))) :
    β = 1 ∨ β.IsSigmaPositive := by
  induction hβ using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Or.inr (isSigmaPositive_σ i)
  | one => exact Or.inl rfl
  | mul x y _ _ hx hy =>
    rcases hx with rfl | hx
    · rwa [one_mul]
    · rcases hy with rfl | hy
      · rw [mul_one]
        exact Or.inr hx
      · exact Or.inr (isSigmaPositive_mul hx hy)

/-- The product of a braid that is trivial or `σ`-positive and a `σ`-positive braid is
`σ`-positive. -/
theorem isSigmaPositive_mul_of_eq_one_or {β γ : BraidGroup n} (hβ : β = 1 ∨ β.IsSigmaPositive)
    (hγ : γ.IsSigmaPositive) : (β * γ).IsSigmaPositive := by
  rcases hβ with rfl | hβ
  · rwa [one_mul]
  · exact isSigmaPositive_mul hβ hγ

/-- From two strands on the Garside element `Δ` is `σ`-positive. -/
theorem isSigmaPositive_garside (hn : 2 ≤ n) : (garside n).IsSigmaPositive := by
  obtain ⟨l, hl, h⟩ := exists_garside_eq_mul_σ (⟨0, by omega⟩ : Fin (n - 1))
  rw [h]
  exact isSigmaPositive_mul_of_eq_one_or
    (eq_one_or_isSigmaPositive_of_mem_positiveSubmonoid hl) (isSigmaPositive_σ _)

/-- On three strands the Garside element `Δ` is the half twist `σ_1 σ_0 σ_1`, a `σ`-positive
braid. -/
theorem isSigmaPositive_garside_three :
    garside 3 = (σ 1 * σ 0 * σ 1 : BraidGroup 3) ∧ (garside 3).IsSigmaPositive :=
  ⟨rfl, isSigmaPositive_garside (by norm_num)⟩

/-- From two strands on the full twist `Δ ^ 2` is `σ`-positive. -/
theorem isSigmaPositive_garside_sq (hn : 2 ≤ n) : (garside n ^ 2).IsSigmaPositive := by
  rw [pow_two]
  exact isSigmaPositive_mul (isSigmaPositive_garside hn) (isSigmaPositive_garside hn)

/-- The integer powers of the full twist commute with every braid. -/
theorem mul_garside_sq_zpow (β : BraidGroup n) (j : ℤ) :
    β * (garside n ^ 2) ^ j = (garside n ^ 2) ^ j * β :=
  Subgroup.mem_center_iff.1 (Subgroup.zpow_mem _ (garside_sq_mem_center n) j) β

/-- The powers of the full twist are the even powers of the Garside element. -/
theorem garside_sq_zpow (n : ℕ) (k : ℤ) : (garside n ^ 2) ^ k = garside n ^ (2 * k) := by
  rw [← zpow_natCast, ← zpow_mul, Nat.cast_ofNat]

/-- Every Artin generator is below the full twist: `σ_i < Δ ^ 2` in the Dehornoy ordering. -/
theorem dehornoyLT_σ_garside_sq (i : Fin (n - 1)) : DehornoyLT (σ i) (garside n ^ 2) := by
  have hn : 2 ≤ n := by
    have := i.isLt
    omega
  obtain ⟨r, hr, h⟩ := exists_garside_eq_σ_mul i
  rw [DehornoyLT, pow_two]
  nth_rewrite 1 [h]
  rw [mul_assoc, inv_mul_cancel_left]
  exact isSigmaPositive_mul_of_eq_one_or
    (eq_one_or_isSigmaPositive_of_mem_positiveSubmonoid hr) (isSigmaPositive_garside hn)

/-- On two strands the Garside element is the generator, and `Δ ^ 2 < σ_0 ^ 3 < Δ ^ 4` in the
Dehornoy ordering. -/
theorem dehornoyLT_garside_two :
    garside 2 = (σ 0 : BraidGroup 2) ∧ DehornoyLT (garside 2 ^ (2 : ℤ)) (σ 0 ^ (3 : ℤ)) ∧
      DehornoyLT (σ 0 ^ (3 : ℤ) : BraidGroup 2) (garside 2 ^ (4 : ℤ)) := by
  have h : garside 2 = σ 0 := rfl
  rw [h, dehornoyLT_zpow_two, dehornoyLT_zpow_two]
  exact ⟨rfl, by decide, by decide⟩

/-- From two strands on every braid `β` is bounded by powers of the full twist: for some `m`
the braids `Δ ^ (2 * m) * β` and `β⁻¹ * Δ ^ (2 * m)` are `σ`-positive. -/
theorem exists_isSigmaPositive_garside_sq_pow_mul (hn : 2 ≤ n) (β : BraidGroup n) :
    ∃ m : ℕ, ((garside n ^ 2) ^ m * β).IsSigmaPositive ∧
      (β⁻¹ * (garside n ^ 2) ^ m).IsSigmaPositive := by
  have hz := isSigmaPositive_garside_sq hn
  have hc : ∀ (m : ℕ) (γ : BraidGroup n), γ * (garside n ^ 2) ^ m = (garside n ^ 2) ^ m * γ := by
    intro m γ
    rw [← zpow_natCast]
    exact mul_garside_sq_zpow γ m
  have hβ : β ∈ Subgroup.closure (Set.range (σ : Fin (n - 1) → BraidGroup n)) := by
    rw [closure_range_σ]
    exact Subgroup.mem_top β
  induction hβ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨1, ?_, ?_⟩
    · rw [pow_one]
      exact isSigmaPositive_mul hz (isSigmaPositive_σ i)
    · rw [pow_one]
      exact dehornoyLT_σ_garside_sq i
  | one =>
    refine ⟨1, ?_, ?_⟩
    · rwa [pow_one, mul_one]
    · rwa [pow_one, inv_one, one_mul]
  | mul x y _ _ hx hy =>
    obtain ⟨a, hx1, hx2⟩ := hx
    obtain ⟨b, hy1, hy2⟩ := hy
    refine ⟨a + b, ?_, ?_⟩
    · have h := isSigmaPositive_mul hx1 hy1
      rwa [mul_assoc, ← mul_assoc x, hc b x, mul_assoc, ← mul_assoc, ← pow_add] at h
    · have h := isSigmaPositive_mul hy2 hx2
      rwa [mul_assoc, ← mul_assoc _ x⁻¹, ← hc b x⁻¹, mul_assoc, ← mul_assoc, ← mul_inv_rev,
        ← pow_add, add_comm] at h
  | inv x _ hx =>
    obtain ⟨a, hx1, hx2⟩ := hx
    refine ⟨a, ?_, ?_⟩
    · rwa [← hc a x⁻¹]
    · rwa [inv_inv, hc a x]

/-- From two strands on every braid lies between two consecutive powers of the full twist: for
every braid `β` there is an integer `k` with `Δ ^ (2 * k) ≤ β < Δ ^ (2 * k + 2)` in the Dehornoy
ordering. -/
theorem exists_garside_zpow_le_and_lt (hn : 2 ≤ n) (β : BraidGroup n) :
    ∃ k : ℤ, (garside n ^ (2 * k) = β ∨ DehornoyLT (garside n ^ (2 * k)) β) ∧
      DehornoyLT β (garside n ^ (2 * k + 2)) := by
  obtain ⟨m, h1, h2⟩ := exists_isSigmaPositive_garside_sq_pow_mul hn β
  have key : ∀ (j : ℕ) (a : ℤ), ¬DehornoyLT β ((garside n ^ 2) ^ a) →
      DehornoyLT β ((garside n ^ 2) ^ (a + j)) →
        ∃ k : ℤ, ¬DehornoyLT β ((garside n ^ 2) ^ k) ∧
          DehornoyLT β ((garside n ^ 2) ^ (k + 1)) := by
    intro j
    induction j with
    | zero =>
      intro a h h'
      rw [Nat.cast_zero, add_zero] at h'
      exact absurd h' h
    | succ j ih =>
      intro a h h'
      by_cases hj : DehornoyLT β ((garside n ^ 2) ^ (a + j))
      · exact ih a h hj
      · exact ⟨a + j, hj, by rwa [Nat.cast_succ, ← add_assoc] at h'⟩
  have hlow : ¬DehornoyLT β ((garside n ^ 2) ^ (-(m : ℤ))) := by
    refine not_dehornoyLT_of_dehornoyLT ?_
    rw [DehornoyLT, zpow_neg, inv_inv, zpow_natCast]
    exact h1
  have hhigh : DehornoyLT β ((garside n ^ 2) ^ (-(m : ℤ) + (2 * m : ℕ))) := by
    have e : -(m : ℤ) + ((2 * m : ℕ) : ℤ) = m := by omega
    rw [e, zpow_natCast]
    exact h2
  obtain ⟨k, hk1, hk2⟩ := key (2 * m) (-(m : ℤ)) hlow hhigh
  rw [garside_sq_zpow] at hk1 hk2
  refine ⟨k, ?_, ?_⟩
  · rcases dehornoyLT_or_eq_or_dehornoyLT (garside n ^ (2 * k)) β with h | h | h
    · exact Or.inr h
    · exact Or.inl h
    · exact absurd h hk1
  · rwa [mul_add, mul_one] at hk2

/-- Conjugation moves a braid by less than one central step in each direction: if `A`, `B`
and `z` commute with every braid, `A ≤ α < A * z` and `B ≤ β < B * z` in the Dehornoy ordering,
then `B * z⁻¹ < α * β * α⁻¹ < B * z * z`. -/
theorem dehornoyLT_conj_of_central {A B z α β : BraidGroup n} (hA : ∀ γ, γ * A = A * γ)
    (hB : ∀ γ, γ * B = B * γ) (hz : ∀ γ, γ * z = z * γ)
    (hα1 : A = α ∨ DehornoyLT A α) (hα2 : DehornoyLT α (A * z))
    (hβ1 : B = β ∨ DehornoyLT B β) (hβ2 : DehornoyLT β (B * z)) :
    DehornoyLT (B * z⁻¹) (α * β * α⁻¹) ∧ DehornoyLT (α * β * α⁻¹) (B * z * z) := by
  obtain ⟨α₀, rfl⟩ : ∃ α₀, α = A * α₀ := ⟨A⁻¹ * α, (mul_inv_cancel_left A α).symm⟩
  obtain ⟨β₀, rfl⟩ : ∃ β₀, β = B * β₀ := ⟨B⁻¹ * β, (mul_inv_cancel_left B β).symm⟩
  have a1 : α₀ = 1 ∨ α₀.IsSigmaPositive := by
    rcases hα1 with h | h
    · exact Or.inl (mul_eq_left.1 h.symm)
    · rw [DehornoyLT, inv_mul_cancel_left] at h
      exact Or.inr h
  have a2 : (α₀⁻¹ * z).IsSigmaPositive := by
    rwa [DehornoyLT, mul_inv_rev, mul_assoc, inv_mul_cancel_left] at hα2
  have b1 : β₀ = 1 ∨ β₀.IsSigmaPositive := by
    rcases hβ1 with h | h
    · exact Or.inl (mul_eq_left.1 h.symm)
    · rw [DehornoyLT, inv_mul_cancel_left] at h
      exact Or.inr h
  have b2 : (β₀⁻¹ * z).IsSigmaPositive := by
    rwa [DehornoyLT, mul_inv_rev, mul_assoc, inv_mul_cancel_left] at hβ2
  have e : A * α₀ * (B * β₀) * (A * α₀)⁻¹ = B * (α₀ * β₀ * α₀⁻¹) := by
    calc A * α₀ * (B * β₀) * (A * α₀)⁻¹ = A * (α₀ * B * β₀ * α₀⁻¹) * A⁻¹ := by
          simp only [mul_inv_rev, mul_assoc]
      _ = α₀ * B * β₀ * α₀⁻¹ := by rw [← hA, mul_inv_cancel_right]
      _ = B * (α₀ * β₀ * α₀⁻¹) := by simp only [hB α₀, mul_assoc]
  rw [e]
  constructor
  · refine dehornoyLT_mul_left B ?_
    rw [DehornoyLT, inv_inv, ← hz, mul_assoc, mul_assoc]
    exact isSigmaPositive_mul_of_eq_one_or a1 (isSigmaPositive_mul_of_eq_one_or b1 a2)
  · rw [mul_assoc B]
    refine dehornoyLT_mul_left B ?_
    have h := isSigmaPositive_mul_of_eq_one_or a1 (isSigmaPositive_mul b2 a2)
    rw [mul_assoc β₀⁻¹ z, ← mul_assoc z α₀⁻¹ z, ← hz α₀⁻¹] at h
    rw [DehornoyLT, mul_inv_rev, mul_inv_rev, inv_inv]
    simp only [mul_assoc] at h ⊢
    exact h

/-- From two strands on conjugation moves a braid by at most one full twist in each direction:
if `Δ ^ (2 * k) ≤ β < Δ ^ (2 * k + 2)` in the Dehornoy ordering, then
`Δ ^ (2 * k - 2) ≤ α * β * α⁻¹ < Δ ^ (2 * k + 4)` for every braid `α`
(Clay and Rolfsen, Problem 7.38). -/
theorem garside_zpow_le_conj_and_lt (hn : 2 ≤ n) (α : BraidGroup n) {β : BraidGroup n} {k : ℤ}
    (h1 : garside n ^ (2 * k) = β ∨ DehornoyLT (garside n ^ (2 * k)) β)
    (h2 : DehornoyLT β (garside n ^ (2 * k + 2))) :
    (garside n ^ (2 * k - 2) = α * β * α⁻¹ ∨
        DehornoyLT (garside n ^ (2 * k - 2)) (α * β * α⁻¹)) ∧
      DehornoyLT (α * β * α⁻¹) (garside n ^ (2 * k + 4)) := by
  obtain ⟨l, hα1, hα2⟩ := exists_garside_zpow_le_and_lt hn α
  have e : ∀ j : ℤ, garside n ^ (2 * j + 2) = (garside n ^ 2) ^ j * garside n ^ 2 := by
    intro j
    rw [← zpow_add_one, garside_sq_zpow, mul_add, mul_one]
  rw [← garside_sq_zpow] at h1 hα1
  rw [e] at h2 hα2
  have hz : ∀ γ : BraidGroup n, γ * garside n ^ 2 = garside n ^ 2 * γ := fun γ => by
    have h := mul_garside_sq_zpow γ 1
    rwa [zpow_one] at h
  have h := dehornoyLT_conj_of_central (mul_garside_sq_zpow · l) (mul_garside_sq_zpow · k) hz
    hα1 hα2 h1 h2
  have e1 : garside n ^ (2 * k - 2) = (garside n ^ 2) ^ k * (garside n ^ 2)⁻¹ := by
    rw [← zpow_sub_one, garside_sq_zpow, mul_sub, mul_one]
  have e2 : garside n ^ (2 * k + 4) = (garside n ^ 2) ^ k * garside n ^ 2 * garside n ^ 2 := by
    rw [← zpow_add_one, ← zpow_add_one, garside_sq_zpow]
    congr 1
    omega
  rw [e1, e2]
  exact ⟨Or.inr h.1, h.2⟩

/-! ### The negative cone -/

/-- A product of `σ`-negative braids is `σ`-negative: the `σ`-negative braids form a
semigroup. -/
theorem isSigmaNegative_mul {β γ : BraidGroup n} (hβ : β.IsSigmaNegative)
    (hγ : γ.IsSigmaNegative) : (β * γ).IsSigmaNegative := by
  rw [IsSigmaNegative, mul_inv_rev]
  exact isSigmaPositive_mul hγ hβ

/-- On two strands the power `σ_0 ^ k` is `σ`-negative exactly when the exponent `k` is
negative. -/
theorem isSigmaNegative_zpow_two (k : ℤ) :
    (σ 0 ^ k : BraidGroup 2).IsSigmaNegative ↔ k < 0 := by
  rw [IsSigmaNegative, ← zpow_neg, isSigmaPositive_zpow_two]
  omega

/-- From two strands on the inverse `Δ⁻¹` of the Garside element is `σ`-negative, and `Δ` itself
is not. -/
theorem isSigmaNegative_garside_inv (hn : 2 ≤ n) :
    (garside n)⁻¹.IsSigmaNegative ∧ ¬(garside n).IsSigmaNegative := by
  refine ⟨?_, not_isSigmaNegative_of_isSigmaPositive (isSigmaPositive_garside hn)⟩
  rw [IsSigmaNegative, inv_inv]
  exact isSigmaPositive_garside hn

/-- `σ`-negativity is not invariant under conjugation: on three strands `σ_1 σ_0⁻¹` is
`σ`-negative, but its conjugate by the half twist `σ_0 σ_1 σ_0` is not. -/
theorem not_isSigmaNegative_conj :
    (σ 1 * (σ 0)⁻¹ : BraidGroup 3).IsSigmaNegative ∧
      ¬((σ 0 * σ 1 * σ 0) * (σ 1 * (σ 0)⁻¹) * (σ 0 * σ 1 * σ 0)⁻¹ :
        BraidGroup 3).IsSigmaNegative := by
  have hinv : ((σ 1 * (σ 0)⁻¹ : BraidGroup 3))⁻¹ = σ 0 * (σ 1)⁻¹ := by group
  have hconj : ((σ 0 * σ 1 * σ 0) * (σ 1 * (σ 0)⁻¹) * (σ 0 * σ 1 * σ 0)⁻¹ : BraidGroup 3) =
      σ 0 * (σ 1)⁻¹ := by
    have h := BiInvariantOrder.braid_conj_eq_inv (σ_braid (n := 3) (i := 0) (j := 1) rfl)
    have h' := congrArg (fun x : BraidGroup 3 => x⁻¹) h
    simp only [inv_inv] at h'
    rw [← h']
    group
  refine ⟨?_, ?_⟩
  · rw [IsSigmaNegative, hinv]
    exact isSigmaPositive_σ_mul_σ_inv
  · rw [hconj]
    exact not_isSigmaNegative_of_isSigmaPositive isSigmaPositive_σ_mul_σ_inv

end DehornoySanity

end Braid
