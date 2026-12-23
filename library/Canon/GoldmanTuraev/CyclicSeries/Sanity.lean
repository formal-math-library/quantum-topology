/-
Tests for series of cyclic words.
-/
import Canon.GoldmanTuraev.CyclicSeries
import Canon.Lemmas.GoldmanTuraev.CyclicWords

/-!
# Tests for series of cyclic words

* The class of a word is its cyclic word: `|x y| = |y x|`, it differs from `|x x|`, and `|x x|`
  has coefficient `1`, not `2`.
* `|a b| = |b a|` for all series, every family of coefficients on cyclic words is a class, and
  the class vanishes exactly when the sums over rotations of every word do, so `|A|` is the
  quotient of `A` by the commutators.
* Constants survive, unlike in `KV.tr`, with which the classes agree on nonempty words.
-/

noncomputable section

namespace KV.CyclicSeriesSanity

open Finset

variable {K : Type*} [Field K]

/-- The coefficient of a series of cyclic words does not see rotations of a word. -/
theorem apply_rotate (s : CyclicSeries K (Fin 2)) : s ↑([0, 1] : List (Fin 2)) = s ↑([1, 0] : List (Fin 2)) :=
  congrArg s (Cycle.coe_eq_coe.2 ⟨1, rfl⟩)

/-- The cyclic words `x y` and `x x` are different, so some series separates them. -/
theorem exists_separating :
    ∃ s : CyclicSeries K (Fin 2), s ↑([0, 1] : List (Fin 2)) ≠ s ↑([0, 0] : List (Fin 2)) :=
  ⟨Pi.single ↑([0, 1] : List (Fin 2)) 1, by
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide)]
    exact one_ne_zero⟩

/-- `|x x y y|` differs from `|x y x y|`: the classes remember the cyclic order of the letters, so
`|A|` is not the abelianisation of `A`. -/
theorem cyclicClass_xxyy_ne_xyxy :
    Ass.cyclicClass (Ass.gen 0 * Ass.gen 0 * Ass.gen 1 * Ass.gen 1 : Ass K (Fin 2)) ≠
      Ass.cyclicClass (Ass.gen 0 * Ass.gen 1 * Ass.gen 0 * Ass.gen 1 : Ass K (Fin 2)) := by
  intro h
  have h1 := Ass.cyclicClass_prod_gen (K := K) ([0, 0, 1, 1] : List (Fin 2))
    ↑([0, 0, 1, 1] : List (Fin 2))
  have h2 := Ass.cyclicClass_prod_gen (K := K) ([0, 1, 0, 1] : List (Fin 2))
    ↑([0, 0, 1, 1] : List (Fin 2))
  rw [if_pos rfl] at h1
  rw [if_neg (by decide)] at h2
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    ← mul_assoc] at h1 h2
  rw [h, h2] at h1
  exact zero_ne_one h1

/-- The class of a word has coefficient `1` on its cyclic word and `0` on all others. -/
theorem cyclicClass_word {n : ℕ} (w : List (Fin n)) (c : Cycle (Fin n)) :
    Ass.cyclicClass (w.map (Ass.gen (K := K))).prod c =
      if (↑w : Cycle (Fin n)) = c then 1 else 0 :=
  Ass.cyclicClass_prod_gen w c

/-- `|x x|` has coefficient `1` on the cyclic word `x x`: a word is counted once. -/
theorem cyclicClass_xx :
    Ass.cyclicClass (Ass.gen 0 * Ass.gen 0 : Ass K (Fin 2)) ↑([0, 0] : List (Fin 2)) = 1 := by
  simpa using Ass.cyclicClass_prod_gen (K := K) ([0, 0] : List (Fin 2)) ↑([0, 0] : List (Fin 2))

/-- `|y x|` has coefficient `1` on the cyclic word `x y`. -/
theorem cyclicClass_yx :
    Ass.cyclicClass (Ass.gen 1 * Ass.gen 0 : Ass K (Fin 2)) ↑([0, 1] : List (Fin 2)) = 1 := by
  have h : (↑([1, 0] : List (Fin 2)) : Cycle (Fin 2)) = ↑([0, 1] : List (Fin 2)) :=
    Cycle.coe_eq_coe.2 ⟨1, rfl⟩
  have h' := Ass.cyclicClass_prod_gen (K := K) ([1, 0] : List (Fin 2)) ↑([0, 1] : List (Fin 2))
  rw [if_pos h] at h'
  simpa using h'

/-- `|a b| = |b a|`. -/
theorem cyclicClass_mul_comm {n : ℕ} (a b : Ass K (Fin n)) :
    Ass.cyclicClass (a * b) = Ass.cyclicClass (b * a) :=
  Ass.cyclicClass_mul_comm a b

/-- The class of `1` is not zero: the constants survive. -/
theorem cyclicClass_one :
    Ass.cyclicClass (1 : Ass K (Fin 2)) ↑([] : List (Fin 2)) = 1 := by
  simpa using Ass.cyclicClass_prod_gen (K := K) ([] : List (Fin 2)) ↑([] : List (Fin 2))

/-- Without letters the only cyclic word is the empty one, so the series still form a line: the
constants are series of cyclic words. -/
theorem nontrivial_no_letters : Nontrivial (CyclicSeries K (Fin 0)) :=
  haveI : Nonempty (Cycle (Fin 0)) := ⟨↑([] : List (Fin 0))⟩
  Pi.nontrivial

/-- In `KV.tr` the class of `1` is zero. -/
theorem tr_mk_one : tr.mk (1 : Ass K (Fin 2)) = 0 :=
  tr.mk_one

/-- With finitely many letters every series of cyclic words is a class. -/
theorem cyclicClass_surjective (n : ℕ) :
    Function.Surjective (Ass.cyclicClass : Ass K (Fin n) → CyclicSeries K (Fin n)) := by
  intro s
  obtain ⟨f, hf⟩ := Ass.exists_coeff_eq (X := Fin n)
    fun w => if cycleWord (↑w : Cycle (Fin n)) = w then s ↑w else 0
  refine ⟨f, funext fun c => ?_⟩
  rw [Ass.cyclicClass_apply, sum_eq_single (cycleWord c)]
  · rw [hf, coe_cycleWord, if_pos rfl]
  · intro w hw hne
    rw [hf, if_neg]
    rw [Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw)]
    exact Ne.symm hne
  · exact fun h => absurd
      (Multiset.mem_toFinset.2 (Cycle.mem_lists_iff_coe_eq.2 (coe_cycleWord c))) h

/-- The number of different words in a cyclic word times the sum over the rotations is the
length times the coefficient of the class. -/
theorem card_mul_sum_rotate {n : ℕ} (a : Ass K (Fin n)) (w : List (Fin n)) :
    ((↑w : Cycle (Fin n)).lists.toFinset.card : K) *
        ∑ i ∈ range w.length, Ass.coeff (w.rotate i) a =
      (w.length : K) * Ass.cyclicClass a ↑w := by
  have key : ∀ u ∈ (↑w : Cycle (Fin n)).lists.toFinset,
      ∑ i ∈ range w.length, Ass.coeff (u.rotate i) a =
        ∑ i ∈ range w.length, Ass.coeff (w.rotate i) a := by
    intro u hu
    obtain ⟨j, rfl⟩ := (Cycle.coe_eq_coe.1
      (Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hu))).symm
    simpa only [List.rotate_rotate, add_comm j] using Finset.sum_range_add_of_periodic
      (fun i => Ass.coeff (w.rotate i) a) w.length j
      fun i => by simp only [List.rotate_add_length_right]
  rw [← nsmul_eq_mul, ← sum_const, ← sum_congr rfl key, sum_comm, Ass.cyclicClass_apply,
    ← nsmul_eq_mul]
  conv_rhs => rw [← card_range w.length, ← sum_const]
  refine sum_congr rfl fun i hi => ?_
  refine sum_nbij' (fun u => u.rotate i) (fun u => u.rotate (w.length - i)) ?_ ?_ ?_ ?_
    fun _ _ => rfl
  iterate 2
    intro u hu
    simp only [Multiset.mem_toFinset, Cycle.mem_lists_iff_coe_eq] at hu ⊢
    exact (coe_rotate _ _).trans hu
  iterate 2
    intro u hu
    simp only [Multiset.mem_toFinset, Cycle.mem_lists_iff_coe_eq] at hu
    have hl : u.length = w.length := (Cycle.coe_eq_coe.1 hu).perm.length_eq
    rw [List.rotate_rotate]
    first
      | rw [Nat.add_sub_cancel' (mem_range.1 hi).le, ← hl, List.rotate_length]
      | rw [Nat.sub_add_cancel (mem_range.1 hi).le, ← hl, List.rotate_length]

/-- On nonempty words the classes are those of `KV.tr`. -/
theorem tr_mk_eq_zero_iff [CharZero K] {n : ℕ} (a : Ass K (Fin n)) :
    tr.mk a = 0 ↔ ∀ c : Cycle (Fin n), c.length ≠ 0 → Ass.cyclicClass a c = 0 := by
  rw [tr.mk_eq_zero_iff_sum_coeff_rotate]
  constructor
  · intro h c hc
    induction c using Quotient.inductionOn with
    | h w =>
      have hw : w ≠ [] := fun e => hc (by simp [e])
      have h' := card_mul_sum_rotate a w
      rw [h w hw, mul_zero, eq_comm, mul_eq_zero] at h'
      exact h'.resolve_left (Nat.cast_ne_zero.2 (by simpa using hw))
  · intro h w hw
    have h' := card_mul_sum_rotate a w
    rw [h ↑w (by simpa using hw), mul_zero, mul_eq_zero] at h'
    refine h'.resolve_left (Nat.cast_ne_zero.2 ?_)
    exact card_ne_zero.2 ⟨w, Multiset.mem_toFinset.2 (Cycle.mem_lists_iff_coe_eq.2 rfl)⟩

/-- The class vanishes exactly when, for every word, the sum over its rotations vanishes, the
empty word being its own only rotation: the kernel is the closed span of the commutators. -/
theorem cyclicClass_eq_zero_iff [CharZero K] {n : ℕ} (a : Ass K (Fin n)) :
    Ass.cyclicClass a = 0 ↔
      Ass.coeff [] a = 0 ∧
        ∀ w : List (Fin n), w ≠ [] → ∑ i ∈ range w.length, Ass.coeff (w.rotate i) a = 0 := by
  rw [← tr.mk_eq_zero_iff_sum_coeff_rotate, tr_mk_eq_zero_iff, funext_iff]
  have hnil : Ass.cyclicClass a ↑([] : List (Fin n)) = Ass.coeff [] a := by
    rw [Ass.cyclicClass_apply, sum_eq_single []]
    · intro u hu hne
      exact absurd (List.length_eq_zero_iff.1 (Cycle.coe_eq_coe.1
        (Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hu))).perm.length_eq) hne
    · exact fun h => absurd
        (Multiset.mem_toFinset.2 (Cycle.mem_lists_iff_coe_eq.2 rfl)) h
  constructor
  · exact fun h => ⟨hnil ▸ h _, fun c _ => h c⟩
  · rintro ⟨h0, h⟩ c
    by_cases hc : c.length = 0
    · induction c using Quotient.inductionOn with
      | h w =>
        obtain rfl : w = [] := List.length_eq_zero_iff.1 (by simpa using hc)
        exact hnil.trans h0
    · exact h c hc

/-- The cyclic words of length `d` are all cyclic words of that length. -/
theorem mem_cyclicWords_iff {n d : ℕ} (c : Cycle (Fin n)) :
    c ∈ cyclicWords n d ↔ c.length = d :=
  mem_cyclicWords

/-- The chosen word of a cyclic word is one of its words. -/
theorem coe_cycleWord_eq {n : ℕ} (c : Cycle (Fin n)) : (↑(cycleWord c) : Cycle (Fin n)) = c :=
  coe_cycleWord c

end KV.CyclicSeriesSanity

end
