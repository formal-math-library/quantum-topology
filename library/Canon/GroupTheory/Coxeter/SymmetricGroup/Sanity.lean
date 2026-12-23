import Canon.GroupTheory.Coxeter.SymmetricGroup
import Mathlib.Algebra.Group.Action.End
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Coxeter.Matrix

namespace Equiv.Perm

private theorem coxeterLength_le_of_prod {n : ℕ} {w : Perm (Fin (n + 1))} (l : List (Fin n))
    (h : (l.map (coxeterGen n)).prod = w) : coxeterLength n w ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, h⟩

private theorem exists_word_length_eq {n : ℕ} {w : Perm (Fin (n + 1))}
    (hex : ∃ l : List (Fin n), (l.map (coxeterGen n)).prod = w) :
    ∃ l : List (Fin n), l.length = coxeterLength n w ∧ (l.map (coxeterGen n)).prod = w := by
  obtain ⟨l, hl⟩ := hex
  exact Nat.sInf_mem (s := {m | ∃ l : List (Fin n), l.length = m ∧ (l.map (coxeterGen n)).prod = w})
    ⟨l.length, l, rfl, hl⟩

private theorem le_coxeterLength_of {n m : ℕ} {w : Perm (Fin (n + 1))}
    (hex : ∃ l : List (Fin n), (l.map (coxeterGen n)).prod = w)
    (h : ∀ l : List (Fin n), (l.map (coxeterGen n)).prod = w → m ≤ l.length) :
    m ≤ coxeterLength n w := by
  obtain ⟨l, hl, hw⟩ := exists_word_length_eq hex
  rw [← hl]
  exact h l hw

/-- Every element of `S₃` is the product of one of six words of length at most three. -/
private theorem exists_short_word (v : Perm (Fin 3)) :
    ∃ l ∈ ([[], [0], [1], [0, 1], [1, 0], [0, 1, 0]] : List (List (Fin 2))),
      (l.map (coxeterGen 2)).prod = v := by
  have hcard : (([[], [0], [1], [0, 1], [1, 0], [0, 1, 0]] : List (List (Fin 2))).map
      fun l => (l.map (coxeterGen 2)).prod).toFinset.card = Fintype.card (Perm (Fin 3)) := by
    rw [Fintype.card_perm, Fintype.card_fin]; decide
  have hv := Finset.eq_univ_of_card _ hcard ▸ Finset.mem_univ v
  obtain ⟨l, hl, hlv⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  exact ⟨l, hl, hlv⟩

private theorem exists_word_three (v : Perm (Fin 3)) :
    ∃ l : List (Fin 2), (l.map (coxeterGen 2)).prod = v :=
  let ⟨l, _, hl⟩ := exists_short_word v
  ⟨l, hl⟩

private theorem two_le_coxeterLength {w : Perm (Fin 3)} (h0 : (1 : Perm (Fin 3)) ≠ w)
    (h1 : ∀ a, coxeterGen 2 a ≠ w) : 2 ≤ coxeterLength 2 w := by
  refine le_coxeterLength_of (exists_word_three w) fun l hl => ?_
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · exact (h0 (by simpa using hl)).elim
  · exact (h1 a (by simpa using hl)).elim
  · simp only [List.length_cons]; omega

private theorem three_le_coxeterLength {w : Perm (Fin 3)} (h0 : (1 : Perm (Fin 3)) ≠ w)
    (h1 : ∀ a, coxeterGen 2 a ≠ w) (h2 : ∀ a b, coxeterGen 2 a * coxeterGen 2 b ≠ w) :
    3 ≤ coxeterLength 2 w := by
  refine le_coxeterLength_of (exists_word_three w) fun l hl => ?_
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · exact (h0 (by simpa using hl)).elim
  · exact (h1 a (by simpa using hl)).elim
  · exact (h2 a b (by simpa using hl)).elim
  · simp only [List.length_cons]; omega

private theorem eq_one_of_coxeterLength_eq_zero {w : Perm (Fin 3)} (h : coxeterLength 2 w = 0) :
    w = 1 := by
  obtain ⟨l, hl, hw⟩ := exists_word_length_eq (exists_word_three w)
  have hnil := List.eq_nil_of_length_eq_zero (hl.trans h)
  subst hnil
  simpa using hw.symm

private theorem youngSubgroup_zero_fix {u : Perm (Fin 3)} (hu : u ∈ youngSubgroup 2 {0}) :
    u 2 = 2 := by
  have hle : youngSubgroup 2 {0} ≤ MulAction.stabilizer (Perm (Fin 3)) (2 : Fin 3) := by
    rw [youngSubgroup, Set.image_singleton, Subgroup.closure_le, Set.singleton_subset_iff,
      SetLike.mem_coe, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
    decide
  simpa [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def] using hle hu

private theorem coxeterGen_zero_mem_youngSubgroup : coxeterGen 2 0 ∈ youngSubgroup 2 {0} :=
  Subgroup.subset_closure (Set.mem_image_of_mem _ (Set.mem_singleton _))

/-- The identity has length `0`. -/
theorem coxeterLength_one (n : ℕ) : coxeterLength n 1 = 0 :=
  Nat.le_zero.mp (coxeterLength_le_of_prod [] (by simp))

/-- Every elementary transposition `sᵢ` has length `1`. -/
theorem coxeterLength_coxeterGen {n : ℕ} (i : Fin n) : coxeterLength n (coxeterGen n i) = 1 := by
  refine le_antisymm (coxeterLength_le_of_prod [i] (by simp))
    (le_coxeterLength_of ⟨[i], by simp⟩ ?_)
  rintro (_ | ⟨a, l⟩) hl
  · have hne : coxeterGen n i ≠ 1 := by
      rw [coxeterGen, Ne, swap_eq_one_iff]; exact Fin.castSucc_lt_succ.ne
    exact (hne (by simpa using hl.symm)).elim
  · simp

/-- The transposition `(0 2)` of `S₃`, a reflection but not a simple one, has length `3`. -/
theorem coxeterLength_swap_zero_two : coxeterLength 2 (swap 0 2) = 3 := by
  have hw : ([0, 1, 0].map (coxeterGen 2)).prod = swap 0 2 := by decide
  exact le_antisymm (coxeterLength_le_of_prod _ hw)
    (three_le_coxeterLength (by decide) (by decide) (by decide))

/-- `s₀ s₁ s₀` is a reduced word in `S₃`. -/
theorem isReducedWord_zero_one_zero : IsReducedWord 2 [0, 1, 0] := by
  have hw : ([0, 1, 0].map (coxeterGen 2)).prod = swap 0 2 := by decide
  rw [IsReducedWord, hw, coxeterLength_swap_zero_two]
  rfl

/-- `s₀ s₀` is not a reduced word in `S₂`. -/
theorem not_isReducedWord_zero_zero : ¬IsReducedWord 1 [0, 0] := by
  have hw : ([0, 0].map (coxeterGen 1)).prod = 1 := by decide
  rw [IsReducedWord, hw, coxeterLength_one]
  decide

/-- The longest element of `S₂` (Rouquier's `w([1, 2])`) is the transposition `(1 2)`. -/
theorem longestElement_one : longestElement 1 = swap 0 1 := by
  have h : coxeterLength 1 (coxeterGen 1 0) ≤ coxeterLength 1 (longestElement 1) :=
    Classical.choose_spec (Finite.exists_max (coxeterLength 1)) _
  rw [coxeterLength_coxeterGen] at h
  have hcard : (([[], [0]] : List (List (Fin 1))).map
      fun l => (l.map (coxeterGen 1)).prod).toFinset.card = Fintype.card (Perm (Fin 2)) := by
    rw [Fintype.card_perm, Fintype.card_fin]; decide
  have hv := Finset.eq_univ_of_card _ hcard ▸ Finset.mem_univ (longestElement 1)
  obtain ⟨l, hl, hlv⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  have key : ∀ l ∈ ([[], [0]] : List (List (Fin 1))),
      (l.map (coxeterGen 1)).prod = swap 0 1 ∨ l.length = 0 := by decide
  rcases key l hl with h' | h'
  · exact hlv.symm.trans h'
  · have := coxeterLength_le_of_prod l hlv
    omega

/-- The longest element of `S₃` is the order-reversing permutation `(0 2)`, of length `3`. -/
theorem longestElement_two : longestElement 2 = swap 0 2 := by
  have h : coxeterLength 2 (swap 0 2) ≤ coxeterLength 2 (longestElement 2) :=
    Classical.choose_spec (Finite.exists_max (coxeterLength 2)) _
  rw [coxeterLength_swap_zero_two] at h
  have key : ∀ l ∈ ([[], [0], [1], [0, 1], [1, 0], [0, 1, 0]] : List (List (Fin 2))),
      (l.map (coxeterGen 2)).prod = swap 0 2 ∨ l.length ≤ 2 := by decide
  obtain ⟨l, hl, hw⟩ := exists_short_word (longestElement 2)
  rcases key l hl with h' | h'
  · exact hw.symm.trans h'
  · have := coxeterLength_le_of_prod l hw
    omega

/-- No generators: the trivial subgroup. -/
theorem youngSubgroup_empty (n : ℕ) : youngSubgroup n ∅ = ⊥ := by
  rw [youngSubgroup, Set.image_empty, Subgroup.closure_empty]

/-- All generators: the whole symmetric group. -/
theorem youngSubgroup_univ (n : ℕ) : youngSubgroup n _root_.Set.univ = ⊤ := by
  rw [youngSubgroup, Set.image_univ]
  exact Subgroup.closure_eq_top_of_mclosure_eq_top (mclosure_swap_castSucc_succ n)

/-- `S({0, 1}) × S({2})` does not contain the transposition `(0 2)`. -/
theorem swap_zero_two_not_mem_youngSubgroup : swap 0 2 ∉ youngSubgroup 2 {0} :=
  fun h => absurd (youngSubgroup_zero_fix h) (by decide)

/-- For the trivial parabolic subgroup every element is a minimal `w S(E)` representative. -/
theorem minLengthLeftCosetReps_empty (n : ℕ) :
    minLengthLeftCosetReps n ∅ = _root_.Set.univ := by
  ext w
  refine ⟨fun _ => Set.mem_univ w, fun _ u hu => ?_⟩
  rw [youngSubgroup_empty, Subgroup.mem_bot] at hu
  rw [hu, mul_one]

/-- For `S(E) = S₃` the only minimal representative is the identity. -/
theorem minLengthLeftCosetReps_univ : minLengthLeftCosetReps 2 _root_.Set.univ = {1} := by
  ext w
  refine ⟨fun h => ?_, fun h u _ => ?_⟩
  · have h0 := h w⁻¹ (by rw [youngSubgroup_univ]; exact Subgroup.mem_top _)
    rw [mul_inv_cancel, coxeterLength_one] at h0
    exact eq_one_of_coxeterLength_eq_zero (Nat.le_zero.mp h0)
  · rw [Set.mem_singleton_iff.mp h, coxeterLength_one]
    exact Nat.zero_le _

/-- `s₁ s₀` is not minimal in `s₁ s₀ S({0, 1})`: `s₁ s₀ · s₀ = s₁` is shorter. -/
theorem coxeterGen_one_mul_zero_not_mem_minLengthLeftCosetReps :
    coxeterGen 2 1 * coxeterGen 2 0 ∉ minLengthLeftCosetReps 2 {0} := by
  intro h
  have h' := h (coxeterGen 2 0) coxeterGen_zero_mem_youngSubgroup
  rw [mul_assoc, show coxeterGen 2 0 * coxeterGen 2 0 = 1 by decide, mul_one,
    coxeterLength_coxeterGen] at h'
  have h2 := two_le_coxeterLength (w := coxeterGen 2 1 * coxeterGen 2 0) (by decide) (by decide)
  omega

/-- For the trivial parabolic subgroup every element is a minimal `S(E) w` representative. -/
theorem minLengthRightCosetReps_empty (n : ℕ) :
    minLengthRightCosetReps n ∅ = _root_.Set.univ := by
  ext w
  refine ⟨fun _ => Set.mem_univ w, fun _ u hu => ?_⟩
  rw [youngSubgroup_empty, Subgroup.mem_bot] at hu
  rw [hu, one_mul]

/-- `s₁ s₀` is minimal in `S({0, 1}) s₁ s₀` (the other element is `s₀ s₁ s₀`, of length `3`). -/
theorem coxeterGen_one_mul_zero_mem_minLengthRightCosetReps :
    coxeterGen 2 1 * coxeterGen 2 0 ∈ minLengthRightCosetReps 2 {0} := by
  intro u hu
  have key : ∀ l ∈ ([[], [0], [1], [0, 1], [1, 0], [0, 1, 0]] : List (List (Fin 2))),
      (l.map (coxeterGen 2)).prod 2 = 2 →
        (l.map (coxeterGen 2)).prod = 1 ∨ (l.map (coxeterGen 2)).prod = coxeterGen 2 0 := by
    decide
  obtain ⟨l, hl, rfl⟩ := exists_short_word u
  have hw : coxeterLength 2 (coxeterGen 2 1 * coxeterGen 2 0) ≤ 2 :=
    coxeterLength_le_of_prod [1, 0] (by simp)
  rcases key l hl (youngSubgroup_zero_fix hu) with h | h
  · rw [h, one_mul]
  · rw [h, show coxeterGen 2 0 * (coxeterGen 2 1 * coxeterGen 2 0) = swap 0 2 by decide,
      coxeterLength_swap_zero_two]
    omega

/-- `s₀ s₁` is not minimal in `S({0, 1}) s₀ s₁`: `s₀ · s₀ s₁ = s₁` is shorter. -/
theorem coxeterGen_zero_mul_one_not_mem_minLengthRightCosetReps :
    coxeterGen 2 0 * coxeterGen 2 1 ∉ minLengthRightCosetReps 2 {0} := by
  intro h
  have h' := h (coxeterGen 2 0) coxeterGen_zero_mem_youngSubgroup
  rw [← mul_assoc, show coxeterGen 2 0 * coxeterGen 2 0 = 1 by decide, one_mul,
    coxeterLength_coxeterGen] at h'
  have h2 := two_le_coxeterLength (w := coxeterGen 2 0 * coxeterGen 2 1) (by decide) (by decide)
  omega

/-- Agreement of the alias `Pi.single 1 1` with the Kronecker delta at the identity. -/
theorem kroneckerDeltaOne_apply (n : ℕ) (R : Type*) [Zero R] [One R] (w : Perm (Fin (n + 1))) :
    kroneckerDeltaOne n R w = if w = 1 then 1 else 0 := by
  rw [kroneckerDeltaOne, Pi.single_apply]

/-- `δ₁ = 1`. -/
theorem kroneckerDeltaOne_one (n : ℕ) : kroneckerDeltaOne n ℤ 1 = 1 := by
  rw [kroneckerDeltaOne_apply, if_pos rfl]

/-- `δ_{sᵢ} = 0`. -/
theorem kroneckerDeltaOne_coxeterGen {n : ℕ} (i : Fin n) :
    kroneckerDeltaOne n ℤ (coxeterGen n i) = 0 := by
  rw [kroneckerDeltaOne_apply, if_neg]
  rw [coxeterGen, swap_eq_one_iff]
  exact Fin.castSucc_lt_succ.ne

/-- `δ_{w₀} = 0` in `S₃`. -/
theorem kroneckerDeltaOne_swap_zero_two : kroneckerDeltaOne 2 ℤ (swap 0 2) = 0 := by
  rw [kroneckerDeltaOne_apply, if_neg (by decide)]

/-- At the bottom of a wiring diagram every strand is at its starting position. -/
theorem wiringLevel_zero {n : ℕ} (l : List (Fin n)) : wiringLevel n l 0 = 1 := by
  simp [wiringLevel]

/-- At the top, the strand starting at `a` is at `w a`, for `w` the product of the word. -/
theorem wiringLevel_length {n : ℕ} (l : List (Fin n)) :
    wiringLevel n l l.length = (l.map (coxeterGen n)).prod := by
  simp [wiringLevel]

/-- In the diagram of `s₀ s₁` the bottom crossing is `s₁` (`s₀` is stacked on top). -/
theorem wiringLevel_zero_one_one : wiringLevel 2 [0, 1] 1 = coxeterGen 2 1 := by
  decide

/-- No strand crosses itself. -/
theorem wiringCrossings_self {n : ℕ} (l : List (Fin n)) (a : Fin (n + 1)) :
    wiringCrossings n l a a = 0 := by
  simp [wiringCrossings]

/-- In the diagram of the reduced word `s₀ s₁ s₀` of `w₀ ∈ S₃` any two strands cross once. -/
theorem wiringCrossings_zero_one_zero :
    ∀ a b : Fin 3, a ≠ b → wiringCrossings 2 [0, 1, 0] a b = 1 := by
  decide

/-- In the diagram of the non-reduced word `s₀ s₀` the two strands cross twice. -/
theorem wiringCrossings_zero_zero : wiringCrossings 1 [0, 0] 0 1 = 2 := by
  decide

/-- In the diagram of `s₀ s₁` (bottom crossing `s₁`, top crossing `s₀`) the strands starting at
`0` and `1` never cross. -/
theorem wiringCrossings_zero_one : wiringCrossings 2 [0, 1] 0 1 = 0 := by
  decide

/-- The generators `sᵢ = coxeterGen n i` satisfy the relations of the Coxeter matrix
`CoxeterMatrix.A n`: `(sᵢ sⱼ) ^ mᵢⱼ = 1` with `mᵢᵢ = 1`, `mᵢⱼ = 3` for `|i - j| = 1` and
`mᵢⱼ = 2` otherwise.

Catalogue: qt-def-coxeter-presentation-of-the-symmetric-group. -/
theorem coxeterGen_mul_pow_coxeterMatrixA {n : ℕ} (i j : Fin n) :
    (coxeterGen n i * coxeterGen n j) ^ CoxeterMatrix.A n i j = 1 := by
  have hM : CoxeterMatrix.A n i j =
      if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2 := rfl
  rw [hM]
  clear hM
  split_ifs with hij hadj
  · subst hij
    rw [pow_one, coxeterGen, swap_mul_self]
  · have h3 : ∀ {a b c : Fin (n + 1)}, a ≠ b → a ≠ c → b ≠ c → (swap a b * swap a c) ^ 3 = 1 :=
      fun hab hac hbc => (isThreeCycle_swap_mul_swap_same hab hac hbc).orderOf ▸
        pow_orderOf_eq_one _
    rcases hadj with h | h
    · have hji : j.succ = i.castSucc :=
        Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
      rw [coxeterGen, coxeterGen, hji, swap_comm j.castSucc]
      exact h3 (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega)
    · have hij' : i.succ = j.castSucc :=
        Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
      rw [coxeterGen, coxeterGen, hij', swap_comm i.castSucc]
      exact h3 (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]; omega)
  · have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    have hd : Disjoint (swap i.castSucc i.succ) (swap j.castSucc j.succ) :=
      disjoint_swap_swap (by simp [Fin.ext_iff]; omega)
    rw [coxeterGen, coxeterGen, hd.commute.mul_pow, sq, sq, swap_mul_self, swap_mul_self,
      one_mul]

/-- Agreement of `Equiv.Perm.coxeterGen` with the source's Coxeter presentation of
`S(Ω) = S[0, n]`: the `i`-th generator is the simple transposition `(i, i + 1)`, the simple
transpositions generate the symmetric group, and they satisfy the relations of Mathlib's Coxeter
matrix of type `Aₙ` (`CoxeterMatrix.A n`).

Catalogue: qt-def-coxeter-presentation-of-the-symmetric-group. -/
theorem coxeterGen_mathlib_agreement (n : ℕ) :
    (∀ i : Fin n, coxeterGen n i = swap i.castSucc i.succ) ∧
      Subgroup.closure (_root_.Set.range (coxeterGen n)) = ⊤ ∧
      ∀ i j : Fin n, (coxeterGen n i * coxeterGen n j) ^ CoxeterMatrix.A n i j = 1 :=
  ⟨fun _ => rfl, Subgroup.closure_eq_top_of_mclosure_eq_top (mclosure_swap_castSucc_succ n),
    coxeterGen_mul_pow_coxeterMatrixA⟩

end Equiv.Perm

namespace CoxeterSymmetricGroupFallback

open Equiv.Perm

/-- Test for `wiringLevel` (guard `t ≤ l.length`): at height `1 ≤ 2` of the word `[0, 1]`
the value is the bottom crossing `s₁`, not the fallback `s₀ s₁` (the whole product). -/
theorem wiringLevel_ne_fallback :
    wiringLevel 2 [0, 1] 1 ≠ (([0, 1] : List (Fin 2)).map (coxeterGen 2)).prod := by
  decide

end CoxeterSymmetricGroupFallback
