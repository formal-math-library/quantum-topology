import Canon.GroupTheory.Coxeter.Subexpression

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Along the Bruhat order the elements agree or the length increases strictly. -/
private theorem eq_or_length_lt_of_bruhatLE {u w : W} (h : cs.BruhatLE u w) :
    u = w ∨ cs.length u < cs.length w := by
  unfold CoxeterSystem.BruhatLE at h
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hbc ih =>
    obtain ⟨_, _, _, hlt⟩ := hbc
    rcases ih with rfl | h
    · exact Or.inr hlt
    · exact Or.inr (h.trans hlt)

/-- `u < u t` in the Bruhat order, `t` a reflection, iff `ℓ(u) < ℓ(u t)`. -/
private theorem bruhatLT_mul_iff {u t : W} (ht : cs.IsReflection t) :
    (cs.BruhatLE u (u * t) ∧ u ≠ u * t) ↔ cs.length u < cs.length (u * t) :=
  ⟨fun h ↦ (cs.eq_or_length_lt_of_bruhatLE h.1).resolve_left h.2,
    fun h ↦ ⟨Relation.ReflTransGen.single ⟨t, ht, rfl, h⟩, ne_of_apply_ne cs.length h.ne⟩⟩

/-- `u < u s_i` iff `ℓ(u) < ℓ(u s_i)`. -/
private theorem bruhatLT_mul_simple_iff (u : W) (i : B) :
    (cs.BruhatLE u (u * cs.simple i) ∧ u ≠ u * cs.simple i) ↔
      cs.length u < cs.length (u * cs.simple i) :=
  cs.bruhatLT_mul_iff (cs.isReflection_simple i)

/-- `u < s_i u` iff `ℓ(u) < ℓ(s_i u)`. -/
private theorem bruhatLT_simple_mul_iff (u : W) (i : B) :
    (cs.BruhatLE u (cs.simple i * u) ∧ u ≠ cs.simple i * u) ↔
      cs.length u < cs.length (cs.simple i * u) := by
  have ht : cs.IsReflection (u⁻¹ * cs.simple i * u) := ⟨u⁻¹, i, by rw [inv_inv]⟩
  have he : cs.simple i * u = u * (u⁻¹ * cs.simple i * u) := by simp [mul_assoc]
  rw [he]
  exact cs.bruhatLT_mul_iff ht

/-- The trivial sequence `(1, …, 1)` is a subsequence of every expression.
Catalogue: rt-def-subsequence-01-sequence-expression. -/
theorem isSubsequence_one (ω : List B) : cs.IsSubsequence ω fun _ ↦ 1 :=
  fun _ ↦ Or.inl rfl

/-- A simple reflection `s_j ≠ s_i` is not a subsequence of the one-letter expression `s_i`:
the letter at place `i` must be `1` or `s_i` itself.
Catalogue: rt-def-subsequence-01-sequence-expression. -/
theorem not_isSubsequence_of_ne {i j : B} (h : cs.simple j ≠ cs.simple i) :
    ¬ cs.IsSubsequence [i] fun _ ↦ cs.simple j := fun hs ↦ by
  rcases hs ⟨0, by simp⟩ with h1 | h1
  · simpa [h1] using cs.length_simple j
  · exact h (by simpa using h1)

/-- The 01-sequence `1 ⋯ 1` of `ω = s_1 ⋯ s_m` is the indicator of the subsequence
`(s_1, …, s_m)`.
Catalogue: rt-def-subsequence-01-sequence-expression. -/
theorem subsequence_true (ω : List B) :
    cs.subsequence ω (fun _ ↦ true) = fun i ↦ cs.simple (ω.get i) := by
  funext i
  simp [subsequence]

/-- The subsequence with 01-sequence `e` is a subsequence of `ω`.
Catalogue: rt-def-subsequence-01-sequence-expression. -/
theorem isSubsequence_subsequence (ω : List B) (e : Fin ω.length → Bool) :
    cs.IsSubsequence ω (cs.subsequence ω e) := fun i ↦ by
  cases h : e i <;> simp [subsequence, h]

/-- Every subsequence of `ω` has a 01-sequence: `π = s^e` for some `e`.
Catalogue: rt-def-subsequence-01-sequence-expression. -/
theorem exists_subsequence_eq (ω : List B) (π : Fin ω.length → W)
    (hπ : cs.IsSubsequence ω π) : ∃ e, cs.subsequence ω e = π := by
  classical
  refine ⟨fun i ↦ decide (π i ≠ 1), funext fun i ↦ ?_⟩
  have hne (k : B) : cs.simple k ≠ 1 := fun h ↦ by simpa [h] using cs.length_simple k
  rcases hπ i with h | h <;> simp [subsequence, h, hne]

/-- The 01-sequence of a subsequence is unique (it is the indicator function), as `s_i ≠ 1`.
Catalogue: rt-def-subsequence-01-sequence-expression. -/
theorem subsequence_injective (ω : List B) : Function.Injective (cs.subsequence ω) := by
  intro e f h
  funext i
  have hi := congrFun h i
  have hne (k : B) : cs.simple k ≠ 1 := fun h ↦ by simpa [h] using cs.length_simple k
  cases he : e i <;> cases hf : f i <;> simp [subsequence, he, hf] at hi ⊢ <;>
    first | exact hne _ hi | exact hne _ hi.symm

/-- The all-zero subexpression `e = 0 ⋯ 0` of any word gives `y_m = y_e = id`.
Catalogue: rt-def-subexpression. -/
theorem subexpressionSuffix_false (y : List B) :
    cs.subexpressionSuffix y (fun _ ↦ false) (Fin.last _) = 1 := by
  simp [subexpressionSuffix]

/-- The last term of Williamson's sequence is the element expressed: `y_m = y_e`.
Catalogue: rt-def-subexpression. -/
theorem subexpressionSuffix_last (y : List B) (e : Fin y.length → Bool) :
    cs.subexpressionSuffix y e (Fin.last _) = cs.subexpressionEndpoint y e := by
  simp [subexpressionSuffix, subexpressionEndpoint, bruhatStroll, List.take_of_length_le]

/-- For the word `y = s s'` and `e = 11`, `y_1 = s'`: `y_j` multiplies in the last `j` factors.
Catalogue: rt-def-subexpression. -/
theorem subexpressionSuffix_pair (i i' : B) :
    cs.subexpressionSuffix [i, i'] (fun _ ↦ true) 1 = cs.simple i' := by
  simp [subexpressionSuffix, List.ofFn_succ]

/-- The first index of every 01-sequence carries the token `U`: `x_0 s_1 = s_1 > 1 = x_0`.
Catalogue: rt-def-defect. -/
theorem isUpToken_zero (i : B) (ω : List B) (e : Fin (i :: ω).length → Bool) :
    cs.IsUpToken (i :: ω) e ⟨0, by simp⟩ := by
  simp only [IsUpToken, bruhatLT_mul_simple_iff]
  simp [bruhatStroll, cs.length_simple]

/-- At an index with `e_i = 1` the token is `U` iff the stroll moved up, `x_i > x_{i-1}`.
Catalogue: rt-def-defect. -/
theorem isUpToken_iff_of_true (ω : List B) (e : Fin ω.length → Bool) (i : Fin ω.length)
    (he : e i = true) :
    cs.IsUpToken ω e i ↔ (cs.BruhatLE (cs.bruhatStroll ω e i.castSucc) (cs.bruhatStroll ω e i.succ)
      ∧ cs.bruhatStroll ω e i.castSucc ≠ cs.bruhatStroll ω e i.succ) := by
  have h : cs.bruhatStroll ω e i.succ = cs.bruhatStroll ω e i.castSucc * cs.simple (ω.get i) := by
    simp only [bruhatStroll, Fin.val_succ, Fin.val_castSucc]
    rw [List.prod_take_succ _ _ (by simp)]
    simp [he]
  rw [h]
  rfl

/-- An index carries `D` (`¬U`) iff the road `x_{i-1} s_i` goes down: `x_{i-1} s_i < x_{i-1}`.
Catalogue: rt-def-defect. -/
theorem not_isUpToken_iff (ω : List B) (e : Fin ω.length → Bool) (i : Fin ω.length) :
    ¬ cs.IsUpToken ω e i ↔
      (cs.BruhatLE (cs.bruhatStroll ω e i.castSucc * cs.simple (ω.get i))
          (cs.bruhatStroll ω e i.castSucc) ∧
        cs.bruhatStroll ω e i.castSucc * cs.simple (ω.get i) ≠ cs.bruhatStroll ω e i.castSucc) := by
  have h := cs.bruhatLT_mul_simple_iff
    (cs.bruhatStroll ω e i.castSucc * cs.simple (ω.get i)) (ω.get i)
  rw [mul_assoc, cs.simple_mul_simple_self, mul_one] at h
  unfold IsUpToken
  rw [h, cs.bruhatLT_mul_simple_iff, not_lt]
  exact ⟨fun h' ↦ lt_of_le_of_ne h' (cs.length_mul_simple_ne _ _), le_of_lt⟩

/-- Elias–Williamson, Example 2.9: the 01-sequence `000` of `sss` is `(U0, U0, U0)`, of defect 3.
Catalogue: rt-def-defect. -/
theorem defect_sss_000 (i : B) : cs.defect [i, i, i] (fun _ ↦ false) = 3 := by
  unfold defect
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) by norm_num]
  congr 2
  · rw [Finset.card_eq_three]
    refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩, by simp, by simp, by simp, ?_⟩
    ext k
    fin_cases k <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsUpToken,
        bruhatLT_mul_simple_iff] <;>
      simp [bruhatStroll, List.ofFn_succ, cs.length_simple]
  · rw [Finset.card_eq_zero]
    ext k
    fin_cases k <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsUpToken,
        bruhatLT_mul_simple_iff] <;>
      simp [bruhatStroll, List.ofFn_succ, cs.length_simple]

/-- Elias–Williamson, Example 2.9: the 01-sequence `101` of `sss` is `(U1, D0, D1)`, of defect
`-1`.
Catalogue: rt-def-defect. -/
theorem defect_sss_101 (i : B) :
    cs.defect [i, i, i] (fun k ↦ decide ((k : ℕ) ≠ 1)) = -1 := by
  unfold defect
  rw [show (-1 : ℤ) = ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) by norm_num]
  congr 2
  · rw [Finset.card_eq_zero]
    ext k
    fin_cases k <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsUpToken,
        bruhatLT_mul_simple_iff] <;>
      simp [bruhatStroll, List.ofFn_succ, cs.length_simple]
  · rw [Finset.card_eq_one]
    refine ⟨⟨1, by simp⟩, ?_⟩
    ext k
    fin_cases k <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsUpToken,
        bruhatLT_mul_simple_iff] <;>
      simp [bruhatStroll, List.ofFn_succ, cs.length_simple]

/-- For `ss` and `e = 10` the left-to-right decorations are `(U1, D0)`: the defect is `-1`.
Catalogue: rt-def-defect. -/
theorem defect_ss_10 (i : B) : cs.defect [i, i] (fun k ↦ decide ((k : ℕ) = 0)) = -1 := by
  unfold defect
  rw [show (-1 : ℤ) = ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) by norm_num]
  congr 2
  · rw [Finset.card_eq_zero]
    ext k
    fin_cases k <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsUpToken,
        bruhatLT_mul_simple_iff] <;>
      simp [bruhatStroll, List.ofFn_succ, cs.length_simple]
  · rw [Finset.card_eq_one]
    refine ⟨⟨1, by simp⟩, ?_⟩
    ext k
    fin_cases k <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsUpToken,
        bruhatLT_mul_simple_iff] <;>
      simp [bruhatStroll, List.ofFn_succ, cs.length_simple]

/-- Williamson's last position is always `U`: `y_0 = id` and `s_{i_m} > id`.
Catalogue: rt-def-defect-subexpression. -/
theorem isUpTokenRightToLeft_last (y : List B) (e : Fin y.length → Bool) (j : Fin y.length)
    (hj : (j : ℕ) + 1 = y.length) : cs.IsUpTokenRightToLeft y e j := by
  simp only [IsUpTokenRightToLeft, bruhatLT_simple_mul_iff]
  have hv : y.length - (j.succ.rev : ℕ) = y.length := by
    rw [Fin.val_rev, Fin.val_succ]
    omega
  have h1 : cs.subexpressionSuffix y e j.succ.rev = 1 := by
    unfold subexpressionSuffix
    rw [hv, List.drop_eq_nil_of_le (by simp), List.prod_nil]
  rw [h1]
  simp [cs.length_simple]

/-- Williamson's defect of `e = 000` of `sss` is `3` (decorations `(U0, U0, U0)`).
Catalogue: rt-def-defect-subexpression. -/
theorem defectRightToLeft_sss_000 (i : B) :
    cs.defectRightToLeft [i, i, i] (fun _ ↦ false) = 3 := by
  unfold defectRightToLeft
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) by norm_num]
  congr 2
  · rw [Finset.card_eq_three]
    refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩, by simp, by simp, by simp, ?_⟩
    ext k
    fin_cases k <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsUpTokenRightToLeft,
        bruhatLT_simple_mul_iff] <;>
      simp [subexpressionSuffix, List.ofFn_succ, cs.length_simple]
  · rw [Finset.card_eq_zero]
    ext k
    fin_cases k <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsUpTokenRightToLeft,
        bruhatLT_simple_mul_iff] <;>
      simp [subexpressionSuffix, List.ofFn_succ, cs.length_simple]

/-- For `ss` and `e = 10` Williamson's right-to-left decorations are `(U1, U0)`: `df(e) = 1`,
whereas the left-to-right defect is `-1` (`defect_ss_10`).
Catalogue: rt-def-defect-subexpression. -/
theorem defectRightToLeft_ss_10 (i : B) :
    cs.defectRightToLeft [i, i] (fun k ↦ decide ((k : ℕ) = 0)) = 1 := by
  unfold defectRightToLeft
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) by norm_num]
  congr 2
  · rw [Finset.card_eq_one]
    refine ⟨⟨1, by simp⟩, ?_⟩
    ext k
    fin_cases k <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsUpTokenRightToLeft,
        bruhatLT_simple_mul_iff] <;>
      simp [subexpressionSuffix, List.ofFn_succ, cs.length_simple]
  · rw [Finset.card_eq_zero]
    ext k
    fin_cases k <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsUpTokenRightToLeft,
        bruhatLT_simple_mul_iff] <;>
      simp [subexpressionSuffix, List.ofFn_succ, cs.length_simple]

/-- Williamson's defect of `e = 100` of `sss` is `2` (decorations `(U1, U0, U0)`), the mirror of
Elias–Williamson's `(U0, U0, U1)` for `001`.
Catalogue: rt-def-defect-subexpression. -/
theorem defectRightToLeft_sss_100 (i : B) :
    cs.defectRightToLeft [i, i, i] (fun k ↦ decide ((k : ℕ) = 0)) = 2 := by
  unfold defectRightToLeft
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) by norm_num]
  congr 2
  · rw [Finset.card_eq_two]
    refine ⟨⟨1, by simp⟩, ⟨2, by simp⟩, by simp, ?_⟩
    ext k
    fin_cases k <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsUpTokenRightToLeft,
        bruhatLT_simple_mul_iff] <;>
      simp [subexpressionSuffix, List.ofFn_succ, cs.length_simple]
  · rw [Finset.card_eq_zero]
    ext k
    fin_cases k <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsUpTokenRightToLeft,
        bruhatLT_simple_mul_iff] <;>
      simp [subexpressionSuffix, List.ofFn_succ, cs.length_simple]

/-- For `s ≠ t` Williamson's first position of `e = 011` of `sst` is `D`: `y_2 = s t` and
`s y_2 = t` is shorter. Here `y_2` is not a power of one generator, so multiplying on the left
(`s_{i_j} y_{m-j}`, Remark 5.4) and on the right (`s t s`) give different decorations.
Catalogue: rt-def-defect-subexpression. -/
theorem not_isUpTokenRightToLeft_sst_011 {i j : B} (h : cs.simple i ≠ cs.simple j) :
    ¬ cs.IsUpTokenRightToLeft [i, i, j] (fun k ↦ decide ((k : ℕ) ≠ 0)) 0 := by
  have hl : cs.length (cs.simple i * cs.simple j) = 2 := by
    rcases cs.length_simple_mul (cs.simple j) i with h2 | h2
    · rw [h2, cs.length_simple]
    · rw [cs.length_simple] at h2
      have h1 : cs.simple i * cs.simple j = 1 := cs.length_eq_zero_iff.mp (by omega)
      have h3 := congrArg (· * cs.simple j) h1
      simp only [mul_assoc, cs.simple_mul_simple_self, mul_one, one_mul] at h3
      exact absurd h3 h
  simp only [IsUpTokenRightToLeft, bruhatLT_simple_mul_iff]
  simp [subexpressionSuffix, List.ofFn_succ, hl, cs.length_simple, ← mul_assoc]

/-- The empty sequence has only the empty subword, with product `1`: `J(∅) = {1}`.
Catalogue: rt-con-set-j-elements-below-subword. -/
theorem belowSubwords_nil : cs.belowSubwords [] = {1} := by
  ext x
  have h1 (e : Fin ([] : List B).length → Bool) : cs.subexpressionEndpoint [] e = 1 := by
    simp [subexpressionEndpoint, bruhatStroll]
  simp only [belowSubwords, Set.mem_ofPred_eq, Set.mem_singleton_iff, h1]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨fun _ ↦ false, h ▸ Relation.ReflTransGen.refl⟩⟩
  rcases cs.eq_or_length_lt_of_bruhatLE h with h | h
  · exact h
  · simp at h

/-- The simple reflection `s` lies in `J(s)` for the one-letter sequence `s`.
Catalogue: rt-con-set-j-elements-below-subword. -/
theorem simple_mem_belowSubwords (i : B) : cs.simple i ∈ cs.belowSubwords [i] := by
  refine ⟨fun _ ↦ true, ?_⟩
  rw [show cs.subexpressionEndpoint [i] (fun _ ↦ true) = cs.simple i by
    simp [subexpressionEndpoint, bruhatStroll, List.ofFn_succ]]
  exact Relation.ReflTransGen.refl

/-- `J(s)` is downward closed in the Bruhat order.
Catalogue: rt-con-set-j-elements-below-subword. -/
theorem isBruhatIdeal_belowSubwords (s : List B) : cs.IsBruhatIdeal (cs.belowSubwords s) := by
  intro z x hzx hx
  obtain ⟨e, hx⟩ := hx
  exact ⟨e, Relation.ReflTransGen.trans hzx hx⟩

/-- A simple reflection `t ≠ s` is not below a subword of the one-letter sequence `s`.
Catalogue: rt-con-set-j-elements-below-subword. -/
theorem simple_not_mem_belowSubwords {i j : B} (h : cs.simple j ≠ cs.simple i) :
    cs.simple j ∉ cs.belowSubwords [i] := by
  rintro ⟨e, he⟩
  simp only [subexpressionEndpoint, bruhatStroll, List.ofFn_succ, Fin.val_last] at he
  simp only [List.length_cons, List.length_nil, List.ofFn_zero, List.take_succ_cons,
    List.take_zero, List.prod_cons, List.prod_nil, mul_one] at he
  split_ifs at he
  · rcases cs.eq_or_length_lt_of_bruhatLE he with h' | h'
    · exact h (by simpa using h')
    · simp [cs.length_simple] at h'
  · rcases cs.eq_or_length_lt_of_bruhatLE he with h' | h'
    · simpa [h'] using cs.length_simple j
    · simp [cs.length_simple] at h'

end CoxeterSystem
