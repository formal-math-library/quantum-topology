import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IAStates.Segments

/-!
# The monodromies of the strands as polynomials in the inverses of the coordinates

The product of the step matrices along `n` strands is a matrix of polynomials with natural
coefficients in the inverses of the coordinates. An entry counts the ways to choose a state at
each strand; the exponents are the edges of the strands in the second state.

## Main results

* `map_transportPoly`: the value is the monodromy along the strands.
* `transportShape`: the exponents of the entries.
* `mem_support_trace_transportPoly`: the exponents of the trace along a closed strand are sums
  of segments, or the whole curve.
-/

namespace ConjectureProofs.FGDuality.IA

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}
  (l : ATropicalPoint Γ)

/-- The matrix of the step after a strand, as a matrix of polynomials in the inverses of the
coordinates. -/
noncomputable def stepPoly (t : (E × Bool) × ℕ) : Matrix (Fin 2) (Fin 2) (MvPolynomial E ℕ) :=
  if t.2 < l.bundle t.1 then !![1, 1; 0, MvPolynomial.X t.1.1]
  else !![1, 0; MvPolynomial.X t.1.1, MvPolynomial.X t.1.1]

/-- The product of the step matrices along `n` strands from `s` on. -/
noncomputable def transportPoly (s : (E × Bool) × ℕ) :
    ℕ → Matrix (Fin 2) (Fin 2) (MvPolynomial E ℕ)
  | 0 => 1
  | n + 1 => transportPoly s n * stepPoly l (l.next^[n] s)

/-- The product along two consecutive runs of strands. -/
theorem transportPoly_add (s : (E × Bool) × ℕ) (m n : ℕ) :
    transportPoly l s (m + n) = transportPoly l s m * transportPoly l (l.next^[m] s) n := by
  induction n with
  | zero => simp [transportPoly]
  | succ n ih =>
    rw [← add_assoc, transportPoly, transportPoly, ih, mul_assoc, ← Function.iterate_add_apply,
      add_comm n m]

/-- The product along several turns around a closed strand is a power. -/
theorem transportPoly_mul {s : (E × Bool) × ℕ} {N : ℕ} (h : l.next^[N] s = s) (q : ℕ) :
    transportPoly l s (q * N) = transportPoly l s N ^ q := by
  induction q with
  | zero => simp [transportPoly]
  | succ q ih => rw [Nat.succ_mul, transportPoly_add, iterate_mul_eq_self l h, ih, pow_succ]

section Evaluation

variable {K : Type*} [Field K] (x : E → K)

/-- The value of a polynomial in the inverses of the coordinates. -/
noncomputable def invEval : MvPolynomial E ℕ →+* K :=
  MvPolynomial.eval₂Hom (Nat.castRingHom K) fun e => (x e)⁻¹

/-- The value of the matrix of a step is the matrix of the turn. -/
theorem map_stepPoly (t : (E × Bool) × ℕ) :
    (stepPoly l t).map (invEval x) =
      if (l.next t).1 = Γ.left t.1 then xLeftStep x t.1 else xRightStep x t.1 := by
  unfold stepPoly ATropicalPoint.next
  by_cases h : t.2 < l.bundle t.1
  · rw [if_pos h, if_pos h, if_pos rfl]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [xLeftStep, invEval]
  · rw [if_neg h, if_neg h, if_neg fun h' => left_ne_right Γ t.1 h'.symm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [xRightStep, invEval]

/-- **The value of the product of the step matrices is the monodromy along the strands.** -/
theorem map_transportPoly (s : (E × Bool) × ℕ) (n : ℕ) :
    pathMatrix Γ (xLeftStep x) (xRightStep x)
        ((List.range (n + 1)).map fun i => (l.next^[i] s).1) =
      (transportPoly l s n).map (invEval x) := by
  induction n with
  | zero => simp [pathMatrix, transportPoly, Matrix.map_one]
  | succ n ih =>
    rw [List.range_succ, List.range_succ, List.map_append, List.map_append, List.map_singleton,
      List.map_singleton, List.append_assoc, List.singleton_append, pathMatrix_append,
      transportPoly, Matrix.map_mul, map_stepPoly]
    rw [List.range_succ, List.map_append, List.map_singleton] at ih
    rw [ih]
    simp [pathMatrix, Function.iterate_succ_apply']

end Evaluation

section Shape

/-- The exponents of the entries of the product along `n` strands: only segments between two
first states; a last run, entered by a left turn, when the product ends in the second state; a
first run, left by a right turn, when it begins in it. -/
structure TransportShape (s : (E × Bool) × ℕ) (n : ℕ)
    (M : Matrix (Fin 2) (Fin 2) (MvPolynomial E ℕ)) : Prop where
  /-- From the first state to the first state: segments. -/
  apply_zero_zero : ∀ c ∈ (M 0 0).support, c ∈ segments l
  /-- From the first state to the second state: segments and a last run. -/
  apply_zero_one : ∀ c ∈ (M 0 1).support, ∃ g ∈ segments l, ∃ m k, m + k = n ∧
    IsEntryLeft l (l.next^[m] s) ∧ c = g + strandCount l (l.next^[m] s) k
  /-- From the second state to the first state: a first run and segments. -/
  apply_one_zero : ∀ c ∈ (M 1 0).support, ∃ g ∈ segments l, ∃ m,
    0 ≤ (piece l (l.next^[m] s)).2 ∧ c = strandCount l s (m + 1) + g
  /-- From the second state to the second state: all strands, or both runs and segments. -/
  apply_one_one : ∀ c ∈ (M 1 1).support, c = strandCount l s n ∨
    ∃ g ∈ segments l, ∃ m m' k, 0 ≤ (piece l (l.next^[m] s)).2 ∧ m' + k = n ∧
      IsEntryLeft l (l.next^[m'] s) ∧
        c = strandCount l s (m + 1) + g + strandCount l (l.next^[m'] s) k

omit [Fintype E] [DecidableEq E] in
/-- The exponents of a polynomial times a variable. -/
theorem exists_of_mem_support_mul_X {p : MvPolynomial E ℕ} {e : E} {c : E →₀ ℕ}
    (h : c ∈ (p * MvPolynomial.X e).support) :
    ∃ c' ∈ p.support, c = c' + Finsupp.single e 1 := by
  rw [MvPolynomial.support_mul_X, Finset.mem_map] at h
  obtain ⟨c', hc', rfl⟩ := h
  exact ⟨c', hc', rfl⟩

/-- **The exponents of the entries of the product along the strands.** -/
theorem transportShape {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) (n : ℕ) :
    TransportShape l s n (transportPoly l s n) := by
  induction n with
  | zero =>
    refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
    · simp [transportPoly] at hc
      subst hc
      exact zero_mem _
    · simp [transportPoly] at hc
    · simp [transportPoly] at hc
    · simp [transportPoly] at hc
      subst hc
      exact Or.inl (strandCount_zero l s).symm
  | succ n ih =>
    have hext : ∀ m k, m + k = n → strandCount l (l.next^[m] s) (k + 1) =
        strandCount l (l.next^[m] s) k + Finsupp.single (l.next^[n] s).1.1 1 := fun m k hmk => by
      rw [strandCount_succ, ← Function.iterate_add_apply, add_comm k, hmk]
    by_cases h : (l.next^[n] s).2 < l.bundle (l.next^[n] s).1
    · have hL : IsEntryLeft l (l.next^[n + 1] s) := by
        rw [Function.iterate_succ_apply', isEntryLeft_next_iff, piece_neg_iff]
        exact h
      simp only [transportPoly, stepPoly, if_pos h]
      refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
      · exact ih.apply_zero_zero c (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using hc)
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_one] at hc
        rcases Finset.mem_union.1 (MvPolynomial.support_add hc) with h1 | h1
        · exact ⟨c, ih.apply_zero_zero c h1, n + 1, 0, rfl, hL,
            by rw [strandCount_zero, add_zero]⟩
        · obtain ⟨c', hc', rfl⟩ := exists_of_mem_support_mul_X h1
          obtain ⟨g, hg, m, k, hmk, hm, rfl⟩ := ih.apply_zero_one c' hc'
          exact ⟨g, hg, m, k + 1, by omega, hm, by rw [hext m k hmk, add_assoc]⟩
      · exact ih.apply_one_zero c (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using hc)
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_one] at hc
        rcases Finset.mem_union.1 (MvPolynomial.support_add hc) with h1 | h1
        · obtain ⟨g, hg, m, hm, rfl⟩ := ih.apply_one_zero c h1
          exact Or.inr ⟨g, hg, m, n + 1, 0, hm, rfl, hL, by rw [strandCount_zero, add_zero]⟩
        · obtain ⟨c', hc', rfl⟩ := exists_of_mem_support_mul_X h1
          rcases ih.apply_one_one c' hc' with rfl | ⟨g, hg, m, m', k, hm, hmk, hm', rfl⟩
          · exact Or.inl (strandCount_succ l s n).symm
          · exact Or.inr ⟨g, hg, m, m', k + 1, hm, by omega, hm',
              by rw [hext m' k hmk, add_assoc]⟩
    · have hR : 0 ≤ (piece l (l.next^[n] s)).2 :=
        not_lt.1 fun h' => h ((piece_neg_iff l _).1 h')
      simp only [transportPoly, stepPoly, if_neg h]
      refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_one] at hc
        rcases Finset.mem_union.1 (MvPolynomial.support_add hc) with h1 | h1
        · exact ih.apply_zero_zero c h1
        · obtain ⟨c', hc', rfl⟩ := exists_of_mem_support_mul_X h1
          obtain ⟨g, hg, m, k, hmk, hm, rfl⟩ := ih.apply_zero_one c' hc'
          rw [add_assoc, ← hext m k hmk]
          refine add_mem hg (AddSubmonoid.subset_closure
            ⟨_, iterate_mem_strands l m hs, k, hm, ?_, rfl⟩)
          rw [← Function.iterate_add_apply, add_comm k, hmk]
          exact hR
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, zero_add] at hc
        obtain ⟨c', hc', rfl⟩ := exists_of_mem_support_mul_X hc
        obtain ⟨g, hg, m, k, hmk, hm, rfl⟩ := ih.apply_zero_one c' hc'
        exact ⟨g, hg, m, k + 1, by omega, hm, by rw [hext m k hmk, add_assoc]⟩
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_one] at hc
        rcases Finset.mem_union.1 (MvPolynomial.support_add hc) with h1 | h1
        · exact ih.apply_one_zero c h1
        · obtain ⟨c', hc', rfl⟩ := exists_of_mem_support_mul_X h1
          rcases ih.apply_one_one c' hc' with rfl | ⟨g, hg, m, m', k, hm, hmk, hm', rfl⟩
          · exact ⟨0, zero_mem _, n, hR, by rw [add_zero, strandCount_succ]⟩
          · refine ⟨g + strandCount l (l.next^[m'] s) (k + 1), add_mem hg
              (AddSubmonoid.subset_closure ⟨_, iterate_mem_strands l m' hs, k, hm', ?_, rfl⟩),
              m, hm, by rw [hext m' k hmk]; abel⟩
            rw [← Function.iterate_add_apply, add_comm k, hmk]
            exact hR
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, zero_add] at hc
        obtain ⟨c', hc', rfl⟩ := exists_of_mem_support_mul_X hc
        rcases ih.apply_one_one c' hc' with rfl | ⟨g, hg, m, m', k, hm, hmk, hm', rfl⟩
        · exact Or.inl (strandCount_succ l s n).symm
        · exact Or.inr ⟨g, hg, m, m', k + 1, hm, by omega, hm',
            by rw [hext m' k hmk, add_assoc]⟩

/-- **The exponents of the trace along a closed strand** are sums of segments or the whole
curve. -/
theorem mem_support_trace_transportPoly {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) {N : ℕ}
    (h : l.next^[N] s = s) {c : E →₀ ℕ} (hc : c ∈ (transportPoly l s N).trace.support) :
    c ∈ segments l ∨ c = strandCount l s N := by
  rw [Matrix.trace_fin_two] at hc
  rcases Finset.mem_union.1 (MvPolynomial.support_add hc) with h1 | h1
  · exact Or.inl ((transportShape l hs N).apply_zero_zero c h1)
  · rcases (transportShape l hs N).apply_one_one c h1 with
      h2 | ⟨g, hg, m, m', k, hm, hmk, hm', rfl⟩
    · exact Or.inr h2
    · refine Or.inl ?_
      have h3 : l.next^[k] (l.next^[m'] s) = s := by
        rw [← Function.iterate_add_apply, add_comm k, hmk, h]
      have h4 : strandCount l (l.next^[m'] s) (k + m + 1) =
          strandCount l (l.next^[m'] s) k + strandCount l s (m + 1) := by
        rw [add_assoc, strandCount_add, h3]
      rw [show strandCount l s (m + 1) + g + strandCount l (l.next^[m'] s) k =
        g + strandCount l (l.next^[m'] s) (k + m + 1) by rw [h4]; abel]
      refine add_mem hg (AddSubmonoid.subset_closure
        ⟨_, iterate_mem_strands l m' hs, k + m, hm', ?_, rfl⟩)
      rw [add_comm k m, Function.iterate_add_apply, h3]
      exact hm

end Shape

/-- At the constant terms the product along at least one strand is the first row of a matrix
whose first entry is `1`. -/
theorem constantCoeff_transportPoly (s : (E × Bool) × ℕ) (n : ℕ) :
    MvPolynomial.constantCoeff (transportPoly l s (n + 1) 0 0) = 1 ∧
      MvPolynomial.constantCoeff (transportPoly l s (n + 1) 1 0) = 0 ∧
      MvPolynomial.constantCoeff (transportPoly l s (n + 1) 1 1) = 0 := by
  induction n with
  | zero =>
    simp only [transportPoly, one_mul, stepPoly]
    split_ifs <;> simp
  | succ n ih =>
    rw [transportPoly]
    unfold stepPoly
    split_ifs <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2.1, ih.2.2]

end ConjectureProofs.FGDuality.IA
