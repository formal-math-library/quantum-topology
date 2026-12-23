import Canon.ColoredJones.BrokenQuantumTrace
import Canon.Lemmas.ColoredJones.OneColour
import Canon.Lemmas.ColoredJones.ColouredBraidRep
import Canon.Lemmas.ColoredJones.TrefoilThree

/-!
# Tests for the broken quantum trace of a braid

The broken quantum trace is computed for the trivial braids on one and two strands, the two
kinks, the trefoil and a crossing of two strands of different colours.  For strands of one
colour `N` it is the normalised coloured Jones polynomial of the closed braid up to the power of
`T` of the framing and of the open strand, and the quantum trace is `[N] v ^ (N - 1)` times it.
The function `J_β'` is shown to be the restriction of the broken quantum trace to the diagonal,
as a function of one colour for each cycle of the permutation of the braid.
-/

namespace ColoredJones

open LaurentPolynomial

/-! ### The broken quantum trace -/

/-- The operator of a word of one letter has the entries of the letter. -/
theorem tau_singleton_apply {m : ℕ} (g : Fin (m - 1) × Bool) (n a b : Fin m → ℕ)
    (ha : a ∈ states n) : tau [g] n a b = letterEntry g n a b := by
  rw [tau, colourAfter, Finset.sum_eq_single a]
  · rw [tau, if_pos rfl, one_mul]
  · intro c _ hc
    rw [tau, if_neg (Ne.symm hc), zero_mul]
  · intro h
    exact absurd ha h

/-- The broken quantum trace of the trivial braid: the sum of the entries of `K⁻¹` over the
label tuples whose first label is `0`. -/
theorem brokenQuantumTrace_nil_eq {m : ℕ} [NeZero m] (n : Fin m → ℕ) :
    brokenQuantumTrace [] n = ∑ a ∈ states n with ∀ i : Fin m, i.val = 0 → a i = 0,
      T (-(2 * ∑ i, ((n i : ℤ) - 1 - 2 * (a i : ℤ)))) := by
  rw [brokenQuantumTrace, colourAfter]
  refine Finset.sum_congr ?_ fun a _ => ?_
  · ext a
    simp only [Finset.mem_filter]
    tauto
  · rw [tau, if_pos rfl, one_mul]

/-- When all strands carry the colour `N`, the broken quantum trace is the sum, over the
labellings `a` of the strands by `0, …, N - 1` with first label `0`, of the diagonal entries of
the matrix of the braid times the entries of `K⁻¹`. -/
theorem brokenQuantumTrace_const_eq_sum (N m : ℕ) [NeZero m] (w : List (Fin (m - 1) × Bool)) :
    brokenQuantumTrace w (fun _ : Fin m => N) =
      ∑ a : Fin m → Fin N,
        if ∀ j : Fin m, j.val = 0 → (a j).val = 0 then
          braidMatrix N m w a a * T (-(2 * ∑ i, ((N : ℤ) - 1 - 2 * ((a i : ℕ) : ℤ))))
        else 0 := by
  rw [brokenQuantumTrace, Finset.sum_filter, colourAfter_const, states,
    sum_piFinset_range_eq_sum_fin]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hmem : (fun i => ((a i : Fin N) : ℕ)) ∈
      Fintype.piFinset (fun _ : Fin m => Finset.range N) := by
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_range.2 (a i).isLt
  simp only [hmem, and_true]
  rw [tau_const_eq_braidMatrix]

/-- **The broken quantum trace of a braid with strands of one colour is the normalised coloured
Jones polynomial of its closure, with the framing and the open strand put back**: for a word
`w` on `m + 1` strands of colour `N`, with exponent sum `e`, it is
`v ^ (-(N - 1)) T ^ (-(N² - 1) e)` times the polynomial `ColoredJones.normalized N (m + 1) w`,
which has the value `1` on the unknot. -/
theorem brokenQuantumTrace_const_succ (N m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) :
    brokenQuantumTrace w (fun _ : Fin (m + 1) => N) =
      T (-(2 * ((N : ℤ) - 1))) * (T (-(((N : ℤ) ^ 2 - 1) * wordExponent w)) *
        normalized N (m + 1) w) := by
  rw [normalized_eq_brokenTrace N (Nat.succ_ne_zero m), brokenTrace,
    brokenQuantumTrace_const_eq_sum, ← mul_assoc (T _) (T _), ← mul_assoc, ← T_add, ← T_add,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rw [mul_left_comm, ← T_add]
    congr 2
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    ring
  · rw [mul_zero]

/-- **The quantum trace is `[N] v ^ (N - 1)` times the broken quantum trace** when all strands
carry the colour `N ≥ 1`: closing the first strand multiplies the broken quantum trace by the
quantum integer `[N]`, the value of the unknot, and by the entry `v ^ (N - 1)` of `K` that the
broken quantum trace carries on the open strand. -/
theorem quantumTraceB_const_eq_qInt_mul_brokenQuantumTrace (N m : ℕ) (hN : 1 ≤ N)
    (w : List (Fin (m + 1 - 1) × Bool)) :
    quantumTraceB w (fun _ : Fin (m + 1) => N) =
      QuantumGroup.qInt v N * (T (2 * ((N : ℤ) - 1)) *
        brokenQuantumTrace w (fun _ : Fin (m + 1) => N)) := by
  rw [quantumTrace_const_succ N m hN, brokenQuantumTrace_const_succ, ← mul_assoc (T _) (T _),
    ← T_add]
  have h : 2 * ((N : ℤ) - 1) + -(2 * ((N : ℤ) - 1)) = 0 := by ring
  rw [h, T_zero, one_mul]

/-- The trivial braid on one strand of colour `N ≥ 1`: the only label tuple with first label
`0` is `(0)`, and the broken quantum trace is the entry `v ^ (-(N - 1))` of `K⁻¹`. -/
theorem brokenQuantumTrace_unknot (N : ℕ) (hN : 1 ≤ N) :
    brokenQuantumTrace (m := 1) [] (fun _ => N) = T (-(2 * ((N : ℤ) - 1))) := by
  rw [brokenQuantumTrace_const_eq_sum,
    Finset.sum_eq_single (fun _ => (⟨0, hN⟩ : Fin N))]
  · have hnil : braidMatrix N 1 [] = 1 := by
      simp [braidMatrix, YangBaxter.wordMatrix]
    rw [if_pos (fun _ _ => rfl), hnil, Matrix.one_apply_eq, one_mul]
    simp
  · intro a _ ha
    rw [if_neg]
    intro h
    apply ha
    funext j
    exact Fin.ext (h j (by omega))
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The trivial braid on one strand of colour `2` has the broken quantum trace `v⁻¹ = T⁻²`. -/
theorem brokenQuantumTrace_unknot_two :
    brokenQuantumTrace (m := 1) [] ![2] = T (-2) := by
  have h : (![2] : Fin 1 → ℕ) = fun _ => 2 := by
    funext i
    simp
  rw [h, brokenQuantumTrace_unknot 2 one_le_two]
  norm_num

/-- A strand of colour `0` carries the zero module: the broken quantum trace is `0`. -/
theorem brokenQuantumTrace_unknot_zero :
    brokenQuantumTrace (m := 1) [] ![0] = 0 := by
  have h : (![0] : Fin 1 → ℕ) = fun _ => 0 := by
    funext i
    simp
  rw [h, brokenQuantumTrace_const_eq_sum]
  exact Finset.sum_of_isEmpty _

/-- The broken quantum trace is not the quantum trace: on the trivial braid on one strand of
colour `2` the quantum trace is `[2] = v + v⁻¹`. -/
theorem brokenQuantumTrace_unknot_two_ne_quantumTraceB :
    brokenQuantumTrace (m := 1) [] ![2] ≠ quantumTraceB (m := 1) [] ![2] := by
  have h : (![2] : Fin 1 → ℕ) = fun _ => 2 := by
    funext i
    simp
  rw [brokenQuantumTrace_unknot_two, h, quantumTrace_const_one_nil]
  have h2 : QuantumGroup.qInt v ((2 : ℕ) : ℤ) = T 2 + T (-2) := by
    rw [Nat.cast_ofNat, QuantumGroup.qInt_two]
    rfl
  rw [h2]
  intro h3
  have h4 : (T 2 : LaurentPolynomial ℤ) = 0 := by simpa using h3
  exact (isUnit_T 2).ne_zero h4

/-- The trivial braid on two strands of colours `1` and `2`: the first strand carries `e_0`,
the second strand is traced, and the broken quantum trace is `[2] = v + v⁻¹`. -/
theorem brokenQuantumTrace_nil_one_two :
    brokenQuantumTrace (m := 2) [] ![1, 2] = T 2 + T (-2) := by
  have hfilter : ((states ![1, 2]).filter fun a : Fin 2 → ℕ =>
      ∀ i : Fin 2, i.val = 0 → a i = 0) = {![0, 0], ![0, 1]} := by
    decide
  rw [brokenQuantumTrace_nil_eq, hfilter, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [Fin.sum_univ_two, add_comm]

/-- The trivial braid on two strands of colours `2` and `1`: it is the first strand that is
not traced, so that the broken quantum trace is `v⁻¹`, not the `[2]` of the colours `1`, `2`. -/
theorem brokenQuantumTrace_nil_two_one :
    brokenQuantumTrace (m := 2) [] ![2, 1] = T (-2) := by
  have hfilter : ((states ![2, 1]).filter fun a : Fin 2 → ℕ =>
      ∀ i : Fin 2, i.val = 0 → a i = 0) = {![0, 0]} := by
    decide
  rw [brokenQuantumTrace_nil_eq, hfilter, Finset.sum_singleton]
  simp [Fin.sum_univ_two]

/-- The unknot as the closure of a braid on one strand has the normalised polynomial `1`. -/
theorem normalized_unknot (N : ℕ) (hN : 1 ≤ N) : normalized N 1 [] = 1 := by
  have h := brokenQuantumTrace_const_succ N 0 []
  rw [brokenQuantumTrace_unknot N hN] at h
  have he : wordExponent ([] : List (Fin (0 + 1 - 1) × Bool)) = 0 := rfl
  rw [he, mul_zero, neg_zero, T_zero, one_mul] at h
  have h2 := congrArg (fun x => T (2 * ((N : ℤ) - 1)) * x) h
  simp only [← mul_assoc, ← T_add] at h2
  simpa using h2.symm

/-- The positive kink `σ₀` on two strands of colour `2`: the broken quantum trace is
`v⁻¹ T⁻³ = T⁻⁵`, the value `v⁻¹` of the trivial braid on one strand times the factor `T⁻³` of
a positive kink. -/
theorem brokenQuantumTrace_positive_kink :
    brokenQuantumTrace (m := 2) [(0, true)] ![2, 2] = T (-5) := by
  have h : (![2, 2] : Fin 2 → ℕ) = fun _ => 2 := by
    funext i
    fin_cases i <;> rfl
  have hw : ([(0, true)] : List (Fin (2 - 1) × Bool)) = stabWord (m := 0) [] true := rfl
  have he : wordExponent (stabWord (m := 0) [] true) = 1 := rfl
  rw [h, hw, brokenQuantumTrace_const_succ 2 1, normalized_stabWord,
    normalized_unknot 2 one_le_two, he, mul_one, ← T_add]
  norm_num

/-- The negative kink `σ₀⁻¹` on two strands of colour `2`: the broken quantum trace is
`v⁻¹ T³ = T`. -/
theorem brokenQuantumTrace_negative_kink :
    brokenQuantumTrace (m := 2) [(0, false)] ![2, 2] = T 1 := by
  have h : (![2, 2] : Fin 2 → ℕ) = fun _ => 2 := by
    funext i
    fin_cases i <;> rfl
  have hw : ([(0, false)] : List (Fin (2 - 1) × Bool)) = stabWord (m := 0) [] false := rfl
  have he : wordExponent (stabWord (m := 0) [] false) = -1 := rfl
  rw [h, hw, brokenQuantumTrace_const_succ 2 1, normalized_stabWord,
    normalized_unknot 2 one_le_two, he, mul_one, ← T_add]
  norm_num

/-- The right-handed trefoil `σ₀³` with both strands of colour `3`: the broken quantum trace is
`v⁻² T⁻²⁴` times the coloured Jones polynomial `q² + q⁵ - q⁷ + q⁸ - q⁹ - q¹⁰ + q¹¹` of the
trefoil, where `q = T⁴`. -/
theorem brokenQuantumTrace_trefoil_three :
    brokenQuantumTrace (m := 2) [(0, true), (0, true), (0, true)] ![3, 3] =
      T (-20) + T (-8) - 1 + T 4 - T 8 - T 12 + T 16 := by
  have h : (![3, 3] : Fin 2 → ℕ) = fun _ => 3 := by
    funext i
    fin_cases i <;> rfl
  have he : wordExponent ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)) = 3 :=
    rfl
  rw [h, brokenQuantumTrace_const_succ 3 1, normalized_three_trefoil, he]
  simp only [mul_add, mul_sub, ← T_add]
  norm_num

/-- The crossing `σ₀⁻¹` of two strands of colours `1` and `2`, off the diagonal: the target is
`V(2) ⊗ V(1)`, so that of the two label tuples `(0, 0)` and `(0, 1)` of the source with first
label `0` only `(0, 0)` labels a basis vector of the target, and the broken quantum trace is
its entry `v⁻¹`. -/
theorem brokenQuantumTrace_inverse_generator_one_two :
    brokenQuantumTrace (m := 2) [(0, false)] ![1, 2] = T (-2) := by
  have hfilter : ((states ![1, 2]).filter fun a : Fin 2 → ℕ =>
      (∀ i : Fin 2, i.val = 0 → a i = 0) ∧
        a ∈ states (colourAfter [((0 : Fin (2 - 1)), false)] ![1, 2])) = {![0, 0]} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_singleton, mem_states_iff, Fin.forall_fin_two,
      colourAfter, leftStrand, rightStrand, Function.comp_apply]
    constructor
    · rintro ⟨⟨h0, h1⟩, ⟨h2, -⟩, h3, h4⟩
      funext i
      fin_cases i
      · simpa using h2
      · have : a 1 < 1 := by simpa using h4
        simpa using this
    · rintro rfl
      simp
  rw [brokenQuantumTrace, hfilter, Finset.sum_singleton, tau_singleton_apply]
  · simp [letterEntry, leftStrand, rightStrand, crossingMinus, coeffMinus, braceProduct]
  · simp [mem_states_iff, Fin.forall_fin_two]

/-- The entry of `σ₀⁻¹` on strands of colours `1` and `2` at the label tuple `(0, 1)`, which
labels no basis vector of the target `V(2) ⊗ V(1)`, is not zero in the formula of the braiding
operator: the broken quantum trace leaves it out. -/
theorem tau_inverse_generator_one_two_outside :
    tau (m := 2) [(0, false)] ![1, 2] ![0, 1] ![0, 1] = 1 - T (-4) := by
  rw [tau_singleton_apply]
  · have h : letterEntry (m := 2) (0, false) ![1, 2] ![0, 1] ![0, 1] =
        (T 2 - T (-2)) * T (-2) := by
      simp [letterEntry, leftStrand, rightStrand, crossingMinus, coeffMinus, braceProduct]
    rw [h, sub_mul, ← T_add, ← T_add]
    norm_num
  · simp [mem_states_iff, Fin.forall_fin_two]

/-! ### The function `J_β'` -/

/-- The diagonal: the colours of the strands are the same at the end of the word as at the
start exactly when `n (β̄ i) = n i` for all positions `i`, where `β̄` is the permutation of the
braid of the word. -/
theorem colourAfter_eq_self_iff {m : ℕ} (w : List (Fin (m - 1) × Bool)) (n : Fin m → ℕ) :
    colourAfter w n = n ↔
      ∀ i, n (Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk w)) i) = n i := by
  rw [colourAfter_eq_comp_toPerm]
  constructor
  · intro h i
    have h2 := congrFun h (Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk w)) i)
    simp only [Function.comp_apply, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at h2
    exact h2.symm
  · intro h
    funext i
    have h2 := h ((Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk w)))⁻¹ i)
    simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h2
    simp only [Function.comp_apply, Equiv.Perm.coe_inv]
    exact h2.symm

/-- A colouring of the cycles gives a colouring of the strands that lies on the diagonal. -/
theorem colourAfter_cycleColouring {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (c : Quotient (Equiv.Perm.SameCycle.setoid
      (Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk w)))) → ℕ) :
    colourAfter w (fun i => c (Quotient.mk _ i)) = fun i => c (Quotient.mk _ i) := by
  rw [colourAfter_eq_self_iff]
  intro i
  congr 1
  exact Quotient.sound ((Equiv.Perm.sameCycle_apply_left).2 (Equiv.Perm.SameCycle.refl _ i))

/-- A colouring of the strands on the diagonal is constant along the cycles of the permutation
of the braid. -/
theorem eq_of_sameCycle_of_colourAfter_eq {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (n : Fin m → ℕ) (hn : colourAfter w n = n) {i j : Fin m}
    (hij : (Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk w))).SameCycle i j) :
    n i = n j := by
  rw [colourAfter_eq_self_iff] at hn
  have key : ∀ k : ℤ, ∀ i,
      n ((Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk w)) ^ k) i) = n i := by
    intro k
    induction k with
    | zero => intro i; rw [zpow_zero, Equiv.Perm.one_apply]
    | succ k ih =>
      intro i
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hn]
    | pred k ih =>
      intro i
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
      have h2 := hn ((Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk w)))⁻¹ i)
      simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h2
      simp only [Equiv.Perm.coe_inv]
      exact h2.symm
  obtain ⟨k, rfl⟩ := hij
  exact (key k i).symm

/-- **`J_β'` is the restriction of the broken quantum trace to the diagonal**: every colouring
`n` of the strands on the diagonal comes from exactly one colouring `c` of the cycles of the
permutation of the braid, and `J_β'` at `c` is the broken quantum trace at `n`. -/
theorem existsUnique_brokenJonesFunction_eq {m : ℕ} [NeZero m] (w : List (Fin (m - 1) × Bool))
    (n : Fin m → ℕ) (hn : colourAfter w n = n) :
    ∃! c : Quotient (Equiv.Perm.SameCycle.setoid
        (Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk w)))) → ℕ,
      (∀ i, c (Quotient.mk _ i) = n i) ∧ brokenJonesFunction w c = brokenQuantumTrace w n := by
  refine ⟨Quotient.lift n fun i j hij => eq_of_sameCycle_of_colourAfter_eq w n hn hij,
    ⟨fun i => rfl, rfl⟩, ?_⟩
  rintro c ⟨hc, -⟩
  funext x
  induction x using Quotient.inductionOn with
  | _ i => exact hc i

/-- The two strands of the braid `σ₀` on two strands lie in one cycle of its permutation. -/
theorem sameCycle_generator (x y : Fin 2) :
    (Braid.BraidGroup.toPerm 2 (Braid.BraidGroup.mk 2
      (FreeGroup.mk [((0 : Fin (2 - 1)), true)]))).SameCycle x y := by
  have h1 : FreeGroup.mk [((0 : Fin (2 - 1)), true)] = FreeGroup.of 0 := rfl
  have h2 : Braid.BraidGroup.toPerm 2 (Braid.BraidGroup.mk 2
      (FreeGroup.mk [((0 : Fin (2 - 1)), true)])) = Equiv.swap 0 1 := by
    rw [h1, Braid.BraidGroup.mk_of, Braid.BraidGroup.toPerm, Braid.BraidGroup.lift_σ]
    rfl
  rw [h2]
  fin_cases x <;> fin_cases y
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact ⟨1, by simp⟩
  · exact ⟨1, by simp⟩
  · exact Equiv.Perm.SameCycle.refl _ _

/-- The braid `σ₀` on two strands closes to a knot: its permutation has one cycle, and `J_β'`
is a function of one variable. -/
theorem subsingleton_cycles_generator :
    Subsingleton (Quotient (Equiv.Perm.SameCycle.setoid
      (Braid.BraidGroup.toPerm 2 (Braid.BraidGroup.mk 2
        (FreeGroup.mk [((0 : Fin (2 - 1)), true)]))))) := by
  refine ⟨fun x y => ?_⟩
  induction x using Quotient.inductionOn with
  | _ i =>
    induction y using Quotient.inductionOn with
    | _ j => exact Quotient.sound (sameCycle_generator i j)

/-- The trivial braid on `m` strands has `m` cycles, one for each strand: `J_β'` is a function
of `m` variables. -/
theorem cycles_nil_injective (m : ℕ) :
    Function.Injective (fun i : Fin m => (Quotient.mk (Equiv.Perm.SameCycle.setoid
      (Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m
        (FreeGroup.mk ([] : List (Fin (m - 1) × Bool)))))) i)) := by
  intro i j h
  have h2 := Quotient.exact h
  have h1 : FreeGroup.mk ([] : List (Fin (m - 1) × Bool)) = 1 := rfl
  change Equiv.Perm.SameCycle _ i j at h2
  rw [h1, map_one, map_one] at h2
  exact Equiv.Perm.sameCycle_one.1 h2

/-- The trivial braid on one strand: `J_β'` at the colour `N ≥ 1` is `v ^ (-(N - 1))`. -/
theorem brokenJonesFunction_unknot (N : ℕ) (hN : 1 ≤ N) :
    brokenJonesFunction (m := 1) [] (fun _ => N) = T (-(2 * ((N : ℤ) - 1))) :=
  brokenQuantumTrace_unknot N hN

/-- The trivial braid on one strand of colour `2`: `J_β'` is `v⁻¹ = T⁻²`. -/
theorem brokenJonesFunction_unknot_two :
    brokenJonesFunction (m := 1) [] (fun _ => 2) = T (-2) := by
  rw [brokenJonesFunction_unknot 2 one_le_two]
  norm_num

/-- The right-handed trefoil `σ₀³`, a knot: `J_β'` at the colour `3` is `v⁻² T⁻²⁴` times the
coloured Jones polynomial of the trefoil. -/
theorem brokenJonesFunction_trefoil_three :
    brokenJonesFunction (m := 2) [(0, true), (0, true), (0, true)] (fun _ => 3) =
      T (-20) + T (-8) - 1 + T 4 - T 8 - T 12 + T 16 := by
  have h : (![3, 3] : Fin 2 → ℕ) = fun _ => 3 := by
    funext i
    fin_cases i <;> rfl
  rw [← brokenQuantumTrace_trefoil_three, h]
  rfl

/-- **The quantum trace on the diagonal of one colour is `[N] v ^ (N - 1) J_β'`**: for a braid
word on `m + 1` strands and the colour `N ≥ 1` on all cycles. -/
theorem quantumTraceB_const_eq_qInt_mul_brokenJonesFunction (N m : ℕ) (hN : 1 ≤ N)
    (w : List (Fin (m + 1 - 1) × Bool)) :
    quantumTraceB w (fun _ : Fin (m + 1) => N) =
      QuantumGroup.qInt v N * (T (2 * ((N : ℤ) - 1)) * brokenJonesFunction w (fun _ => N)) :=
  quantumTraceB_const_eq_qInt_mul_brokenQuantumTrace N m hN w

end ColoredJones
