import Canon.ColoredJones.BraidJonesFunction
import Canon.ColoredJones.BrokenQuantumTrace.Sanity
import Canon.ColoredJones.LinkFunction.Sanity
import Canon.ColoredJones.StateSum.Sanity

/-!
# Tests for the function `J_β` of a braid

* The diagonal: a colouring of the cycles of the permutation `β̄` gives a colouring of the
  strands with `n (β̄ i) = n i` for all `i`, every such colouring of the strands comes from
  exactly one colouring of the cycles, and `J_β` takes there the value of the quantum trace; on
  the diagonal this is the sum of the diagonal entries of `τ(β) K⁻¹`, source and target of
  `τ(β)` being the same.
* The number of variables: the trivial braid on `m` strands has `m` cycles, every colouring of
  its strands is on the diagonal, and `J_β` is the product of the quantum integers of the `m`
  colours; one crossing of two strands has one cycle, and `J_β` is a function of the colour of
  that cycle alone, `T^(∓(N² - 1)) [N]`; the square of the generator, which closes to the Hopf
  link, has two cycles, and the colours `2` and `3` on them give `[6]`.
* Values: `[N]` for the trivial braid on one strand, `v + v⁻¹` at the colour `2`; the kinks and
  the trefoil `σ₀³` at the colour `2`; the Hopf link at the colours `(2, 2)`; `1` when all
  cycles carry the colour `1`, `0` when some cycle carries the colour `0`, and `1` on no
  strand.
* `J_β` depends only on the braid of the word.  It is not the function `J_β'` of the broken
  quantum trace, but `[N] v^(N - 1)` times it when all cycles carry the colour `N`, and it
  sees the framing: the two kinks get different values.
* The closure: for a closed braid of the word with its blackboard framing, whose component
  `c k` closes the strand in position `k`, a function `J` of the colours of the components is
  the coloured Jones function of this framed link exactly when `J n` is `J_β` at the colours
  that `n` gives to the cycles; every braid word has such a closed braid.
-/

namespace ColoredJones

open LaurentPolynomial

/-! ### The restriction to the diagonal -/

/-- A colouring of the strands that comes from a colouring of the cycles lies on the diagonal:
the strands in the positions `i` and `β̄ i` carry the same colour. -/
theorem cycleColouring_apply_toPerm {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (c : Quotient (Equiv.Perm.SameCycle.setoid
      (Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk w)))) → ℕ) (i : Fin m) :
    c (Quotient.mk _ (Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk w)) i)) =
      c (Quotient.mk _ i) :=
  congrArg c (Quotient.sound
    ((Equiv.Perm.sameCycle_apply_left).2 (Equiv.Perm.SameCycle.refl _ i)))

/-- **`J_β` is the restriction of the quantum trace to the diagonal**: every colouring `n` of
the strands with `n (β̄ i) = n i` for all positions `i` comes from exactly one colouring `c` of
the cycles of the permutation `β̄` of the braid, and `J_β` at `c` is the quantum trace at `n`. -/
theorem existsUnique_braidJonesFunction_eq {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (n : Fin m → ℕ)
    (hn : ∀ i, n (Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk w)) i) = n i) :
    ∃! c : Quotient (Equiv.Perm.SameCycle.setoid
        (Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk w)))) → ℕ,
      (∀ i, c (Quotient.mk _ i) = n i) ∧ braidJonesFunction w c = quantumTraceB w n := by
  have hn' : colourAfter w n = n := (colourAfter_eq_self_iff w n).2 hn
  refine ⟨Quotient.lift n fun i j hij => eq_of_sameCycle_of_colourAfter_eq w n hn' hij,
    ⟨fun i => rfl, rfl⟩, ?_⟩
  rintro c ⟨hc, -⟩
  funext x
  induction x using Quotient.inductionOn with
  | _ i => exact hc i

/-- `J_β` is the quantum trace `ColoredJones.quantumTraceB` at the colouring of the strands by
the colours of their cycles. -/
theorem braidJonesFunction_eq_quantumTraceB {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (c : Quotient (Equiv.Perm.SameCycle.setoid
      (Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk w)))) → ℕ) :
    braidJonesFunction w c = quantumTraceB w fun i => c (Quotient.mk _ i) :=
  rfl

/-- **On the diagonal `J_β` is the trace of `τ(β) K⁻¹`**: for a colouring of the cycles the
colours come back to their places at the end of the word, the target of `τ(β)` is its source,
and `J_β` is the sum of the diagonal entries of `τ(β) K⁻¹`; the action on Verma modules, which
the quantum trace uses off the diagonal, plays no part. -/
theorem braidJonesFunction_eq_sum_tau {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (c : Quotient (Equiv.Perm.SameCycle.setoid
      (Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk w)))) → ℕ) :
    braidJonesFunction w c = ∑ a ∈ states (fun i => c (Quotient.mk _ i)),
      tau w (fun i => c (Quotient.mk _ i)) a a *
        T (-(2 * ∑ i, ((c (Quotient.mk _ i) : ℤ) - 1 - 2 * (a i : ℤ)))) :=
  quantumTraceB_eq_sum_tau w _ (colourAfter_cycleColouring w c)

/-! ### The number of variables -/

/-- The permutation of the trivial braid is the identity. -/
theorem toPerm_nil (m : ℕ) :
    Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m
      (FreeGroup.mk ([] : List (Fin (m - 1) × Bool)))) = 1 := by
  have h1 : FreeGroup.mk ([] : List (Fin (m - 1) × Bool)) = 1 := rfl
  rw [h1, map_one, map_one]

/-- The permutation of one crossing of two strands, of either sign, exchanges the two
positions. -/
theorem toPerm_crossing (s : Bool) :
    Braid.BraidGroup.toPerm 2 (Braid.BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), s)])) =
      Equiv.swap 0 1 := by
  have h2 : Braid.BraidGroup.toPerm 2 (Braid.BraidGroup.mk 2 (FreeGroup.of (0 : Fin (2 - 1)))) =
      Equiv.swap 0 1 := by
    rw [Braid.BraidGroup.mk_of, Braid.BraidGroup.toPerm, Braid.BraidGroup.lift_σ]
    rfl
  cases s with
  | true => exact h2
  | false =>
    have h1 : FreeGroup.mk [((0 : Fin (2 - 1)), false)] = (FreeGroup.of 0)⁻¹ := rfl
    rw [h1, map_inv, map_inv, h2, Equiv.swap_inv]

/-- **The trivial braid: `m` variables.**  On the trivial braid on `m` strands every colouring
`n` of the strands is on the diagonal: it comes from a colouring of the `m` cycles, at which
`J_β` is the product of the quantum integers `[n i]`, the value of the unlink of `m` components
with these colours. -/
theorem exists_braidJonesFunction_nil {m : ℕ} (n : Fin m → ℕ) :
    ∃ c, braidJonesFunction ([] : List (Fin (m - 1) × Bool)) c =
        ∏ i, QuantumGroup.qInt v (n i) ∧ ∀ i, c (Quotient.mk _ i) = n i := by
  obtain ⟨c, ⟨hc, hJ⟩, -⟩ := existsUnique_braidJonesFunction_eq
    ([] : List (Fin (m - 1) × Bool)) n (fun i => by rw [toPerm_nil, Equiv.Perm.one_apply])
  exact ⟨c, hJ.trans (quantumTrace_nil_eq n), hc⟩

/-- The trivial braid on `m` strands: `J_β` at a colouring `c` of the cycles is the product of
the quantum integers of the colours of the `m` strands. -/
theorem braidJonesFunction_nil {m : ℕ} :
    ∀ c, braidJonesFunction ([] : List (Fin (m - 1) × Bool)) c =
      ∏ i, QuantumGroup.qInt v (c (Quotient.mk _ i)) :=
  fun _ => quantumTrace_nil_eq _

/-- **One crossing: one variable.**  The two strands of the braid `σ₀^{±1}` on two strands lie
in one cycle, and `J_β` is a function of the colour `N` of this cycle alone: the closure is an
unknot with one kink, and the value is `T^(-(N² - 1)) [N]` for the generator and
`T^(N² - 1) [N]` for its inverse. -/
theorem braidJonesFunction_kink (s : Bool) :
    ∀ c, braidJonesFunction (m := 2) [(0, s)] c =
      T (-(((c (Quotient.mk _ 0) : ℤ) ^ 2 - 1) * (bif s then 1 else -1))) *
        QuantumGroup.qInt v (c (Quotient.mk _ 0)) := by
  intro c
  have h01 : (Braid.BraidGroup.toPerm 2 (Braid.BraidGroup.mk 2
      (FreeGroup.mk [((0 : Fin (2 - 1)), s)]))).SameCycle 0 1 := by
    rw [toPerm_crossing]
    exact ⟨1, by simp⟩
  have hconst : (fun i : Fin 2 => c (Quotient.mk _ i)) = fun _ => c (Quotient.mk _ 0) := by
    funext i
    fin_cases i
    · rfl
    · exact congrArg c (Quotient.sound h01.symm)
  rw [braidJonesFunction_eq_quantumTraceB, hconst]
  exact quantumTrace_kink _ s

/-- **The Hopf link: two variables.**  The square of the generator on two strands has the
identity permutation and two cycles, which close to the two components of a Hopf link.  There
is a colouring of the cycles with the colour `2` on the cycle of the first position and `3` on
the cycle of the second, and `J_β` has there the value `[6]`. -/
theorem exists_braidJonesFunction_hopf_two_three :
    ∃ c, braidJonesFunction (m := 2) [(0, true), (0, true)] c =
        T 10 + T 6 + T 2 + T (-2) + T (-6) + T (-10) ∧
      c (Quotient.mk _ 0) = 2 ∧ c (Quotient.mk _ 1) = 3 := by
  obtain ⟨c, ⟨hc, hJ⟩, -⟩ := existsUnique_braidJonesFunction_eq (m := 2)
    [(0, true), (0, true)] ![2, 3]
    ((colourAfter_eq_self_iff _ _).1 (colourAfter_pair_pair _ _ 2 3))
  exact ⟨c, hJ.trans quantumTrace_hopf_two_three, hc 0, hc 1⟩

/-- The Hopf link with the colour `2` on both cycles gets `[4]`. -/
theorem exists_braidJonesFunction_hopf_two_two :
    ∃ c, braidJonesFunction (m := 2) [(0, true), (0, true)] c =
        T 6 + T 2 + T (-2) + T (-6) ∧
      c (Quotient.mk _ 0) = 2 ∧ c (Quotient.mk _ 1) = 2 := by
  obtain ⟨c, ⟨hc, hJ⟩, -⟩ := existsUnique_braidJonesFunction_eq (m := 2)
    [(0, true), (0, true)] ![2, 2]
    ((colourAfter_eq_self_iff _ _).1 (colourAfter_pair_pair _ _ 2 2))
  exact ⟨c, hJ.trans quantumTrace_hopf_two_two, hc 0, hc 1⟩

/-! ### Values -/

/-- The trivial braid on one strand closes to the unknot with the framing `0`: `J_β` at the
colour `N` is the quantum integer `[N]`. -/
theorem braidJonesFunction_unknot (N : ℕ) :
    braidJonesFunction (m := 1) [] (fun _ => N) = QuantumGroup.qInt v N := by
  rw [braidJonesFunction_nil]
  simp

/-- The trivial braid on one strand at the colour `2`: `J_β` is `[2] = v + v⁻¹`. -/
theorem braidJonesFunction_unknot_two :
    braidJonesFunction (m := 1) [] (fun _ => 2) = T 2 + T (-2) := by
  have h : (![2] : Fin 1 → ℕ) = fun _ => 2 := by
    funext i
    simp
  rw [← quantumTrace_unknot_two, h]
  rfl

/-- The kinks at the colour `2`: the generator on two strands gets `v^{-3/2} [2]` and its
inverse `v^{3/2} [2]`. -/
theorem braidJonesFunction_kinks_two :
    braidJonesFunction (m := 2) [(0, true)] (fun _ => 2) = T (-3) * (T 2 + T (-2)) ∧
      braidJonesFunction (m := 2) [(0, false)] (fun _ => 2) = T 3 * (T 2 + T (-2)) := by
  have h : (![2, 2] : Fin 2 → ℕ) = fun _ => 2 := by
    funext i
    fin_cases i <;> rfl
  have h2 := (And.intro quantumTrace_positive_kink quantumTrace_negative_kink)
  rw [h] at h2
  exact h2

/-- The braid `σ₀³` on two strands closes to a right-handed trefoil with the framing `3`: at
the colour `2`, `J_β` is the factor `v^{-9/2}` of the framing times `[2]` times the Jones
polynomial `q + q³ - q⁴`, `q = T⁴`. -/
theorem braidJonesFunction_trefoil_two :
    braidJonesFunction (m := 2) [(0, true), (0, true), (0, true)] (fun _ => 2) =
      T (-9) * (T 2 + T (-2)) * (T 4 + T 12 - T 16) := by
  have h : (![2, 2] : Fin 2 → ℕ) = fun _ => 2 := by
    funext i
    fin_cases i <;> rfl
  rw [← quantumTrace_trefoil_two, h]
  rfl

/-- When all cycles carry the colour `1`, the colour of the trivial module, `J_β` is `1`. -/
theorem braidJonesFunction_one {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    braidJonesFunction w (fun _ => 1) = 1 := by
  rw [braidJonesFunction_eq_quantumTraceB]
  exact quantumTrace_colour_one w

/-- A cycle of colour `0` carries the zero module: `J_β` is `0`. -/
theorem braidJonesFunction_eq_zero_of_colour_eq_zero {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (c : Quotient (Equiv.Perm.SameCycle.setoid
      (Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk w)))) → ℕ) (i : Fin m)
    (hi : c (Quotient.mk _ i) = 0) : braidJonesFunction w c = 0 :=
  quantumTrace_eq_zero_of_colour_zero w _ i hi

/-- On no strand there is no cycle to colour, and `J_β` is `1`. -/
theorem braidJonesFunction_no_strand :
    ∀ c, braidJonesFunction (m := 0) [] c = 1 :=
  fun _ => quantumTrace_no_strand _

/-! ### Properties -/

/-- **`J_β` depends only on the braid**: two words that are equal in the braid group have the
same permutation, and their functions agree at colourings of the cycles that give the same
colours to the strands. -/
theorem braidJonesFunction_eq_of_braid_eq {m : ℕ} {w w' : List (Fin (m - 1) × Bool)}
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w'))
    (c : Quotient (Equiv.Perm.SameCycle.setoid
      (Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk w)))) → ℕ)
    (c' : Quotient (Equiv.Perm.SameCycle.setoid
      (Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk w')))) → ℕ)
    (hc : ∀ i, c (Quotient.mk _ i) = c' (Quotient.mk _ i)) :
    braidJonesFunction w c = braidJonesFunction w' c' := by
  have h2 : (fun i => c (Quotient.mk _ i)) = fun i => c' (Quotient.mk _ i) := funext hc
  change quantumTraceB w (fun i => c (Quotient.mk _ i)) =
    quantumTraceB w' (fun i => c' (Quotient.mk _ i))
  rw [h2]
  exact quantumTrace_eq_of_braid_eq_verma h _

/-- A generator followed by its inverse on two strands is the trivial braid: at the colours
`2` and `3` of its two cycles `J_β` is `[2] [3]`, the value of the unlink. -/
theorem exists_braidJonesFunction_generator_inverse :
    ∃ c, braidJonesFunction (m := 2) [(0, true), (0, false)] c =
        QuantumGroup.qInt v 2 * QuantumGroup.qInt v 3 ∧
      c (Quotient.mk _ 0) = 2 ∧ c (Quotient.mk _ 1) = 3 := by
  obtain ⟨c, ⟨hc, hJ⟩, -⟩ := existsUnique_braidJonesFunction_eq (m := 2)
    [(0, true), (0, false)] ![2, 3]
    ((colourAfter_eq_self_iff _ _).1 (colourAfter_pair_pair _ _ 2 3))
  exact ⟨c, hJ.trans (quantumTrace_generator_inverse_eq 2 3 true), hc 0, hc 1⟩

/-- **`J_β` is `[N] v^(N - 1)` times `J_β'`** when all cycles of a braid word on `m + 1`
strands carry the colour `N ≥ 1`: closing the first strand multiplies the function of the
broken quantum trace by the quantum integer `[N]`, the value of the unknot, and by the entry
`v^(N - 1)` of `K` on the open strand. -/
theorem braidJonesFunction_const_eq_qInt_mul_brokenJonesFunction (N m : ℕ) (hN : 1 ≤ N)
    (w : List (Fin (m + 1 - 1) × Bool)) :
    braidJonesFunction w (fun _ => N) =
      QuantumGroup.qInt v N * (T (2 * ((N : ℤ) - 1)) * brokenJonesFunction w (fun _ => N)) := by
  rw [braidJonesFunction_eq_quantumTraceB]
  exact quantumTraceB_const_eq_qInt_mul_brokenJonesFunction N m hN w

/-- `J_β` is not the function `J_β'` of the broken quantum trace: on the trivial braid on one
strand of colour `2` the first is `v + v⁻¹` and the second `v⁻¹`. -/
theorem braidJonesFunction_unknot_two_ne_brokenJonesFunction :
    braidJonesFunction (m := 1) [] (fun _ => 2) ≠ brokenJonesFunction (m := 1) [] (fun _ => 2) := by
  rw [braidJonesFunction_unknot_two, brokenJonesFunction_unknot_two]
  intro h
  have h4 : (T 2 : LaurentPolynomial ℤ) = 0 := by simpa using h
  exact (isUnit_T 2).ne_zero h4

/-- `J_β` sees the framing of the closure: at the colour `2` the generator on two strands and
its inverse, which close to unknots with the framings `1` and `-1`, get different values. -/
theorem braidJonesFunction_kinks_two_ne :
    braidJonesFunction (m := 2) [(0, true)] (fun _ => 2) ≠
      braidJonesFunction (m := 2) [(0, false)] (fun _ => 2) := by
  have h : (![2, 2] : Fin 2 → ℕ) = fun _ => 2 := by
    funext i
    fin_cases i <;> rfl
  have h2 := quantumTrace_kinks_ne
  rw [h] at h2
  rw [braidJonesFunction_eq_quantumTraceB, braidJonesFunction_eq_quantumTraceB]
  exact h2

/-! ### The closure of the braid -/

/-- **`J_β` is the coloured Jones function of the closure of `β`.**  Let `K` be a closed braid
of the word `w` with its blackboard framing, and let `c k` be the number of the component of
`K` that closes the strand in position `k`, so that `c` is constant exactly on the cycles of
the permutation of the strands.  A function `J` of the colours of the components is the
coloured Jones function of the framed link `K` if and only if `J n` is the value of `J_β` at
every colouring `C` of the cycles in which the cycle of `k` has the colour `n (c k)` of its
component. -/
theorem isColoredJonesFunction_iff_braidJonesFunction {m p : ℕ}
    {w : List (Fin (m - 1) × Bool)} {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p}
    (hK : Braid.IsClosedBraid w K.toLink) (hb : K.IsBlackboard) (c : Fin m → Fin p)
    (hc : ∀ k k', c k = c k' ↔ (Braid.strandPerm w).SameCycle k k')
    (hcK : ∀ k : Fin m, ∃ t : ℝ, K.toFun (c k) t = !₂[(m : ℝ) - k, 0, 0])
    (J : (Fin p → ℕ) → ℤ[T;T⁻¹]) :
    IsColoredJonesFunction K J ↔
      ∀ (n : Fin p → ℕ) (C : Quotient (Equiv.Perm.SameCycle.setoid
          (Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk w)))) → ℕ),
        (∀ k, C (Quotient.mk _ k) = n (c k)) → J n = braidJonesFunction w C := by
  have h0 := isColoredJonesFunction_of_isClosedBraid hK hb c hc hcK
  constructor
  · intro h n C hC
    rw [isColoredJonesFunction_unique h h0, braidJonesFunction_eq_quantumTraceB]
    exact congrArg (quantumTraceB w) (funext fun k => (hC k).symm)
  · intro h
    have hJ : J = fun n => quantumTraceB w fun k => n (c k) := by
      funext n
      have hlift : ∀ k k' : Fin m, (Braid.BraidGroup.toPerm m
          (Braid.BraidGroup.mk m (FreeGroup.mk w))).SameCycle k k' → n (c k) = n (c k') := by
        intro k k' hkk'
        have h1 : (Braid.strandPerm w).SameCycle k k' := by
          rw [Braid.strandPerm_eq_toPerm_inv]
          exact Equiv.Perm.sameCycle_inv.2 hkk'
        rw [(hc k k').2 h1]
      rw [h n (Quotient.lift (fun k => n (c k)) hlift) fun k => rfl,
        braidJonesFunction_eq_quantumTraceB]
      rfl
    rw [hJ]
    exact h0

/-- **Every braid word closes to a framed link whose coloured Jones function is `J_β`.**  A
braid word `w` on `m` strands has a closed braid `K` which, with its blackboard framing, has a
coloured Jones function `J`; the component `c k` of `K` closes the strand in position `k`, the
components correspond to the cycles of the permutation of the strands, and `J n` is the value
of `J_β` at the colouring of the cycles in which the cycle of `k` has the colour `n (c k)`. -/
theorem exists_isColoredJonesFunction_eq_braidJonesFunction {m : ℕ}
    (w : List (Fin (m - 1) × Bool)) :
    ∃ (p : ℕ) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p) (c : Fin m → Fin p)
      (J : (Fin p → ℕ) → ℤ[T;T⁻¹]),
      Braid.IsClosedBraid w K.toLink ∧ K.IsBlackboard ∧ Function.Surjective c ∧
        (∀ k k', c k = c k' ↔ (Braid.BraidGroup.toPerm m
          (Braid.BraidGroup.mk m (FreeGroup.mk w))).SameCycle k k') ∧
        IsColoredJonesFunction K J ∧
        ∀ (n : Fin p → ℕ) (C : Quotient (Equiv.Perm.SameCycle.setoid
            (Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk w)))) → ℕ),
          (∀ k, C (Quotient.mk _ k) = n (c k)) → J n = braidJonesFunction w C := by
  obtain ⟨p, K, c, hK, hb, hsurj, hc, hJ⟩ := exists_isColoredJonesFunction w
  refine ⟨p, K, c, _, hK, hb, hsurj, fun k k' => ?_, hJ, fun n C hC => ?_⟩
  · rw [hc, Braid.strandPerm_eq_toPerm_inv]
    exact Equiv.Perm.sameCycle_inv
  · rw [braidJonesFunction_eq_quantumTraceB]
    exact congrArg (quantumTraceB w) (funext fun k => (hC k).symm)

end ColoredJones
