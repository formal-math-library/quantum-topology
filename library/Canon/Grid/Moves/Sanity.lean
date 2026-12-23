/-
Tests for the grid moves: examples, non-examples, counts and invariance of the number of
components.
-/
import Canon.Grid.Moves
import Canon.Lemmas.Grid.Diagram
import Canon.Lemmas.Grid.StabilizationSlide
import Canon.Lemmas.Grid.Transpose
import Mathlib.Logic.Relation

/-!
# Tests for the grid moves

The examples are the two diagrams of grid number `2` (both draw the unknot), the diagram of grid
number `3` with `O = (0 1)` and `X = (0 2)`, the diagram of the Hopf link with `O = 1` and
`X i = i + 2` of grid number `4`, the diagram of the two-component unlink with `O = 1` and
`X = (0 1)(2 3)`, and the diagram of the trefoil with `O = 1` and `X i = i + 2` of grid number `5`.
-/

namespace Grid

namespace Diagram

open Equiv

variable {n : ℕ}

/-! ### Cyclic permutations -/

/-- The two diagrams of grid number `2` differ by a cyclic permutation. -/
theorem isCyclicPermutation_unknot :
    (mk 1 (swap 0 1) (by decide) : Diagram 2).IsCyclicPermutation
      (mk (swap 0 1) 1 (by decide)) := by
  decide

/-- Moving the top row of the diagram with `O = (0 1)`, `X = (0 2)` to the bottom puts the `O`s in
the rows `2, 1, 0` and the `X`s in the rows `0, 2, 1` of the columns `0, 1, 2`. -/
theorem isCyclicPermutation_three_rows :
    (mk (swap 0 1) (swap 0 2) (by decide) : Diagram 3).IsCyclicPermutation
      (mk (swap 0 2) (swap 1 2) (by decide)) := by
  decide

/-- Moving the leftmost column of the diagram with `O = (0 1)`, `X = (0 2)` to the far right puts
the `O`s in the rows `0, 2, 1` and the `X`s in the rows `1, 0, 2` of the columns `0, 1, 2`. -/
theorem isCyclicPermutation_three_columns :
    (mk (swap 0 1) (swap 0 2) (by decide) : Diagram 3).IsCyclicPermutation
      (mk (swap 1 2) (swap 0 1) (by decide)) := by
  decide

/-- Moving the top row of the trefoil diagram to the bottom. -/
theorem isCyclicPermutation_trefoil :
    (mk 1 (finRotate 5 ^ 2) (by decide) : Diagram 5).IsCyclicPermutation
      (mk (finRotate 5) (finRotate 5 ^ 3) (by decide)) := by
  decide

/-- Moving the top row of the unlink diagram to the bottom: every decoration moves up by one
row. -/
theorem isCyclicPermutation_unlink_rows :
    (mk 1 (swap 0 1 * swap 2 3) (by decide) : Diagram 4).IsCyclicPermutation
      (mk (finRotate 4) (finRotate 4 * (swap 0 1 * swap 2 3)) (by decide)) := by
  decide

/-- Moving the leftmost column of the unlink diagram to the far right. -/
theorem isCyclicPermutation_unlink_columns :
    (mk 1 (swap 0 1 * swap 2 3) (by decide) : Diagram 4).IsCyclicPermutation
      (mk (finRotate 4) (swap 0 1 * swap 2 3 * finRotate 4) (by decide)) := by
  decide

/-- Shifting the `O`s by a row and the `X`s by a column is not a cyclic permutation. -/
theorem not_isCyclicPermutation_mixed :
    ¬ (mk (swap 1 2) (swap 0 1) (by decide) : Diagram 3).IsCyclicPermutation
      (mk (swap 0 1) (swap 1 2) (by decide)) := by
  decide

set_option maxRecDepth 100000 in
/-- The sixteen shifts of the rows and of the columns of the unlink diagram give eight
diagrams. -/
theorem card_isCyclicPermutation_unlink :
    Fintype.card {G' : Diagram 4 //
      (mk 1 (swap 0 1 * swap 2 3) (by decide) : Diagram 4).IsCyclicPermutation G'} = 8 := by
  decide

/-- The cyclic permutations of the diagram with `O = (0 1)`, `X = (0 2)` of grid number `3` are
three diagrams, among the twelve diagrams of that grid number. -/
theorem card_isCyclicPermutation_three :
    Fintype.card {G' : Diagram 3 //
      (mk (swap 0 1) (swap 0 2) (by decide) : Diagram 3).IsCyclicPermutation G'} = 3 := by
  decide

/-- A diagram is not a cyclic permutation of the Hopf link diagram if its `O`s are not again on a
(broken) diagonal: the unlink diagram is not one. -/
theorem not_isCyclicPermutation_hopf_unlink :
    ¬ (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).IsCyclicPermutation
      (mk 1 (swap 0 1 * swap 2 3) (by decide)) := by
  decide

/-- The powers of the rotation `i ↦ i + 1` are the shifts `i ↦ i + a`. -/
theorem finRotate_pow_eq_finCycle (n a : ℕ) :
    finRotate (n + 1) ^ a = finCycle (Fin.ofNat (n + 1) a) := by
  have hsucc : ∀ a : ℕ, Fin.ofNat (n + 1) (a + 1) = Fin.ofNat (n + 1) a + 1 := fun a => by
    apply Fin.ext
    simp [Fin.ofNat, Fin.val_add, Nat.add_mod]
  induction a with
  | zero => ext i; simp [Fin.ofNat]
  | succ a ih =>
    ext i
    rw [pow_succ, Perm.mul_apply, ih, finCycle_apply, finRotate_apply, finCycle_apply, hsucc,
      add_assoc, add_comm 1]

/-- A cyclic permutation is a power of the one-step shift of the rows followed by a power of the
one-step shift of the columns, and conversely. -/
theorem isCyclicPermutation_iff_pow (G G' : Diagram (n + 1)) :
    G.IsCyclicPermutation G' ↔ ∃ a b : ℕ,
      G'.O = finRotate (n + 1) ^ a * G.O * finRotate (n + 1) ^ b ∧
      G'.X = finRotate (n + 1) ^ a * G.X * finRotate (n + 1) ^ b := by
  constructor
  · rintro ⟨a, b, hO, hX⟩
    refine ⟨a, b, ?_, ?_⟩
    · rw [hO, finRotate_pow_eq_finCycle, finRotate_pow_eq_finCycle, Fin.ofNat_val_eq_self,
        Fin.ofNat_val_eq_self]
    · rw [hX, finRotate_pow_eq_finCycle, finRotate_pow_eq_finCycle, Fin.ofNat_val_eq_self,
        Fin.ofNat_val_eq_self]
  · rintro ⟨a, b, hO, hX⟩
    exact ⟨Fin.ofNat (n + 1) a, Fin.ofNat (n + 1) b, by rw [hO, finRotate_pow_eq_finCycle,
      finRotate_pow_eq_finCycle], by rw [hX, finRotate_pow_eq_finCycle,
      finRotate_pow_eq_finCycle]⟩

/-- Moving the top row of a diagram to the bottom is a cyclic permutation. -/
theorem isCyclicPermutation_of_rows {G G' : Diagram (n + 1)} (hO : G'.O = finRotate (n + 1) * G.O)
    (hX : G'.X = finRotate (n + 1) * G.X) : G.IsCyclicPermutation G' :=
  (isCyclicPermutation_iff_pow G G').2 ⟨1, 0, by simp [hO], by simp [hX]⟩

/-- Moving the leftmost column of a diagram to the far right is a cyclic permutation. -/
theorem isCyclicPermutation_of_columns {G G' : Diagram (n + 1)}
    (hO : G'.O = G.O * finRotate (n + 1)) (hX : G'.X = G.X * finRotate (n + 1)) :
    G.IsCyclicPermutation G' :=
  (isCyclicPermutation_iff_pow G G').2 ⟨0, 1, by simp [hO], by simp [hX]⟩

/-- The trivial shift: a diagram of positive grid number is a cyclic permutation of itself. -/
theorem isCyclicPermutation_refl (G : Diagram (n + 1)) : G.IsCyclicPermutation G :=
  (isCyclicPermutation_iff_pow G G).2 ⟨0, 0, by simp, by simp⟩

/-- The empty diagram has no cyclic permutation. -/
theorem not_isCyclicPermutation_zero (G G' : Diagram 0) : ¬ G.IsCyclicPermutation G' :=
  fun ⟨a, _⟩ => a.elim0

/-- Cyclic permutations can be undone by cyclic permutations. -/
theorem isCyclicPermutation_comm (G G' : Diagram n) :
    G.IsCyclicPermutation G' ↔ G'.IsCyclicPermutation G := by
  have key : ∀ G G' : Diagram n, G.IsCyclicPermutation G' → G'.IsCyclicPermutation G := by
    rintro G G' ⟨a, b, hO, hX⟩
    have hn : NeZero n := ⟨fun h => by subst h; exact a.elim0⟩
    have hinv : ∀ c : Fin n, finCycle (-c) * finCycle c = 1 := fun c => by
      ext i; simp [finCycle_apply, add_assoc]
    have hinv' : ∀ c : Fin n, finCycle c * finCycle (-c) = 1 := fun c => by
      ext i; simp [finCycle_apply, add_assoc]
    refine ⟨-a, -b, ?_, ?_⟩
    · rw [hO]
      calc G.O = 1 * G.O * 1 := by simp
        _ = finCycle (-a) * finCycle a * G.O * (finCycle b * finCycle (-b)) := by
          rw [hinv, hinv']
        _ = finCycle (-a) * (finCycle a * G.O * finCycle b) * finCycle (-b) := by group
    · rw [hX]
      calc G.X = 1 * G.X * 1 := by simp
        _ = finCycle (-a) * finCycle a * G.X * (finCycle b * finCycle (-b)) := by
          rw [hinv, hinv']
        _ = finCycle (-a) * (finCycle a * G.X * finCycle b) * finCycle (-b) := by group
  exact ⟨key G G', key G' G⟩

/-- Cyclic permutations can be composed. -/
theorem IsCyclicPermutation.trans {G G' G'' : Diagram n} (h : G.IsCyclicPermutation G')
    (h' : G'.IsCyclicPermutation G'') : G.IsCyclicPermutation G'' := by
  obtain ⟨a, b, hO, hX⟩ := h
  obtain ⟨a', b', hO', hX'⟩ := h'
  have hn : NeZero n := ⟨fun h => by subst h; exact a.elim0⟩
  have hadd : ∀ c d : Fin n, finCycle c * finCycle d = finCycle (c + d) := fun c d => by
    ext i; simp only [Perm.mul_apply, finCycle_apply]; congr 1; rw [add_assoc, add_comm d c]
  refine ⟨a' + a, b + b', ?_, ?_⟩
  · rw [hO', hO, ← hadd, ← hadd]; group
  · rw [hX', hX, ← hadd, ← hadd]; group

/-- Two diagrams whose permutations of the columns are conjugate have the same number of
components. -/
theorem card_component_eq_of_next_conj {G G' : Diagram n} (ρ : Perm (Fin n))
    (h : G'.next = ρ⁻¹ * G.next * ρ) : Fintype.card G'.Component = Fintype.card G.Component := by
  refine Fintype.card_congr (Quotient.congr ρ fun a b => ?_)
  change G'.next.SameCycle a b ↔ G.next.SameCycle (ρ a) (ρ b)
  rw [h]
  have := Equiv.Perm.sameCycle_conj (f := G.next) (g := ρ⁻¹) (x := a) (y := b)
  simpa using this

/-- A cyclic permutation does not change the number of components of the link. -/
theorem IsCyclicPermutation.card_component {G G' : Diagram n} (h : G.IsCyclicPermutation G') :
    Fintype.card G'.Component = Fintype.card G.Component := by
  obtain ⟨a, b, hO, hX⟩ := h
  refine card_component_eq_of_next_conj (finCycle b) ?_
  simp only [next, hO, hX]; group

/-! ### Commutations -/

/-- In the unlink diagram the columns `1` and `2` may be exchanged: the decorations of column `2`
lie in the rows `2` and `3`, on one side of the decorations of column `1`, in the rows `1`
and `0`. -/
theorem isCommutation_unlink_columns :
    (mk 1 (swap 0 1 * swap 2 3) (by decide) : Diagram 4).IsCommutation
      (mk (swap 1 2) (swap 0 1 * swap 2 3 * swap 1 2) (by decide)) := by
  decide

/-- In the unlink diagram the rows `1` and `2` may be exchanged. -/
theorem isCommutation_unlink_rows :
    (mk 1 (swap 0 1 * swap 2 3) (by decide) : Diagram 4).IsCommutation
      (mk (swap 1 2) (swap 1 2 * (swap 0 1 * swap 2 3)) (by decide)) := by
  decide

set_option maxRecDepth 100000 in
/-- The unlink diagram admits exactly two commutations. -/
theorem card_isCommutation_unlink :
    Fintype.card {G' : Diagram 4 //
      (mk 1 (swap 0 1 * swap 2 3) (by decide) : Diagram 4).IsCommutation G'} = 2 := by
  decide

/-- The columns `0` and `1` of the unlink diagram, whose decorations lie in the same two rows, may
not be exchanged. -/
theorem not_isCommutation_unlink_same_rows :
    ¬ (mk 1 (swap 0 1 * swap 2 3) (by decide) : Diagram 4).IsCommutation
      (mk (swap 0 1) (swap 2 3) (by decide)) := by
  decide

/-- The columns `0` and `2` of the unlink diagram are not adjacent: exchanging them is not a
commutation, although their decorations are not interleaved. -/
theorem not_isCommutation_unlink_far_columns :
    ¬ (mk 1 (swap 0 1 * swap 2 3) (by decide) : Diagram 4).IsCommutation
      (mk (swap 0 2) (swap 0 1 * swap 2 3 * swap 0 2) (by decide)) := by
  decide

/-- The rows `0` and `2` of the unlink diagram are not adjacent: exchanging them is not a
commutation. -/
theorem not_isCommutation_unlink_far_rows :
    ¬ (mk 1 (swap 0 1 * swap 2 3) (by decide) : Diagram 4).IsCommutation
      (mk (swap 0 2) (swap 0 2 * (swap 0 1 * swap 2 3)) (by decide)) := by
  decide

/-- Exchanging the first two columns of the Hopf link diagram, whose decorations are interleaved,
is not a commutation (it would unlink the two components). -/
theorem not_isCommutation_hopf_columns :
    ¬ (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).IsCommutation
      (mk (swap 0 1) (finRotate 4 ^ 2 * swap 0 1) (by decide)) := by
  decide

set_option maxRecDepth 100000 in
/-- The Hopf link diagram admits no commutation at all: any two adjacent columns, and any two
adjacent rows, are interleaved. -/
theorem not_isCommutation_hopf (G' : Diagram 4) :
    ¬ (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4).IsCommutation G' := by
  revert G'
  decide

/-- Exchanging the first two columns of the trefoil diagram is not a commutation. -/
theorem not_isCommutation_trefoil_columns :
    ¬ (mk 1 (finRotate 5 ^ 2) (by decide) : Diagram 5).IsCommutation
      (mk (swap 0 1) (finRotate 5 ^ 2 * swap 0 1) (by decide)) := by
  decide

/-- The relation "on one arc" is symmetric in the two pairs of decorations. -/
theorem OnOneArc.symm {a b c d : Fin n} (hcd : c ≠ d) (h : OnOneArc a b c d) :
    OnOneArc c d a b := by
  simp only [OnOneArc, InOpenArc, Fin.lt_def, ne_eq, Fin.ext_iff] at *
  omega

/-- A commutation can be undone by a commutation. -/
theorem IsCommutation.symm {G G' : Diagram n} (h : G.IsCommutation G') : G'.IsCommutation G := by
  unfold IsCommutation at h ⊢
  rcases h with ⟨i, j, hij, hji, harc, hO, hX⟩ | ⟨i, j, hij, hji, harc, hO, hX⟩
  · refine Or.inl ⟨i, j, hij, hji, ?_, ?_, ?_⟩
    · have := OnOneArc.symm (G.O_ne_X j) harc
      simpa [hO, hX] using this
    · rw [hO, mul_assoc, swap_mul_self, mul_one]
    · rw [hX, mul_assoc, swap_mul_self, mul_one]
  · refine Or.inr ⟨i, j, hij, hji, ?_, ?_, ?_⟩
    · have hne : G.O.symm j ≠ G.X.symm j := by
        intro h
        apply G.O_ne_X (G.O.symm j)
        rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply]
      have e1 : ∀ (σ : Perm (Fin n)) (k : Fin n),
          Equiv.symm (swap i j * σ) k = σ.symm (swap i j k) := fun σ k => by
        rw [Equiv.symm_apply_eq]; simp
      have := OnOneArc.symm hne harc
      simpa [hO, hX, e1] using this
    · rw [hO, ← mul_assoc, swap_mul_self, one_mul]
    · rw [hX, ← mul_assoc, swap_mul_self, one_mul]

/-- A commutation does not change the number of components of the link. -/
theorem IsCommutation.card_component {G G' : Diagram n} (h : G.IsCommutation G') :
    Fintype.card G'.Component = Fintype.card G.Component := by
  unfold IsCommutation at h
  rcases h with ⟨i, j, -, -, -, hO, hX⟩ | ⟨i, j, -, -, -, hO, hX⟩
  · refine card_component_eq_of_next_conj (swap i j) ?_
    simp only [next, hO, hX, mul_inv_rev, swap_inv, mul_assoc]
  · refine card_component_eq_of_next_conj 1 ?_
    simp only [next, hO, hX, mul_inv_rev, swap_inv, mul_assoc, inv_one, one_mul, mul_one]
    rw [← mul_assoc (swap i j), swap_mul_self, one_mul]

/-- A commutation changes the diagram. -/
theorem not_isCommutation_self (G : Diagram n) : ¬ G.IsCommutation G := by
  unfold IsCommutation
  rintro (⟨i, j, hij, -, -, hO, -⟩ | ⟨i, j, hij, -, -, hO, -⟩)
  · have h1 : swap i j = 1 := mul_eq_left.1 hO.symm
    have h2 : i = j := by simpa using congrArg (fun σ : Perm (Fin n) => σ j) h1
    exact hij.ne h2
  · have h1 : swap i j = 1 := mul_eq_right.1 hO.symm
    have h2 : i = j := by simpa using congrArg (fun σ : Perm (Fin n) => σ j) h1
    exact hij.ne h2

/-! ### Stabilizations -/

/-- Splitting the bottom row of the diagram of grid number `2` with `O = 1`, the `O` of that row
staying below and its `X` going above, and inserting the new column between the two columns, gives
the diagram of grid number `3` with `O = 1` and `X i = i - 1`. -/
theorem isStabilization_unknot :
    (mk 1 (swap 0 1) (by decide) : Diagram 2).IsStabilization
      (mk 1 (finRotate 3 ^ 2) (by decide) : Diagram 3) := by
  decide

/-- A diagram of grid number `2` has exactly eight stabilizations: two rows to split, three places
for the new column (left of, between, right of the two columns), two ways of distributing the
two decorations of the row, and four coincidences. -/
theorem card_isStabilization_unknot :
    Fintype.card {G' : Diagram 3 //
      (mk 1 (swap 0 1) (by decide) : Diagram 2).IsStabilization G'} = 8 := by
  decide

/-- Every diagram of grid number `3` is a stabilization of a diagram of grid number `2`. -/
theorem exists_isStabilization_three (G' : Diagram 3) : ∃ G : Diagram 2, G.IsStabilization G' := by
  revert G'
  decide

/-- The Hopf link diagram of grid number `4` is not a stabilization. -/
theorem not_isStabilization_hopf (G : Diagram 3) :
    ¬ G.IsStabilization (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4) := by
  revert G
  decide

/-- The new column may stand anywhere: splitting the bottom row of the diagram with `O = (0 1)`,
`X = (0 2)`, whose decorations are in the columns `1` and `2`, and inserting the new column at the
far left, where its neighbour is the column `0`, is a stabilization.  The `O`s are then in the
rows `1, 2, 0, 3` and the `X`s in the rows `0, 3, 2, 1` of the columns `0, 1, 2, 3`. -/
theorem isStabilization_far :
    (mk (swap 0 1) (swap 0 2) (by decide) : Diagram 3).IsStabilization
      (mk (swap 0 1 * swap 1 2) (swap 1 3) (by decide) : Diagram 4) := by
  decide

/-- The restricted stabilizations suffice, on the example: inserting the new column next to the
`O` of the split row, between the columns `0` and `1`, is a stabilization too, and the
stabilization `isStabilization_far` with the new column at the far left arises from it by the
commutation of the new column with the column on its left. -/
theorem isCommutation_of_isStabilization_far :
    (mk (swap 0 1) (swap 0 2) (by decide) : Diagram 3).IsStabilization
        (mk (swap 0 2) (swap 0 3 * swap 3 1) (by decide) : Diagram 4) ∧
      (mk (swap 0 2) (swap 0 3 * swap 3 1) (by decide) : Diagram 4).IsCommutation
        (mk (swap 0 1 * swap 1 2) (swap 1 3) (by decide) : Diagram 4) := by
  decide

set_option maxRecDepth 100000 in
/-- The diagram with `O = (0 1)`, `X = (0 2)` of grid number `3` has exactly twenty
stabilizations: three rows to split, four places for the new column, two ways of distributing
the two decorations of the row, and four coincidences. -/
theorem card_isStabilization_three :
    Fintype.card {G' : Diagram 4 //
      (mk (swap 0 1) (swap 0 2) (by decide) : Diagram 3).IsStabilization G'} = 20 := by
  decide

/-- The old columns keep their order: the diagram obtained from the stabilization
`isStabilization_far` by exchanging its last two columns, those of the `O` and of the `X` of the
split row, is not a stabilization of the same diagram. -/
theorem not_isStabilization_far_exchanged :
    ¬ (mk (swap 0 1) (swap 0 2) (by decide) : Diagram 3).IsStabilization
      (mk (swap 0 1 * swap 1 3 * swap 1 2) (swap 1 2 * swap 1 3) (by decide) : Diagram 4) := by
  decide

/-- A stabilization adds two consecutive breaks: the two decorations of some column of the new
diagram, the column that is inserted, lie in adjacent rows. -/
theorem IsStabilization.exists_adjacent_rows {G : Diagram n} {G' : Diagram n.succ}
    (h : G.IsStabilization G') :
    ∃ p : Fin n.succ, (G'.O p : ℕ) + 1 = G'.X p ∨ (G'.X p : ℕ) + 1 = G'.O p := by
  obtain ⟨j, p, rO, rX, hr, -, -, hOp, hXp⟩ := h
  refine ⟨p, ?_⟩
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (by rw [hOp, hXp]; rfl)
  · exact Or.inl (by rw [hOp, hXp]; rfl)

/-- In a stabilization of a diagram of grid number `2` the new column always stands next to the
column of a decoration of the split row, and three of the four decorations involved share a
corner: some block of two adjacent columns and two adjacent rows contains exactly three
decorations. -/
theorem exists_block_of_isStabilization (G : Diagram 2) (G' : Diagram 3)
    (h : G.IsStabilization G') :
    ∃ i j : Fin 2, (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
      (p.1 = i.castSucc ∨ p.1 = i.succ) ∧ (p.2 = j.castSucc ∨ p.2 = j.succ) ∧
        (G'.O p.1 = p.2 ∨ G'.X p.1 = p.2)).card = 3 := by
  revert G G'
  decide

/-- The restricted stabilizations of the source suffice.  Every stabilization `G'` of `G` arises
by finitely many commutations and cyclic permutations from a stabilization `G''` of `G` in which
three of the four decorations involved share a corner: the new column `p` stands next to a
column `q` whose `X` lies in the row of the `O` of the new column, and the `X` of the new column
lies in an adjacent row. -/
theorem IsStabilization.exists_restricted {G : Diagram n} {G' : Diagram n.succ}
    (h : G.IsStabilization G') :
    ∃ G'' : Diagram n.succ, G.IsStabilization G'' ∧
      (∃ p q : Fin n.succ, ((p : ℕ) + 1 = q ∨ (q : ℕ) + 1 = p) ∧ G''.X q = G''.O p ∧
        ((G''.X p : ℕ) + 1 = G''.O p ∨ (G''.O p : ℕ) + 1 = G''.X p)) ∧
      Relation.ReflTransGen
        (fun A B : Diagram n.succ => A.IsCommutation B ∨ A.IsCyclicPermutation B) G'' G' := by
  obtain ⟨G'', hx, hchain⟩ := h.exists_isStabilizationX
  have hchain' : Relation.ReflTransGen
      (fun A B : Diagram n.succ => A.IsCommutation B ∨ A.IsCyclicPermutation B) G'' G' := by
    clear h
    induction hchain with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail (hstep.imp Or.inl id)
  refine ⟨G'', hx.isStabilization, ?_, hchain'⟩
  obtain ⟨j, p, rO, rX, hr, ⟨c, hc, hp⟩, -, hX, hOp, hXp⟩ := hx
  refine ⟨p, p.succAbove c, hp, ?_, ?_⟩
  · rw [hX, hOp, hc]
    exact if_pos rfl
  · rw [hXp, hOp]
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (by rw [h1, h2, Fin.val_castSucc, Fin.val_succ])
    · exact Or.inr (by rw [h1, h2, Fin.val_castSucc, Fin.val_succ])

/-- Stabilizations with the roles of rows and columns exchanged are sequences of grid moves.  Let
`G'` arise from `G` by splitting the column `c` in the two adjacent columns `cO` and `cX`, which
receive the `O` and the `X` of the column `c`, and inserting a new row at any level `q`, with its
`O` in the column `cX` and its `X` in the column `cO`.  Then `G'` is reached from `G` by finitely
many grid moves: a stabilization, followed by commutations of rows. -/
theorem reflTransGen_move_of_column_split {G : Diagram n} {G' : Diagram n.succ} {c : Fin n}
    {q cO cX : Fin n.succ}
    (hc : (cO = c.castSucc ∧ cX = c.succ) ∨ (cO = c.succ ∧ cX = c.castSucc))
    (hO : ∀ a : Fin n, G'.O (splitRow c cO a) = q.succAbove (G.O a))
    (hX : ∀ a : Fin n, G'.X (splitRow c cX a) = q.succAbove (G.X a))
    (hOq : G'.O cX = q) (hXq : G'.X cO = q) :
    Relation.ReflTransGen (fun D D' : (k : ℕ) × Diagram k => Move D.2 D'.2)
      ⟨n, G⟩ ⟨n + 1, G'⟩ :=
  LMoveEquiv.reflTransGen_move
    (IsColSplit.lMoveEquiv (l := 1) ⟨hc, hO, hX, hOq, hXq⟩ (lab := fun _ => 0)
      (lab' := fun _ => 0) (fun _ => rfl) (fun _ _ => rfl) rfl rfl)

/-- A stabilization of a diagram of grid number `2` again draws a knot. -/
theorem card_component_of_isStabilization_two (G : Diagram 2) (G' : Diagram 3)
    (h : G.IsStabilization G') : Fintype.card G'.Component = Fintype.card G.Component := by
  revert G G'
  decide

/-- A stabilization does not change the link: if `G'` arises from `G` by a stabilization that
inserts a column at the position `p`, the components of the two links correspond, the component
of a column of `G` going to the component of the same column in `G'`, and the new column lies on
the component of the row that was split. -/
theorem IsStabilization.exists_equiv_component {G : Diagram n} {G' : Diagram n.succ}
    (h : G.IsStabilization G') :
    ∃ (p : Fin n.succ) (e : G.Component ≃ G'.Component),
      (∀ i, e (G.comp i) = G'.comp (p.succAbove i)) ∧ ∃ i, G'.comp p = G'.comp (p.succAbove i) := by
  obtain ⟨j, p, rO, rX, -, hO, hX, hOp, hXp⟩ := h
  obtain ⟨e, he⟩ := exists_equiv_component_of_splitRow p j rO rX
    (fun r => if r < j then r.castSucc else r.succ) hO hX hOp hXp
  refine ⟨p, e, he, G.O.symm j, ?_⟩
  have hnext : G'.next (p.succAbove (G.O.symm j)) = p := by
    rw [next_apply, Equiv.symm_apply_eq, hXp, hO, Equiv.apply_symm_apply]
    exact if_pos rfl
  have hcomp := G'.comp_next (p.succAbove (G.O.symm j))
  rwa [hnext] at hcomp

/-- A stabilization does not change the number of components of the link. -/
theorem IsStabilization.card_component {G : Diagram n} {G' : Diagram n.succ}
    (h : G.IsStabilization G') : Fintype.card G'.Component = Fintype.card G.Component := by
  obtain ⟨p, e, -, -⟩ := h.exists_equiv_component
  exact (Fintype.card_congr e).symm

/-! ### Grid moves -/

/-- A cyclic permutation is a grid move. -/
theorem move_unknot :
    Move (mk 1 (swap 0 1) (by decide) : Diagram 2)
      (mk (swap 0 1) 1 (by decide) : Diagram 2) :=
  Move.cyclicPermutation (by decide)

/-- A commutation is a grid move. -/
theorem move_unlink :
    Move (mk 1 (swap 0 1 * swap 2 3) (by decide) : Diagram 4)
      (mk (swap 1 2) (swap 0 1 * swap 2 3 * swap 1 2) (by decide) : Diagram 4) :=
  Move.commutation (by decide)

/-- A stabilization is a grid move. -/
theorem move_unknot_three :
    Move (mk 1 (swap 0 1) (by decide) : Diagram 2)
      (mk 1 (finRotate 3 ^ 2) (by decide) : Diagram 3) :=
  Move.stabilization (by decide)

/-- A destabilization is a grid move. -/
theorem move_three_unknot :
    Move (mk 1 (finRotate 3 ^ 2) (by decide) : Diagram 3)
      (mk 1 (swap 0 1) (by decide) : Diagram 2) :=
  Move.destabilization (by decide)

/-- Between diagrams of the same grid number a grid move is a cyclic permutation or a
commutation. -/
theorem move_iff (G G' : Diagram n) :
    Move G G' ↔ G.IsCyclicPermutation G' ∨ G.IsCommutation G' := by
  constructor
  · intro h
    cases h with
    | cyclicPermutation h => exact Or.inl h
    | commutation h => exact Or.inr h
  · rintro (h | h)
    · exact Move.cyclicPermutation h
    · exact Move.commutation h

/-- A grid move raising the grid number by one is a stabilization. -/
theorem move_succ_iff (G : Diagram n) (G' : Diagram n.succ) : Move G G' ↔ G.IsStabilization G' := by
  constructor
  · intro h
    cases h with
    | stabilization h => exact h
  · exact Move.stabilization

/-- A grid move lowering the grid number by one is the inverse of a stabilization. -/
theorem move_pred_iff (G' : Diagram n.succ) (G : Diagram n) : Move G' G ↔ G.IsStabilization G' := by
  constructor
  · intro h
    cases h with
    | destabilization h => exact h
  · exact Move.destabilization

/-- A grid move changes the grid number by at most one. -/
theorem Move.size {m : ℕ} {G : Diagram n} {G' : Diagram m} (h : Move G G') :
    m = n ∨ m = n + 1 ∨ n = m + 1 := by
  cases h <;> simp

/-- The trefoil diagram of grid number `5` does not arise from a diagram of grid number `2` by a
single grid move. -/
theorem not_move_unknot_trefoil :
    ¬ Move (mk 1 (swap 0 1) (by decide) : Diagram 2)
      (mk 1 (finRotate 5 ^ 2) (by decide) : Diagram 5) :=
  fun h => by simpa using h.size

/-- No single grid move leads from the Hopf link diagram to the unlink diagram. -/
theorem not_move_hopf_unlink :
    ¬ Move (mk 1 (finRotate 4 ^ 2) (by decide) : Diagram 4)
      (mk 1 (swap 0 1 * swap 2 3) (by decide) : Diagram 4) := by
  rw [move_iff]
  decide

/-- Every grid move can be undone by a grid move. -/
theorem Move.symm {m : ℕ} {G : Diagram n} {G' : Diagram m} (h : Move G G') : Move G' G := by
  cases h with
  | cyclicPermutation h => exact Move.cyclicPermutation ((isCyclicPermutation_comm _ _).1 h)
  | commutation h => exact Move.commutation h.symm
  | stabilization h => exact Move.destabilization h
  | destabilization h => exact Move.stabilization h

/-- A grid move does not change the number of components of the link. -/
theorem Move.card_component {m : ℕ} {G : Diagram n} {G' : Diagram m} (h : Move G G') :
    Fintype.card G'.Component = Fintype.card G.Component := by
  cases h with
  | cyclicPermutation h => exact h.card_component
  | commutation h => exact h.card_component
  | stabilization h => exact h.card_component
  | destabilization h => exact h.card_component.symm

/-- Grid diagrams connected by a finite sequence of grid moves draw links with the same number of
components. -/
theorem card_component_of_reflTransGen_move {D D' : (k : ℕ) × Diagram k}
    (h : Relation.ReflTransGen (fun D D' : (k : ℕ) × Diagram k => Move D.2 D'.2) D D') :
    Fintype.card D'.2.Component = Fintype.card D.2.Component := by
  induction h with
  | refl => rfl
  | tail _ h ih => rw [← ih]; exact h.card_component

/-- No finite sequence of grid moves leads from the diagram of the unknot of grid number `2` to
the diagram of the Hopf link: the numbers of components differ. -/
theorem not_reflTransGen_move_unknot_hopf :
    ¬ Relation.ReflTransGen (fun D D' : (k : ℕ) × Diagram k => Move D.2 D'.2)
      ⟨2, mk 1 (swap 0 1) (by decide)⟩ ⟨4, mk 1 (finRotate 4 ^ 2) (by decide)⟩ := by
  intro h
  have h1 := card_component_of_reflTransGen_move h
  revert h1
  decide

/-- Every diagram of grid number `3` is reached from the diagram of grid number `2` with `O = 1`
by a finite sequence of grid moves: all of them draw the unknot. -/
theorem reflTransGen_move_unknot_three (G' : Diagram 3) :
    Relation.ReflTransGen (fun D D' : (k : ℕ) × Diagram k => Move D.2 D'.2)
      ⟨2, mk 1 (swap 0 1) (by decide)⟩ ⟨3, G'⟩ := by
  have key : ∀ G' : Diagram 3,
      (mk 1 (swap 0 1) (by decide) : Diagram 2).IsStabilization G' ∨
        (mk (swap 0 1) 1 (by decide) : Diagram 2).IsStabilization G' := by
    decide
  rcases key G' with h | h
  · exact Relation.ReflTransGen.single (Move.stabilization h)
  · exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (r := fun D D' : (k : ℕ) × Diagram k => Move D.2 D'.2)
        (a := ⟨2, _⟩) (b := ⟨2, _⟩) move_unknot)
      (Relation.ReflTransGen.single (Move.stabilization h))

end Diagram

end Grid
