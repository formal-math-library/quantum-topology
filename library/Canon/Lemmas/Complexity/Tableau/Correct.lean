import Canon.Lemmas.Complexity.Tableau.Form

/-!
# The meaning of the assignments of a tableau

Values of the wires that solve the assignments of one step of a tableau
(`Complexity.Tableau.Layout.stepAssign`) and show, in the row of a moment, a state and stacks of
letters, show in the row of the next moment the state and the stacks after a step of the machine
of the two tables.

* `Complexity.Tableau.Layout.winIdx`: the number of the window of a state and stacks.
* `Complexity.Tableau.Layout.stepAssign_of_solution`: the row of the next moment.
-/

namespace Complexity

namespace Tableau

namespace Layout

open Quantum.Wire

variable (L : Layout)

/-- The content of the `p`-th of the top cells of the stacks `S`: `0` for an empty cell, and
`a + 1` for a cell that holds the letter `a`. -/
def digit (S : ℕ → List ℕ) (p : ℕ) : ℕ :=
  ((S (p / L.B))[p % L.B]?).elim 0 (· + 1)

/-- The place, in the level `q` of the chain, of the wire of the state `σ` and of the contents
of the first `q` of the top cells of the stacks `S`. -/
def idx (σ : ℕ) (S : ℕ → List ℕ) : ℕ → ℕ
  | 0 => σ
  | q + 1 => idx σ S q + L.levelSize q * L.digit S q

/-- The number of the window of the state `σ` and the stacks `S`. -/
def winIdx (σ : ℕ) (S : ℕ → List ℕ) : ℕ :=
  L.idx σ S (L.κ * L.B)

variable {L} {ns : ℕ → ℕ} {rep : ℕ → ℕ → List ℕ} {t : ℕ} {s : ℕ → Bool} {σ : ℕ}
  {S : ℕ → List ℕ}

/-- The content of a top cell of stacks of letters is less than the number of contents. -/
theorem digit_lt (hlet : ∀ k < L.κ, ∀ a ∈ S k, a < L.A) {p : ℕ} (hp : p < L.κ * L.B) :
    L.digit S p < L.A + 1 := by
  unfold digit
  cases h : (S (p / L.B))[p % L.B]? with
  | none => simp
  | some a =>
    have := hlet _ (L.div_lt_of_lt hp) a (List.mem_of_getElem? h)
    simpa using this

/-- The place of a state and of the contents of the first `q` top cells is a place of the level
`q` of the chain. -/
theorem idx_lt (hσ : σ < L.nS) (hlet : ∀ k < L.κ, ∀ a ∈ S k, a < L.A) :
    ∀ q ≤ L.κ * L.B, L.idx σ S q < L.levelSize q
  | 0, _ => by
    rw [L.levelSize_zero]
    exact hσ
  | q + 1, hq => by
    have h1 := idx_lt hσ hlet q (by omega)
    have h2 := digit_lt hlet (p := q) (by omega)
    rw [L.levelSize_succ]
    calc L.idx σ S (q + 1) = L.idx σ S q + L.levelSize q * L.digit S q := rfl
      _ < L.levelSize q + L.levelSize q * L.digit S q := by omega
      _ = L.levelSize q * (L.digit S q + 1) := by ring
      _ ≤ L.levelSize q * (L.A + 1) := Nat.mul_le_mul_left _ h2

/-- In a solution of the assignments of the flags, the flag of a top cell tells whether the cell
is empty. -/
theorem flagWire_of_solution (hBH : L.κ = 0 ∨ L.B ≤ L.H)
    (hsol : ∀ x ∈ L.flagAssign t, s x.1 = termsVal x.2 s)
    (hlet : ∀ k < L.κ, ∀ a ∈ S k, a < L.A)
    (hcell : ∀ k < L.κ, ∀ i < L.H, ∀ a < L.A,
      s (L.cellWire t k i a) = decide ((S k)[i]? = some a))
    {p : ℕ} (hp : p < L.κ * L.B) :
    s (L.flagWire t p) = decide ((S (p / L.B))[p % L.B]? = none) := by
  have hk := L.div_lt_of_lt hp
  have hi := L.mod_lt_of_lt hBH hp
  have h := hsol (L.flagWire t p,
    [] :: (List.range L.A).map fun a => [L.cellWire t (p / L.B) (p % L.B) a])
    (List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩)
  rw [h, termsVal_cons, termsVal_map_range L.A _ s
    (fun a => (S (p / L.B))[p % L.B]? = some a)
    (fun a ha => by simp [hcell _ hk _ hi a ha])
    (fun a _ b _ h1 h2 => Option.some.inj (h1.symm.trans h2))]
  cases hS : (S (p / L.B))[p % L.B]? with
  | none => simp
  | some b =>
    have hb := hlet _ hk b (List.mem_of_getElem? hS)
    simp [hb]

/-- In a solution of the assignments of the flags, the wire of a content of a top cell tells
whether the cell has this content. -/
theorem digitWire_of_solution (hBH : L.κ = 0 ∨ L.B ≤ L.H)
    (hsol : ∀ x ∈ L.flagAssign t, s x.1 = termsVal x.2 s)
    (hlet : ∀ k < L.κ, ∀ a ∈ S k, a < L.A)
    (hcell : ∀ k < L.κ, ∀ i < L.H, ∀ a < L.A,
      s (L.cellWire t k i a) = decide ((S k)[i]? = some a))
    {p d : ℕ} (hp : p < L.κ * L.B) (hd : d < L.A + 1) :
    s (L.digitWire t p d) = decide (d = L.digit S p) := by
  unfold digitWire digit
  split_ifs with h0
  · subst h0
    rw [flagWire_of_solution hBH hsol hlet hcell hp]
    cases (S (p / L.B))[p % L.B]? <;> simp
  · rw [hcell _ (L.div_lt_of_lt hp) _ (L.mod_lt_of_lt hBH hp) _ (by omega)]
    cases (S (p / L.B))[p % L.B]? with
    | none => simp [h0]
    | some b =>
      simp only [Option.some.injEq, Option.elim_some]
      exact decide_eq_decide.2 (by omega)

/-- In a solution of the assignments of the flags and of the chain, the wire `u` of the level
`q` of the chain tells whether `u` is the place of the state and of the contents of the first
`q` top cells. -/
theorem chainWire_of_solution (hBH : L.κ = 0 ∨ L.B ≤ L.H)
    (hflag : ∀ x ∈ L.flagAssign t, s x.1 = termsVal x.2 s)
    (hsol : ∀ x ∈ L.chainAssign t, s x.1 = termsVal x.2 s)
    (hσ : σ < L.nS) (hlet : ∀ k < L.κ, ∀ a ∈ S k, a < L.A)
    (hst : ∀ u < L.nS, s (L.stateWire t u) = decide (u = σ))
    (hcell : ∀ k < L.κ, ∀ i < L.H, ∀ a < L.A,
      s (L.cellWire t k i a) = decide ((S k)[i]? = some a)) :
    ∀ q ≤ L.κ * L.B, ∀ u < L.levelSize q, s (L.chainWire t q u) = decide (u = L.idx σ S q)
  | 0, _, u, hu => by
    rw [L.levelSize_zero] at hu
    have h := hsol (L.chainWire t 0 u, [[L.stateWire t u]])
      (List.mem_append_left _ (List.mem_map.2 ⟨u, List.mem_range.2 hu, rfl⟩))
    change s (L.chainWire t 0 u) = decide (u = σ)
    rw [h, ← hst u hu]
    simp [termsVal]
  | q + 1, hq, u, hu => by
    have hn : 0 < L.levelSize q := by
      rw [L.levelSize_succ] at hu
      exact Nat.pos_of_ne_zero fun h => by simp [h] at hu
    have h1 : u % L.levelSize q < L.levelSize q := Nat.mod_lt _ hn
    have h2 : u / L.levelSize q < L.A + 1 :=
      Nat.div_lt_of_lt_mul (by rwa [← L.levelSize_succ])
    have h := hsol (L.chainWire t (q + 1) u,
      [[L.chainWire t q (u % L.levelSize q), L.digitWire t q (u / L.levelSize q)]])
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨q, List.mem_range.2 (by omega),
        List.mem_map.2 ⟨u, List.mem_range.2 hu, rfl⟩⟩))
    have h3 := chainWire_of_solution hBH hflag hsol hσ hlet hst hcell q (by omega) _ h1
    have h4 := digitWire_of_solution hBH hflag hlet hcell (p := q) (by omega) h2
    have h5 := idx_lt hσ hlet q (by omega)
    have h6 := Nat.div_add_mod u (L.levelSize q)
    rw [h]
    simp only [termsVal_cons, termsVal_nil, List.all_cons, List.all_nil, Bool.and_true,
      Bool.xor_false, h3, h4]
    rw [← Bool.decide_and, decide_eq_decide]
    change _ ↔ u = L.idx σ S q + L.levelSize q * L.digit S q
    constructor
    · rintro ⟨e1, e2⟩
      rw [← e1, ← e2]
      omega
    · intro e
      rw [e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hn, Nat.mod_eq_of_lt h5,
        Nat.div_eq_of_lt h5]
      exact ⟨rfl, (Nat.zero_add _)⟩

/-- In a solution of the assignments of the flags and of the chain, the wire of a window tells
whether it is the window of the state and the stacks. -/
theorem winWire_of_solution (hBH : L.κ = 0 ∨ L.B ≤ L.H)
    (hflag : ∀ x ∈ L.flagAssign t, s x.1 = termsVal x.2 s)
    (hsol : ∀ x ∈ L.chainAssign t, s x.1 = termsVal x.2 s)
    (hσ : σ < L.nS) (hlet : ∀ k < L.κ, ∀ a ∈ S k, a < L.A)
    (hst : ∀ u < L.nS, s (L.stateWire t u) = decide (u = σ))
    (hcell : ∀ k < L.κ, ∀ i < L.H, ∀ a < L.A,
      s (L.cellWire t k i a) = decide ((S k)[i]? = some a))
    {w : ℕ} (hw : w < L.nW) : s (L.winWire t w) = decide (w = L.winIdx σ S) :=
  chainWire_of_solution hBH hflag hsol hσ hlet hst hcell _ le_rfl w hw

/-- A solution of the assignments of one step that shows, in the row of the moment `t`, the
state `σ` and the stacks `S` of letters, none higher than the number of cells, shows in the row
of the moment `t + 1` the state that the table `ns` gives for the window of `σ` and `S`, and the
stacks in which the list that the table `rep` gives replaces the top `B` letters. -/
theorem stepAssign_of_solution (hBH : L.κ = 0 ∨ L.B ≤ L.H)
    (hsol : ∀ x ∈ L.stepAssign ns rep t, s x.1 = termsVal x.2 s)
    (hσ : σ < L.nS) (hlet : ∀ k < L.κ, ∀ a ∈ S k, a < L.A)
    (hlen : ∀ k < L.κ, (S k).length ≤ L.H)
    (hst : ∀ u < L.nS, s (L.stateWire t u) = decide (u = σ))
    (hcell : ∀ k < L.κ, ∀ i < L.H, ∀ a < L.A,
      s (L.cellWire t k i a) = decide ((S k)[i]? = some a)) :
    (∀ u < L.nS, s (L.stateWire (t + 1) u) = decide (u = ns (L.winIdx σ S))) ∧
      ∀ k < L.κ, ∀ i < L.H, ∀ a < L.A, s (L.cellWire (t + 1) k i a) =
        decide ((rep (L.winIdx σ S) k ++ (S k).drop L.B)[i]? = some a) := by
  have hflag : ∀ x ∈ L.flagAssign t, s x.1 = termsVal x.2 s := fun x hx =>
    hsol x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
  have hchain : ∀ x ∈ L.chainAssign t, s x.1 = termsVal x.2 s := fun x hx =>
    hsol x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))
  have hwin : ∀ w < L.nW, s (L.winWire t w) = decide (w = L.winIdx σ S) := fun w hw =>
    winWire_of_solution hBH hflag hchain hσ hlet hst hcell hw
  have hw₀ : L.winIdx σ S < L.nW := idx_lt hσ hlet _ le_rfl
  have hw₀' : s (L.winWire t (L.winIdx σ S)) = true := by
    rw [hwin _ hw₀]
    exact decide_eq_true rfl
  refine ⟨fun u hu => ?_, fun k hk i hi a ha => ?_⟩
  · have h := hsol (L.stateWire (t + 1) u,
      (List.range L.nW).flatMap fun w => if ns w = u then [[L.winWire t w]] else [])
      (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.2 ⟨u, List.mem_range.2 hu, rfl⟩)))
    rw [h, termsVal_flatMap_range_ite L.nW (fun w => ns w = u) (fun w => [L.winWire t w]) s
      (L.winIdx σ S) fun w hw _ hall => by
        simp only [List.all_cons, List.all_nil, Bool.and_true] at hall
        rw [hwin w hw] at hall
        exact of_decide_eq_true hall]
    simp only [List.all_cons, List.all_nil, Bool.and_true, hw₀', hw₀, true_and, and_true]
    exact decide_eq_decide.2 eq_comm
  · have h := hsol (L.cellWire (t + 1) k i a,
      (List.range L.nW).flatMap fun w =>
        if L.cellCond rep k i a w then [L.cellCtl rep t k i a w] else [])
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk,
        List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
          List.mem_map.2 ⟨a, List.mem_range.2 ha, rfl⟩⟩⟩))
    rw [h, termsVal_flatMap_range_ite L.nW (fun w => L.cellCond rep k i a w)
      (fun w => L.cellCtl rep t k i a w) s (L.winIdx σ S) fun w hw _ hall => by
        have : s (L.winWire t w) = true := by
          unfold cellCtl at hall
          split_ifs at hall <;> simp only [List.all_cons, Bool.and_eq_true] at hall <;>
            exact hall.1
        rw [hwin w hw] at this
        exact of_decide_eq_true this]
    refine decide_eq_decide.2 ?_
    unfold cellCond cellCtl
    by_cases hlen' : i < (rep (L.winIdx σ S) k).length
    · rw [if_pos hlen', if_pos hlen', List.getElem?_append_left hlen']
      simp [hw₀, hw₀']
    · rw [if_neg hlen', if_neg hlen', List.getElem?_append_right (not_lt.1 hlen'),
        List.getElem?_drop]
      have e : L.B + (i - (rep (L.winIdx σ S) k).length) =
          i + L.B - (rep (L.winIdx σ S) k).length := by omega
      rw [e]
      by_cases hH : i + L.B - (rep (L.winIdx σ S) k).length < L.H
      · simp [hw₀, hw₀', hH, hcell k hk _ hH a ha]
      · have hnone : (S k)[i + L.B - (rep (L.winIdx σ S) k).length]? = none :=
          List.getElem?_eq_none (by have := hlen k hk; omega)
        simp [hH, hnone]

end Layout

end Tableau

end Complexity
