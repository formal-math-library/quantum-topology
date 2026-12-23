import Canon.Lemmas.Cluster.MutationFinite.Rows
import Mathlib.Data.List.GetD

/-!
# Mutation of rows for computation by the kernel

The kernel evaluates lazily and pays for every unfolding of an instance or of a compiled
recursion, so mutation of rows is given here again by recursors on lists and numbers, one row
after another, and every intermediate matrix is evaluated before it is used.  These functions
agree with those of `Canon.Lemmas.Cluster.MutationFinite.Rows`.
-/

namespace Cluster.Quiv

/-- A natural number handed on after its evaluation. -/
noncomputable def forceNat {α : Type*} (x : ℕ) (k : ℕ → α) : α :=
  Nat.casesOn x (k 0) fun m => k (Nat.succ m)

/-- An integer handed on after its evaluation. -/
noncomputable def forceInt {α : Type*} (x : ℤ) (k : ℤ → α) : α :=
  Int.casesOn x (fun m => forceNat m fun m => k (.ofNat m))
    (fun m => forceNat m fun m => k (.negSucc m))

/-- A row handed on after the evaluation of its entries. -/
noncomputable def forceRow {α : Type*} (r : List ℤ) : (List ℤ → α) → α :=
  List.rec (fun k => k []) (fun x _ ih k => forceInt x fun x => ih fun r => k (x :: r)) r

/-- A list of rows handed on after the evaluation of its entries. -/
noncomputable def forceRows {α : Type*} (M : List (List ℤ)) : (List (List ℤ) → α) → α :=
  List.rec (fun k => k []) (fun x _ ih k => forceRow x fun x => ih fun r => k (x :: r)) M

/-- An entry of a row, zero outside. -/
noncomputable def rowEntry (r : List ℤ) : ℕ → ℤ :=
  List.rec (fun _ => 0) (fun x _ ih j => Nat.casesOn j x fun m => ih m) r

/-- A row of a list of rows, empty outside. -/
noncomputable def rowAt (M : List (List ℤ)) : ℕ → List ℤ :=
  List.rec (fun _ => []) (fun x _ ih j => Nat.casesOn j x fun m => ih m) M

/-- The negative of an integer, by cases. -/
noncomputable def negEntry (x : ℤ) : ℤ :=
  Int.casesOn x (fun m => Int.negOfNat m) (fun m => .ofNat (Nat.succ m))

/-- The change of an entry `x` by the entries `a` and `b` on the mutated column and row: the
product is added when both are nonnegative and subtracted when both are negative. -/
noncomputable def addMutation (x a b : ℤ) : ℤ :=
  Int.casesOn a
    (fun a => Int.casesOn b (fun b => Int.add x (.ofNat (Nat.mul a b))) (fun _ => x))
    (fun a => Int.casesOn b (fun _ => x)
      (fun b => Int.add x (Int.negOfNat (Nat.mul (Nat.succ a) (Nat.succ b)))))

/-- One row after the mutation at `k`, from its entry `a` in the column of `k`, its entries from
the position `j` on and those of the row of `k`. -/
noncomputable def mutRow (k : ℕ) (a : ℤ) (r : List ℤ) : ℕ → List ℤ → List ℤ :=
  List.rec (fun _ _ => []) (fun x _ ih j rk => List.casesOn rk [] fun b rk =>
    (bif Nat.beq j k then negEntry x else addMutation x a b) :: ih (Nat.succ j) rk) r

/-- The rows from the position `i` on after the mutation at `k`, from the row `rk` of `k`. -/
noncomputable def mutRowsFrom (k : ℕ) (rk : List ℤ) (M : List (List ℤ)) : ℕ → List (List ℤ) :=
  List.rec (fun _ => []) (fun r _ ih i =>
    (bif Nat.beq i k then r.map negEntry else mutRow k (rowEntry r k) r 0 rk) :: ih (Nat.succ i)) M

/-- Successive mutations, each evaluated before the next. -/
noncomputable def mutRowsList (ks : List ℕ) : List (List ℤ) → List (List ℤ) :=
  List.rec (fun M => M) (fun k _ ih M => forceRows (mutRowsFrom k (rowAt M k) M 0) ih) ks

/-- Evaluation does not change a natural number. -/
theorem forceNat_eq {α : Type*} (x : ℕ) (k : ℕ → α) : forceNat x k = k x := by
  cases x <;> rfl

/-- Evaluation does not change an integer. -/
theorem forceInt_eq {α : Type*} (x : ℤ) (k : ℤ → α) : forceInt x k = k x := by
  cases x with
  | ofNat m => exact forceNat_eq m fun m => k (.ofNat m)
  | negSucc m => exact forceNat_eq m fun m => k (.negSucc m)

/-- Evaluation does not change a row. -/
theorem forceRow_eq {α : Type*} (r : List ℤ) (k : List ℤ → α) : forceRow r k = k r := by
  induction r generalizing k with
  | nil => rfl
  | cons x r ih => exact (forceInt_eq x fun x => forceRow r fun r => k (x :: r)).trans (ih _)

/-- Evaluation does not change a list of rows. -/
theorem forceRows_eq {α : Type*} (M : List (List ℤ)) (k : List (List ℤ) → α) :
    forceRows M k = k M := by
  induction M generalizing k with
  | nil => rfl
  | cons x M ih => exact (forceRow_eq x fun x => forceRows M fun r => k (x :: r)).trans (ih _)

/-- The entries of a row. -/
theorem rowEntry_eq (r : List ℤ) (j : ℕ) : rowEntry r j = r.getD j 0 := by
  induction r generalizing j with
  | nil => rfl
  | cons x r ih => cases j with
    | zero => rfl
    | succ m => exact (ih m).trans List.getD_cons_succ.symm

/-- The rows of a list of rows. -/
theorem rowAt_eq (M : List (List ℤ)) (j : ℕ) : rowAt M j = M.getD j [] := by
  induction M generalizing j with
  | nil => rfl
  | cons x M ih => cases j with
    | zero => rfl
    | succ m => exact (ih m).trans List.getD_cons_succ.symm

/-- The negative by cases is the negative. -/
theorem negEntry_eq (x : ℤ) : negEntry x = -x := by
  cases x with
  | ofNat m => exact Int.negOfNat_eq
  | negSucc m => rfl

/-- The change of an entry by a mutation. -/
theorem addMutation_eq (x a b : ℤ) :
    addMutation x a b = x + (absInt a * b + a * absInt b) / 2 := by
  have hp : ∀ m : ℕ, absInt (Int.ofNat m) = (m : ℤ) := fun _ => rfl
  have hn : ∀ m : ℕ, absInt (Int.negSucc m) = (m : ℤ) + 1 := fun _ => rfl
  cases a with
  | ofNat a => cases b with
    | ofNat b =>
      show x + Int.ofNat (a * b) = _
      rw [hp, hp]
      simp [← two_mul]
    | negSucc b =>
      show x = _
      simp only [hp, hn]
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]
      ring_nf
      simp
  | negSucc a => cases b with
    | ofNat b =>
      show x = _
      simp only [hp, hn]
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]
      ring_nf
      simp
    | negSucc b =>
      show x + Int.negOfNat ((a + 1) * (b + 1)) = _
      simp only [hn]
      simp only [Int.negSucc_eq, Int.negOfNat_eq, Int.ofNat_eq_natCast]
      congr 1
      refine (Int.ediv_eq_of_eq_mul_left two_ne_zero ?_).symm
      push_cast
      ring

/-- The entries of a mutated row. -/
theorem mutRow_spec (k : ℕ) (a : ℤ) (r : List ℤ) :
    ∀ (o : ℕ) (rk : List ℤ), r.length = rk.length →
      (mutRow k a r o rk).length = r.length ∧ ∀ j < r.length, (mutRow k a r o rk).getD j 0 =
        if o + j = k then -r.getD j 0
        else r.getD j 0 + (absInt a * rk.getD j 0 + a * absInt (rk.getD j 0)) / 2 := by
  induction r with
  | nil => exact fun o rk _ => ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | cons x r ih =>
    intro o rk h
    obtain _ | ⟨b, rk⟩ := rk
    · simp at h
    · obtain ⟨hl, hv⟩ := ih (o + 1) rk (by simpa using h)
      refine ⟨congrArg Nat.succ hl, fun j hj => ?_⟩
      cases j with
      | zero =>
        show (bif Nat.beq o k then negEntry x else addMutation x a b) = _
        by_cases ho : o = k
        · simp [ho, Nat.beq_refl, negEntry_eq]
        · simp [ho, show Nat.beq o k = false from Bool.eq_false_iff.2
            (fun h => ho (Nat.eq_of_beq_eq_true h)), addMutation_eq]
      | succ m =>
        refine (List.getD_cons_succ.trans (hv m (by simpa using hj))).trans ?_
        simp only [List.getD_cons_succ, Nat.add_right_comm o 1 m, ← Nat.add_assoc]

/-- The rows after a mutation. -/
theorem mutRowsFrom_spec (k : ℕ) (rk : List ℤ) (M : List (List ℤ)) :
    ∀ o : ℕ, (∀ r ∈ M, r.length = rk.length) →
      (mutRowsFrom k rk M o).length = M.length ∧ ∀ i < M.length,
        ((mutRowsFrom k rk M o).getD i []).length = rk.length ∧
        ∀ j < rk.length, entryAt (mutRowsFrom k rk M o) i j =
          if o + i = k ∨ j = k then -entryAt M i j
          else entryAt M i j + (absInt (entryAt M i k) * rk.getD j 0 +
            entryAt M i k * absInt (rk.getD j 0)) / 2 := by
  induction M with
  | nil => exact fun o _ => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | cons r M ih =>
    intro o h
    obtain ⟨hl, hv⟩ := ih (o + 1) fun s hs => h s (List.mem_cons_of_mem r hs)
    refine ⟨congrArg Nat.succ hl, fun i hi => ?_⟩
    cases i with
    | zero =>
      have hr := h r List.mem_cons_self
      obtain ⟨hrl, hrv⟩ := mutRow_spec k (rowEntry r k) r 0 rk hr
      show (bif Nat.beq o k then r.map negEntry
          else mutRow k (rowEntry r k) r 0 rk).length = rk.length ∧
        ∀ j < rk.length, (bif Nat.beq o k then r.map negEntry
          else mutRow k (rowEntry r k) r 0 rk).getD j 0 = _
      by_cases ho : o = k
      · refine ⟨by simp [ho, Nat.beq_refl, hr], fun j hj => ?_⟩
        simp [ho, Nat.beq_refl, entryAt, negEntry_eq, List.getElem?_eq_getElem (hr ▸ hj)]
      · have hb : Nat.beq o k = false :=
          Bool.eq_false_iff.2 fun h => ho (Nat.eq_of_beq_eq_true h)
        refine ⟨by simp [hb, hrl, hr], fun j hj => ?_⟩
        simp only [hb, cond_false, Nat.add_zero, ho, false_or]
        rw [hrv j (hr.symm ▸ hj), rowEntry_eq]
        simp [entryAt]
    | succ m =>
      obtain ⟨h1, h2⟩ := hv m (by simpa using hi)
      refine ⟨by rw [← h1]; rfl, fun j hj => ?_⟩
      refine Eq.trans (show entryAt (mutRowsFrom k rk (r :: M) o) (m + 1) j =
        entryAt (mutRowsFrom k rk M (o + 1)) m j from rfl) ((h2 j hj).trans ?_)
      simp only [entryAt, List.getD_cons_succ, Nat.add_right_comm o 1 m, ← Nat.add_assoc]

/-- The rows are a square of size `n`. -/
def IsSquareRows (n : ℕ) (M : List (List ℤ)) : Prop :=
  M.length = n ∧ ∀ r ∈ M, r.length = n

/-- Tabulated rows are square. -/
theorem isSquareRows_tabulate (n : ℕ) (f : ℕ → ℕ → ℤ) : IsSquareRows n (tabulate n f) :=
  ⟨by simp [tabulate], fun r hr => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    simp⟩

/-- Square rows are determined by their entries. -/
theorem IsSquareRows.ext {n : ℕ} {M M' : List (List ℤ)} (h : IsSquareRows n M)
    (h' : IsSquareRows n M') (he : ∀ i < n, ∀ j < n, entryAt M i j = entryAt M' i j) : M = M' := by
  refine List.ext_getElem (h.1.trans h'.1.symm) fun i hi hi' => ?_
  refine List.ext_getElem ((h.2 _ (List.getElem_mem hi)).trans
    (h'.2 _ (List.getElem_mem hi')).symm) fun j hj hj' => ?_
  have := he i (h.1 ▸ hi) j (h.2 _ (List.getElem_mem hi) ▸ hj)
  simpa [entryAt, hi, hi', hj, hj'] using this

/-- The two mutations of square rows agree. -/
theorem mutRowsFrom_eq_mutateRows {n : ℕ} {M : List (List ℤ)} (h : IsSquareRows n M) {k : ℕ}
    (hk : k < n) : mutRowsFrom k (rowAt M k) M 0 = mutateRows n M k := by
  have hrk : (rowAt M k).length = n := by
    rw [rowAt_eq, List.getD_eq_getElem _ _ (h.1.symm ▸ hk)]
    exact h.2 _ (List.getElem_mem _)
  obtain ⟨hl, hv⟩ := mutRowsFrom_spec k (rowAt M k) M 0 fun r hr => (h.2 r hr).trans hrk.symm
  refine IsSquareRows.ext (n := n) ⟨hl.trans h.1, fun r hr => ?_⟩
    (isSquareRows_tabulate n _) fun i hi j hj => ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi' : i < M.length := hl ▸ hi
    rw [← List.getD_eq_getElem (d := []) _ hi]
    exact (hv i hi').1.trans hrk
  · rw [(hv i (h.1.symm ▸ hi)).2 j (hrk.symm ▸ hj), mutateRows, entryAt_tabulate _ hi hj,
      rowAt_eq, Nat.zero_add]
    rfl

/-- The successive mutations of square rows agree. -/
theorem mutRowsList_eq_mutateRowsList {n : ℕ} {M : List (List ℤ)} (h : IsSquareRows n M)
    (ks : List ℕ) (hks : ∀ k ∈ ks, k < n) : mutRowsList ks M = mutateRowsList n M ks := by
  induction ks generalizing M with
  | nil => rfl
  | cons k ks ih =>
    refine (forceRows_eq _ _).trans ?_
    rw [mutRowsFrom_eq_mutateRows h (hks k List.mem_cons_self)]
    exact ih (isSquareRows_tabulate n _) fun l hl => hks l (List.mem_cons_of_mem k hl)

end Cluster.Quiv
