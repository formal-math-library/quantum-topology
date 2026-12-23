import Canon.Lemmas.Braid.WordAlgorithm
import Canon.Lemmas.Garside.NormalForm

/-!
# Thurston's algorithm on tables of permutations

The algorithm of `Canon.Lemmas.Braid.WordAlgorithm` works on lists of integers. This file shows
that these lists are tables of permutations, and that on such tables the pair step and the
cascade of the algorithm are the pair step and the cascade on permutations of
`Canon.Lemmas.Garside.NormalForm`.

## Main definitions

* `Braid.WordAlgorithm.permTable`: the table `[v 0, …, v (n - 1)]` of a permutation `v`.
* `Braid.WordAlgorithm.IsTable`: a list of the numbers `0, …, n - 1` in some order.
* `Braid.WordAlgorithm.permStep`: the pair step on permutations.

## Main results

* `Braid.WordAlgorithm.isTable_permTable`, `Braid.WordAlgorithm.IsTable.exists_eq_permTable`:
  the tables of size `n` are the tables of the permutations of `0, …, n - 1`.
* `Braid.WordAlgorithm.exists_isGreatestAdmissible_pairStep`: the pair step on the tables of
  `γ` and `π` gives the tables of `γ * s` and `s⁻¹ * π` for the greatest admissible `s`.
* `Braid.WordAlgorithm.cascade_permTable`: the cascade on tables is the cascade on
  permutations.
* `Braid.WordAlgorithm.isTable_of_mem_run`, `Braid.WordAlgorithm.length_snd_run`,
  `Braid.WordAlgorithm.fst_run_le`: after a word with letters in range, every factor is a
  table, there is one factor for each letter, and the exponent is at most the length.
-/

namespace Braid.WordAlgorithm

open Garside.Perm Garside.WeakMeet

variable {n m : ℕ}

/-! ### Tables of permutations -/

/-- The table of a permutation `v` of `0, …, n - 1`: the list `[v 0, …, v (n - 1)]`. -/
def permTable (v : Equiv.Perm (Fin n)) : List ℤ :=
  List.ofFn fun i => ((v i : ℕ) : ℤ)

/-- The table of a permutation of `0, …, n - 1` has `n` entries. -/
@[simp] theorem length_permTable (v : Equiv.Perm (Fin n)) : (permTable v).length = n := by
  simp [permTable]

/-- The entries of the table of a permutation. -/
theorem getElem_permTable (v : Equiv.Perm (Fin n)) (i : ℕ) (h : i < (permTable v).length) :
    (permTable v)[i] = ((v ⟨i, by simpa using h⟩ : ℕ) : ℤ) := by
  simp [permTable]

/-- A permutation is determined by its table. -/
theorem permTable_injective : Function.Injective (permTable : Equiv.Perm (Fin n) → List ℤ) := by
  intro u v h
  have h1 := List.ofFn_injective h
  ext i
  have h2 := congrFun h1 i
  exact_mod_cast h2

/-- The table of a permutation has no repeated entry. -/
theorem nodup_permTable (v : Equiv.Perm (Fin n)) : (permTable v).Nodup := by
  rw [permTable, List.nodup_ofFn]
  intro i j h
  apply v.injective
  ext
  have h' : ((v i : ℕ) : ℤ) = ((v j : ℕ) : ℤ) := h
  exact_mod_cast h'

/-- A list of the values of a function on `0, …, n - 1` that agree with the values of a
permutation is the table of the permutation. -/
theorem map_range_eq_permTable (v : Equiv.Perm (Fin n)) (f : ℕ → ℤ)
    (h : ∀ i : Fin n, f i = ((v i : ℕ) : ℤ)) : (List.range n).map f = permTable v := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < n := by simpa using h1
    rw [getElem_permTable, List.getElem_map, List.getElem_range]
    exact h ⟨i, hi⟩

/-- The table of the identity is `[0, …, n - 1]`. -/
theorem map_range_eq_permTable_one :
    ((List.range n).map fun p : ℕ => (p : ℤ)) = permTable (1 : Equiv.Perm (Fin n)) :=
  map_range_eq_permTable 1 _ fun _ => rfl

/-- The table of the order reversing permutation is `[n - 1, …, 0]`. -/
theorem map_range_eq_permTable_revPerm :
    ((List.range n).map fun p : ℕ => (n : ℤ) - 1 - p) =
      permTable (Fin.revPerm : Equiv.Perm (Fin n)) := by
  apply map_range_eq_permTable
  intro i
  rw [Fin.revPerm_apply, Fin.val_rev]
  have := i.isLt
  omega

/-- The inverse table of the table of a permutation is the table of the inverse. -/
theorem invTable_permTable (v : Equiv.Perm (Fin n)) : invTable (permTable v) = permTable v⁻¹ := by
  rw [invTable, length_permTable]
  apply map_range_eq_permTable
  intro i
  have h1 : (v⁻¹ i : ℕ) < (permTable v).length := by simp
  have h2 : (permTable v)[(v⁻¹ i : ℕ)] = ((i : ℕ) : ℤ) := by
    rw [getElem_permTable]
    simp
  have h3 := (nodup_permTable v).idxOf_getElem (v⁻¹ i : ℕ) h1
  rw [h2] at h3
  rw [h3]

/-- The table of a generator: the table of an adjacent transposition. -/
theorem letterTable_false (j : Fin m) :
    letterTable (m + 1) (j : ℤ) false = permTable (adjSwap j) := by
  apply map_range_eq_permTable
  intro i
  rw [adjSwap_val]
  simp only [cond_false]
  have := i.isLt
  have := j.isLt
  split_ifs <;> omega

/-- The table of the fundamental element divided on the right by a generator: the table of the
product of the order reversing permutation and an adjacent transposition. -/
theorem letterTable_true (j : Fin m) :
    letterTable (m + 1) (j : ℤ) true = permTable (Fin.revPerm * adjSwap j) := by
  apply map_range_eq_permTable
  intro i
  rw [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev, adjSwap_val]
  simp only [cond_true]
  have := i.isLt
  have := j.isLt
  split_ifs <;> omega

/-! ### Tables -/

/-- A table of size `n`: a list of the numbers `0, …, n - 1` in some order. -/
def IsTable (n : ℕ) (l : List ℤ) : Prop :=
  l.Perm ((List.range n).map Nat.cast)

/-- The table of a permutation of `0, …, n - 1` is a table of size `n`. -/
theorem isTable_permTable (v : Equiv.Perm (Fin n)) : IsTable n (permTable v) := by
  have h1 : permTable v = ((List.finRange n).map v).map fun i : Fin n => ((i : ℕ) : ℤ) := by
    rw [permTable, List.ofFn_eq_map, List.map_map]
    rfl
  have h2 : ((List.range n).map Nat.cast : List ℤ) =
      (List.finRange n).map fun i : Fin n => ((i : ℕ) : ℤ) := by
    rw [← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  rw [IsTable, h1, h2]
  exact v.map_finRange_perm.map _

/-- A table of size `n` has `n` entries. -/
theorem IsTable.length_eq {l : List ℤ} (h : IsTable n l) : l.length = n := by
  rw [List.Perm.length_eq h]
  simp

/-- A table has no repeated entry. -/
theorem IsTable.nodup {l : List ℤ} (h : IsTable n l) : l.Nodup := by
  rw [List.Perm.nodup_iff h]
  exact (List.nodup_range).map (fun a b hab => by exact_mod_cast hab)

/-- The entries of a table of size `n` are the integers `0, …, n - 1`. -/
theorem IsTable.mem_iff {l : List ℤ} (h : IsTable n l) {z : ℤ} : z ∈ l ↔ 0 ≤ z ∧ z < n := by
  rw [List.Perm.mem_iff h, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [List.mem_range] at ha
    exact ⟨Int.natCast_nonneg a, by exact_mod_cast ha⟩
  · rintro ⟨h0, h1⟩
    refine ⟨z.toNat, ?_, ?_⟩
    · rw [List.mem_range]
      omega
    · exact Int.toNat_of_nonneg h0

/-- Every table of size `n` is the table of a permutation of `0, …, n - 1`. -/
theorem IsTable.exists_eq_permTable {l : List ℤ} (h : IsTable n l) :
    ∃ v : Equiv.Perm (Fin n), l = permTable v := by
  have hlen := h.length_eq
  have hmem : ∀ i : Fin n, 0 ≤ l[i.val]'(by rw [hlen]; exact i.isLt) ∧
      l[i.val]'(by rw [hlen]; exact i.isLt) < n := fun i =>
    h.mem_iff.1 (List.getElem_mem _)
  let f : Fin n → Fin n := fun i =>
    ⟨(l[i.val]'(by rw [hlen]; exact i.isLt)).toNat, by have := hmem i; omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    have h1 : (l[i.val]'(by rw [hlen]; exact i.isLt)).toNat =
        (l[j.val]'(by rw [hlen]; exact j.isLt)).toNat := congrArg Fin.val hij
    have h2 : l[i.val]'(by rw [hlen]; exact i.isLt) = l[j.val]'(by rw [hlen]; exact j.isLt) := by
      have := hmem i
      have := hmem j
      omega
    exact Fin.ext ((List.Nodup.getElem_inj_iff h.nodup).1 h2)
  refine ⟨Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩, ?_⟩
  apply List.ext_getElem
  · rw [hlen, length_permTable]
  · intro i h1 h2
    rw [getElem_permTable]
    have hi : i < n := by rw [← hlen]; exact h1
    have h3 : 0 ≤ l[i] ∧ l[i] < n := hmem ⟨i, hi⟩
    change l[i] = (((l[i]'h1).toNat : ℕ) : ℤ)
    omega

/-- The table of a letter with an index `j` such that `0 ≤ j` and `j + 1 < n` is a table of
size `n`. -/
theorem isTable_letterTable {j : ℤ} (h0 : 0 ≤ j) (h1 : j + 1 < n) (neg : Bool) :
    IsTable n (letterTable n j neg) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj : j.toNat < m := by omega
  have hj' : j = ((⟨j.toNat, hj⟩ : Fin m) : ℤ) := by
    change j = ((j.toNat : ℕ) : ℤ)
    omega
  rw [hj']
  cases neg
  · rw [letterTable_false]
    exact isTable_permTable _
  · rw [letterTable_true]
    exact isTable_permTable _

/-! ### The pair step -/

/-- The pair step on the tables of two permutations `γ` and `π` gives the tables of `γ * s` and
of `s⁻¹ * π`, for the greatest admissible permutation `s` of the pair. -/
theorem exists_isGreatestAdmissible_pairStep (γ π : Equiv.Perm (Fin n)) :
    ∃ s : Equiv.Perm (Fin n), IsGreatestAdmissible γ π s ∧
      pairStep (permTable γ) (permTable π) = (permTable (γ * s), permTable (s⁻¹ * π)) := by
  have hx : Function.Injective fun i : Fin n => ((γ i : ℕ) : ℤ) := by
    intro i j h
    apply γ.injective
    ext
    have h' : ((γ i : ℕ) : ℤ) = ((γ j : ℕ) : ℤ) := h
    exact_mod_cast h'
  have hy : Function.Injective fun i : Fin n => ((π⁻¹ i : ℕ) : ℤ) := by
    intro i j h
    apply π⁻¹.injective
    ext
    have h' : ((π⁻¹ i : ℕ) : ℤ) = ((π⁻¹ j : ℕ) : ℤ) := h
    exact_mod_cast h'
  obtain ⟨s, h1, h2, h3⟩ := exists_perm_sort _ _ hx hy
  have hcast : ∀ (u : Equiv.Perm (Fin n)) (a b : Fin n),
      ((u a : ℕ) : ℤ) < ((u b : ℕ) : ℤ) ↔ u a < u b := fun u a b => by
    rw [Fin.lt_def]
    exact Int.ofNat_lt
  have hadm : ∀ s' : Equiv.Perm (Fin n), IsAdmissible γ π s' ↔
      ∀ c d, c < d → s'.symm d < s'.symm c →
        ((γ c : ℕ) : ℤ) < ((γ d : ℕ) : ℤ) ∧ ((π⁻¹ d : ℕ) : ℤ) < ((π⁻¹ c : ℕ) : ℤ) := by
    intro s'
    simp only [hcast]
    rfl
  refine ⟨s, ⟨(hadm s).2 h2, fun s' hs' => h3 s' ((hadm s').1 hs')⟩, ?_⟩
  have hzip : (permTable γ).zip (invTable (permTable π)) =
      List.ofFn fun i : Fin n => (((γ i : ℕ) : ℤ), ((π⁻¹ i : ℕ) : ℤ)) := by
    rw [invTable_permTable, permTable, permTable, List.ofFn_eq_map, List.ofFn_eq_map,
      List.zip_map', List.ofFn_eq_map]
  rw [pairStep, hzip, h1, List.map_ofFn, List.map_ofFn]
  have e1 : (List.ofFn (Prod.fst ∘ fun t : Fin n => (((γ (s t) : ℕ) : ℤ), ((π⁻¹ (s t) : ℕ) : ℤ))))
      = permTable (γ * s) := rfl
  have e2 : (List.ofFn (Prod.snd ∘ fun t : Fin n => (((γ (s t) : ℕ) : ℤ), ((π⁻¹ (s t) : ℕ) : ℤ))))
      = permTable (π⁻¹ * s) := rfl
  rw [e1, e2, invTable_permTable, mul_inv_rev, inv_inv]

/-- The pair step keeps tables. -/
theorem IsTable.pairStep {x b : List ℤ} (hx : IsTable n x) (hb : IsTable n b) :
    IsTable n (pairStep x b).1 ∧ IsTable n (pairStep x b).2 := by
  obtain ⟨γ, rfl⟩ := hx.exists_eq_permTable
  obtain ⟨π, rfl⟩ := hb.exists_eq_permTable
  obtain ⟨s, -, hs⟩ := exists_isGreatestAdmissible_pairStep γ π
  rw [hs]
  exact ⟨isTable_permTable _, isTable_permTable _⟩

/-- The pair step on permutations: the pair `(γ, π)` is sent to `(γ * s, s⁻¹ * π)` for the
greatest admissible permutation `s` of the pair. -/
noncomputable def permStep (γ π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) :=
  (γ * (exists_isGreatestAdmissible_pairStep γ π).choose,
    (exists_isGreatestAdmissible_pairStep γ π).choose⁻¹ * π)

/-- The pair step on permutations is a correct pair step. -/
theorem isPairStep_permStep : IsPairStep (permStep (n := n)) := fun γ π =>
  ⟨_, (exists_isGreatestAdmissible_pairStep γ π).choose_spec.1, rfl⟩

/-- The pair step on tables of permutations is the pair step on permutations. -/
theorem pairStep_permTable (γ π : Equiv.Perm (Fin n)) :
    pairStep (permTable γ) (permTable π) =
      (permTable (permStep γ π).1, permTable (permStep γ π).2) :=
  (exists_isGreatestAdmissible_pairStep γ π).choose_spec.2

/-! ### The cascade -/

/-- The cascade lengthens the list of factors by one. -/
@[simp] theorem length_cascade (x : List ℤ) (fs : List (List ℤ)) :
    (cascade x fs).length = fs.length + 1 := by
  induction fs generalizing x with
  | nil => rfl
  | cons b fs ih => simp [cascade, ih]

/-- The cascade of a table through a list of tables is a list of tables. -/
theorem isTable_of_mem_cascade {x : List ℤ} {fs : List (List ℤ)} (hx : IsTable n x)
    (hfs : ∀ t ∈ fs, IsTable n t) : ∀ t ∈ cascade x fs, IsTable n t := by
  induction fs generalizing x with
  | nil =>
    intro t ht
    rw [cascade, List.mem_singleton] at ht
    rw [ht]
    exact hx
  | cons b fs ih =>
    intro t ht
    have hb := hfs b List.mem_cons_self
    rw [cascade, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact (hx.pairStep hb).1
    · exact ih (hx.pairStep hb).2 (fun t ht => hfs t (List.mem_cons_of_mem _ ht)) t ht

/-- The cascade on tables of permutations is the cascade on permutations. -/
theorem cascade_permTable (γ : Equiv.Perm (Fin n)) (L : List (Equiv.Perm (Fin n))) :
    cascade (permTable γ) (L.map permTable) = (cascadePerm permStep γ L).map permTable := by
  induction L generalizing γ with
  | nil => rfl
  | cons π L ih =>
    rw [List.map_cons, cascade, pairStep_permTable, ih, cascadePerm, List.map_cons]

/-! ### The state after a word -/

/-- The number of inverse letters read is at most the length of the word. -/
theorem fst_run_le (n : ℕ) (w : List ℤ) : (run n w).1 ≤ w.length := by
  induction w with
  | nil => simp [run]
  | cons c w ih =>
    have h : run n (c :: w) = step n c (run n w) := rfl
    rw [h, step, List.length_cons]
    split_ifs <;> dsimp only <;> omega

/-- There is one factor for each letter read. -/
theorem length_snd_run (n : ℕ) (w : List ℤ) : (run n w).2.length = w.length := by
  induction w with
  | nil => simp [run]
  | cons c w ih =>
    have h : run n (c :: w) = step n c (run n w) := rfl
    rw [h, step, List.length_cons]
    split_ifs <;> simp [ih]

/-- After a word whose letters `c` satisfy `c ≠ 0` and `|c| < n`, every factor is a table of
size `n`. -/
theorem isTable_of_mem_run {w : List ℤ} (hw : ∀ c ∈ w, c ≠ 0 ∧ |c| < n) :
    ∀ t ∈ (run n w).2, IsTable n t := by
  induction w with
  | nil => simp [run]
  | cons c w ih =>
    have h : run n (c :: w) = step n c (run n w) := rfl
    obtain ⟨hc0, hcn⟩ := hw c List.mem_cons_self
    have hc1 : 1 ≤ |c| := Int.one_le_abs hc0
    have ih' := ih fun c hc => hw c (List.mem_cons_of_mem _ hc)
    rw [h, step]
    split_ifs
    all_goals
      exact isTable_of_mem_cascade (isTable_letterTable (by omega) (by omega) _) ih'

/-! ### Further facts on tables and on the effect of a letter -/

/-- A rearrangement of a table is a table. -/
theorem IsTable.of_perm {l l' : List ℤ} (h : IsTable n l) (hp : l'.Perm l) : IsTable n l' :=
  List.Perm.trans hp h

/-- The inverse table of a table is a table. -/
theorem IsTable.invTable {l : List ℤ} (h : IsTable n l) : IsTable n (invTable l) := by
  obtain ⟨v, rfl⟩ := h.exists_eq_permTable
  rw [invTable_permTable]
  exact isTable_permTable _

/-- The entries of a table of size `n` are at most `n` in absolute value. -/
theorem IsTable.natAbs_le {l : List ℤ} (h : IsTable n l) {B : ℕ} (hB : n ≤ B) :
    ∀ z ∈ l, z.natAbs ≤ B := by
  intro z hz
  have := h.mem_iff.1 hz
  omega

/-- The effect of a letter on a state, with the two cases written as one. -/
theorem step_eq (n : ℕ) (c : ℤ) (st : ℕ × List (List ℤ)) :
    step n c st = (if 0 < c then st.1 else st.1 + 1,
      cascade (letterTable n (if st.1 % 2 = 0 then |c| - 1 else n - 2 - (|c| - 1))
        (!decide (0 < c))) st.2) := by
  unfold step
  by_cases hc : 0 < c
  · simp [hc]
  · simp [hc]

end Braid.WordAlgorithm
