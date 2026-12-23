import Canon.AlgebraicTopology.Spectrum.Symmetric.Multimorphism
import Mathlib.GroupTheory.Perm.Fin

/-!
# The sign of the insertion of one place behind a block

The permutation that moves the last of `d₁ + ⋯ + dᵣ + 1` places behind the `i`-th block has the sign
`(-1)^(dᵢ₊₁ + ⋯ + dᵣ)`.
-/

open Finset

namespace ComplementaryLemmas

variable {r : ℕ}

/-- The places before the `j`-th block. -/
def placesBefore (d : Fin r → ℕ) (j : Fin r) : ℕ :=
  ∑ l, if l < j then d l else 0

/-- The places after the `j`-th block. -/
def placesAfter (d : Fin r → ℕ) (j : Fin r) : ℕ :=
  ∑ l, if j < l then d l else 0

/-- The places of the `j`-th block follow those before it. -/
theorem finSigmaFinEquiv_val (d : Fin r → ℕ) (j : Fin r) (a : Fin (d j)) :
    (finSigmaFinEquiv ⟨j, a⟩ : ℕ) = placesBefore d j + a := by
  rw [finSigmaFinEquiv_apply, placesBefore, ← sum_filter]
  congr 1
  refine sum_bij (fun l _ => Fin.castLE j.2.le l) (fun l _ => ?_) (fun l _ l' _ h => ?_)
    (fun l hl => ?_) fun _ _ => rfl
  · exact mem_filter.2 ⟨mem_univ _, l.2⟩
  · exact Fin.castLE_injective _ h
  · exact ⟨⟨l, (mem_filter.1 hl).2⟩, mem_univ _, rfl⟩

/-- The number of all places. -/
theorem placesBefore_add (d : Fin r → ℕ) (j : Fin r) :
    placesBefore d j + d j + placesAfter d j = ∑ l, d l := by
  have h : ∀ l, d l = (if l < j then d l else 0) + (if l = j then d l else 0) +
      if j < l then d l else 0 := fun l => by
    rcases lt_trichotomy l j with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp
    · simp [h, h.ne', h.not_gt]
  rw [sum_congr rfl fun l _ => h l, sum_add_distrib, sum_add_distrib, sum_ite_eq' univ j]
  simp [placesBefore, placesAfter]

/-- A block lies before each later one. -/
theorem placesBefore_mono (d : Fin r → ℕ) {i j : Fin r} (h : i < j) :
    placesBefore d i + d i ≤ placesBefore d j := by
  rw [placesBefore, ← sum_ite_eq' univ i d |>.trans (if_pos (mem_univ i)), ← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  rcases lt_trichotomy l i with h' | rfl | h'
  · simp [h', h'.ne, h'.trans h]
  · simp [h]
  · simp [h'.ne', h'.not_gt]

/-- The insertion of places keeps the old places of each block. -/
theorem blockInsert_castAdd (d m : Fin r → ℕ) {n k : ℕ} (h : ∑ i, d i = n) (h' : ∑ i, m i = k)
    (j : Fin r) (a : Fin (d j)) : (blockInsert d m h h' (Fin.castAdd k (blocks d h ⟨j, a⟩)) : ℕ) =
      finSigmaFinEquiv (n := fun i => d i + m i) ⟨j, Fin.castAdd (m j) a⟩ := by
  simp only [blockInsert, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply]
  rfl

/-- The insertion of places puts the new places of each block behind the old ones. -/
theorem blockInsert_natAdd (d m : Fin r → ℕ) {n k : ℕ} (h : ∑ i, d i = n) (h' : ∑ i, m i = k)
    (j : Fin r) (a : Fin (m j)) : (blockInsert d m h h' (Fin.natAdd n (blocks m h' ⟨j, a⟩)) : ℕ) =
      finSigmaFinEquiv (n := fun i => d i + m i) ⟨j, Fin.natAdd (d j) a⟩ := by
  simp only [blockInsert, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm_apply_apply]
  rfl

/-- The insertion of one place behind the `i`-th block is a cycle. -/
theorem blockInsert_single_eq (d m : Fin r → ℕ) (i : Fin r) (hm : ∀ j, m j = if j = i then 1 else 0)
    {n : ℕ} (h : ∑ j, d j = n) (h' : ∑ j, m j = 1) :
    blockInsert d m h h' = Fin.cycleIcc ⟨placesBefore d i + d i, by
      have := placesBefore_add d i; omega⟩ (Fin.last n) := by
  have hn := placesBefore_add d i
  have hb : ∀ j, placesBefore (fun j => d j + m j) j =
      placesBefore d j + if i < j then 1 else 0 := fun j => by
    have : ∀ l, (if l < j then d l + m l else 0) =
        (if l < j then d l else 0) + if l = i then if i < j then 1 else 0 else 0 := fun l => by
      rw [hm]
      by_cases hl : l = i
      · subst hl
        simp only [if_true]
        split_ifs <;> rfl
      · simp [hl]
    rw [placesBefore, sum_congr rfl fun l _ => this l, sum_add_distrib, sum_ite_eq' univ i,
      if_pos (mem_univ i)]
    rfl
  refine Equiv.ext fun x => Fin.ext ?_
  induction x using Fin.addCases with
  | left x =>
    obtain ⟨⟨j, a⟩, rfl⟩ := (blocks d h).surjective x
    rw [blockInsert_castAdd, finSigmaFinEquiv_val, hb]
    have hx : (Fin.castAdd 1 (blocks d h ⟨j, a⟩) : ℕ) = placesBefore d j + a :=
      finSigmaFinEquiv_val d j a
    have ha : (Fin.castAdd (m j) a : ℕ) = a := rfl
    by_cases hj : i < j
    · have hij := placesBefore_mono d hj
      have hlast : Fin.castAdd 1 (blocks d h ⟨j, a⟩) < Fin.last n := Fin.castSucc_lt_last _
      rw [Fin.cycleIcc_of_ge_of_lt (Fin.le_def.2 (by rw [hx]; dsimp only; omega)) hlast,
        Fin.val_add_one_of_lt hlast, hx, ha, if_pos hj]
      omega
    · rw [Fin.cycleIcc_of_lt (Fin.lt_def.2 ?_), hx, ha, if_neg hj, Nat.add_zero]
      rw [hx]
      rcases eq_or_lt_of_le (not_lt.1 hj) with rfl | hj
      · exact Nat.add_lt_add_left a.2 _
      · exact ((Nat.add_lt_add_left a.2 _).trans_le (placesBefore_mono d hj)).trans_le
          (Nat.le_add_right _ _)
  | right x =>
    obtain ⟨⟨j, a⟩, rfl⟩ := (blocks m h').surjective x
    rw [blockInsert_natAdd, finSigmaFinEquiv_val, hb]
    have ha := a.2
    have hj : j = i := by
      by_contra hj
      have := hm j
      rw [if_neg hj] at this
      omega
    subst hj
    have hx : Fin.natAdd n (blocks m h' ⟨j, a⟩) = Fin.last n := Fin.ext (by
      have := (blocks m h' ⟨j, a⟩).2
      change n + _ = n
      omega)
    have ha' : (Fin.natAdd (d j) a : ℕ) = d j := by
      have := hm j
      rw [if_pos rfl] at this
      change d j + _ = d j
      omega
    rw [hx, Fin.cycleIcc_of_last (Fin.le_last _), if_neg (lt_irrefl j), ha', Nat.add_zero]

/-- **The insertion of one place** behind the `i`-th block has the sign `(-1)^(dᵢ₊₁ + ⋯ + dᵣ)`. -/
theorem sign_blockInsert_single (d m : Fin r → ℕ) (i : Fin r)
    (hm : ∀ j, m j = if j = i then 1 else 0) {n : ℕ} (h : ∑ j, d j = n) (h' : ∑ j, m j = 1) :
    Equiv.Perm.sign (blockInsert d m h h') = (-1) ^ placesAfter d i := by
  rw [blockInsert_single_eq d m i hm h h', Fin.sign_cycleIcc_of_le (Fin.le_last _)]
  congr 1
  have := placesBefore_add d i
  change n - (placesBefore d i + d i) = _
  omega

end ComplementaryLemmas
