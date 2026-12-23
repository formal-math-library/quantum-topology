/-
The raised family of a partition.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.RaisedFamilies
import Canon.Lemmas.DAHA.TypeA.Stable.BoxColumns

/-!
# The raised family of a partition

The columns are added from the last one to the first: each column puts one box on every slot
present and then opens the new slots.

## Main definitions

* `DAHA.TypeA.rowSlots`: the slots of a partition.
* `DAHA.TypeA.rowValue`: the normalised value of its raised family.

## Main results

* `DAHA.TypeA.exists_isRaised_rowSlots`: the raised family.
* `DAHA.TypeA.slotPoint_rowSlots`: its eigenvalues are the spectral point, reordered.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {q v c : Kˣ} {A : Subring K}

/-- The first `r` rows of a partition as slots, the last row first. -/
def rowSlots (μ : YoungDiagram) (r : ℕ) : List (ℕ × ℕ) :=
  ((List.range r).map fun i => (μ.rowLen i, i)).reverse

/-- The normalised value of the first `r` rows. -/
def rowValue (q v : Kˣ) (μ : YoungDiagram) (r n : ℕ) : K :=
  ∏ i ∈ Finset.range r, (((v : K) ^ 2) ^ i * ∏ j ∈ Finset.range (μ.rowLen i - 1),
    (((q ^ (-((j : ℤ) + 1)) : Kˣ) : K) * ((v : K) ^ 2) ^ i - ((v : K) ^ 2) ^ (n + 1)))

/-- A product over a list of indices. -/
theorem list_prod_map_range {M : Type*} [CommMonoid M] (F : ℕ → M) (s : ℕ) :
    ((List.range s).map F).prod = ∏ i ∈ Finset.range s, F i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]
    simp

/-- The number of slots. -/
theorem length_rowSlots (μ : YoungDiagram) (r : ℕ) : (rowSlots μ r).length = r := by
  simp [rowSlots]

/-- A new row is a new slot at the front. -/
theorem rowSlots_succ (μ : YoungDiagram) (r : ℕ) :
    rowSlots μ (r + 1) = (μ.rowLen r, r) :: rowSlots μ r := by
  simp [rowSlots, List.range_succ]

variable (hv : (v : K) ^ 2 ≠ 1) (hq : c * c = q) (hqA : ((q⁻¹ : Kˣ) : K) ∈ A)

include hv hq hqA in
/-- Every partition has a raised family. -/
theorem exists_isRaised_rowSlots (ht : (v : K) ^ 2 ∈ A) (hgen : IndependentParameters q v)
    (μ : YoungDiagram) :
    ∃ φ, IsRaised A q v c (rowSlots μ (μ.colLen 0)) μ.card (rowValue q v μ (μ.colLen 0))
      (fun n => twistScalar c v n μ) φ := by
  induction hd : μ.card using Nat.strong_induction_on generalizing μ with
  | _ d ih =>
  subst hd
  rcases Nat.eq_zero_or_pos (μ.colLen 0) with h0 | hpos
  · obtain rfl := eq_bot_of_colLen_eq_zero h0
    refine ⟨1, ?_⟩
    convert isRaised_nil A q v c using 1
    · simp [rowSlots, h0]
    · rfl
    · funext n; simp [rowValue, h0]
    · funext n; simp [twistScalar]
  set ν := removeColumn μ with hν
  set L := μ.colLen 0 with hL
  set s := ν.colLen 0 with hs
  have hsL : s ≤ L := colLen_removeColumn_le μ
  have hcard : μ.card = L + ν.card := card_eq_colLen_add μ
  have hrow : ∀ i < L, μ.rowLen i = ν.rowLen i + 1 := fun i hi => by
    have := rowLen_pos_of_lt hi
    rw [hν, rowLen_removeColumn]
    omega
  have hone : ∀ i, s ≤ i → i < L → μ.rowLen i = 1 := fun i h1 h2 => by
    rw [hrow i h2, YoungDiagram.rowLen_eq_zero_of_colLen_zero_le h1]
  have key : ∀ k, s + k ≤ L → ∃ φ, IsRaised A q v c (rowSlots μ (s + k)) (ν.card + (s + k))
      (rowValue q v μ (s + k)) (fun n => ∏ i ∈ Finset.range (s + k),
        ∏ j ∈ Finset.range (μ.rowLen i), c ^ (-(2 * (j : ℤ) + 1)) * v ^ (2 * (i : ℤ) - n)) φ := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨φ, hφ⟩ := ih ν.card (by omega) ν rfl
      rw [← List.nil_append (rowSlots ν s)] at hφ
      obtain ⟨φ', hφ'⟩ := hφ.exists_rotate hv hq hqA ht hgen _ fun x hx => by
        simp only [rowSlots, List.mem_reverse, List.mem_map, List.mem_range] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        exact rowLen_pos_of_lt hi
      refine ⟨φ', ?_⟩
      convert hφ' using 1
      · rw [List.append_nil, Nat.add_zero]
        simp only [rowSlots, List.map_reverse, List.map_map]
        congr 1
        refine List.map_congr_left fun i hi => ?_
        rw [List.mem_range] at hi
        simp [hrow i (by omega)]
      · rw [length_rowSlots, Nat.add_zero]
      · funext n
        rw [Nat.add_zero]
        simp only [rowSlots, List.map_reverse, List.map_map, List.prod_reverse,
          list_prod_map_range, rowValue, ← Finset.prod_mul_distrib, ← hs]
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        obtain ⟨m, hm⟩ : ∃ m, ν.rowLen i = m + 1 :=
          ⟨ν.rowLen i - 1, by have := rowLen_pos_of_lt hi; omega⟩
        simp only [hrow i (by omega), Function.comp_apply, hm, Nat.add_sub_cancel,
          Finset.prod_range_succ]
        push_cast
        ring
      · funext n
        rw [Nat.add_zero, twistScalar_eq_prod n ν (le_of_eq hs.symm)]
        simp only [rowSlots, List.map_reverse, List.map_map, List.prod_reverse,
          list_prod_map_range, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [hrow i (by omega), Finset.prod_range_succ]
        congr 1
        simp only [Function.comp_apply]
        rw [← hq, mul_zpow, ← zpow_add, ← zpow_neg_one, ← mul_assoc, ← zpow_add]
        congr 2
        ring
    | succ k ihk =>
      intro hk
      obtain ⟨φ, hφ⟩ := ihk (by omega)
      obtain ⟨φ', hφ'⟩ := hφ.exists_cons hv hq hqA ht
      refine ⟨φ', ?_⟩
      have h1 := hone (s + k) (by omega) (by omega)
      convert hφ' using 1
      · rw [← Nat.add_assoc, rowSlots_succ, h1, length_rowSlots]
      · omega
      · funext n
        rw [rowValue, ← Nat.add_assoc, Finset.prod_range_succ, length_rowSlots, h1]
        simp [rowValue]
      · funext n
        rw [← Nat.add_assoc, Finset.prod_range_succ, length_rowSlots, h1]
        simp
  obtain ⟨φ, hφ⟩ := key (L - s) (by omega)
  rw [Nat.add_sub_cancel' hsL] at hφ
  refine ⟨φ, ?_⟩
  convert hφ using 1
  · omega
  · funext n
    exact twistScalar_eq_prod n μ (le_of_eq hL.symm)

/-- The eigenvalue at a slot of a partition. -/
theorem slotPoint_rowSlots (μ : YoungDiagram) {i : ℕ} (hi : i ≤ n) :
    slotPoint q v n (rowSlots μ (μ.colLen 0)) i =
      q ^ (-(μ.rowLen (if i < μ.colLen 0 then μ.colLen 0 - 1 - i else n + μ.colLen 0 - i) : ℤ)) *
        v ^ (2 * ((if i < μ.colLen 0 then μ.colLen 0 - 1 - i else n + μ.colLen 0 - i : ℕ) : ℤ)
          - n) := by
  rw [slotPoint, length_rowSlots]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by rw [length_rowSlots]; exact h)]
    simp [rowSlots]
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_zero_le
      (show μ.colLen 0 ≤ n + μ.colLen 0 - i by omega)]
    simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul]
    congr 1
    omega

end DAHA.TypeA
