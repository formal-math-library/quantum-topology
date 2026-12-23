import Canon.Topology.Knot.Braid.Permutation

/-!
# The strings of positive permutation braids

`BraidGroup.permBraid π` is the positive permutation braid of `π`: read from the first letter of
its word, the string that starts at `i` ends at `π i`. The homomorphism `BraidGroup.toPerm` reads
a braid the other way, from the end of a string to its start, so it sends this braid to `π⁻¹`.
-/

namespace BraidGroup

variable {n : ℕ}

/-- The exchange of the positions `a` and `a + 1`. -/
private def exchange (t a : ℕ) : ℕ :=
  if t = a then a + 1 else if t = a + 1 then a else t

/-- A string follows the letters of a word one after the other, from the first to the last. -/
private theorem toPerm_prod_inv_val (L : List ℕ) (hL : ∀ a ∈ L, a < n - 1) (x : Fin n) :
    ((toPerm n (L.map (sigmaOfNat (n := n))).prod)⁻¹ x).val = L.foldl exchange x.val := by
  induction L generalizing x with
  | nil => simp
  | cons a L ih =>
    have ha := hL a (by simp)
    have hσ : toPerm n (sigmaOfNat a) = Equiv.swap (⟨a, by omega⟩ : Fin n) ⟨a + 1, by omega⟩ := by
      rw [sigmaOfNat, dif_pos ha]
      exact PresentedGroup.toGroup.of _
    rw [List.map_cons, List.prod_cons, map_mul, mul_inv_rev, Equiv.Perm.mul_apply,
      ih (fun b hb => hL b (by simp [hb])), hσ, Equiv.swap_inv, List.foldl_cons]
    congr 1
    simp only [Equiv.swap_apply_def, exchange, Fin.ext_iff]
    split_ifs <;> simp_all

/-- The run of letters `m - 1, …, m - c` takes position `m` to `m - c` and moves the positions
`m - c, …, m - 1` up by one. -/
private theorem foldl_run (m c t : ℕ) (hc : c ≤ m) :
    ((List.range c).map fun r => m - 1 - r).foldl exchange t =
      if t = m then m - c else if m - c ≤ t ∧ t < m then t + 1 else t := by
  induction c with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.foldl_nil]
    split_ifs <;> omega
  | succ c ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, exchange]
    split_ifs <;> omega

/-- The strings before the position `m` that end before `v`. -/
private def below (π : Equiv.Perm (Fin n)) (m : ℕ) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n => j.val < m ∧ π j < v).card

/-- The string at `m` adds one to the count if it ends before `v`. -/
private theorem below_succ (π : Equiv.Perm (Fin n)) {m : ℕ} (hm : m < n) (v : Fin n) :
    below π (m + 1) v = below π m v + if π ⟨m, hm⟩ < v then 1 else 0 := by
  have h : (Finset.univ.filter fun j : Fin n => j.val < m + 1 ∧ π j < v) =
      (Finset.univ.filter fun j : Fin n => j.val < m ∧ π j < v) ∪
        if π ⟨m, hm⟩ < v then {⟨m, hm⟩} else ∅ := by
    ext j
    have hj : j.val = m ↔ j = ⟨m, hm⟩ := by rw [Fin.ext_iff]
    split_ifs with h <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, Finset.notMem_empty, or_false, Order.lt_add_one_iff, le_iff_lt_or_eq,
      hj, or_and_right]
    · exact or_congr_right ⟨fun h => h.1, fun h' => ⟨h', h' ▸ h⟩⟩
    · exact or_iff_left fun h' => h (h'.1 ▸ h'.2)
  rw [below, h, Finset.card_union_of_disjoint]
  · split_ifs <;> simp [below]
  · rw [Finset.disjoint_left]
    intro j hj
    have := (Finset.mem_filter.1 hj).2.1
    split_ifs
    · rw [Finset.mem_singleton]
      rintro rfl
      exact lt_irrefl _ this
    · simp

/-- Each string before `m` ends before or behind the string at `m`. -/
private theorem card_inversions (π : Equiv.Perm (Fin n)) (m : Fin n) :
    (Finset.univ.filter fun i : Fin n => i < m ∧ π m < π i).card + below π m (π m) = m := by
  rw [below, ← Finset.card_union_of_disjoint]
  · rw [← Finset.filter_or]
    conv_rhs => rw [← Fin.card_Iio m]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, ← Fin.lt_def,
      ← and_or_left]
    exact and_iff_left_of_imp fun h => (lt_or_gt_of_ne (π.injective.ne h.ne')).imp id id
  · rw [Finset.disjoint_filter]
    exact fun i _ h h' => lt_asymm h.2 h'.2

/-- The count grows past the end of a string that is counted. -/
private theorem below_lt (π : Equiv.Perm (Fin n)) {m : ℕ} {x : Fin n} (hx : x.val < m) {v : Fin n}
    (h : π x < v) : below π m (π x) < below π m v :=
  Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.1, hj.2.trans h⟩).2 ⟨x, by simp [hx, h], by simp⟩

/-- A string does not count for its own end. -/
private theorem below_self_lt (π : Equiv.Perm (Fin n)) {m : ℕ} {x : Fin n} (hx : x.val < m)
    (hm : m ≤ n) : below π m (π x) < m := by
  have h : (Finset.univ.filter fun j : Fin n => j.val < m).card = m := by
    rw [Fin.card_filter_val_lt, min_eq_right hm]
  conv_rhs => rw [← h]
  exact Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.1).2 ⟨x, by simp [hx], by simp⟩

/-- Of all strings, `v` end before `v`. -/
private theorem below_last (π : Equiv.Perm (Fin n)) (v : Fin n) : below π n v = v := by
  have h : (Finset.univ.filter fun j : Fin n => j.val < n ∧ π j < v) =
      (Finset.Iio v).map π.symm.toEmbedding := by
    ext j
    simp [Finset.mem_map_equiv]
  rw [below, h, Finset.card_map, Fin.card_Iio]

/-- Read from its first letter, the word of `π` takes the string at `x` to `π x`. -/
private theorem foldl_permWord (π : Equiv.Perm (Fin n)) (x : Fin n) :
    (permWord π).foldl exchange x.val = π x := by
  let c (m : ℕ) : ℕ := if h : m < n then
    (Finset.univ.filter fun i : Fin n => i < ⟨m, h⟩ ∧ π ⟨m, h⟩ < π i).card else 0
  have hw : permWord π =
      (List.range n).flatMap fun m => (List.range (c m)).map fun r => m - 1 - r := by
    rw [permWord, ← List.map_coe_finRange_eq_range, List.flatMap_map]
    congr 1
    funext m
    simp [c]
  have key : ∀ k ≤ n, ((List.range k).flatMap fun m =>
      (List.range (c m)).map fun r => m - 1 - r).foldl exchange x.val =
        if x.val < k then below π k (π x) else x.val := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hc : c k + below π k (π ⟨k, hk⟩) = k := by
        simp only [c, dif_pos (show k < n from hk)]
        exact card_inversions π ⟨k, hk⟩
      rw [List.range_succ, List.flatMap_append, List.foldl_append, ih (by omega),
        List.flatMap_singleton, foldl_run _ _ _ (by omega), below_succ π hk]
      rcases lt_trichotomy x.val k with hx | hx | hx
      · rw [if_pos hx, if_pos (hx.trans (Nat.lt_succ_self k))]
        have hlt : below π k (π x) < k := below_self_lt π hx (Nat.le_of_succ_le hk)
        have hne : π x ≠ π ⟨k, hk⟩ := π.injective.ne fun h => by simp [h] at hx
        rcases lt_or_gt_of_ne hne with h | h
        · have := below_lt π hx h
          rw [if_neg (lt_asymm h)]
          split_ifs <;> omega
        · have : below π k (π ⟨k, hk⟩) ≤ below π k (π x) := Finset.card_le_card fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact ⟨hj.1, hj.2.trans h⟩
          rw [if_pos h]
          split_ifs <;> omega
      · obtain rfl : x = ⟨k, hk⟩ := Fin.ext hx
        simp only [lt_irrefl, if_false, if_true, Nat.lt_succ_self]
        omega
      · rw [if_neg (by omega : ¬ x.val < k), if_neg (by omega : ¬ x.val < k + 1)]
        split_ifs <;> omega
  rw [hw, key n le_rfl, if_pos x.isLt, below_last]

/-- In the positive permutation braid of `π` the string that starts at `x` ends at `π x`. As
`toPerm` is a homomorphism to functions, which are composed from the right, it takes the end of a
string to its start: it sends this braid to `π⁻¹`. -/
theorem toPerm_permBraid (π : Equiv.Perm (Fin n)) : toPerm n (permBraid π) = π⁻¹ := by
  rw [← inv_inj, inv_inv]
  ext x
  rw [permBraid, toPerm_prod_inv_val, foldl_permWord]
  intro a ha
  simp only [permWord, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_range] at ha
  obtain ⟨m, r, hr, rfl⟩ := ha
  have := card_inversions π m
  omega

/-- The generator `pureGenerator t s` is a pure braid. -/
private theorem toPerm_pureGenerator (t : Fin n) (s : Fin t) :
    toPerm n (pureGenerator t s) = 1 := by
  have hs : (s : ℕ) < n - 1 := by omega
  have h : toPerm n (sigmaOfNat s.val) ^ 2 = 1 := by
    rw [sigmaOfNat, dif_pos hs, show toPerm n (sigma ⟨s.val, hs⟩) =
      Equiv.swap (⟨s.val, by omega⟩ : Fin n) ⟨s.val + 1, by omega⟩ from
        PresentedGroup.toGroup.of _, sq, Equiv.swap_mul_self]
  rw [pureGenerator, map_mul, map_mul, map_pow, h, mul_one, ← map_mul, mul_inv_cancel, map_one]

/-- In a combed braid `c`, too, the string that starts at `x` ends at `c.perm x`. -/
theorem CombedBraid.toPerm_toBraid (c : CombedBraid n) : toPerm n c.toBraid = c.perm⁻¹ := by
  have h (t : Fin n) : toPerm n (FreeGroup.lift (pureGenerator t) (c.factor t)) = 1 := by
    have : (toPerm n).comp (FreeGroup.lift (pureGenerator t)) = 1 :=
      FreeGroup.ext_hom _ _ fun s => by simp [toPerm_pureGenerator]
    exact DFunLike.congr_fun this (c.factor t)
  rw [toBraid, map_mul, toPerm_permBraid, map_list_prod, List.map_map]
  simp [Function.comp_def, h]

end BraidGroup
