/-
The permutation that a flag of faces of a simplex gives.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.CycleSigns
import Canon.Lemmas.DefectTQFT.Orbifold.LowerSphereDual

/-!
# The permutation of a flag

A top simplex of the barycentric subdivision of the boundary of a simplex is a flag of faces. It
lists the vertices: those of the least face in their order, and then one vertex at a time.

## Main results

* `DefectTQFT.IsNatChain.equivBitIndices_orderEmbOfFin_zero`: the least face comes first.
* `DefectTQFT.IsNatChain.exists_perm`: the permutation, and its sign.
-/

open Finset

namespace DefectTQFT

/-- The least face of a chain comes first. -/
theorem IsNatChain.equivBitIndices_orderEmbOfFin_zero {K : Set (Finset ℕ)} {u : Finset ℕ} {j : ℕ}
    (hu : IsNatChain K u) (hj : u.card = j + 1) :
    Finset.equivBitIndices (u.orderEmbOfFin hj 0) = dualCell (natChainOf u) := by
  obtain ⟨l, hl, -⟩ := hu.exists_sort_eq
  have h := List.getElem_of_eq hl (i := 0) (by simp [hj])
  rwa [List.getElem_map, List.getElem_cons_zero] at h

/-- **The permutation of a flag.** The flag of a top simplex of the barycentric subdivision lists
the vertices. The sign of the listing is that of a permutation, for which the faces of the flag are
initial segments, and which is increasing on the least one. -/
theorem IsNatChain.exists_perm {m j : ℕ} {u : Finset ℕ} (hu : IsNatChain (properFaces m) u)
    (hj : u.card = j + 1) (hc : (dualCell (natChainOf u)).card + j + 1 = m) :
    ∃ τ : Equiv.Perm (Fin m),
      (-1 : ℤˣ) ^ inversions (flagList ∅
        ((u.sort (· ≤ ·)).map Finset.equivBitIndices ++ [range m])) = Equiv.Perm.sign τ ∧
      StrictMonoOn τ {i | i < (dualCell (natChainOf u)).card} ∧ ∀ (t : Fin (j + 1)) (i : Fin m),
        (τ i : ℕ) ∈ Finset.equivBitIndices (u.orderEmbOfFin hj t) ↔
          (i : ℕ) < (dualCell (natChainOf u)).card + t := by
  obtain ⟨l, hl, hlen⟩ := hu.exists_sort_eq
  have hpw := hu.pairwise_ssubset
  rw [hl] at hpw
  set F := dualCell (natChainOf u) with hF
  have hmem : ∀ t ∈ F :: l, t ⊂ range m := fun t ht => by
    rw [← hl] at ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht
    exact (hu.2.1 _ (mem_image_of_mem _ ((mem_sort _).1 hq))).1
  have hlist : (u.sort (· ≤ ·)).map Finset.equivBitIndices ++ [range m] =
      F :: (l ++ [range m]) := by
    rw [hl]
    rfl
  obtain ⟨hg, -⟩ := isChain_grow (l := l ++ [range m]) (a := F) (b := m)
    (by
      rw [← List.cons_append, List.pairwise_append]
      exact ⟨hpw, List.pairwise_singleton _ _, fun t ht r hr => by
        rw [List.mem_singleton.1 hr]; exact hmem t ht⟩)
    (fun t ht => by
      rw [← List.cons_append] at ht
      rcases List.mem_append.1 ht with ht | ht
      · exact (card_le_card (hmem t ht).subset).trans_eq (card_range m)
      · rw [List.mem_singleton.1 ht, card_range])
    (by rw [List.length_append, List.length_singleton]; omega)
  obtain ⟨w, hw, hwn, hwl, hwF, hwi, hwlast⟩ := flagList_grow hg
  set W := F.sort (· ≤ ·) ++ w with hW
  have hWf : flagList ∅ ((u.sort (· ≤ ·)).map Finset.equivBitIndices ++ [range m]) = W := by
    rw [hlist, flagList, hw, sdiff_empty]
  have hWl : W.length = m := by
    rw [hW, List.length_append, length_sort, hwl, List.length_append, List.length_singleton]
    omega
  have hWn : W.Nodup := List.nodup_append'.2 ⟨sort_nodup _ _, hwn, fun x hx hx' =>
    hwF x hx' ((mem_sort _).1 hx)⟩
  have hWr : ∀ x ∈ W, x < m := fun x hx => by
    rw [List.getLastD_concat] at hwlast
    rw [← mem_range, hwlast]
    simpa [hW] using hx
  have hτ : Function.Injective fun i : Fin m => (⟨W[i], hWr _ (List.getElem_mem _)⟩ : Fin m) :=
    fun i i' h => Fin.ext ((hWn.getElem_inj_iff).1 (congrArg Fin.val h))
  let τ : Equiv.Perm (Fin m) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hτ)
  refine ⟨τ, ?_, ?_, fun t i => ?_⟩
  · rw [hWf, ← neg_one_pow_inversions_ofFn (Fin.valOrderEmb m)]
    congr 2
    exact List.ext_getElem (by simp [hWl]) fun i h h' => by simp [τ]
  · have hWF (i : Fin m) (hi : i < F.card) : (τ i : ℕ) = F.orderEmbOfFin rfl ⟨i, hi⟩ := by
      change W[i] = _
      rw [orderEmbOfFin_apply]
      exact List.getElem_append_left _
    intro i hi i' hi' h
    rw [Fin.lt_def, hWF i hi, hWF i' hi']
    exact (F.orderEmbOfFin rfl).strictMono h
  · have ht : Finset.equivBitIndices (u.orderEmbOfFin hj t) = (W.take (F.card + t)).toFinset := by
      have h1 : ((u.sort (· ≤ ·)).map Finset.equivBitIndices)[(t : ℕ)]'(by simp [hj]; omega) =
          Finset.equivBitIndices (u.orderEmbOfFin hj t) := by
        rw [List.getElem_map, orderEmbOfFin_apply]
        rfl
      rw [← h1]
      simp only [hl]
      obtain ⟨_ | t, ht⟩ := t
      · simp [hW]
      · have h2 := hwi t (by simp; omega)
        rw [List.getElem_append_left (by omega)] at h2
        simp [hW, List.take_append, length_sort, h2, List.take_of_length_le]
    rw [ht, List.mem_toFinset]
    change W[i] ∈ _ ↔ _
    rw [List.mem_take_iff_getElem]
    constructor
    · rintro ⟨i', hi', h⟩
      obtain rfl := (hWn.getElem_inj_iff).1 h
      omega
    · exact fun h => ⟨i, by omega, rfl⟩

end DefectTQFT
