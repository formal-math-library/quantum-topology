/-
Growth of a largest part by known parts of a tiling.
-/
import Canon.Lemmas.Diagram.FourEndGrowth
import Canon.Lemmas.Diagram.TilingUnions

/-!
# Growth by known parts of a tiling

If few arcs lead out of the part `0` of a tiling and some other parts together, then they make up a
disc, since what lies outside would otherwise fall into pieces that are too small.  So known parts
with four ends may be added one after the other, or all at once in a given shape.

## Main results

* `RefinedNotions.IsTiling.isDiscPart_insert`: a part is added to a disc.
* `RefinedNotions.IsKnown.isShape`: known parts have a given shape.
-/

open Diagram

namespace RefinedNotions

open TilingSearch

variable {D : PD} {B : Set D.Crossing} {t : D.Crossing → ℕ} {M i : ℕ} {u : List D.Dart}
  {w : D.Dart → ℕ} {V : List (ℕ × List D.Dart)} {I : Finset ℕ}

/-- The parts of a tiling have crossings. -/
theorem IsTiling.nonempty (h : IsTiling D t M) (hi : 0 < i) (hiM : i ≤ M) :
    (t ⁻¹' {i}).Nonempty := by
  obtain ⟨l, hl, hl4⟩ := h.exists_isRim hi hiM
  obtain ⟨d, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl4
  exact ⟨d.1, ((hl.mem_iff d).1 List.mem_cons_self).1⟩

/-- What lies outside a union of parts is connected, if more parts are left than a piece of it can
contain. -/
theorem IsTiling.preconnected_compl (h : IsTiling D t M) (hP : D.IsPrime)
    (hmax : ∀ T, Disjoint (t ⁻¹' {0}) T → D.numOut T ≤ 4 → ∃ i, T ⊆ t ⁻¹' {i}) (h0 : 0 ∈ I)
    (h10 : D.numOut (t ⁻¹' I) ≤ 10) (hA : ∀ A, Disjoint (t ⁻¹' (I : Set ℕ)) A →
      D.numOut A + 4 ≤ D.numOut (t ⁻¹' I) → (t '' A).ncard + I.card < M) :
    ((SimpleGraph.fromRel D.Adj).induce (t ⁻¹' (I : Set ℕ))ᶜ).Preconnected := by
  by_contra hcon
  obtain ⟨A, A', -, -, -, hAA, -, hsum, hA4⟩ :=
    hP.exists_of_not_preconnected (by rwa [D.numOut_compl]) hcon
  rw [D.numOut_compl] at hsum
  have hAI : ∀ x ∈ A, x ∉ t ⁻¹' (I : Set ℕ) := fun x hx => hAA.subset (Or.inl hx)
  have hAI' : ∀ x ∈ A', x ∉ t ⁻¹' (I : Set ℕ) := fun x hx => hAA.subset (Or.inr hx)
  obtain ⟨i, hi⟩ := hmax A (Set.disjoint_right.2 fun x hx hx' => hAI x hx (by
    rw [Set.mem_preimage, show t x = 0 from hx']
    exact h0)) hA4.le
  have h1 := hA A' (Set.disjoint_right.2 hAI') (by omega)
  have h2 : (((Finset.Icc 1 M \ I).erase i : Finset ℕ) : Set ℕ) ⊆ t '' A' := by
    intro j hj
    simp only [Finset.coe_erase, Finset.coe_sdiff, Finset.coe_Icc, Set.mem_sdiff, Set.mem_Icc,
      Finset.mem_coe, Set.mem_singleton_iff] at hj
    obtain ⟨c, rfl⟩ := h.nonempty hj.1.1.1 hj.1.1.2
    have h3 : c ∈ A ∪ A' := hAA.ge hj.1.2
    exact ⟨c, h3.resolve_left fun hc => hj.2 (hi hc), rfl⟩
  have h3 := Set.ncard_le_ncard h2 (Set.toFinite _)
  rw [Set.ncard_coe_finset] at h3
  have h4 := Finset.pred_card_le_card_erase (s := Finset.Icc 1 M \ I) (a := i)
  have h5 : Finset.Icc 1 M \ I = Finset.Icc 1 M \ I.erase 0 := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_erase]
    exact and_congr_right fun h => not_congr ⟨fun h' => ⟨by omega, h'⟩, fun h' => h'.2⟩
  have h6 := Finset.le_card_sdiff (I.erase 0) (Finset.Icc 1 M)
  rw [← h5, Nat.card_Icc, Finset.card_erase_of_mem h0] at h6
  have h7 := Finset.card_pos.2 ⟨0, h0⟩
  omega

/-- What lies outside a union of parts with at most eight ends is connected, if there are more than
two parts. -/
theorem IsTiling.preconnected_compl_of_le_eight (h : IsTiling D t M) (hP : D.IsPrime)
    (hmax : ∀ T, Disjoint (t ⁻¹' {0}) T → D.numOut T ≤ 4 → ∃ i, T ⊆ t ⁻¹' {i}) (h0 : 0 ∈ I)
    (h8 : D.numOut (t ⁻¹' I) ≤ 8) (hIM : I.card + 1 < M) :
    ((SimpleGraph.fromRel D.Adj).induce (t ⁻¹' (I : Set ℕ))ᶜ).Preconnected := by
  refine h.preconnected_compl hP hmax h0 (h8.trans (by norm_num)) fun A hA hA4 => ?_
  obtain ⟨j, hj⟩ := hmax A (hA.mono_left (Set.preimage_mono (Set.singleton_subset_iff.2 h0)))
    (by omega)
  have h1 := Set.ncard_le_ncard (Set.image_subset_iff.2 hj) (Set.finite_singleton j)
  rw [Set.ncard_singleton] at h1
  omega

/-- **A part is added to a disc.** -/
theorem IsTiling.isDiscPart_insert (h : IsTiling D t M) (hP : D.IsPrime)
    (hmax : ∀ T, Disjoint (t ⁻¹' {0}) T → D.numOut T ≤ 4 → ∃ i, T ⊆ t ⁻¹' {i}) (h0 : 0 ∈ I)
    (hIM : I.card + 2 < M) (hI : D.IsDiscPart (t ⁻¹' I)) (hi : i ∉ I) (hiM : i ≤ M)
    (h8 : D.numOut (t ⁻¹' (insert i I : Finset ℕ)) ≤ 8) :
    D.IsDiscPart (t ⁻¹' (insert i I : Finset ℕ)) := by
  have hi0 : 0 < i := Nat.pos_of_ne_zero fun h1 => hi (h1 ▸ h0)
  have hT : D.numOut (t ⁻¹' {i}) = 4 := by
    obtain ⟨l, hl, hl4⟩ := h.exists_isRim hi0 hiM
    rw [← hl.length_eq, hl4]
  have hne := h.nonempty hi0 hiM
  have hdis : Disjoint (t ⁻¹' (I : Set ℕ)) (t ⁻¹' {i}) :=
    Disjoint.preimage t (Set.disjoint_singleton_right.2 hi)
  have hcard : (insert i I).card = I.card + 1 := Finset.card_insert_of_notMem hi
  have hU : t ⁻¹' ((insert i I : Finset ℕ) : Set ℕ) = t ⁻¹' I ∪ t ⁻¹' {i} := by
    rw [Finset.coe_insert, ← Set.union_singleton, Set.preimage_union]
  refine ⟨?_, ?_, ?_⟩
  · rw [hU]
    exact hI.nonempty.mono Set.subset_union_left
  · rw [hU] at h8 ⊢
    obtain ⟨d, hd, hd'⟩ : ∃ d : D.Dart, d.1 ∈ t ⁻¹' (I : Set ℕ) ∧ (D.edge d).1 ∈ t ⁻¹' {i} := by
      by_contra! hcon
      have h1 := PD.numOut_union hcon hdis
      have h2 : D.numOut (t ⁻¹' (I : Set ℕ))ᶜ ≤ 4 := by
        rw [D.numOut_compl]
        omega
      obtain ⟨j, hj⟩ := hmax _ (disjoint_compl_right.mono_left (Set.preimage_mono
        (Set.singleton_subset_iff.2 h0))) h2
      obtain ⟨a, ha, hb⟩ : ∃ a ∈ Finset.Icc 1 M \ I, a ≠ j := by
        refine Finset.exists_mem_ne ?_ j
        have h3 : Finset.Icc 1 M \ I = Finset.Icc 1 M \ I.erase 0 := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_erase]
          exact and_congr_right fun h => not_congr ⟨fun h' => ⟨by omega, h'⟩, fun h' => h'.2⟩
        have h4 := Finset.le_card_sdiff (I.erase 0) (Finset.Icc 1 M)
        rw [← h3, Nat.card_Icc, Finset.card_erase_of_mem h0] at h4
        omega
      rw [Finset.mem_sdiff, Finset.mem_Icc] at ha
      obtain ⟨c, rfl⟩ := h.nonempty ha.1.1 ha.1.2
      exact hb (hj ha.2)
    exact PD.preconnected_union hI.inside (h.preconnected hi0 hiM) hdis hd hd'
  · exact h.preconnected_compl_of_le_eight hP hmax (Finset.mem_insert_of_mem h0) h8 (by omega)

theorem TilingSearch.of_fits {e : ℕ} {E : List (List ℕ × ℕ)} {C : List ℕ} (h : fits e E C = true)
    {i : ℕ} (hi : i < E.length) : (C.take (i + 2)).foldl Nat.xor 0 % 127 ≤ e ∧
      ∀ j ≤ i, (C.getD j 0 ^^^ C.getD (i + 1) 0) % 127 + (if j ∈ E[i].1 then 2 else 0) =
        C.getD j 0 % 127 + 4 := by
  have h1 := List.all_eq_true.1 h i (List.mem_range.2 hi)
  rw [Bool.and_eq_true] at h1
  refine ⟨Nat.le_of_ble_eq_true h1.1, fun j hj => ?_⟩
  have h2 := Nat.eq_of_beq_eq_true (List.all_eq_true.1 h1.2 j
    (List.mem_range.2 (Nat.lt_succ_of_le hj)))
  rw [show E.getD i ([], 0) = E[i] by simp [hi]] at h2
  refine Eq.trans ?_ h2
  by_cases h3 : j ∈ E[i].1
  · rw [if_pos h3, List.contains_iff_mem.2 h3]
    rfl
  · rw [if_neg h3, Bool.eq_false_iff.2 fun h => h3 (List.contains_iff_mem.1 h)]
    rfl

/-- **Known parts that are joined in a given way.** -/
theorem IsKnown.isShape (hk : IsKnown D t u w V) (hV : u.length + 3 * V.length ≤ 126)
    (hP : D.IsPrime) (ht : IsTiling D t M) (h : D.IsLargestPair (t ⁻¹' {0}) B)
    (hmax : ∀ T, Disjoint (t ⁻¹' {0}) T → D.numOut T ≤ 4 → ∃ i, T ⊆ t ⁻¹' {i})
    {L : List (ℕ × List D.Dart)} (hL : ∀ v ∈ L, v ∈ V) {E : List (List ℕ × ℕ)}
    (hE : E.length = L.length) (hE' : ∀ i (hi : i < E.length), ∃ j ≤ i, j ∈ E[i].1)
    (hs : ∀ i (hi : i < E.length), (t ⁻¹' {(L.getD i (0, [])).1}).ncard = E[i].2)
    {e : ℕ} (he : e ≤ 10) (hEM : E.length + 2 < M) (heM : e ≤ 8 ∨ E.length + B.ncard < M)
    (h8 : (code D w (t ⁻¹' {0}) :: L.map fun v => (weights w v.2).sum).foldl Nat.xor 0 % 127 ≤ 8)
    (hf : fits e E (code D w (t ⁻¹' {0}) :: L.map fun v => (weights w v.2).sum) = true) :
    IsShape D E (fun i => t ⁻¹' {(0 :: L.map Prod.fst).getD i 0}) ∧
      (0 :: L.map Prod.fst).Nodup ∧
      ⋃ i ≤ E.length, t ⁻¹' {(0 :: L.map Prod.fst).getD i 0} =
        t ⁻¹' (0 :: L.map Prod.fst).toFinset ∧
      code D w (t ⁻¹' (0 :: L.map Prod.fst).toFinset) =
        (code D w (t ⁻¹' {0}) :: L.map fun v => (weights w v.2).sum).foldl Nat.xor 0 := by
  set g : ℕ → ℕ := fun i => (0 :: L.map Prod.fst).getD i 0
  set C := code D w (t ⁻¹' {0}) :: L.map fun v => (weights w v.2).sum
  have hg : ∀ i (hi : i < (0 :: L.map Prod.fst).length), g i = (0 :: L.map Prod.fst)[i] :=
    fun i hi => by
      simp only [g, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have h0 : outer D (t ⁻¹' {0}) ⊆ seen D t (numbers V) :=
    outer_subset_seen (Set.singleton_subset_iff.2 List.mem_cons_self)
  have hLV : ∀ i (hi : i < L.length), L[i] ∈ V := fun i hi => hL _ (List.getElem_mem hi)
  have hgN : ∀ i ≤ L.length, g i ∈ numbers V ∧ C.getD i 0 = code D w (t ⁻¹' {g i}) := by
    intro i hi
    cases i with
    | zero => exact ⟨List.mem_cons_self, rfl⟩
    | succ i =>
      have h1 := hLV i hi
      have h2 : L[i].1 ∈ numbers V := List.mem_cons_of_mem _ (List.mem_map_of_mem h1)
      have h3 : g (i + 1) = L[i].1 := by simp [g, show i < L.length from hi]
      have h4 : C.getD (i + 1) 0 = (weights w L[i].2).sum := by
        simp [C, show i < L.length from hi]
      rw [h3, h4, hk.isNumbering.code_eq_sum (outer_subset_seen (Set.singleton_subset_iff.2 h2))
        (hk.isRim _ h1).1.nodup (hk.isRim _ h1).1.mem_iff]
      exact ⟨h2, rfl⟩
  have hout : ∀ i ≤ L.length, outer D (t ⁻¹' {g i}) ⊆ seen D t (numbers V) := fun i hi =>
    outer_subset_seen (Set.singleton_subset_iff.2 (hgN i hi).1)
  have heq : ∀ i (hi : i < E.length), ∀ j ≤ i,
      (code D w (t ⁻¹' {g j}) ^^^ code D w (t ⁻¹' {g (i + 1)})) % 127 +
        (if j ∈ E[i].1 then 2 else 0) = D.numOut (t ⁻¹' {g j}) + 4 := by
    intro i hi j hj
    rw [← hk.code_mod_eq hV (hout j (by omega)), ← (hgN j (by omega)).2,
      ← (hgN (i + 1) (hE ▸ hi)).2]
    exact (of_fits hf hi).2 j hj
  have hne : ∀ i (hi : i < E.length), ∀ j ≤ i, g j ≠ g (i + 1) := by
    intro i hi j hj h1
    have h2 := heq i hi j hj
    rw [h1, Nat.xor_self] at h2
    split_ifs at h2 <;> omega
  have hdis : ∀ i (hi : i < E.length), ∀ j ≤ i,
      Disjoint (t ⁻¹' {g j}) (t ⁻¹' {g (i + 1)}) := fun i hi j hj =>
    Disjoint.preimage t (Set.disjoint_singleton.2 (hne i hi j hj))
  have hnd : (0 :: L.map Prod.fst).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    have key : ∀ i j : ℕ, i < j → j < (0 :: L.map Prod.fst).length → g i ≠ g j := by
      intro i j hij hj
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show j ≠ 0 by omega)
      exact hne j (by simpa [hE] using hj) i (by omega)
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have h1 : g i = g j := by
      rw [hg i hi, hg j hj]
      exact hij
    rcases lt_trichotomy i j with h2 | rfl | h2
    · exact absurd h1 (key i j h2 hj)
    · rfl
    · exact absurd h1.symm (key j i h2 hi)
  have hfour : ∀ i < E.length, D.numOut (t ⁻¹' {g (i + 1)}) = 4 := by
    intro i hi
    have h1 := hk.isRim _ (hLV i (hE ▸ hi))
    rw [show g (i + 1) = (L[i]'(hE ▸ hi)).1 by simp [g, show i < L.length from hE ▸ hi]]
    exact h1.1.length_eq.symm.trans h1.2
  have hun : ∀ i (hi : i < E.length), ∀ j ≤ i, D.numOut (t ⁻¹' {g j} ∪ t ⁻¹' {g (i + 1)}) +
      (if j ∈ E[i].1 then 2 else 0) = D.numOut (t ⁻¹' {g j}) + 4 := by
    intro i hi j hj
    rw [← heq i hi j hj, ← hk.isNumbering.code_union (hout j (by omega)) (hout (i + 1) (by omega))
      (hdis i hi j hj), hk.code_mod_eq hV]
    rw [← Set.preimage_union]
    exact outer_subset_seen (Set.union_subset (Set.singleton_subset_iff.2 (hgN j (by omega)).1)
      (Set.singleton_subset_iff.2 (hgN (i + 1) (by omega)).1))
  -- the first parts together
  have hU : ∀ i, ⋃ j ≤ i, t ⁻¹' {g j} = t ⁻¹' ((Finset.range (i + 1)).image g : Finset ℕ) := by
    intro i
    ext x
    simp [eq_comm]
  have hUo : ∀ i ≤ E.length, outer D (⋃ j ≤ i, t ⁻¹' {g j}) ⊆ seen D t (numbers V) := by
    intro i hi
    rw [← Set.preimage_iUnion₂]
    exact outer_subset_seen (Set.iUnion₂_subset fun j hj =>
      Set.singleton_subset_iff.2 (hgN j (by omega)).1)
  have hC : C.length = E.length + 1 := by simp [C, hE]
  have key : ∀ i ≤ E.length, D.IsDiscPart (⋃ j ≤ i, t ⁻¹' {g j}) ∧
      code D w (⋃ j ≤ i, t ⁻¹' {g j}) = (C.take (i + 1)).foldl Nat.xor 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      have h1 : ⋃ j ≤ 0, t ⁻¹' {g j} = t ⁻¹' {0} := by simp [g]
      rw [h1]
      exact ⟨h.left, (Nat.zero_xor _).symm⟩
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hd : Disjoint (⋃ j ≤ i, t ⁻¹' {g j}) (t ⁻¹' {g (i + 1)}) :=
        Set.disjoint_iUnion₂_left.2 fun j hj => hdis i hi j hj
      have h3 : code D w (⋃ j ≤ i + 1, t ⁻¹' {g j}) = (C.take (i + 1 + 1)).foldl Nat.xor 0 := by
        have h4 : i + 1 < C.length := by omega
        rw [Set.biUnion_le_succ, hk.isNumbering.code_union (hUo i (by omega)) (hout (i + 1)
          (by omega)) hd, h2, ← (hgN (i + 1) (by omega)).2, ← List.take_append_getElem h4,
          List.foldl_append, show C.getD (i + 1) 0 = C[i + 1] by simp [h4]]
        rfl
      have hT : (t ⁻¹' {g (i + 1)}).Nonempty := Set.nonempty_iff_ne_empty.2 fun h4 => by
        have h5 := hfour i hi
        simp [h4, PD.numOut] at h5
      refine ⟨⟨h1.nonempty.mono ?_, ?_, ?_⟩, h3⟩
      · rw [Set.biUnion_le_succ]
        exact Set.subset_union_left
      · rw [Set.biUnion_le_succ]
        obtain ⟨j, hj, hjE⟩ := hE' i hi
        obtain ⟨d, hd1, hd2⟩ : ∃ d : D.Dart, d.1 ∈ t ⁻¹' {g j} ∧
            (D.edge d).1 ∈ t ⁻¹' {g (i + 1)} := by
          by_contra! hcon
          have h4 := hun i hi j hj
          rw [if_pos hjE, PD.numOut_union hcon (hdis i hi j hj), hfour i hi] at h4
          omega
        exact PD.preconnected_union h1.inside (hP.isDiscPart_of_numOut_lt ⟨_, hd2⟩
          ((hfour i hi).trans_lt (by norm_num))).inside hd (Set.mem_iUnion₂.2 ⟨j, hj, hd1⟩) hd2
      · have h4 : D.numOut (⋃ j ≤ i + 1, t ⁻¹' {g j}) ≤ e := by
          rw [← hk.code_mod_eq hV (hUo (i + 1) hi), h3]
          exact (of_fits hf hi).1
        rw [hU] at h4 ⊢
        have hc := Finset.card_image_le (s := Finset.range (i + 1 + 1)) (f := g)
        rw [Finset.card_range] at hc
        have heM' : e ≤ 8 ∨ i + 1 = E.length ∨ i + 2 + B.ncard < M := by omega
        rcases heM' with heM | hi' | heM
        · exact ht.preconnected_compl_of_le_eight hP hmax (Finset.mem_image.2 ⟨0, by simp, rfl⟩)
            (h4.trans heM) (by omega)
        · refine ht.preconnected_compl_of_le_eight hP hmax (Finset.mem_image.2 ⟨0, by simp, rfl⟩) ?_
            (by omega)
          rw [← hU, ← hk.code_mod_eq hV (hUo _ hi), h3, hi', ← hC, List.take_length]
          exact h8
        refine ht.preconnected_compl hP hmax (Finset.mem_image.2 ⟨0, by simp, rfl⟩) (h4.trans he)
          fun A hA hA6 => ?_
        have h5 : g (i + 1) ∈ (Finset.range (i + 1 + 1)).image g :=
          Finset.mem_image_of_mem g (Finset.self_mem_range_succ _)
        have h6 := h.ncard_le_right A (hA.mono_left (Set.preimage_mono (Set.singleton_subset_iff.2
          (Finset.mem_image.2 ⟨0, by simp, rfl⟩)))) (fun h6 => by
            obtain ⟨c, hc⟩ := hT
            have h7 : c ∈ t ⁻¹' (((Finset.range (i + 1 + 1)).image g : Finset ℕ) : Set ℕ) := by
              rw [Set.mem_preimage, show t c = g (i + 1) from hc]
              exact h5
            exact Set.disjoint_left.1 hA h7 (h6.ge fun h8 =>
              Set.disjoint_left.1 (hdis i hi 0 (Nat.zero_le i)) h8 hc)) (by omega)
        have h7 := Set.ncard_image_le (f := t) (Set.toFinite A)
        omega
  have hall : ⋃ i ≤ E.length, t ⁻¹' {g i} = t ⁻¹' (0 :: L.map Prod.fst).toFinset := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop,
      List.coe_toFinset, Set.mem_ofPred_eq, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, h1⟩
      have h2 : i < (0 :: L.map Prod.fst).length := by simp; omega
      exact ⟨i, h2, by rw [h1, hg i h2]⟩
    · rintro ⟨i, hi, h1⟩
      have h2 : i ≤ E.length := by simp at hi; omega
      exact ⟨i, h2, by rw [← h1, hg i hi]⟩
  refine ⟨⟨fun {i j} hj hi => ?_, fun i hi => ?_, fun {i} hi => hfour i hi,
    fun i hi j hj => hun i hi j hj, fun i hi => (key i hi).1⟩, hnd, hall, ?_⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show i ≠ 0 by omega)
    exact hdis i hi j (by omega)
  · rw [← hs i hi]
    simp [show i < L.length from hE ▸ hi]
  · rw [← hall, (key _ le_rfl).2, ← hC, List.take_length]

end RefinedNotions
