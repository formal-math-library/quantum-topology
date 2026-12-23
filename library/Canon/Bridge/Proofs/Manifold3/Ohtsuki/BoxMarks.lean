/-
Products of boxes on marked strands with an excess.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.YBound

/-!
# Products of boxes with an excess

In the equality case of the bound for marked strands a product of boxes gives a class in the next
step as soon as a marked strand is used by none of the boxes or a strand that counts once is used
by two of them.

## Main definitions

* `Canon.BraidGroup.IsBoxEntry`: a bracket of two bands on three positions.
* `Canon.BraidGroup.leftEntry`, `Canon.BraidGroup.rightEntry`: a box on either copy of a doubled
  strand.

## Main results

* `Canon.BraidGroup.markedClass_boxes_mem`.
-/

noncomputable section

open MonoidAlgebra Canon.OhtsukiBrunnian
open scoped commutatorElement

namespace Canon.BraidGroup

variable {n j : ℕ}

/-- A bracket of two bands on three positions. -/
def IsBoxEntry (e : BracketEntry n) : Prop :=
  IsBracketEntry e ∧ e.1 = 1

/-- The inverse of a box, at the same positions. -/
def invEntry (e : BracketEntry n) : BracketEntry n :=
  (e.1, e.2.1, e.2.2⁻¹)

/-- The inverse of a box is a box. -/
theorem IsBoxEntry.inv {e : BracketEntry n} (h : IsBoxEntry e) : IsBoxEntry (invEntry e) := by
  obtain ⟨r, F, x⟩ := e
  obtain ⟨⟨h1, hbr, h3⟩, rfl⟩ := h
  refine ⟨⟨h1, ?_, h3⟩, rfl⟩
  change IsBracket bandValue bandSupport 1 F x at hbr
  show IsBracket bandValue bandSupport 1 F x⁻¹
  cases hbr with
  | @comm p _ G y hy hp =>
    cases hy with
    | of q =>
      rw [commutatorElement_inv, Finset.union_comm]
      exact .comm q (.of p) (fun h => hp h.symm)

/-- The positions of a strand carried to the end and doubled, the left copy at the doubled one. -/
def leftPosition (a : Fin (n + 1)) : Fin (n + 1) ↪ Fin (n + 3) :=
  ((toPerm (toLast n a)).toEmbedding.trans (outerPosition n)).trans Fin.castSuccEmb

/-- The positions with the right copy at the doubled strand. -/
def rightPosition (a : Fin (n + 1)) : Fin (n + 1) ↪ Fin (n + 3) :=
  ((toPerm (toLast n a)).toEmbedding.trans (outerPosition n)).trans (outerPosition (n + 1))

/-- The braids on the left copy. -/
def leftHom (a : Fin (n + 1)) : pureBraidGroup (n + 1) →* pureBraidGroup (n + 3) :=
  (pureInclusion (n + 2)).comp ((outerInclusion n).comp (conjPureHom (toLast n a)))

/-- The braids on the right copy. -/
def rightHom (a : Fin (n + 1)) : pureBraidGroup (n + 1) →* pureBraidGroup (n + 3) :=
  (outerInclusion (n + 1)).comp ((outerInclusion n).comp (conjPureHom (toLast n a)))

/-- An entry on the left copy. -/
def leftEntry (a : Fin (n + 1)) (e : BracketEntry (n + 1)) : BracketEntry (n + 3) :=
  (e.1, e.2.1.map (leftPosition a), leftHom a e.2.2)

/-- An entry on the right copy. -/
def rightEntry (a : Fin (n + 1)) (e : BracketEntry (n + 1)) : BracketEntry (n + 3) :=
  (e.1, e.2.1.map (rightPosition a), rightHom a e.2.2)

/-- The left copy of the doubled strand. -/
theorem leftPosition_self (a : Fin (n + 1)) :
    leftPosition a a = (Fin.last (n + 1)).castSucc := by
  simp [leftPosition, toPerm_toLast, outerPosition_last]

/-- The right copy of the doubled strand. -/
theorem rightPosition_self (a : Fin (n + 1)) : rightPosition a a = Fin.last (n + 2) := by
  simp [rightPosition, toPerm_toLast, outerPosition_last]

/-- Other strands have one position beside the two copies. -/
theorem position_of_ne (a : Fin (n + 1)) {i : Fin (n + 1)} (h : i ≠ a) :
    leftPosition a i = leafPosition a i ∧ rightPosition a i = leafPosition a i := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
  simp only [leftPosition, rightPosition, leafPosition, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, toPerm_toLast_succAbove, outerPosition_castSucc, Fin.castSuccEmb_apply,
    and_self]

/-- A box beside a doubled strand is a box. -/
theorem IsBoxEntry.leaf (a : Fin (n + 1)) {e : BracketEntry (n + 1)} (h : IsBoxEntry e) :
    IsBoxEntry (leafEntry a e) :=
  ⟨h.1.leaf a, h.2⟩

/-- A box on the left copy is a box. -/
theorem IsBoxEntry.left (a : Fin (n + 1)) {e : BracketEntry (n + 1)} (h : IsBoxEntry e) :
    IsBoxEntry (leftEntry a e) :=
  ⟨⟨h.1.1, h.1.2.1.map (leftHom a) (leftPosition a) fun _ _ _ hb =>
      (isBand_outerInclusion (isBand_conjPure _ hb)).pureInclusion,
    by simpa [leftEntry] using h.1.2.2⟩, h.2⟩

/-- A box on the right copy is a box. -/
theorem IsBoxEntry.right (a : Fin (n + 1)) {e : BracketEntry (n + 1)} (h : IsBoxEntry e) :
    IsBoxEntry (rightEntry a e) :=
  ⟨⟨h.1.1, h.1.2.1.map (rightHom a) (rightPosition a) fun _ _ _ hb =>
      isBand_outerInclusion (isBand_outerInclusion (isBand_conjPure _ hb)),
    by simpa [rightEntry] using h.1.2.2⟩, h.2⟩

/-- A doubled box is the product of the boxes on the two copies modulo weight two. -/
theorem pureDoubleLast_box_mem {a : Fin (n + 1)} {e : BracketEntry (n + 1)} (he : IsBoxEntry e)
    (ha : a ∈ e.2.1) :
    pureDoubleLast (n + 1) (outerInclusion n (conjPureHom (toLast n a) e.2.2)) *
      (leftHom a e.2.2 * rightHom a e.2.2)⁻¹ ∈ Subgroup.lowerCentralSeries ⊤ 2 := by
  obtain ⟨⟨-, hbr, hc⟩, hr⟩ := he
  rw [hr] at hbr hc
  have hcard : e.2.1.card = 1 + 2 := by
    have := IsBracket.card_le (s := bandSupport) (fun q => (card_bandSupport q).le) hbr
    omega
  have h := (pureDoubleLast_bracket_mem (hbr.map
    ((outerInclusion n).comp (conjPureHom (toLast n a)))
    ((toPerm (toLast n a)).toEmbedding.trans (outerPosition n))
    fun _ _ _ hb => isBand_outerInclusion (isBand_conjPure _ hb))).2
    (Finset.mem_map.2 ⟨a, ha, by simp [toPerm_toLast, outerPosition_last]⟩)
    (by rw [Finset.card_map, hcard])
  exact (mk'_eq_iff _).1 h

/-- **Products of boxes with an excess give classes in the next step.** -/
theorem markedClass_boxes_mem {φ : Fin n → ℤ} {t : ℕ} {H : Finset (Fin n)} {K : BraidGroup n}
    (hm : IsMarking φ t H K) (hj : 3 * j ≤ 2 * t + H.card) (l : List (BracketEntry n))
    (hl : ∀ e ∈ l, IsBoxEntry e)
    (hx : (∃ i ∈ markedStrands n t H, useCount l i = 0) ∨ ∃ i ∈ H, 2 ≤ useCount l i) :
    markedClass φ K (markedStrands n t H) (entryProd l) ∈ yGraphFiltration ℚ (j + 1) := by
  induction t using Nat.strong_induction_on generalizing n φ with
  | _ t ih =>
  by_cases hout : ∃ i ∈ markedStrands n t H, useCount l i = 0
  · obtain ⟨i, hi, h0⟩ := hout
    have hmem := entryProd_map_sub_mem l (fun e he => (hl e he).1) (forgetStrand i)
      (MonoidHom.id _) fun e he =>
        forgetStrand_bracket_mul_inv_mem (hl e he).1.2.1 (useCount_eq_zero.1 h0 e he)
    have := markedBound j _ n φ t H K hm hj _ (.inl hmem)
    rwa [map_sub, markedClass_forget _ _ hi, mapDomainAlgHom_id, AlgHom.id_apply, zero_sub,
      neg_mem_iff] at this
  obtain ⟨i, hiH, hi2⟩ := hx.resolve_left hout
  push Not at hout
  have hl' : ∀ e ∈ l, IsBracketEntry e := fun e he => (hl e he).1
  by_cases hw : j + 1 ≤ (l.map Prod.fst).sum
  · exact antitone_yGraphFiltration hw
      (markedClass_mem_yGraphFiltration φ K _ (entryProd_mem_pureWeight l hl'))
  set T : Finset (Fin n) := Finset.univ.filter fun p : Fin n => (p : ℕ) < t
  obtain ⟨a, hat, ha1⟩ : ∃ a : Fin n, (a : ℕ) < t ∧ useCount l a = 1 := by
    by_contra hc
    push Not at hc
    have h2 : 2 * t ≤ ∑ p ∈ T, useCount l p := by
      rw [show 2 * t = T.card • 2 by
        rw [Fin.card_filter_val_lt, min_eq_right hm.le, smul_eq_mul, mul_comm],
        ← Finset.sum_const]
      refine Finset.sum_le_sum fun p hp => ?_
      have h1 := hc p (by simpa [T] using hp)
      have h0 := hout p (mem_markedStrands.2 (.inl (by simpa [T] using hp)))
      omega
    have h1 : H.card < ∑ p ∈ H, useCount l p := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_lt_sum (fun p hp =>
        Nat.one_le_iff_ne_zero.2 (hout p (mem_markedStrands.2 (.inr hp)))) ⟨i, hiH, hi2⟩
    have h3 := sum_useCount_add_le (T ∪ H) l hl'
    rw [Finset.sum_union (Finset.disjoint_left.2 fun p hp hpH => by
      have := hm.le_of_mem p hpH
      simp only [T, Finset.mem_filter] at hp
      omega)] at h3
    omega
  obtain ⟨e, he, hae⟩ : ∃ e ∈ l, a ∈ e.2.1 := by
    by_contra hno
    push Not at hno
    rw [useCount_eq_zero.2 hno] at ha1
    omega
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he
  have hsplit : ∀ p : Fin n, useCount (l₁ ++ e :: l₂) p =
      useCount l₁ p + (useCount l₂ p + if p ∈ e.2.1 then 1 else 0) := fun p => by
    simp [useCount, List.countP_append, List.countP_cons]
  have hsa := hsplit a
  rw [if_pos hae] at hsa
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := a.2; omega⟩
  obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  obtain ⟨φ', K', H', hm', hcard, hHmem, hla, hra, hdbl⟩ := hm.exists_doubled hat
  simp only [List.forall_mem_append, List.forall_mem_cons] at hl hl'
  obtain ⟨hl₁, he', hl₂⟩ := hl
  have hE1 : ∀ x ∈ l₁.map (leafEntry a), IsBoxEntry x := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact (hl₁ y hy).leaf a
  have hE2 : ∀ x ∈ l₂.map (leafEntry a), IsBoxEntry x := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact (hl₂ y hy).leaf a
  have hbr : IsBandBracket e.1 (e.2.1.map (toPerm (toLast n a)).toEmbedding)
      (conjPureHom (toLast n a) e.2.2) :=
    he'.1.2.1.map _ _ fun _ _ _ hb => isBand_conjPure _ hb
  have h := hdbl j l₁ l₂ e.2.2 e.1 hj
    (fun x h => ⟨hl'.1 x h, useCount_eq_zero.1 (by omega) x h⟩)
    (fun x h => ⟨hl'.2.2 x h, useCount_eq_zero.1 (by omega) x h⟩) he'.1.1 he'.1.mem_series
    (forgetStrand_bracket_mem hbr (by
      rw [← toPerm_toLast n a]; exact Finset.mem_map_of_mem _ hae)) (markedBound j _)
  rw [entryProd_append, entryProd_cons, ← mul_assoc]
  refine (Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ ?_)).1 h
  -- the doubled box is the product of the two boxes up to a deep element
  set X := leafDoubled a e.2.2 -
    (of ℚ _ (leftHom a e.2.2) - 1) * (of ℚ _ (rightHom a e.2.2) - 1)
  have hXd : X ∈ deepWeight (n + 3) 2 := by
    have hs : ∀ f : pureBraidGroup (n + 1) →* pureBraidGroup (n + 3),
        f e.2.2 ∈ Subgroup.lowerCentralSeries ⊤ 1 := fun f =>
      Subgroup.lowerCentralSeries_antitone _ he'.1.1 (map_mem_series f he'.1.mem_series)
    have hP := of_sub_of_mem_deepWeight le_rfl (mul_mem (hs (leftHom a)) (hs (rightHom a)))
      (pureDoubleLast_box_mem he' hae)
    convert hP using 1
    simp only [X, leafDoubled, doubledPart, leftHom, rightHom, MonoidHom.comp_apply, map_mul]
    noncomm_ring
  rw [show leafDoubled a e.2.2 = X + entryProd [leftEntry a e, rightEntry a e] by
    simp [X, entryProd, augmentationProd, leftEntry, rightEntry],
    mul_add, add_mul, map_add]
  refine add_mem (markedBound j _ _ φ' t H' K' hm' (by omega) _ (.inl (mul_mem_deepWeight_right
    (mul_mem_deepWeight_left (entryProd_mem_pureWeight _ fun x hx => (hE1 x hx).1) hXd)
    (entryProd_mem_pureWeight _ fun x hx => (hE2 x hx).1)))) ?_
  rw [← entryProd_append, ← entryProd_append]
  refine ih t (Nat.lt_succ_self t) hm' (by omega) _ (fun x hx => ?_)
    (.inr ⟨leafPosition a i, hHmem i hiH, ?_⟩)
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | rfl | rfl) | hx
    exacts [hE1 x hx, he'.left a, he'.right a, hE2 x hx]
  · have hia : i ≠ a := fun e => absurd (hm.le_of_mem i hiH) (by rw [e]; omega)
    obtain ⟨e₁, e₂⟩ := position_of_ne a hia
    have hmap : ∀ m : List (BracketEntry (n + 1)),
        useCount (m.map (leafEntry a)) (leafPosition a i) = useCount m i := fun m => by
      simp [useCount, List.countP_map, Function.comp_def, leafEntry]
    have hl' : (leafPosition a i ∈ (leftEntry a e).2.1) ↔ i ∈ e.2.1 := by
      rw [← e₁]; exact Finset.mem_map' _
    have hr' : (leafPosition a i ∈ (rightEntry a e).2.1) ↔ i ∈ e.2.1 := by
      rw [← e₂]; exact Finset.mem_map' _
    have hsi := hsplit i
    have hgoal : useCount (l₁.map (leafEntry a) ++ [leftEntry a e, rightEntry a e] ++
        l₂.map (leafEntry a)) (leafPosition a i) =
        useCount l₁ i + ((if i ∈ e.2.1 then 2 else 0) + useCount l₂ i) := by
      rw [← hmap l₁, ← hmap l₂]
      simp only [useCount, List.countP_append, List.countP_cons, List.countP_nil, hl', hr',
        decide_eq_true_eq]
      split_ifs <;> omega
    rw [hgoal]
    split_ifs at hsi ⊢ <;> omega

end Canon.BraidGroup

end
