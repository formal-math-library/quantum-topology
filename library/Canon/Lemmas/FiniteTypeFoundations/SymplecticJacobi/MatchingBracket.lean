/-
The bracket of symplectic Jacobi diagrams as a sum over matchings of odd size.
-/
import Canon.FiniteTypeFoundations.SymplecticJacobi.Matching
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Associativity
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Degree

/-!
# The bracket by matchings

For an alternating form a matching between two diagrams, read from the second to the first, has
the weight changed by the sign of its size.  So in the bracket the matchings of even size cancel
and those of size `n` odd count `2 / 2 ^ n`.  Of two trees the matchings of size at least two
leave diagrams with loops.

## Main results

* `SymplecticJacobi.Space.star_ofFin_eq_sum_matchingSum`.
* `SymplecticJacobi.Space.bracket_ofFin_eq_sum_matchingSum`.
* `SymplecticJacobi.Space.bracket_sub_matchingSum_one_mem_loopPart`.
-/

noncomputable section

namespace FiniteTypeFoundations.SymplecticJacobi

open Jacobi

variable {L M : Type}

namespace PairSet

variable (P : PairSet L)

/-- A set of disjoint pairs with the order in every pair reversed. -/
def mirror : PairSet L :=
  ⟨P.pairs.map (Equiv.prodComm L L).toEmbedding, fun p hp => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
    exact (P.fst_ne_snd q hq).symm, fun p hp p' hp' x hx hx' => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
    obtain ⟨q', hq', rfl⟩ := Finset.mem_map.1 hp'
    exact congrArg _ (P.eq_of_common q hq q' hq' x hx.symm hx'.symm)⟩

theorem mirror_pairs : P.mirror.pairs = P.pairs.map (Equiv.prodComm L L).toEmbedding := rfl

@[simp]
theorem mirror_mirror : P.mirror.mirror = P :=
  PairSet.ext <| Finset.ext fun p => by simp [mirror_pairs]

/-- Reversing the pairs does not change who is paired with whom. -/
theorem mirror_partner : P.mirror.partner = P.partner := by
  funext l
  rcases P.cases_point l with ⟨p, hp, rfl | rfl⟩ | h
  · rw [P.partner_fst hp]
    exact P.mirror.partner_snd (p := (p.2, p.1))
      (Finset.mem_map_of_mem (Equiv.prodComm L L).toEmbedding hp)
  · rw [P.partner_snd hp]
    exact P.mirror.partner_fst (p := (p.2, p.1))
      (Finset.mem_map_of_mem (Equiv.prodComm L L).toEmbedding hp)
  · rw [P.partner_of_notMem h, partner_of_notMem]
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hq
    exact (h p hp).symm

/-- The points in the pairs are twice as many as the pairs. -/
theorem card_fixed_add [Fintype L] [DecidableEq L] :
    Fintype.card {l // P.partner l = l} + 2 * P.pairs.card ≤ Fintype.card L := by
  classical
  have hd : Disjoint (P.pairs.image Prod.fst) (P.pairs.image Prod.snd) := by
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, e⟩ := Finset.mem_image.1 hx'
    obtain rfl := P.eq_of_common p hp q hq p.1 (Or.inl rfl) (Or.inr e.symm)
    exact P.fst_ne_snd p hp e.symm
  have hsub : P.pairs.image Prod.fst ∪ P.pairs.image Prod.snd ⊆
      (Finset.univ.filter fun l => P.partner l = l)ᶜ := by
    intro x hx
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      P.partner_eq_self_iff]
    intro h
    rcases Finset.mem_union.1 hx with hx | hx <;> obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exacts [(h p hp).1 rfl, (h p hp).2 rfl]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, Finset.card_compl,
    Finset.card_image_of_injOn fun p hp q hq e =>
      P.eq_of_common p hp q hq p.1 (Or.inl rfl) (Or.inl e),
    Finset.card_image_of_injOn fun p hp q hq e =>
      P.eq_of_common p hp q hq p.2 (Or.inr rfl) (Or.inr e)] at hcard
  have hle := Finset.card_le_univ (Finset.univ.filter fun l => P.partner l = l)
  rw [Fintype.card_subtype]
  omega

end PairSet

namespace Space

variable {H : Type} [AddCommGroup H] [Module ℚ H] (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ)
variable {a m b m' : ℕ}

/-- A union with a strut component is zero after leaving out the struts. -/
theorem strutFree_cls_sum_eq_zero (D : Diagram (Fin a) (Fin m)) (E : Diagram (Fin b) (Fin m'))
    (h : ¬(D.LegsOnVertices ∧ E.LegsOnVertices)) : strutFree ((D.sum E).cls ℚ) = 0 := by
  rw [Diagram.cls, strutFree_of, if_neg]
  intro hG
  replace hG : (D.sum E).LegsOnVertices := (legsOnVertices_map_iff (D.sum E) _ _).1 hG
  refine h ⟨fun l => ?_, fun l => ?_⟩
  · rcases hq : D.pair (Sum.inr l) with q | q
    · exact ⟨q, rfl⟩
    · obtain ⟨⟨v, i⟩, hv⟩ := hG (Sum.inl l)
      have h' := D.sum_pair_inl E (Sum.inr l)
      rw [hq] at h'
      exact absurd (hv.symm.trans h') (by simp [Diagram.sumEquiv])
  · rcases hq : E.pair (Sum.inr l) with q | q
    · exact ⟨q, rfl⟩
    · obtain ⟨⟨v, i⟩, hv⟩ := hG (Sum.inr l)
      have h' := D.sum_pair_inr E (Sum.inr l)
      rw [hq] at h'
      exact absurd (hv.symm.trans h') (by simp [Diagram.sumEquiv])

/-- The product of two diagrams: every matching counts one half for each of its pairs. -/
theorem star_ofFin_eq_sum_pairSet (D : Diagram (Fin a) (Fin m)) (c : Fin m → H)
    (E : Diagram (Fin b) (Fin m')) (d : Fin m' → H) :
    star ω (ofFin D c) (ofFin E d) = ∑ P : PairSet (Fin m ⊕ Fin m'),
      ((1 / 2 : ℚ) ^ P.pairs.card * pairWeight ω crossPair (Sum.elim c d) P) •
        glueTerm (Sum.elim c d) P (strutFree ((D.sum E).cls ℚ)) := by
  rw [star_ofFin]
  by_cases hl : D.LegsOnVertices ∧ E.LegsOnVertices
  swap
  · rw [strutFree_cls_sum_eq_zero D E hl]
    rcases not_and_or.1 hl with h | h <;> simp [strutFree_of, h]
  obtain ⟨hD, hE⟩ := hl
  rw [← star_ofFin, star_ofFin_union ω D hD c E hE, contraction, LinearMap.sum_apply,
    strutFree_cls _ (hD.sum hE)]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [LinearMap.smul_apply, pairWeight, pairWeight, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [precedingHalf_leftBeforeRight, crossPair]
  split_ifs <;> ring

/-- A matching of non-zero weight has at most as many pairs as the first diagram has legs. -/
theorem pairWeight_crossPair_eq_zero_of_lt (c : Fin m → H) (d : Fin m' → H)
    (P : PairSet (Fin m ⊕ Fin m')) (h : m < P.pairs.card) :
    pairWeight ω crossPair (Sum.elim c d) P = 0 := by
  classical
  by_contra hw
  have hmaps : Set.MapsTo Prod.fst (P.pairs : Set ((Fin m ⊕ Fin m') × (Fin m ⊕ Fin m')))
      (((Finset.univ : Finset (Fin m)).map Function.Embedding.inl :
        Finset (Fin m ⊕ Fin m')) : Set (Fin m ⊕ Fin m')) := by
    intro p hp
    have := Finset.prod_ne_zero_iff.1 hw p hp
    rcases hp1 : p.1 with i | j
    · simp
    · simp [hp1, crossPair] at this
  have := Finset.card_le_card_of_injOn _ hmaps fun p hp q hq e =>
    P.eq_of_common p hp q hq p.1 (Or.inl rfl) (Or.inl e)
  simp at this
  omega

/-- **The product by matchings**: every matching between the two diagrams counts, those of size `n`
with `1 / 2 ^ n`. -/
theorem star_ofFin_eq_sum_matchingSum (D : Diagram (Fin a) (Fin m)) (c : Fin m → H)
    (E : Diagram (Fin b) (Fin m')) (d : Fin m' → H) :
    star ω (ofFin D c) (ofFin E d) =
      ∑ n ∈ Finset.range (m + 1), ((1 : ℚ) / 2 ^ n) • matchingSum ω n D c E d := by
  rw [star_ofFin_eq_sum_pairSet]
  simp only [matchingSum, Finset.smul_sum, smul_ite, smul_zero, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rw [one_div_pow]
  · rw [pairWeight_crossPair_eq_zero_of_lt ω c d P (by simpa using h), mul_zero, zero_smul]

/-- The terms of the product in the other order, read as matchings from the first diagram. -/
theorem star_ofFin_comm_eq_sum_pairSet (hω : ∀ x, ω x x = 0) (D : Diagram (Fin a) (Fin m))
    (c : Fin m → H) (E : Diagram (Fin b) (Fin m')) (d : Fin m' → H) :
    star ω (ofFin E d) (ofFin D c) = ∑ P : PairSet (Fin m ⊕ Fin m'),
      ((-1 / 2 : ℚ) ^ P.pairs.card * pairWeight ω crossPair (Sum.elim c d) P) •
        glueTerm (Sum.elim c d) P (strutFree ((D.sum E).cls ℚ)) := by
  rw [star_ofFin_eq_sum_pairSet]
  let τ := Equiv.sumComm (Fin m') (Fin m)
  refine Fintype.sum_equiv ((PairSet.map τ).trans
    ⟨PairSet.mirror, PairSet.mirror, PairSet.mirror_mirror, PairSet.mirror_mirror⟩) _ _ fun Q => ?_
  simp only [Equiv.trans_apply, Equiv.coe_fn_mk]
  have hω' : ∀ x y, ω y x = -ω x y := fun x y => by
    have h := hω (x + y)
    simp only [map_add, LinearMap.add_apply, hω, zero_add, add_zero] at h
    linarith
  have hcard : (PairSet.map τ Q).mirror.pairs.card = Q.pairs.card := by
    simp [PairSet.mirror_pairs, PairSet.map_val]
  have hcomp : Sum.elim c d ∘ τ = Sum.elim d c := by
    funext u; rcases u with u | u <;> rfl
  have hw : pairWeight ω crossPair (Sum.elim c d) (PairSet.map τ Q).mirror =
      (-1) ^ Q.pairs.card * pairWeight ω crossPair (Sum.elim d c) Q := by
    rw [pairWeight, pairWeight, PairSet.mirror_pairs, Finset.prod_map, PairSet.map_val,
      Finset.prod_map, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rcases p with ⟨u | u, v | v⟩ <;> simp [τ, crossPair, hω' (c _) (d _)]
  have hcls : strutFree ((D.sum E).cls ℚ) =
      Jacobi.Space.relabelLegs ℚ τ (strutFree ((E.sum D).cls ℚ)) := by
    rw [← strutFree_relabelLegs, ← Jacobi.Space.union_cls_cls (R := ℚ),
      ← Jacobi.Space.union_cls_cls (R := ℚ), ← Jacobi.Space.union_comm]
  have hglue : ∀ (R R' : PairSet (Fin m ⊕ Fin m')) (x : Jacobi.Space ℚ (Fin m ⊕ Fin m')),
      R.partner = R'.partner → glueTerm (Sum.elim c d) R x = glueTerm (Sum.elim c d) R' x := by
    intro R R' x h
    have key : ∀ (f f' : Fin m ⊕ Fin m' → Fin m ⊕ Fin m') (hf : ∀ l, f (f l) = l)
        (hf' : ∀ l, f' (f' l) = l), f = f' →
        ofSpace (fun l : {l // f l = l} => Sum.elim c d l.1)
            (Jacobi.Space.contract ℚ 0 f hf x) =
          ofSpace (fun l : {l // f' l = l} => Sum.elim c d l.1)
            (Jacobi.Space.contract ℚ 0 f' hf' x) := by
      rintro f f' hf hf' rfl
      rfl
    exact key _ _ R.partner_partner R'.partner_partner h
  rw [hcard, hw, hcls, hglue _ _ _ (PairSet.mirror_partner _), glueTerm_relabelLegs, hcomp,
    ← mul_assoc, ← mul_pow]
  norm_num

/-- **The bracket by matchings**: for an alternating form only the matchings of odd size count,
those of size `n` with `2 / 2 ^ n`. -/
theorem bracket_ofFin_eq_sum_matchingSum (hω : ∀ x, ω x x = 0) (D : Diagram (Fin a) (Fin m))
    (c : Fin m → H) (E : Diagram (Fin b) (Fin m')) (d : Fin m' → H) :
    bracket ω (ofFin D c) (ofFin E d) =
      ∑ n ∈ Finset.range (m + 1) with Odd n, ((2 : ℚ) / 2 ^ n) • matchingSum ω n D c E d := by
  rw [bracket_apply, star_ofFin_eq_sum_pairSet, star_ofFin_comm_eq_sum_pairSet ω hω D c E d,
    ← Finset.sum_sub_distrib]
  simp only [matchingSum, Finset.smul_sum, smul_ite, smul_zero, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.sum_ite_eq, ← sub_smul, ← sub_mul]
  simp only [Finset.mem_filter, Finset.mem_range]
  rcases Nat.even_or_odd P.pairs.card with he | ho
  · rw [if_neg fun h => Nat.not_odd_iff_even.2 he h.2, neg_div, he.neg_pow, sub_self, zero_mul,
      zero_smul]
  by_cases hlt : P.pairs.card < m + 1
  · rw [if_pos ⟨hlt, ho⟩, neg_div, ho.neg_pow, one_div, inv_pow]
    congr 1
    ring
  · rw [if_neg fun h => hlt h.1, pairWeight_crossPair_eq_zero_of_lt ω c d P (by omega), mul_zero,
      zero_smul]

/-- **The bracket of two trees** is the sum of the single contractions, up to diagrams with
loops. -/
theorem bracket_sub_matchingSum_one_mem_loopPart (hω : ∀ x, ω x x = 0)
    (D : Diagram (Fin a) (Fin (a + 2))) (c : Fin (a + 2) → H)
    (E : Diagram (Fin b) (Fin (b + 2))) (d : Fin (b + 2) → H) (hD : D.Connected)
    (hE : E.Connected) :
    bracket ω (ofFin D c) (ofFin E d) - matchingSum ω 1 D c E d ∈ loopPart H (a + b) := by
  classical
  by_cases hl : D.LegsOnVertices ∧ E.LegsOnVertices
  swap
  · have h0 := strutFree_cls_sum_eq_zero D E hl
    rw [bracket_ofFin_eq_sum_matchingSum ω hω]
    simp [matchingSum, h0]
  obtain ⟨hDl, hEl⟩ := hl
  rw [bracket_ofFin_eq_sum_matchingSum ω hω,
    ← Finset.add_sum_erase _ _ (show 1 ∈ {n ∈ Finset.range (a + 2 + 1) | Odd n} by simp),
    show ((2 : ℚ) / 2 ^ 1) = 1 by norm_num, one_smul, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _ ?_
  have hn3 : 2 ≤ n := by
    obtain ⟨hne, hn⟩ := Finset.mem_erase.1 hn
    obtain ⟨-, k, rfl⟩ := Finset.mem_filter.1 hn
    omega
  refine Submodule.sum_mem _ fun P _ => ?_
  split_ifs with hP
  swap
  · exact zero_mem _
  by_cases hw : pairWeight ω crossPair (Sum.elim c d) P = 0
  · rw [hw, zero_smul]
    exact zero_mem _
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨⟨u, v⟩, hp⟩ : P.pairs.Nonempty := Finset.card_pos.1 (by omega)
  have hne := Finset.prod_ne_zero_iff.1 hw _ hp
  have hG : (D.sum E).LegsOnVertices := hDl.sum hEl
  rcases u with u | u <;> rcases v with v | v <;> simp [crossPair] at hne
  rw [strutFree_cls _ hG, glueTerm, LinearMap.comp_apply,
    Jacobi.Space.contract_cls_of_legsOnVertices hG P.partner_partner]
  have hcon := connected_glue_sum hDl hEl hD hE P.partner_partner
    ((D.sum E).glueValid_of_involutive P.partner_partner) (P.partner_fst hp)
  rw [ofSpace_eq_fin _ (Fintype.equivFin _), Diagram.cls, Jacobi.Space.relabelLegs_of, ofSpace_of]
  have hV : Fintype.card (Fin a ⊕ Fin b) = a + b := by simp
  have hleg := P.card_fixed_add
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hP] at hleg
  revert hV
  generalize Fintype.equivFin (Fin a ⊕ Fin b) = e
  intro hV
  revert e
  rw [hV]
  intro e
  exact Submodule.subset_span ⟨_, _, _, (hcon.relabel e).relabelLegs _, by omega, rfl⟩

end Space

end FiniteTypeFoundations.SymplecticJacobi

end
