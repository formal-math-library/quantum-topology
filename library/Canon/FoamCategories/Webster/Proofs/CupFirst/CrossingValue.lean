/-
The value of a bare crossing beside a cup at the first place among all strands.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.InducedFrame
import Canon.FoamCategories.Webster.Proofs.CupFirst.RestCrossing
import Canon.FoamCategories.Webster.Proofs.RedStrip.CrossingGenerators

/-!
# A bare crossing beside the box

A bare crossing of the row without the cup is read in the other strands as one crossing. Beside
the sequences of the ends it is one crossing of all strands, so a combination of bare crossings
below the cup has that value. All bare crossings at a place have one degree, that of their two
labels.

## Main statements

* `FloerLinks.Webster.RedStrip.bareCrossing_mem_deg`: the degree.
* `FloerLinks.Webster.CupFirst.exists_crossingBelow`: the crossings below the cup.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.StendhalTriple
open KLRAlgebra (lo hi)
open Canon.Stendhal (finP finColour finContent mapDomain_finContent Triple)
open Canon.KLR (SizeAlgebra seqEquiv)
open Canon.KLR.SizeAlgebra (cornerIdem)
open RedKLR
open RedCut (redColours orderList orderColours rangeMap)
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra

namespace RedStrip

variable {I : Type u} [Fintype I] {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]
  {n : ℕ} {lam : Fin n → I → ℕ} {ν : Multiset I}

/-- **Bare crossings at a place have one degree.** -/
theorem bareCrossing_mem_deg (i : Fin (n - 1)) (t : StendhalTriple lam ν) :
    bareCrossing Q i t ∈ (crossingBimodule C D Q lam i ν).deg
      (-(redPair C D lam (lo i) (hi i))) := by
  have h := BraidingBimodule.mk_toSpan_mem_deg (C := scaledDatum C D) (pair := redPair C D lam)
    (Q := Q) (lam := lam) (w := crossingPerm i) (ν := ν) (t, [WStendhalDiagram.redCross i t], t)
  simp only [WStendhalDiagram.stackDegree, WStendhalDiagram.Piece.degree,
    WStendhalDiagram.redCross, Sum.elim_inr, Equiv.Perm.one_apply, add_zero] at h
  exact h

omit [Fintype I] in
/-- A position that holds the colour of a red strand is that strand's. -/
theorem redPos_eq_of_getElem {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)
    (t : StendhalTriple lam ν) {p : ℕ} {m : Fin n}
    (h : (t.toTriple hν).toSeq.1[p]? = some (Sum.inr (m : ℕ))) : redPos t.kappa m = p := by
  have hp : p < Multiset.card ν + n := by
    obtain ⟨hp, -⟩ := List.getElem?_eq_some_iff.1 h
    refine hp.trans_le (le_of_eq ?_)
    rw [(t.toTriple hν).toSeq.length_eq, Canon.Stendhal.size_redContent, Canon.KLR.size, hν]
  rcases exists_pos t.kappa hp with ⟨a, rfl⟩ | ⟨m', rfl⟩
  · rw [getElem?_toSeq_blackPos hν t a] at h
    simp at h
  · rw [getElem?_toSeq_redPos hν t m'] at h
    obtain rfl : m' = m := Fin.ext (Sum.inr_injective (Option.some_injective _ h))
    rfl

omit [Fintype I] in
/-- The order of the labels leaves the colours of a triple. -/
theorem orderSeq_one {μ : I →₀ ℕ} (z : Triple μ n) :
    (orderSeq μ (1 : Equiv.Perm (Fin n)) z).1 = z.toSeq.1 := by
  rw [orderSeq_val]
  refine (List.map_congr_left fun c _ => ?_).trans (List.map_id _)
  rcases c with c | c
  · rfl
  show (Sum.inr (labelPerm 1 c) : I ⊕ ℕ) = Sum.inr c
  by_cases h : c < n
  · exact congrArg Sum.inr (labelPerm_val 1 ⟨c, h⟩)
  · exact congrArg Sum.inr (labelPerm_of_le 1 (not_lt.1 h))

omit [Fintype I] in
/-- A list of the colours of all strands in the order of the labels with two neighbouring red
colours at a place comes from a joined triple. -/
theorem exists_joined_triple {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν) {N : ℕ}
    (hN : Canon.KLR.size μ + n = N) (s : Canon.KLR.Seq (finContent μ hN).1)
    (hs : s.1 ∈ orderLists (redColours I n)
      (orderList (I := I) ((1 : Equiv.Perm (Fin n))⁻¹).toEmbedding))
    (i : Fin (n - 1)) {p : ℕ} (hlo : s.1[p]? = some (Sum.inr (lo i)))
    (hhi : s.1[p + 1]? = some (Sum.inr (hi i))) :
    ∃ t : StendhalTriple lam ν, IsJoined i t ∧ redPos t.kappa (lo i) = p ∧
      s.1.map (finColour I n) = (orderSeq μ 1 (t.toTriple hν)).1 := by
  obtain ⟨z, hz⟩ := (RedCut.exists_orderSeq_eq_iff hN 1 s).2 hs
  obtain ⟨t, rfl⟩ := (tripleEquiv (lam := lam) hν).surjective z
  have hcol : s.1.map (finColour I n) = (orderSeq μ 1 (t.toTriple hν)).1 := by
    rw [← Canon.KLR.seqEquiv_val (finColour I n) (mapDomain_finContent μ hN), ← hz]
    rfl
  have hget : ∀ q (m : Fin n), s.1[q]? = some (Sum.inr m) → redPos t.kappa m = q := fun q m hq => by
    refine redPos_eq_of_getElem hν t ?_
    rw [← orderSeq_one, ← hcol, List.getElem?_map, hq]
    rfl
  have h1 := hget _ _ hlo
  have h2 := hget _ _ hhi
  refine ⟨t, Fin.ext ?_, h1, hcol⟩
  have h3 : ((hi i : Fin n) : ℕ) = (lo i : ℕ) + 1 := rfl
  simp only [redPos] at h1 h2
  omega

end RedStrip

namespace CupFirst

variable {I : Type u} [Fintype I] {l : ℕ} {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]
  (hQ : IsParameterPolynomials C Q) (Lam : Fin (l + 2) → I → ℕ) {μ g : I →₀ ℕ}
  {i : Fin (l + 2 - 1)} {i' : Fin (l - 1)}

omit [Fintype I] in
/-- The left strand of a crossing beside the cup among all. -/
theorem restEmb_lo (hi : (i' : ℕ) + 2 = i) : restEmb (l := l) 1 (lo i') = lo i :=
  Fin.ext (by
    show ((gapSkip (0 : Fin (l + 1)) (lo i') : Fin (l + 2)) : ℕ) = _
    rw [gapSkip_val, if_neg (by simp)]
    exact hi)

omit [Fintype I] in
/-- The right strand of a crossing beside the cup among all. -/
theorem restEmb_hi (h : (i' : ℕ) + 2 = i) : restEmb (l := l) 1 (hi i') = hi i :=
  Fin.ext (by
    show ((gapSkip (0 : Fin (l + 1)) (KLRAlgebra.hi i') : Fin (l + 2)) : ℕ) = _
    rw [gapSkip_val, if_neg (by simp)]
    show (i' : ℕ) + 1 + 2 = (i : ℕ) + 1
    omega)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] [NeZero D] in
/-- The labels of the crossing are the same in the row without the cup. -/
theorem redPair_restEmb [Fintype I] (h : (i' : ℕ) + 2 = i) :
    redPair C D (Lam ∘ restEmb (l := l) 1) (lo i') (hi i') = redPair C D Lam (lo i) (hi i) := by
  rw [redPair, redPair]
  simp only [Function.comp_apply, restEmb_lo h, restEmb_hi h]

/-- **A bare crossing beside the box is a combination of bare crossings below the cup.** -/
theorem exists_crossingBelow {ν ν' : Multiset I} (hν : Finsupp.toMultiset μ = ν)
    (hν' : Finsupp.toMultiset (μ + g) = ν') (h : (i' : ℕ) + 2 = i)
    (t : StendhalTriple (Lam ∘ restEmb (l := l) 1) ν) (ht : IsJoined i' t) :
    ∃ x, restOrderIdem hQ Lam μ 1 * x = x ∧ x * restOrderIdem hQ Lam μ (crossingPerm i) = x ∧
      RedStrip.braidingValue hQ (Lam ∘ restEmb (l := l) 1) hν 1 (crossingPerm i') rfl
          (RedStrip.bareCrossing Q i' t) =
        RedStrip.partValue hQ.toOther Lam (restEmb 1) size_restWeight x ∧
      ∃ y : BraidingBimodule Q Lam (crossingPerm i) ν',
        y ∈ (crossingBimodule C D Q Lam i ν').deg (-(redPair C D Lam (lo i) (KLRAlgebra.hi i))) ∧
        RedStrip.braidingValue hQ Lam (lam' := Lam) hν' 1 (crossingPerm i) rfl y =
          RedStrip.toBlock hQ.toOther Lam (size_wholeWeight μ g)
            (firstBlock (finP hQ.toOther Lam) (endsWeight l g) (restWeight l μ)
              (blockOrder (finP hQ.toOther Lam) (endsWeight l g) (redColours I (l + 2))
                (endsOrder I l) ⊗ₜ[k] x)) := by
  let f := restEmb (l := l) 1
  set P := finP hQ.toOther Lam
  set q := redPos t.kappa (lo i')
  obtain ⟨L, hL, hLmem⟩ := RedStrip.exists_sizeColours (μ := μ) 1 (t.toTriple hν)
  obtain ⟨L', hL', hL'mem⟩ := RedStrip.exists_sizeColours (μ := μ) (crossingPerm i')
    (t.toTriple hν)
  -- the colours before and after the crossing differ by it
  have hswap : Canon.KLR.swapAt L' q = L := by
    refine List.map_injective_iff.2 (finColour I l).injective ?_
    rw [← Canon.KLR.swapAt_map, hL', hL, RedStrip.orderSeq_one]
    exact congrArg Canon.KLR.Seq.val (orderSeq_crossing_swap hν (s := t) ht)
  have hLq : ∀ p (m : Fin l), (t.toTriple hν).toSeq.1[p]? = some (Sum.inr (m : ℕ)) →
      (L.map (orderColours I f))[p]? = some (Sum.inr (f m)) := fun p m hp => by
    rw [← RedStrip.orderSeq_one, ← hL, List.getElem?_map] at hp
    obtain ⟨c, hc, hc'⟩ := Option.map_eq_some_iff.1 hp
    obtain rfl : c = Sum.inr m := (finColour I l).injective hc'
    rw [List.getElem?_map, hc]
    rfl
  set Lr := L.map (orderColours I f) with hLr
  set Lr' := L'.map (orderColours I f) with hLr'
  have hswap' : Canon.KLR.swapAt Lr' q = Lr := by rw [hLr', Canon.KLR.swapAt_map, hswap]
  have hmem : Lr ∈ orderLists (redColours I (l + 2)) (orderList (restEmb (l := l) 1)) := by
    rw [show restEmb (l := l) 1 = ((1 : Equiv.Perm (Fin l))⁻¹).toEmbedding.trans f from
      Function.Embedding.ext fun _ => rfl]
    exact (RedStrip.map_mem_orderLists_trans 1 L).2 hLmem
  have hmem' : Lr' ∈ orderLists (redColours I (l + 2))
      (orderList (restEmb (crossingPerm i))) := by
    rw [restEmb_crossingPerm h]
    exact (RedStrip.map_mem_orderLists_trans _ L').2 hL'mem
  set v : SizeAlgebra P (Canon.KLR.size (restWeight l μ)) :=
    SizeAlgebra.E P Lr * SizeAlgebra.T P q with hv
  have hv' : v = SizeAlgebra.T P q * SizeAlgebra.E P Lr' := by
    rw [hv, Canon.KLR.SizeAlgebra.T_mul_E, hswap']
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · rw [hv, ← mul_assoc, restOrderIdem, orderIdem, cornerIdem_mul_E, if_pos hmem]
  · rw [hv', mul_assoc, restOrderIdem, orderIdem, E_mul_cornerIdem, if_pos hmem']
  · refine (RedStrip.braidingValue_bareCrossing hQ (Lam ∘ f) hν 1 rfl
      (size_restWeight (μ := μ)) (t := t) ht hL).trans ?_
    show _ = RedStrip.toBlock hQ.toOther (Lam ∘ f) size_restWeight
      (rangeMap (RedCut.finP_Q_orderColours hQ.toOther Lam f) _ v)
    refine congrArg _ ?_
    rw [hv, map_mul, RedCut.rangeMap_E, RedCut.rangeMap_T]
    refine congrArg (· * _) ?_
    rw [← cornerIdem_singleton]
    refine RedCut.cornerIdem_congr fun l' _ => ?_
    exact ((List.map_injective_iff.2 (orderColours I f).injective).eq_iff).symm
  -- the weights
  set N := Canon.KLR.size (endsWeight l g + restWeight l μ)
  have hW := finContent_eq_wholeSize (I := I) (l := l) μ g (size_wholeWeight μ g)
  have hcr : (L : Multiset (I ⊕ Fin l)) = Finsupp.toMultiset (finContent μ size_restWeight).1 := by
    refine Multiset.map_injective (finColour I l).injective ?_
    rw [Multiset.map_coe, hL, (orderSeq μ 1 (t.toTriple hν)).2,
      ← mapDomain_finContent μ size_restWeight, ← Finsupp.toMultiset_map]
  have hsr : ((L.map (orderColours I f) : List (I ⊕ Fin (l + 2))) : Multiset (I ⊕ Fin (l + 2))) =
      Finsupp.toMultiset (restWeight l μ) := by
    rw [← Multiset.map_coe, hcr, Finsupp.toMultiset_map]
    exact congrArg Finsupp.toMultiset (congrArg Subtype.val
      (rangeWeight_finContent (Equiv.Perm.one_apply _) (Equiv.Perm.one_apply _) size_restWeight))
  let sr : Canon.KLR.Seq (restWeight l μ) := ⟨Lr, hsr⟩
  let sr' : Canon.KLR.Seq (restWeight l μ) := sr.swap q
  have hsr' : sr'.1 = Lr' := by
    show Canon.KLR.swapAt Lr q = Lr'
    rw [← hswap', Canon.KLR.swapAt_swapAt]
  set m := Canon.KLR.size (endsWeight l g)
  -- the triples below the cup
  have hjoin : ∀ s : Canon.KLR.Seq (endsWeight l g),
      s.1 ∈ orderLists (redColours I (l + 2)) (endsOrder I l) →
      ∃ t' : StendhalTriple Lam ν', IsJoined i t' ∧ redPos t'.kappa (lo i) = m + q ∧
        (s.1 ++ Lr).map (finColour I (l + 2)) = (orderSeq (μ + g) 1 (t'.toTriple hν')).1 := by
    intro s hs
    have hcontent : ((s.1 ++ Lr : List (I ⊕ Fin (l + 2))) : Multiset (I ⊕ Fin (l + 2))) =
        Finsupp.toMultiset (finContent (μ + g) (size_wholeWeight μ g)).1 := by
      rw [hW, ← Multiset.coe_add, s.2, hsr]
      exact (map_add _ _ _).symm
    refine RedStrip.exists_joined_triple hν' (size_wholeWeight μ g) ⟨s.1 ++ Lr, hcontent⟩ ?_ i
      ?_ ?_
    · rw [orderList_inv (Equiv.Perm.one_apply _) (Equiv.Perm.one_apply _)]
      show _ = _
      exact (List.filter_append _ _).trans (congrArg₂ (· ++ ·) hs hmem)
    · show (s.1 ++ Lr)[m + q]? = _
      rw [List.getElem?_append_right (by rw [s.length_eq]; omega), s.length_eq,
        Nat.add_sub_cancel_left, hLq _ _ (getElem?_toSeq_redPos hν t (lo i')), restEmb_lo h]
    · show (s.1 ++ Lr)[m + q + 1]? = _
      rw [List.getElem?_append_right (by rw [s.length_eq]; omega), s.length_eq, add_assoc,
        Nat.add_sub_cancel_left, ← redPos_hi_of_isJoined ht,
        hLq _ _ (getElem?_toSeq_redPos hν t (KLRAlgebra.hi i')), restEmb_hi h]
  refine ⟨∑ s : Canon.KLR.Seq (endsWeight l g),
    if hs : s.1 ∈ orderLists (redColours I (l + 2)) (endsOrder I l) then
      RedStrip.bareCrossing Q i (hjoin s hs).choose else 0, ?_, ?_⟩
  · refine sum_mem fun s _ => ?_
    split_ifs with hs
    · exact RedStrip.bareCrossing_mem_deg i _
    · exact zero_mem _
  rw [map_sum, blockOrder, cornerIdem, TensorProduct.sum_tmul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with hs
  swap
  · rw [map_zero, TensorProduct.zero_tmul, map_zero, map_zero]
  obtain ⟨ht', hpos, hcol⟩ := (hjoin s hs).choose_spec
  refine (RedStrip.braidingValue_bareCrossing hQ Lam (lam' := Lam) hν' 1 rfl
    (size_wholeWeight μ g) ht'
    hcol).trans (congrArg _ ?_)
  rw [hpos, firstBlock_apply_tmul]
  -- the weight of all strands
  have hvW : v ⟨restWeight l μ, rfl⟩ = Canon.KLR.tau P (restWeight l μ) q * Canon.KLR.e P sr' := by
    rw [hv', Pi.mul_apply, ← hsr']
    exact congrArg (_ * ·) (Canon.KLR.SizeAlgebra.E_apply
      (⟨restWeight l μ, rfl⟩ : Canon.KLR.SizeWeight _ _) sr')
  rw [hvW, Canon.KLR.juxtapose_mul_tau, Canon.KLR.juxtapose_e]
  have hLw : Canon.KLR.swapAt (s.1 ++ Lr') (m + q) = s.1 ++ Lr := by
    rw [show m = s.1.length from s.length_eq.symm, Canon.KLR.swapAt_append_right, hswap']
  rw [← hLw, ← Canon.KLR.SizeAlgebra.T_mul_E]
  funext W
  rw [Pi.mul_apply]
  by_cases hWW : W = ⟨endsWeight l g + restWeight l μ, rfl⟩
  · subst hWW
    simp only [Pi.single, Function.update, dite_true]
    refine congrArg (_ * ·) ?_
    have hc : ((s.1 ++ Lr' : List (I ⊕ Fin (l + 2))) : Multiset (I ⊕ Fin (l + 2))) =
        Finsupp.toMultiset (endsWeight l g + restWeight l μ) := by
      rw [← Multiset.coe_add, s.2, ← hsr', sr'.2]
      exact (map_add _ _ _).symm
    refine (Canon.KLR.SizeAlgebra.E_apply (⟨_, rfl⟩ : Canon.KLR.SizeWeight _ N)
      ⟨s.1 ++ Lr', hc⟩).trans (congrArg _ (Canon.KLR.Seq.ext ?_))
    show s.1 ++ Lr' = _
    rw [← hsr']
    rfl
  · rw [Canon.KLR.SizeAlgebra.E_apply_of_ne W fun e =>
      hWW (Subtype.ext (Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp
        (e.symm.trans (by
          rw [← Multiset.coe_add, s.2, ← hsr', sr'.2]
          exact (map_add _ _ _).symm)))), mul_zero]
    simp only [Pi.single, Function.update, dif_neg hWW]
    rfl

end CupFirst

end FloerLinks.Webster

end
