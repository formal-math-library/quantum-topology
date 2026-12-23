/-
The exchange of two pairs of red strands with the boxes between them has degree 0.
-/
import Canon.FoamCategories.Webster.Proofs.CupCapClasses.Weights
import Canon.FoamCategories.Webster.Proofs.CupFirst.CrossedKernel
import Canon.FoamCategories.Webster.Proofs.CupFirst.FrontPairFrame
import Canon.FoamCategories.Webster.Proofs.RedKLR.RotatedTail
import Canon.FoamCategories.Webster.Proofs.RedStrip.BlockPass
import Canon.Lemmas.FloerLinks.Webster.Moves.PairSlides

/-!
# The degree of the exchange of two pairs

Let `τ` exchange the first two pairs of red strands, the second label of the first pair being dual
to the first. The word that carries the box of the first pair in front past that of the second is
a diagram with crossed red strands. It has degree `0`: the box of the first pair pairs to zero
with every strand that it passes.

## Main statements

* `FloerLinks.Webster.CupFirst.crossedDiagram_exchangeWord_mem_deg_zero`: the degree.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open Canon.Stendhal (redContent Triple extParams colours)
open FloerLinks.Webster.RedKLR FloerLinks.Webster.RedStrip
open KLR.WStendhalDiagram (IsStack IsReducedFor redPerm stackDegree)
open scoped Classical

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u}

/-- The colours of an embedded content. -/
theorem toMultiset_embedContent (f : ℕ ↪ ℕ) (g : I →₀ ℕ) (n : ℕ) :
    Finsupp.toMultiset (embedContent f g n) = (Finsupp.toMultiset g).map Sum.inl +
      (Multiset.range n).map fun c => Sum.inr (f c) := by
  rw [embedContent, ← Finsupp.toMultiset_map, Canon.Stendhal.toMultiset_redContent,
    Multiset.map_add, Multiset.map_map, Multiset.map_map]
  rfl

/-- The red labels of a sequence of an embedded content. -/
theorem coe_filterMap_getRight_embed {f : ℕ ↪ ℕ} {g : I →₀ ℕ} {n : ℕ}
    (v : Canon.KLR.Seq (embedContent f g n)) :
    ((v.1.filterMap Sum.getRight? : List ℕ) : Multiset ℕ) = (Multiset.range n).map f := by
  rw [← Multiset.filterMap_coe, v.2, toMultiset_embedContent, Multiset.filterMap_add]
  simp only [Multiset.filterMap_map, Function.comp_def, Sum.getRight?_inl, Sum.getRight?_inr]
  refine (congrArg₂ (· + ·) (Multiset.eq_zero_of_forall_notMem fun b hb => ?_)
    (congrFun (Multiset.filterMap_eq_map f) _)).trans (zero_add _)
  simp [Multiset.mem_filterMap] at hb

/-- The red labels of the colours in an order. -/
theorem filterMap_getRight_orderSeq {μ : I →₀ ℕ} {n : ℕ} (τ : Equiv.Perm (Fin n))
    (z : Triple μ n) :
    (orderSeq μ τ z).1.filterMap Sum.getRight? = (List.range' 0 n).map (labelPerm τ) := by
  rw [orderSeq_val, List.filterMap_map]
  refine Eq.trans ?_ (congrArg (List.map (labelPerm τ)) ((filterMap_getRight_colours 0 z.1).trans
    (congrArg (List.range' 0) z.redCount_eq)))
  rw [List.map_filterMap]
  refine List.filterMap_congr fun c _ => ?_
  rcases c with i | c <;> rfl

section Word

variable {k : Type v} [Field k] {D : Canon.CartanDatum I} {P : Canon.KLRParameters D k}
  {ν ν' μ : I →₀ ℕ}

/-- The exchange of a block as the word of its shuffle, on the sequences that it joins. -/
theorem exchangeWord_mul_e_append (a : Canon.KLR.Seq ν) (b : Canon.KLR.Seq μ)
    (t : Canon.KLR.Seq ν') :
    exchangeWord P ν ν' μ * Canon.KLR.e P (frontSeq t (a.append b)) =
      Canon.KLR.crossingWord P _ (Canon.KLR.shuffleLetters 0 (rotateShuffle ν'
        (List.replicate (Canon.KLR.size ν) true ++ List.replicate (Canon.KLR.size μ) false))) *
        Canon.KLR.e P (frontSeq t (a.append b)) := by
  set h := List.replicate (Canon.KLR.size ν) true ++ List.replicate (Canon.KLR.size μ) false with hh
  have hlen : (rotateShuffle ν' h).length =
      (frontSeq (ν := ν) t (a.append b)).1.length := by
    rw [Canon.KLR.Seq.length_eq, rotateShuffle, List.length_append, List.length_replicate, hh,
      List.length_append, List.length_replicate, List.length_replicate, Canon.KLR.size_add,
      Canon.KLR.size_add]
    omega
  obtain ⟨hw, -⟩ := Canon.KLR.crossingWord_shuffleLetters_mem_degreePiece P (rotateShuffle ν' h)
    (frontSeq (ν := ν) t (a.append b)).1 [] (frontSeq t (a.append b)) hlen rfl
  have hw' : Canon.KLR.wordSeq (Canon.KLR.shuffleLetters 0 (rotateShuffle ν' h))
      (frontSeq t (a.append b)) = a.append (t.append b) := Canon.KLR.Seq.ext (by
    rw [List.length_nil, List.nil_append] at hw
    obtain ⟨e₁, e₂⟩ := leftPart_rightPart_rotateShuffle t.1 (a.append b).1 h
    obtain ⟨e₃, e₄⟩ := leftPart_rightPart_replicate a.1 b.1
    rw [a.length_eq, b.length_eq] at e₃ e₄
    rw [hw, show (frontSeq (ν := ν) t (a.append b)).1 = t.1 ++ (a.append b).1 from rfl,
      rotateShuffle, ← t.length_eq, e₁, e₂, hh, Canon.KLR.Seq.append_val,
      Canon.KLR.Seq.append_val, Canon.KLR.Seq.append_val, e₃, e₄])
  rw [exchangeWord, ← hh, mul_assoc, Canon.KLR.crossingWord_mul_e, hw', ← mul_assoc,
    Canon.KLR.concatUnit_mul_e_append]

/-- Identifying the weights keeps words on sequences. -/
theorem weightCast_crossingWord_mul_e {ν₀ : I →₀ ℕ} (h : ν₀ = ν) (c : List ℕ)
    (s : Canon.KLR.Seq ν₀) (s' : Canon.KLR.Seq ν) (hs : s.1 = s'.1) :
    Canon.KLR.weightCast P h (Canon.KLR.crossingWord P ν₀ c * Canon.KLR.e P s) =
      Canon.KLR.crossingWord P ν c * Canon.KLR.e P s' := by
  subst h
  obtain rfl : s = s' := Canon.KLR.Seq.ext hs
  rfl

end Word

variable [Fintype I] {C : CartanDatum I} {D : ℕ} [NeZero D] {w : List I} {m : ℕ}
  {lam : Fin (m + 2 + 2) → I → ℕ}

/-- **A box pairs to zero with every strand**: its crossings with one strand have degree `0`. -/
theorem sum_pairCost_box (hD : (D : ℤ) = C.index) (hw : C.IsLongestWord w)
    (hdual : lam 1 = dualWeight C w (lam 0)) {g : I →₀ ℕ}
    (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (m + 2 + 1))) {a : List (I ⊕ ℕ)}
    (ha : (a : Multiset (I ⊕ ℕ)) =
      Finsupp.toMultiset (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2))
    {x : I ⊕ ℕ} (hx : ∀ r, x = Sum.inr r → r < m + 2 + 2) :
    (a.map (pairCost lam (scaledDatum C D) (redPair C D lam) · x)).sum = 0 := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, ha, toMultiset_embedContent, hg,
    Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_map]
  have hb : ∀ c < 2, boxColour (0 : Fin (m + 2 + 1)) c = c := fun c hc =>
    (if_pos hc).trans (by simp)
  simp only [Multiset.range_succ, Multiset.range_zero, Multiset.map_cons, Multiset.map_zero,
    Multiset.sum_cons, Multiset.sum_zero, Function.comp_apply, hb 0 two_pos, hb 1 one_lt_two,
    add_zero]
  have h0 : ((0 : Fin (m + 2 + 1)).castSucc : Fin (m + 2 + 2)) = 0 := rfl
  rw [capContent, h0]
  rcases x with i | r
  · have h := congrFun (toWeight_count_content (C := C) hw (lam 0)) i
    rw [CartanDatum.toWeight, Finset.sum_apply] at h
    rw [Finset.sum_multiset_map_count]
    simp only [pairCost, CartanDatum.pairing, nsmul_eq_mul,
      mul_neg, Finset.sum_neg_distrib]
    rw [Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
      rw [Multiset.count_eq_zero.2 (by simpa using hj)]; simp,
      Canon.Stendhal.redValue_fin (m := 0) (m' := (0 : Fin (m + 2 + 2))) rfl,
      Canon.Stendhal.redValue_fin (m := 1) (m' := (1 : Fin (m + 2 + 2))) rfl, hdual, ← mul_add, add_comm (dualWeight _ _ _ i : ℤ),
      ← h]
    simp only [scaledDatum, CartanDatum.simpleRoot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => by ring
  · have hr := hx r rfl
    have h := sum_scaledDegree_eq_redPair (lam := lam) hD hw (a := (0 : Fin (m + 2 + 2))) (b := 1)
      (r := ⟨r, hr⟩) hdual (bs := (content C w (lam 0)).toList) (Multiset.coe_toList _)
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList] at h
    simp only [pairCost]
    simp only [Canon.Stendhal.redValue_fin (m := r) (m' := (⟨r, hr⟩ : Fin (m + 2 + 2))) rfl]
    rw [dif_pos (And.intro (show 0 < m + 2 + 2 by omega) hr),
      dif_pos (And.intro (show 1 < m + 2 + 2 by omega) hr)]
    refine (congrArg (· + _) h).trans ?_
    show redPair C D lam 0 _ + redPair C D lam 1 _ + (-redPair C D lam 1 _ + -redPair C D lam 0 _) = 0
    ring

omit [Fintype I] in
/-- Two boxes cross in four crossings of red strands. -/
theorem sum_redBoth_boxes {f f' : ℕ ↪ ℕ} {g g' : I →₀ ℕ} {a b : List (I ⊕ ℕ)}
    (ha : (a : Multiset (I ⊕ ℕ)) = Finsupp.toMultiset (embedContent f g 2))
    (hb : (b : Multiset (I ⊕ ℕ)) = Finsupp.toMultiset (embedContent f' g' 2)) :
    (b.map fun x => (a.map (redBoth · x)).sum).sum = 4 := by
  have hsum : ∀ x, (a.map (redBoth · x)).sum =
      Sum.elim (fun _ : I => 0) (fun _ : ℕ => 2) x := fun x => by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, ha, toMultiset_embedContent]
    rcases x with i | r <;>
      simp [Multiset.range_succ, redBoth]
  simp only [hsum]
  rw [← Multiset.sum_coe, ← Multiset.map_coe, hb, toMultiset_embedContent]
  simp [Multiset.range_succ, Function.comp_def]

variable {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsParameterPolynomials C Q)] {ν : Multiset I} {μ g g₂ : I →₀ ℕ}
  {e₀ : I ⊕ ℕ →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (m + 2 + 1)))
  (hQ : IsParameterPolynomials C Q)

omit [Fintype I] [NeZero D] in
/-- The labels in the order of the exchange of two pairs. -/
theorem labelPerm_pairExchange {pa pb pc : Fin (m + 4 - 1)} (ha : (pa : ℕ) = 0) (hb : (pb : ℕ) = 1)
    (hc : (pc : ℕ) = 2) (c : ℕ) :
    labelPerm (crossingPerm pb * crossingPerm pc * (crossingPerm pa * crossingPerm pb)) c =
      if c < 2 then c + 2 else if c < 4 then c - 2 else c := by
  by_cases h : c < m + 4
  · rw [show c = ((⟨c, h⟩ : Fin (m + 4)) : ℕ) from rfl, labelPerm_val]
    simp only [mul_inv_rev, Equiv.Perm.mul_apply, crossingPerm_inv_val, ha, hb, hc]
    split_ifs <;> first | rfl | omega | simp_all
  · rw [labelPerm_of_le _ (not_lt.1 h), if_neg (by omega), if_neg (by omega)]

omit [Fact (IsParameterPolynomials C Q)] in
/-- **The exchange of the first two pairs has degree `0`**, for the values of its permutation. -/
theorem crossedDiagram_exchangeWord_mem_degreePiece (hD : (D : ℤ) = C.index)
    (hw : C.IsLongestWord w) (hdual : lam 1 = dualWeight C w (lam 0))
    (τ : Equiv.Perm (Fin (m + 2 + 2)))
    (hτ : ∀ c, labelPerm τ c = if c < 2 then c + 2 else if c < 4 then c - 2 else c)
    (hinv : WStendhalDiagram.inversions τ = 4)
    (he : embedContent (boxColour (⟨2, Nat.lt_succ_of_le (Nat.le_add_left 2 m)⟩ : Fin (m + 2 + 1))) g₂ 2 + e₀ =
      embedContent (restColour (0 : Fin (m + 2 + 1))) μ (m + 2))
    (t : Canon.KLR.Seq (embedContent (boxColour (⟨2, Nat.lt_succ_of_le (Nat.le_add_left 2 m)⟩ : Fin (m + 2 + 1))) g₂ 2))
    (v : Canon.KLR.Seq (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2 + e₀))
    (z : Triple (μ + g) (m + 2 + 2))
    (hs : (frontSeq t v).1 = (orderSeq (μ + g) τ z).1) :
    crossedDiagram hν hg hQ τ
        (Canon.KLR.weightCast _
          ((congrArg (_ + ·) he).trans (embedContent_add (0 : Fin (m + 2 + 1)) μ g))
          (exchangeWord (extParams hQ.toOther lam) _ _ e₀ *
            Canon.KLR.e _ (frontSeq t v))) ∈
      BraidingBimodule.degreePiece Q lam τ (ν + capContent C w lam 0)
        (fun x => WStendhalDiagram.pairDegree (scaledDatum C D) (redPair C D lam) x.2.2)
        (0 : ℤ) := by
  by_cases hv : ∃ a b, v = Canon.KLR.Seq.append a b
  swap
  · rw [← exchangeWord_mul_tailLift_one, mul_assoc,
      tailLift_one_mul_e_of_forall_ne t fun a b e' => hv ⟨a, b, e'⟩, mul_zero, map_zero, map_zero]
    exact zero_mem _
  obtain ⟨a, b, rfl⟩ := hv
  have hbot : t.1 ++ (a.1 ++ b.1) = (orderSeq (μ + g) τ z).1 := hs
  rw [exchangeWord_mul_e_append,
    weightCast_crossingWord_mul_e _ _ _ (orderSeq (μ + g) τ z) hs]
  -- the red labels of the three parts
  have hlen : ∀ {j : Fin (m + 2 + 1)} {g : I →₀ ℕ} (u : Canon.KLR.Seq (embedContent (boxColour j) g 2)),
      (u.1.filterMap Sum.getRight?).length = 2 := fun u => by
    rw [← Multiset.coe_card, coe_filterMap_getRight_embed]
    simp
  have hreds := filterMap_getRight_orderSeq τ z
  rw [← hbot, List.filterMap_append, List.filterMap_append] at hreds
  have hrange : (List.range' 0 (m + 2 + 2)).map (labelPerm τ) =
      [2, 3] ++ ([0, 1] ++ List.range' 4 m) := by
    rw [show List.range' 0 (m + 2 + 2) = [0, 1, 2, 3] ++ List.range' 4 m by
      simp [List.range'_succ], List.map_append, List.map_cons, List.map_cons, List.map_cons,
      List.map_cons, List.map_nil, hτ, hτ, hτ, hτ]
    refine congrArg ([2, 3, 0, 1] ++ ·) ((List.map_congr_left fun c hc => ?_).trans
      (List.map_id _))
    rw [hτ, id, if_neg (by simp at hc; omega), if_neg (by simp at hc; omega)]
  obtain ⟨rt, hr⟩ := List.append_inj (hreds.trans hrange) (hlen t)
  obtain ⟨ra, rb⟩ := List.append_inj hr (hlen a)
  -- the top
  have hcont : ((a.1 ++ (t.1 ++ b.1) : List (I ⊕ ℕ)) : Multiset (I ⊕ ℕ)) =
      Finsupp.toMultiset (redContent (μ + g) (m + 2 + 2)) := by
    rw [← (orderSeq (μ + g) τ z).2, ← hbot, ← Multiset.coe_add, ← Multiset.coe_add,
      ← Multiset.coe_add, ← Multiset.coe_add, add_left_comm]
  obtain ⟨z', hz'⟩ := exists_toSeq_eq ⟨_, hcont⟩ (by
    rw [List.filterMap_append, List.filterMap_append, ra, rt, rb]
    have e : List.range' 0 (m + 2 + 2) = [0, 1] ++ ([2, 3] ++ List.range' 4 m) := by
      simp [List.range'_succ]
    exact e ▸ List.pairwise_lt_range')
  have hνg := toMultiset_add_capContent C w lam 0 hν hg
  obtain ⟨s₀, L, hL, hcol, hword, hdeg, hcount⟩ :=
    isPass_blocks (lam := lam) (ν := ν + capContent C w lam 0) (scaledDatum C D)
      (redPair C D lam) hQ.toOther (μ + g) a.1 b.1 t.1 [] 1
      ((tripleEquiv (lam := lam) hνg).symm z') (by
        rw [levelColours_one, word_tripleEquiv_symm]
        exact congrArg Canon.KLR.Seq.val hz')
  rw [one_mul, List.nil_append, hbot] at hcol
  -- the exchange of the places that it makes
  have hperm : redPerm L = τ⁻¹ := by
    have h := congrArg (List.filterMap Sum.getRight?) hcol
    rw [filterMap_getRight_orderSeq, levelColours, List.filterMap_map,
      List.filterMap_congr (g := fun c : I ⊕ ℕ =>
          (Sum.getRight? c).map (labelPerm (redPerm L)⁻¹))
        (fun c _ => by rcases c with i | c <;> rfl),
      ← List.map_filterMap, filterMap_getRight_colours] at h
    have hn := congrArg List.length h
    simp only [List.length_map, List.length_range'] at hn
    rw [hn] at h
    refine Equiv.ext fun c => Fin.ext ?_
    have := List.map_inj_left.1 h (c : ℕ) (by simp)
    rw [labelPerm_val, labelPerm_val, inv_inv] at this
    exact this
  have hred : IsReducedFor τ L :=
    ⟨hperm, by rw [hinv, hcount, sum_redBoth_boxes a.2 t.2]⟩
  obtain ⟨y, -, -, hy, hydeg⟩ := exists_class_of_stack (scaledDatum C D) (redPair C D lam) (Q := Q)
    (s := s₀.relabel (lam ∘ ⇑τ⁻¹)) hL hred
  have hd : stackDegree (scaledDatum C D) (redPair C D lam) 1 L = 0 := by
    refine hdeg.trans (List.sum_eq_zero fun d hd => ?_)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
    refine sum_pairCost_box hD hw hdual hg a.2 fun r hr => ?_
    subst hr
    have : r ∈ t.1.filterMap Sum.getRight? := List.mem_filterMap.2 ⟨_, hx, rfl⟩
    rw [rt] at this
    simp at this
    omega
  rw [hd] at hydeg
  convert hydeg using 1
  refine braidingValue_injective hν hg hQ τ ?_
  have hYv := hy hQ lam hνg 1 comp_one_inv
  rw [show orderSeq (μ + g) (τ * 1) ((s₀.relabel (lam ∘ ⇑τ⁻¹)).toTriple hνg) =
      orderSeq (μ + g) τ z from Canon.KLR.Seq.ext (by
    rw [mul_one]
    refine Eq.trans ?_ hcol
    rw [levelColours, hperm, inv_inv]
    rfl), hword, show Canon.KLR.shuffleLetters _ _ = Canon.KLR.shuffleLetters 0 (rotateShuffle
      (embedContent (boxColour (⟨2, Nat.lt_succ_of_le (Nat.le_add_left 2 m)⟩ : Fin (m + 2 + 1))) g₂ 2)
        (List.replicate (Canon.KLR.size (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2))
          true ++ List.replicate (Canon.KLR.size e₀) false)) by
    rw [rotateShuffle, a.length_eq, b.length_eq, t.length_eq]; rfl] at hYv
  rw [braidingValue_crossedDiagram, orderedValue_apply]
  let S := braidingStrip hQ lam hνg 1 τ (lam' := lam) comp_one_inv (mul_one τ).symm y
  rw [show blockMap hQ.toOther lam (μ + g) (Canon.Stendhal.redQuotientMap hQ.toOther lam (μ + g)
      _) = S.val from hYv.symm]
  exact (congrArg (_ * ·) S.val_right).trans S.left_val

/-- **The exchange of the first two pairs has degree `0`.** -/
theorem crossedDiagram_exchangeWord_mem_deg_zero (hD : (D : ℤ) = C.index)
    (hw : C.IsLongestWord w) (hdual : lam 1 = dualWeight C w (lam 0))
    {pa pb pc : Fin (m + 4 - 1)} (ha : (pa : ℕ) = 0) (hb : (pb : ℕ) = 1) (hc : (pc : ℕ) = 2)
    (he : embedContent (boxColour (⟨2, Nat.lt_succ_of_le (Nat.le_add_left 2 m)⟩ : Fin (m + 2 + 1))) g₂ 2 + e₀ =
      embedContent (restColour (0 : Fin (m + 2 + 1))) μ (m + 2))
    (t : Canon.KLR.Seq (embedContent (boxColour (⟨2, Nat.lt_succ_of_le (Nat.le_add_left 2 m)⟩ : Fin (m + 2 + 1))) g₂ 2))
    (v : Canon.KLR.Seq (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2 + e₀))
    (z : Triple (μ + g) (m + 2 + 2))
    (hs : (frontSeq t v).1 = (orderSeq (μ + g)
      (crossingPerm pb * crossingPerm pc * (crossingPerm pa * crossingPerm pb)) z).1) :
    crossedDiagram hν hg hQ (crossingPerm pb * crossingPerm pc * (crossingPerm pa * crossingPerm pb))
        (Canon.KLR.weightCast _
          ((congrArg (_ + ·) he).trans (embedContent_add (0 : Fin (m + 2 + 1)) μ g))
          (exchangeWord (extParams hQ.toOther lam) _ _ e₀ *
            Canon.KLR.e _ (frontSeq t v))) ∈
      (braidingGradedBimodule C D Q lam
        (crossingPerm pb * crossingPerm pc * (crossingPerm pa * crossingPerm pb))
        (ν + capContent C w lam 0)).deg 0 :=
  crossedDiagram_exchangeWord_mem_degreePiece hν hg hQ hD hw hdual _
    (labelPerm_pairExchange ha hb hc)
    (by
      rw [inversions_pairExchange ha hb hc, inversions_crossingPerm_mul_adjacent (by omega),
        inversions_crossingPerm_mul_adjacent (by omega)]
      simp only [inversions_redSwap])
    he t v z hs

end FloerLinks.Webster.CupFirst

end
