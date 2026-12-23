/-
The idempotents of the two orders of the ends of a box in front.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.CrossedExchange

/-!
# The orders of the ends of a box

Read in the blocks, the orders of the two ends of a box at the first place are the idempotents of
the trivial permutation and of the transposition of the first two places.

## Main statements

* `FloerLinks.Webster.CupFirst.boxBlock_endsOrder`,
  `FloerLinks.Webster.CupFirst.boxBlock_crossedOrder`: in the block of the box.
* `FloerLinks.Webster.CupFirst.toBlock_crossedOrder`: in the block of the row.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open Canon.Stendhal (Triple RedAlgebra redUnit redQuotientMap extParams finP redContent)
open FloerLinks.Webster.Stendhal (boxLabels)
open Canon.KLR (SizeAlgebra size)
open Canon.KLR.SizeAlgebra (cornerIdem)
open FloerLinks.Webster.RedKLR
open FloerLinks.Webster.RedCut (redColours orderList)
open FloerLinks.Webster.RedStrip (CutBlock blockUnit colourValue toBlock)
open FoamCat.Webster (gapSkip gapSkip_val)
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] {k : Type v} [Field k] {D : Canon.CartanDatum I}
  {P : Canon.KLRParameters D k} {l : ℕ} {Lam : Fin (l + 2) → I → ℕ} {μ g : I →₀ ℕ}

omit [Fintype I] in
/-- The reading of the box on an idempotent. -/
theorem boxColours_e {w : Equiv.Perm (Fin (l + 2))} (h₀ : w 0 = 0) (h₁ : w 1 = 1)
    (t : Canon.KLR.Seq (endsWeight l g)) :
    boxColours h₀ h₁ g P Lam (Canon.KLR.e _ t) = Canon.KLR.e _
      ((Canon.KLR.seqEquiv (strandColour I (boxColour (0 : Fin (l + 1)))) rfl).symm
        (Canon.KLR.seqEquiv (rowColour I w) (mapDomain_endsWeight h₀ h₁ g) t)) := by
  rw [boxColours, AlgEquiv.trans_apply, colourIso_e, AlgEquiv.symm_apply_eq, embedIso_e,
    Equiv.apply_symm_apply]

omit [Fintype I] in
/-- The idempotent of the ends in the block of the box. -/
theorem boxBlock_endsOrder :
    boxBlock P Lam g (blockOrder (finP P Lam) (endsWeight l g) (redColours I (l + 2))
      (endsOrder I l)) = blockUnit P (boxLabels Lam (0 : Fin (l + 1))) g 1 := by
  refine (boxBlock_apply _).trans ((congrArg (colourValue P (boxLabels Lam (0 : Fin (l + 1))) g)
    (boxColours_orderIdem (w := (1 : Equiv.Perm (Fin (l + 2)))) rfl rfl g P Lam)).trans ?_)
  show RedStrip.blockMap P _ g _ = RedStrip.blockMap P _ g _
  rw [RedStrip.orderUnit_one]
  rfl

omit [Fintype I] in
/-- Exchanging the colours of the two ends commutes with naming them. -/
theorem strandColour_orderColour_swap (c : I ⊕ ℕ) :
    strandColour I (boxColour (0 : Fin (l + 1)))
        (orderColour I (Equiv.swap (0 : Fin 2) 1) c) =
      orderColour I (Equiv.swap (0 : Fin (l + 2)) 1)
        (strandColour I (boxColour (0 : Fin (l + 1))) c) := by
  rcases c with i | m
  · rfl
  · refine congrArg Sum.inr ?_
    show boxColour (0 : Fin (l + 1)) (labelPerm (Equiv.swap (0 : Fin 2) 1) m) =
      labelPerm (Equiv.swap (0 : Fin (l + 2)) 1) (boxColour (0 : Fin (l + 1)) m)
    rcases lt_or_ge m 2 with h | h
    · interval_cases m
      · show boxColour (0 : Fin (l + 1))
            (labelPerm (Equiv.swap (0 : Fin 2) 1) ((0 : Fin 2) : ℕ)) =
          labelPerm (Equiv.swap (0 : Fin (l + 2)) 1) ((0 : Fin (l + 2)) : ℕ)
        rw [labelPerm_val, labelPerm_val, Equiv.swap_inv, Equiv.swap_inv, Equiv.swap_apply_left,
          Equiv.swap_apply_left]
        rfl
      · show boxColour (0 : Fin (l + 1))
            (labelPerm (Equiv.swap (0 : Fin 2) 1) ((1 : Fin 2) : ℕ)) =
          labelPerm (Equiv.swap (0 : Fin (l + 2)) 1) ((1 : Fin (l + 2)) : ℕ)
        rw [labelPerm_val, labelPerm_val, Equiv.swap_inv, Equiv.swap_inv, Equiv.swap_apply_right,
          Equiv.swap_apply_right]
        rfl
    · have hb : boxColour (0 : Fin (l + 1)) m = l + 2 + m := if_neg (by omega)
      rw [labelPerm_of_le _ h, hb, labelPerm_of_le _ (by omega)]

omit [Fintype I] in
/-- The idempotent of the exchanged ends in the block of the box. -/
theorem boxBlock_crossedOrder :
    boxBlock P Lam g (blockOrder (finP P Lam) (endsWeight l g) (redColours I (l + 2))
      (crossedOrder I l)) =
        blockUnit P (boxLabels Lam (0 : Fin (l + 1))) g (Equiv.swap 0 1) := by
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let e : I ⊕ Fin (l + 2) ↪ I ⊕ ℕ := rowColour I (1 : Equiv.Perm (Fin (l + 2)))
  have h := map_orderIdem (w := Equiv.swap (0 : Fin (l + 2)) 1) (τ := [1, 0]) P Lam
    ((boxRead P Lam g).trans (orderIso P (boxLabels Lam (0 : Fin (l + 1))) g s).symm)
    (boxColour (0 : Fin (l + 1)))
    (((Canon.KLR.seqEquiv e
        (mapDomain_endsWeight (w := (1 : Equiv.Perm (Fin (l + 2)))) rfl rfl g)).trans
      (Canon.KLR.seqEquiv (strandColour I (boxColour (0 : Fin (l + 1)))) rfl).symm).trans
        (Equiv.ofBijective _ (Canon.KLR.seqMap_bijective (orderColour I s)
          (mapDomain_redContent g s))).symm)
    (fun t => ?_) (fun t => ?_) (by simp [List.range_succ, boxColour])
  · have h' : boxRead P Lam g (blockOrder (finP P Lam) (endsWeight l g) (redColours I (l + 2))
        (crossedOrder I l)) =
        orderIso P (boxLabels Lam (0 : Fin (l + 1))) g s
          (redUnit P (boxLabels Lam (0 : Fin (l + 1)) ∘ ⇑s⁻¹) g) := by
      rw [← h, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
      rfl
    rw [boxBlock_apply, h']
    show RedStrip.blockMap P _ g _ = RedStrip.blockMap P _ g _
    rw [orderUnit_eq, orderQuotientIso_mk]
    rfl
  · rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, orderIso_e]
    refine Eq.trans ?_ (congrArg (Canon.KLR.e _) (Equiv.apply_symm_apply
      (Equiv.ofBijective _ (Canon.KLR.seqMap_bijective (orderColour I s)
          (mapDomain_redContent g s))) _).symm)
    exact boxColours_e (w := (1 : Equiv.Perm (Fin (l + 2)))) rfl rfl t
  · set q := (Canon.KLR.seqEquiv e
      (mapDomain_endsWeight (w := (1 : Equiv.Perm (Fin (l + 2)))) rfl rfl g)).trans
      (Canon.KLR.seqEquiv (strandColour I (boxColour (0 : Fin (l + 1)))) rfl).symm with hq
    set T := Equiv.ofBijective _ (Canon.KLR.seqMap_bijective (orderColour I s)
      (mapDomain_redContent g s)) with hT
    have h1 : (T.symm (q t)).1.map (orderColour I s) = (q t).1 :=
      congrArg (fun z => z.1) (T.apply_symm_apply (q t))
    have h2 : (q t).1.map (strandColour I (boxColour (0 : Fin (l + 1)))) = t.1.map e := by
      rw [hq, ← Canon.KLR.seqEquiv_val _ rfl, Equiv.trans_apply, Equiv.apply_symm_apply,
        Canon.KLR.seqEquiv_val]
    refine List.map_injective_iff.2 (orderColour I (Equiv.swap (0 : Fin (l + 2)) 1)).injective ?_
    rw [List.map_map, List.map_map]
    refine Eq.trans (Eq.trans ?_ (congrArg (List.map (strandColour I (boxColour (0 : Fin (l + 1)))))
      h1)) (h2.trans ?_)
    · rw [List.map_map]
      exact List.map_congr_left fun c _ => (strandColour_orderColour_swap c).symm
    · refine List.map_congr_left fun c _ => ?_
      rcases c with i | m
      · rfl
      · refine congrArg Sum.inr ?_
        show ((1 : Equiv.Perm (Fin (l + 2))) m : ℕ) =
          labelPerm (Equiv.swap (0 : Fin (l + 2)) 1)
            ((Equiv.swap (0 : Fin (l + 2)) 1 m : Fin _) : ℕ)
        rw [labelPerm_val, Equiv.swap_inv, Equiv.swap_apply_self]
        rfl

/-- The idempotent of the exchanged order of all strands in the block of the row. -/
theorem toBlock_crossedOrder :
    toBlock P Lam (size_endsWeight_add_restWeight μ g)
        (cornerIdem (finP P Lam) (size (endsWeight l g + restWeight l μ))
          (orderLists (redColours I (l + 2)) (crossedOrder I l ++ orderList (restEmb 1)))) =
      blockUnit P Lam (μ + g) (Equiv.swap 0 1) := by
  refine Eq.trans (congrArg (fun σ => toBlock P Lam (size_endsWeight_add_restWeight μ g)
    (cornerIdem (finP P Lam) (size (endsWeight l g + restWeight l μ))
      (orderLists (redColours I (l + 2)) σ))) ?_)
    (RedStrip.toBlock_orderIdem (P := P) (lam := Lam) (size_endsWeight_add_restWeight μ g)
      (Equiv.swap 0 1))
  simp only [orderList]
  rw [List.finRange_succ, List.finRange_succ]
  simp only [List.map_cons, List.map_map, Equiv.toEmbedding_apply, Function.comp_def,
    show (Fin.succ (0 : Fin (l + 1))) = 1 from rfl, Equiv.swap_inv, Equiv.swap_apply_left,
    Equiv.swap_apply_right, List.cons_append, List.nil_append]
  refine congrArg _ (congrArg _ (List.map_congr_left fun m _ => ?_))
  refine congrArg (fun a : Fin (l + 2) => (Sum.inr a : I ⊕ Fin (l + 2))) ?_
  rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
  refine Fin.ext ?_
  show ((gapSkip (0 : Fin (l + 1)) m : Fin (l + 2)) : ℕ) = _
  rw [gapSkip_val, if_neg (by simp)]
  rfl

end FloerLinks.Webster.CupFirst

end
