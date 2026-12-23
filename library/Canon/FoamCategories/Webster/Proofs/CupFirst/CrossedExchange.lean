/-
The crossed box in front of the other strands, in the block of the row.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.BlockFree
import Canon.FoamCategories.Webster.Proofs.CupFirst.FrameOrders
import Canon.FoamCategories.Webster.Proofs.CupFirst.PairBlock
import Canon.FoamCategories.Webster.Proofs.RedStrip.BlockPull
import Canon.Lemmas.FloerLinks.Webster.Moves.QuotientExchange

/-!
# Exchanging the ends of a box in front

For a box at the first place the diagrams of the row from the two ends in their order into the
exchanged order are those of the box from one order into the other followed by those from the
exchanged order, in the block of the row as well: the box with the other strands is free over the
box, and what the block kills comes from the exchanged order.

## Main statements

* `FloerLinks.Webster.CupFirst.toBlock_boxRow`: the two embeddings of the box agree.
* `FloerLinks.Webster.CupFirst.pushHom_pairBlock_bijective`: the exchange in the block.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open Canon.Stendhal (Triple RedAlgebra redUnit redQuotientMap extParams finP finColour finContent
  finRelabel mapDomain_finContent)
open FloerLinks.Webster.Stendhal (boxLabels)
open Canon.KLR (SizeAlgebra size)
open Canon.KLR.SizeAlgebra (cornerIdem)
open FloerLinks.Webster.RedKLR
open FloerLinks.Webster.RedCut (redColours orderList)
open FloerLinks.Webster.RedStrip (CutBlock blockUnit colourValue toBlock)
open FoamCat.Webster (gapSkip)
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] {k : Type v} [Field k] {D : Canon.CartanDatum I}
  (P : Canon.KLRParameters D k) {l : ℕ} (Lam : Fin (l + 2) → I → ℕ) (μ g : I →₀ ℕ)

/-- The two ends in the exchanged order. -/
abbrev crossedOrder (I : Type u) (l : ℕ) : List (I ⊕ Fin (l + 2)) := [Sum.inr 1, Sum.inr 0]

omit [Fintype I] in
/-- The number of strands of the box and of the others. -/
theorem size_endsWeight_add_restWeight :
    size (μ + g) + (l + 2) = size (endsWeight l g + restWeight l μ) := by
  simp only [endsWeight, restWeight, Canon.KLR.size, map_add, map_sum, Finsupp.toMultiset_single,
    Multiset.card_add, Multiset.card_sum, one_smul, Multiset.card_singleton,
    ← Finsupp.toMultiset_map, Multiset.card_map, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- The box with the other strands in their own order, on all orders. -/
abbrev boxRow : Canon.KLR.KLRAlgebra (finP P Lam) (endsWeight l g) →ₙ+*
    SizeAlgebra (finP P Lam) (size (endsWeight l g + restWeight l μ)) :=
  blockBeside (finP P Lam) (endsWeight l g) (restWeight l μ) (redColours I (l + 2))
    (orderList (restEmb 1))

/-- A diagram of the box on all orders, read in the box. -/
def boxRead : Canon.KLR.KLRAlgebra (finP P Lam) (endsWeight l g) ≃ₐ[k]
    RedAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g :=
  boxColours (w := (1 : Equiv.Perm (Fin (l + 2)))) rfl rfl g P Lam

/-- A diagram of the weight of the row, read in the row. -/
def rowRead : Canon.KLR.KLRAlgebra (finP P Lam) (endsWeight l g + restWeight l μ) ≃ₐ[k]
    RedAlgebra P Lam (μ + g) :=
  fullColours (w := (1 : Equiv.Perm (Fin (l + 2)))) rfl rfl μ g P Lam

/-- A diagram of the box on all orders, in the block of the box. -/
def boxBlock : Canon.KLR.KLRAlgebra (finP P Lam) (endsWeight l g) →ₙ+*
    CutBlock P (boxLabels Lam (0 : Fin (l + 1))) g :=
  AlgHom.toRingHom ((colourValue P (boxLabels Lam (0 : Fin (l + 1))) g).comp
    (boxRead P Lam g).toAlgHom) |>.toNonUnitalRingHom

variable {P Lam μ g}

omit [Fintype I] in
/-- Juxtaposition commutes with the readings. -/
theorem rowRead_juxtapose (a : Canon.KLR.KLRAlgebra (finP P Lam) (endsWeight l g)) :
    rowRead P Lam μ g (Canon.KLR.juxtapose _ _ _ (a ⊗ₜ[k] blockOrder (finP P Lam) 
      (restWeight l μ)
      (redColours I (l + 2)) (orderList (restEmb 1)))) =
      boxRowHom P Lam μ g (boxRead P Lam g a) :=
  (fullColours_juxtapose (w := (1 : Equiv.Perm (Fin (l + 2)))) rfl rfl μ g P Lam a _).trans
    (congrArg (fun y => boxJoin 0 Lam P μ g (boxRead P Lam g a ⊗ₜ[k] y))
      (restColours_orderIdem (w := (1 : Equiv.Perm (Fin (l + 2)))) rfl rfl μ P Lam))

omit [Fintype I] in
/-- The value on the block of the box. -/
theorem boxBlock_apply (a : Canon.KLR.KLRAlgebra (finP P Lam) (endsWeight l g)) :
    boxBlock P Lam g a =
      colourValue P (boxLabels Lam (0 : Fin (l + 1))) g (boxRead P Lam g a) :=
  rfl

omit [Fintype I] in
/-- The map onto the block of the box is onto. -/
theorem boxBlock_surjective : Function.Surjective (boxBlock P Lam g) := fun z => by
  obtain ⟨r, rfl⟩ := colourValue_surjective z
  obtain ⟨a, rfl⟩ := (boxRead P Lam g).surjective r
  exact ⟨a, rfl⟩

omit [Fintype I] in
/-- The weight of the row is that of the two parts. -/
theorem finContent_eq_add :
    finContent (μ + g) (size_endsWeight_add_restWeight μ g) =
      (⟨endsWeight l g + restWeight l μ, rfl⟩ :
        Canon.KLR.SizeWeight (I ⊕ Fin (l + 2)) (size (endsWeight l g + restWeight l μ))) := by
  refine Subtype.ext ?_
  refine Finsupp.mapDomain_injective (rowColour I (1 : Equiv.Perm (Fin (l + 2)))).injective ?_
  rw [mapDomain_fullWeight (w := (1 : Equiv.Perm (Fin (l + 2)))) rfl rfl μ g]
  exact (congrArg (fun f : I ⊕ Fin (l + 2) ↪ I ⊕ ℕ => Finsupp.mapDomain f _)
    (show rowColour I (1 : Equiv.Perm (Fin (l + 2))) = finColour I (l + 2) from
      Function.Embedding.ext fun c => by rcases c with i | m <;> rfl)).trans
    (mapDomain_finContent (μ + g) _)

/-- A diagram of the weight of the row, in the block. -/
theorem toBlock_single
    (x : Canon.KLR.KLRAlgebra (finP P Lam) (endsWeight l g + restWeight l μ)) :
    toBlock P Lam (size_endsWeight_add_restWeight μ g)
        (Pi.single ⟨endsWeight l g + restWeight l μ, rfl⟩ x) =
      colourValue P Lam (μ + g) (rowRead P Lam μ g x) := by
  suffices H : ∀ (W : Canon.KLR.SizeWeight (I ⊕ Fin (l + 2))
      (size (endsWeight l g + restWeight l μ)))
      (hW : W = ⟨endsWeight l g + restWeight l μ, rfl⟩)
      (hm : W.1.mapDomain (finColour I (l + 2)) = Canon.Stendhal.redContent (μ + g) (l + 2)),
      Canon.KLR.relabel (extParams P Lam) (finColour I (l + 2)) hm
          ((Pi.single ⟨endsWeight l g + restWeight l μ, rfl⟩ x :
            SizeAlgebra (finP P Lam) (size (endsWeight l g + restWeight l μ))) W) =
        rowRead P Lam μ g x by
    exact congrArg (colourValue P Lam (μ + g)) (H _ finContent_eq_add _)
  rintro W rfl hm
  rw [Pi.single_eq_same]
  refine DFunLike.congr_fun (Canon.KLR.algHom_ext
    (f := (Canon.KLR.relabel (extParams P Lam) (finColour I (l + 2)) hm).toAlgHom)
    (g := (rowRead P Lam μ g).toAlgHom)
    (fun s => ?_) (fun p => ?_) fun p => ?_) x
  · refine (Canon.KLR.relabel_e _ _ _ s).trans (Eq.symm ((colourIso_e _ _ s).trans ?_))
    refine congrArg _ (Canon.KLR.Seq.ext ?_)
    rw [Canon.KLR.seqEquiv_val, Canon.KLR.seqEquiv_val]
    exact List.map_congr_left fun c _ => by rcases c with i | m <;> rfl
  · exact (Canon.KLR.relabel_x _ _ _ p).trans (colourIso_x _ _ p).symm
  · exact (Canon.KLR.relabel_tau _ _ _ p).trans (colourIso_tau _ _ p).symm

/-- **The two embeddings of the box agree.** -/
theorem toBlock_boxRow (a : Canon.KLR.KLRAlgebra (finP P Lam) (endsWeight l g)) :
    pairBlock P Lam μ g (boxBlock P Lam g a) =
      toBlock P Lam (size_endsWeight_add_restWeight μ g) (boxRow P Lam μ g a) := by
  rw [boxBlock_apply, pairBlock_colourValue, ← rowRead_juxtapose, ← toBlock_single]
  refine congrArg (toBlock P Lam _) ?_
  convert (blockBeside_apply (P := finP P Lam) (ν := endsWeight l g) (ν' := restWeight l μ)
    (S := redColours I (l + 2)) (τ := orderList (restEmb 1)) a).symm using 3

omit [Fintype I] in
/-- The red colours of the two ends. -/
theorem filter_endsWeight_crossedOrder :
    (Finsupp.toMultiset (endsWeight l g)).filter (· ∈ redColours I (l + 2)) =
      ((crossedOrder I l : List (I ⊕ Fin (l + 2))) : Multiset (I ⊕ Fin (l + 2))) :=
  (filter_endsWeight g).trans (Multiset.coe_eq_coe.2 (List.Perm.swap _ _ []))

omit [Fintype I] in
/-- The exchanged order of all strands has no repetition. -/
theorem nodup_crossedOrder :
    (crossedOrder I l ++ orderList (restEmb 1) : List (I ⊕ Fin (l + 2))).Nodup :=
  ((List.Perm.swap _ _ []).append_right _).nodup_iff.1
    (nodup_wholeOrder (w := (1 : Equiv.Perm (Fin (l + 2)))) rfl rfl)

attribute [local instance] tensorLeftModule tensorRightModule in
/-- **The exchange of the two ends in the block of the row.** -/
theorem pushHom_pairBlock_bijective :
    Function.Bijective (Strip.pushHom : BalancedTensorProduct
      ((isIdempotentElem_blockOrder (finP P Lam) (endsWeight l g) (redColours I (l + 2))
        (crossedOrder I l)).map (boxBlock P Lam g)).Corner
      (Strip (NonUnitalRingHom.id _)
        ((isIdempotentElem_blockOrder (finP P Lam) (endsWeight l g) (redColours I (l + 2))
          (endsOrder I l)).map (boxBlock P Lam g))
        (NonUnitalRingHom.id _)
        ((isIdempotentElem_blockOrder (finP P Lam) (endsWeight l g) (redColours I (l + 2))
          (crossedOrder I l)).map (boxBlock P Lam g)))
      (Strip (pairBlock P Lam μ g : CutBlock P (boxLabels Lam (0 : Fin (l + 1))) g →ₙ+*
          CutBlock P Lam (μ + g))
        ((isIdempotentElem_blockOrder (finP P Lam) (endsWeight l g) (redColours I (l + 2))
          (crossedOrder I l)).map (boxBlock P Lam g))
        (NonUnitalRingHom.id _)
        ((isIdempotentElem_cornerIdem (P := finP P Lam)
          (n := size (endsWeight l g + restWeight l μ))
          (orderLists (redColours I (l + 2)) (crossedOrder I l ++ orderList (restEmb 1)))).map
            (toBlock P Lam (size_endsWeight_add_restWeight μ g)))) →+
      Strip (pairBlock P Lam μ g : CutBlock P (boxLabels Lam (0 : Fin (l + 1))) g →ₙ+*
          CutBlock P Lam (μ + g))
        ((isIdempotentElem_blockOrder (finP P Lam) (endsWeight l g) (redColours I (l + 2))
          (endsOrder I l)).map (boxBlock P Lam g))
        (NonUnitalRingHom.id _)
        ((isIdempotentElem_cornerIdem (P := finP P Lam)
          (n := size (endsWeight l g + restWeight l μ))
          (orderLists (redColours I (l + 2)) (crossedOrder I l ++ orderList (restEmb 1)))).map
            (toBlock P Lam (size_endsWeight_add_restWeight μ g)))) := by
  obtain ⟨κ, x, y, hfree, hu⟩ := exists_isLeftFree_blockBeside (P := finP P Lam)
    (S := redColours I (l + 2)) (ν := endsWeight l g) (ν' := restWeight l μ)
    (σ := crossedOrder I l) (τ := orderList (restEmb 1))
    (by convert filter_endsWeight_crossedOrder (I := I) (l := l) (g := g))
    (by convert filter_restWeight (w := (1 : Equiv.Perm (Fin (l + 2)))) μ rfl rfl)
    nodup_crossedOrder
  refine Strip.pushHom_bijective_map (j := boxRow P Lam μ g)
    (hf := isIdempotentElem_blockOrder _ _ _ (endsOrder I l))
    (hf' := isIdempotentElem_blockOrder _ _ _ (crossedOrder I l))
    (hg := isIdempotentElem_cornerIdem _) toBlock_boxRow boxBlock_surjective
    ?_ (hfree.pushHom_bijective hu) fun z hz => ?_
  · exact fun u => by
      obtain ⟨v, hv⟩ := RedCut.cutMap_surjective (RedCut.blockValue P Lam
        (size_endsWeight_add_restWeight μ g) u)
      exact ⟨v, (congrArg (RedCut.cutProj P Lam _) hv).trans (RedCut.cutProj_blockValue _ u)⟩
  · have hc : RedCut.cutMap (finP P Lam) (redColours I (l + 2))
        (size (endsWeight l g + restWeight l μ)) z.val = 0 := by
      have h1 := RedCut.blockValue_cutProj (size_endsWeight_add_restWeight μ g)
        (RedCut.cutMap (finP P Lam) (redColours I (l + 2))
          (size (endsWeight l g + restWeight l μ)) z.val)
      replace hz : RedCut.cutProj P Lam (size_endsWeight_add_restWeight μ g)
        (RedCut.cutMap (finP P Lam) (redColours I (l + 2))
          (size (endsWeight l g + restWeight l μ)) z.val) = 0 := hz
      rw [hz, map_zero, ← map_one (redQuotientMap P Lam (μ + g)), RedCut.cutValue_mk,
        map_one] at h1
      refine Eq.trans ?_ h1.symm
      rw [← map_mul]
      refine congrArg _ ?_
      show z.val = Pi.single _ _ * z.val
      conv_lhs => rw [← z.left_val]
      conv_rhs => rw [← z.left_val, ← mul_assoc]
      rw [finContent_eq_add]
      refine congrArg (· * z.val) ?_
      rw [blockBeside_apply]
      funext W
      rcases eq_or_ne W ⟨endsWeight l g + restWeight l μ, rfl⟩ with rfl | hne <;> simp [*]
    refine AddSubgroup.closure_mono ?_ (RedCut.mem_closure_of_cutMap_eq_zero
      (RedCut.hasExactPull_cutMap nodup_crossedOrder _ _) (blockBeside_blockOrder _) z hc)
    rintro r ⟨p, c, hc, rfl⟩
    refine ⟨p, c, ?_, rfl⟩
    show RedCut.cutProj P Lam _ (RedCut.cutMap _ _ _ _) = 0
    rw [hc, map_zero]

end FloerLinks.Webster.CupFirst

end
