import Canon.Bridge.Proofs.ShadowStateSum.Traced.FullWord

/-!
# The used word as a diagram of the link of the full row

Once the blocks are traced, the used word labelled by components is a numbered diagram of the link
of the kept strands of the full row with the blackboard framing.

## Main result

* `Canon.ShadowRow.RowData.isNumberedDiagram_usedWord_of_traced`.
-/

noncomputable section

namespace Canon.ShadowRow.RowData

open Set SlicedTangle Link
open CraneYetter (rowStrand)
open ChainMail (pairMeridian)

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {ν σ τ : Type} [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ]
  (R : RowData ν σ τ) {K : Link}

/-- **The used word of the kept strands.** Given its blocks traced below the height `25`, the used
word is a numbered diagram of the link of the kept strands with the blackboard framing. -/
theorem isNumberedDiagram_usedWord_of_traced
    (hK : R.isBlockRow_full.rowArcs.IsUsedLink R.keptSlots K)
    (hslots : ∀ c, (R.slots c).Nonempty) (himm : ∀ i t, deriv (K.shadow i) t ≠ 0)
    {ec : τ → Fin K.numComponents} {dc : σ → Fin K.numComponents}
    (hlab : ∀ x, ∀ m ∈ sideUsed R.keptSlots x, rowStrand R.fullBlocks R.fullCaps x m 25 ∈
      range (K.curve (R.fullLabel ec (pairSlot x m))))
    (hdc : ∀ c, ∃ θ, pairMeridian R.fullCaps (R.fullCaps.idxOf (.inl (c, false), true)) θ ∈
      range (K.curve (dc c)))
    {Xb : List (E × E)}
    (hwb : Traced K (blocks (newEnds R.ends ec) R.blockSides
        (newBlock R.ends R.blockSides ec R.block) Finset.univ.toList :
          SlicedTangle _ (NoCoupon _) _ _).slices []
      ((subRow (usedStrands R.keptSlots) R.fullBlocks).map fun a =>
        rowStrand R.fullBlocks R.fullCaps a.1 a.2 25) Xb)
    (hlow : ∀ q ∈ K.image, (groundPoint q).2 < 25 → ¬K.IsSimplePoint q →
      ∃ z ∈ Xb, q = z.1 ∨ q = z.2)
    (hnodup : (Xb.map fun z => groundPoint z.1).Nodup)
    (hbelow : ∀ z ∈ Xb, (groundPoint z.1).2 < 25)
    (hlabels : List.Forall₂ (LabelsCrossing K)
      (blocks (newEnds R.ends ec) R.blockSides (newBlock R.ends R.blockSides ec R.block)
        Finset.univ.toList : SlicedTangle _ (NoCoupon _) _ _).crossingLabels Xb) :
    IsNumberedDiagram (F := K.blackboard himm)
      (R.usedWord ec dc : SlicedTangle _ (NoCoupon _) [] []) := by
  refine hK.isNumberedDiagram_usedRow R.isPairedRow_full hlab (dc := R.fullMeridian ec dc) ?_ himm
    (fun p => R.mem_keptPairs_iff hslots p) ((Finset.nodup_toList _).map fun a b e => by simpa using e)
    (R.filter_fullCaps hslots) hwb hlow hnodup hbelow hlabels (R.slices_usedWord ec dc hslots)
  rintro (⟨c, _ | _⟩ | p) hp
  · exact hdc c
  · simp [keptSlots] at hp
  · simp [keptSlots] at hp

end Canon.ShadowRow.RowData

end
