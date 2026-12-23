import Canon.Bridge.Proofs.ShadowStateSum.Traced.FullBlocks
import Canon.Bridge.Proofs.ShadowStateSum.Traced.UsedDiagram

/-!
# The used word is a diagram of the link of a row

When the used arcs of each block have one moving end, the used word, labelled by the components
of the labels and the meridians, is a numbered diagram of the link of the used strands of the full
row with the blackboard framing.

## Main result

* `Canon.ShadowRow.RowData.isNumberedDiagram_usedWord`.
-/

noncomputable section

namespace Canon.ShadowRow.RowData

open Set SlicedTangle Link
open CraneYetter (rowStrand)
open ChainMail (pairMeridian)

attribute [local instance high] instBEqOfDecidableEq

variable {ν σ τ : Type} [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ]
  (R : RowData ν σ τ)

/-- **The used word is a diagram of the used link.** On a link of the kept strands of the full row
whose components are named by `ec` and `dc`, the used word is a numbered diagram with the
blackboard framing. -/
theorem isNumberedDiagram_usedWord {K : Link}
    (hK : R.isBlockRow_full.rowArcs.IsUsedLink R.keptSlots K)
    (hslots : ∀ c, (R.slots c).Nonempty)
    (hmove : ∀ ξ, HasOneMovingEnd (R.pattern ξ) ↑(R.usedArcs ξ))
    (himm : ∀ i t, deriv (K.shadow i) t ≠ 0)
    {ec : τ → Fin K.numComponents} {dc : σ → Fin K.numComponents}
    (hlab : ∀ x, ∀ m ∈ sideUsed R.keptSlots x, rowStrand R.fullBlocks R.fullCaps x m 25 ∈
      range (K.curve (R.fullLabel ec (pairSlot x m))))
    (hdc : ∀ c, ∃ θ, pairMeridian R.fullCaps (R.fullCaps.idxOf (.inl (c, false), true)) θ ∈
      range (K.curve (dc c))) :
    IsNumberedDiagram (F := K.blackboard himm)
      (R.usedWord ec dc : SlicedTangle _ (NoCoupon _) [] []) := by
  obtain ⟨Xb, hwb, hlow, hnodup, hbelow, hlabels⟩ := R.exists_traced_fullBlocks hK ec hmove
    fun x m hm => hlab (.inl (x.1, false), x.2) m (mem_sideUsed.2 (by exact hm))
  exact R.isNumberedDiagram_usedWord_of_traced hK hslots himm hlab hdc hwb hlow hnodup hbelow
    hlabels

end Canon.ShadowRow.RowData

end
