/-
A corner cut with the two sides of all blocks exchanged.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.CutData

/-!
# Exchanging the sides

A pair of balls may be read with its two sides exchanged.  Doing so in all blocks at a vertex
gives again a cut of the corner.

## Main results

* `Canon.ShadowRow.BallPair.exists_swap`: a pair with its sides exchanged;
* `Canon.ShadowRow.IsCornerCut.exists_exchange`: the cut with all sides exchanged.
-/

open Set Metric Geometry Geometry.SimplicialComplex
open Canon Canon.Ends Canon.GluingSpines Canon.CraneYetter

noncomputable section

namespace Canon.ShadowRow

/-- A pair of balls with its sides exchanged. -/
theorem BallPair.exists_swap {Y : Type*} [TopologicalSpace Y] {N B : Type*} (P : BallPair Y N B) :
    ∃ P' : BallPair Y N B, ∀ b, P'.side b = P.side (!b) ∧ P'.toBall b = P.toBall (!b) ∧
      P'.figure b = P.figure (!b) :=
  ⟨{ side := fun b => P.side (!b)
     toBall := fun b => P.toBall (!b)
     figure := fun b => P.figure (!b)
     isCompact_side := fun b => P.isCompact_side _
     continuousOn_toBall := fun b => P.continuousOn_toBall _
     bijOn_toBall := fun b => P.bijOn_toBall _
     free_eq := P.free_eq.symm
     isClosed_free := by
       show IsClosed (P.figure false).free
       rw [← P.free_eq]
       exact P.isClosed_free
     ends_eq := P.ends_eq.symm
     band_side := fun e p hp h => (P.band_side e p hp h).symm
     mem_other_iff := fun b y hy => P.mem_other_iff (!b) y hy
     toBall_eq := fun y hy => (P.toBall_eq y ⟨hy.2, hy.1⟩).symm }, fun _ => ⟨rfl, rfl, rfl⟩⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {X : Set E} [Nonempty (Triangle (restrict K X))]
  {ε : (restrict K X).RegionOrientation} {F : (restrict K X).GermFrame} {v : E}
  {A : Bool → Set E} {ends : facesAt K X v 3 → Bool → facesAt K X v 2}
  {θ : facesAt K X v 3 → Bool → E → ℝ} {g : RowBlock ε F → Fin 5 → ℝ × ℝ → ℝ × ℝ}
  {exchanged : VertexBlock ε F v → Bool}
  {Q : ∀ i : VertexBlock ε F v, BallPair E (BlockNode ε F i.1) (BlockBand ε F i.1)}

/-- **All sides exchanged**: again a cut of the corner. -/
theorem IsCornerCut.exists_exchange (h : IsCornerCut K X ε F A ends θ g exchanged Q) :
    ∃ Q' : ∀ i : VertexBlock ε F v, BallPair E (BlockNode ε F i.1) (BlockBand ε F i.1),
      IsCornerCut K X ε F A ends θ g (fun i => !exchanged i) Q' ∧
        ∀ i c, (Q' i).side c = (Q i).side (!c) ∧ (Q' i).toBall c = (Q i).toBall (!c) := by
  choose Q' hQ' using fun i => (Q i).exists_swap
  have hs : ∀ i c, (Q' i).side c = (Q i).side (!c) := fun i c => (hQ' i c).1
  have ht : ∀ i c, (Q' i).toBall c = (Q i).toBall (!c) := fun i c => (hQ' i c).2.1
  have hf : ∀ i c, (Q' i).figure c = rowFigure ε F i.1 :=
    fun i c => ((hQ' i c).2.2).trans (h.figure_eq i _)
  have hsupp : ∀ i, (Q' i).support = (Q i).support := fun i => by
    simp only [BallPair.support, hs, Bool.not_true, Bool.not_false]
    exact union_comm _ _
  have hnode : ∀ i k, (Q' i).nodePart k = (Q i).nodePart k := fun i k => by
    ext y
    simp only [BallPair.nodePart, mem_ofPred_eq, hs, ht, hf, h.figure_eq]
    exact ⟨fun ⟨b, hb⟩ => ⟨!b, hb⟩, fun ⟨b, hb⟩ => ⟨!b, by rwa [Bool.not_not]⟩⟩
  have hband : ∀ i j, (Q' i).bandPart j = (Q i).bandPart j := fun i j => by
    ext y
    simp only [BallPair.bandPart, mem_ofPred_eq, hs, ht, hf, h.figure_eq]
    exact ⟨fun ⟨b, hb⟩ => ⟨!b, hb⟩, fun ⟨b, hb⟩ => ⟨!b, by rwa [Bool.not_not]⟩⟩
  have hxor : ∀ c e : Bool, xor c (!e) = xor (!c) e := by decide
  have hxor' : ∀ c e : Bool, xor (!c) e = !xor c e := by decide
  refine ⟨Q', ⟨hf, fun i c => ?_, fun i => hsupp i ▸ h.support_subset i,
    fun y hy => (h.cover y hy).imp fun i hi => (hsupp i).symm ▸ hi,
    fun i j hij y hy => ?_, fun i k y hy => (hnode i k).trans (h.node_edge i k y hy),
    fun i j k l c b h₁ h₂ => by rw [hnode, hnode]; exact h.nodePart_eq i j k l c b h₁ h₂,
    fun i j k l c b h₁ h₂ h₃ => ?_, fun i j t e => ?_, fun i t ht' hc y hy => ?_⟩,
    fun i c => ⟨hs i c, ht i c⟩⟩
  · rw [hs, hsupp, h.side_eq, hxor]
  · rw [hsupp, hsupp] at hy
    simp only [hnode]
    exact h.meet i j hij y hy
  · obtain ⟨he, hiff⟩ := h.join i j k l c b h₁ h₂ h₃
    refine ⟨by rw [he, hxor'], fun s y p hp => ?_⟩
    rw [hs, ht, hs, ht, ← hxor' s]
    exact hiff (!s) y p hp
  · obtain ⟨lo, hi, σ, hne, hlo, hhi, hiff⟩ := h.band i j t e
    refine ⟨lo, hi, σ, hne, hlo, hhi, fun s y p hp => ?_⟩
    rw [hs, ht, hxor]
    exact hiff (!s) y p hp
  · simp only [hband]
    exact h.exists_band i t ht' hc y (hsupp i ▸ hy)

end Canon.ShadowRow

end
