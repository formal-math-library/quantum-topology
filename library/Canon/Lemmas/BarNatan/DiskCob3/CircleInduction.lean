/-
Every smoothing arises from one without circles by adding discs.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Birth
import Canon.Lemmas.BarNatan.DiskCob3.Rigid
import Canon.Lemmas.BarNatan.DiskCob3.SmoothingPicture
import Canon.Lemmas.Jordan.CirclePartition
import Canon.Lemmas.Jordan.CurveInDisc
import Canon.Lemmas.Jordan.LineGerm
import Canon.Lemmas.Jordan.PlaneSchoenflies

/-!
# Induction over the circles of a smoothing

An innermost circle of a smoothing bounds a disc that does not meet the rest of the smoothing.  So
every smoothing arises from one that consists of arcs by adding one circle after the other.

## Main results

* `BarNatan.DiskCob3.induction_circles`
-/

open Set Metric Topology
open FurtherNotions (pieces pieces_union pieces_of_isConnected finite_pieces subset_of_mem_pieces
  isClosed_sdiff_of_mem_pieces)

namespace BarNatan.DiskCob3

open Underlying (eq_of_mem_pieces)

variable {B : Set ℂ}

/-- A smoothing with circles arises from a smaller one by adding a disc. -/
theorem exists_addsDisc_of_not_isCircleFree {T : DiskCob3 B} (hT : ¬ T.IsCircleFree) :
    ∃ S D, AddsDisc S T D ∧ (pieces S.curve).ncard < (pieces T.curve).ncard := by
  have hB := T.finite
  have hB1 : ∀ b ∈ B, ‖b‖ = 1 := fun b hb => mem_sphere_zero_iff_norm.1 (T.subset_sphere hb)
  have := locallyConnectedSpace_curve hB T
  have hfin := finite_pieces T.isCompact
  -- an innermost circle
  obtain ⟨K₀, hK₀⟩ : {K ∈ pieces T.curve | Jordan.IsJordanCurve K ∧ K ⊆ ball 0 1}.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    refine hT ⟨pieces T.curve, hfin, ?_, ?_, ?_⟩
    · exact fun K hK L hL hKL => disjoint_left.2 fun z hz hz' => hKL (eq_of_mem_pieces hK hL hz hz')
    · exact (sUnion_image _ _).symm ▸ Subset.antisymm
        (fun z hz => mem_iUnion₂.2 ⟨z, hz, mem_connectedComponentIn hz⟩)
        (iUnion₂_subset fun z _ => connectedComponentIn_subset _ z)
    · rintro _ ⟨z, hz, rfl⟩
      rcases isJordanCurve_or_isArc hB hB1 hz with h1 | ⟨p, hp, q, hq, -, h1, h2⟩
      · exact absurd h (Nonempty.ne_empty ⟨_, ⟨z, hz, rfl⟩, h1⟩)
      · exact ⟨p, q, h1, hB1 p hp, hB1 q hq, h2⟩
  obtain ⟨K, ⟨hKT, hK, hK1⟩, hmin⟩ := (hfin.sep _).exists_minimalFor Jordan.cell _ ⟨K₀, hK₀⟩
  have hcl := isClosed_sdiff_of_mem_pieces T.isCompact.isClosed hKT
  have hKsub := subset_of_mem_pieces hKT
  have hin : Jordan.inside K ⊆ ball 0 1 := hK.inside_subset_ball (hKsub.trans T.subset_closedBall)
  have hdisj : Disjoint (T.curve \ K) (Jordan.cell K) := by
    refine disjoint_left.2 fun z hz hzK => ?_
    have hL : connectedComponentIn T.curve z ∈ pieces T.curve := ⟨z, hz.1, rfl⟩
    have hzL := mem_connectedComponentIn hz.1
    have hLK : Disjoint (connectedComponentIn T.curve z) K := disjoint_left.2 fun w hw hw' =>
      hz.2 (eq_of_mem_pieces hL hKT hw hw' ▸ hzL)
    rcases isJordanCurve_or_isArc hB hB1 hz.1 with h1 | ⟨p, hp, q, hq, -, h1, -⟩
    · have h2 := hK.cell_subset_inside_of_mem h1.1 hLK hzL hzK
      have h3 := hmin ⟨hL, h1⟩ (h2.trans subset_union_left)
      obtain ⟨w, hw⟩ := hK.nonempty
      exact disjoint_left.1 (Jordan.disjoint_inside K) (h2 (h3 (Or.inr hw))) hw
    · have h2 := Jordan.subset_inside_of_isPreconnected h1.isPreconnected hLK hzL
        (hzK.resolve_right hz.2)
      exact (mem_ball_zero_iff.1 (hin (h2 h1.left_mem))).ne (hB1 p hp)
  have hf : frontier (Jordan.cell K) = K := by
    rw [hK.isCompact_cell.isClosed.frontier_eq, hK.interior_cell, Jordan.cell, union_sdiff_left]
    exact (Jordan.disjoint_inside K).symm.sdiff_eq_left
  let S : DiskCob3 B := ⟨T.curve \ K, by
    refine isSmoothing_of_radial hB T.subset_sphere hcl (sdiff_subset.trans T.subset_closedBall) ?_
      fun z hz hz1 => (T.isFlat z hz.1 hz1).of_inter_eq hK.isCompact.isClosed.isOpen_compl hz.2
        (by ext w; simp)
    obtain ⟨r, hr, h⟩ := exists_radial T
    obtain ⟨r', hr', h'⟩ := exists_lt_subset_ball hK.isCompact.isClosed hK1
    refine ⟨max r r', max_lt hr hr', fun z hz hz' => ?_⟩
    rw [max_lt_iff] at hz
    rw [← h z hz.1 hz', mem_sdiff]
    exact and_iff_left fun hzK => (mem_ball_zero_iff.1 (h' hzK)).not_gt hz.2⟩
  refine ⟨S, Jordan.cell K, ⟨?_, union_subset hin hK1, hdisj, ?_⟩, ncard_lt_ncard ?_ hfin⟩
  · obtain ⟨Ψ, hΨ⟩ := hK.exists_homeomorph_image_eq_sphere
    have h1 := (Jordan.image_cell_eq hK Ψ.continuous.continuousOn Ψ.injective.injOn).2
    have h2 : Jordan.cell (sphere 0 1) = closedBall 0 1 := by
      rw [Jordan.cell, Jordan.inside_sphere one_pos, ball_union_sphere]
    exact ⟨Ψ.symm, by rw [← h2, ← hΨ, ← h1, ← image_comp, Ψ.symm_comp_self, image_id]⟩
  · rw [hf]
    exact (sdiff_union_of_subset hKsub).symm
  · have h1 : pieces T.curve = pieces (T.curve \ K) ∪ {K} := by
      rw [← pieces_of_isConnected ⟨hK.nonempty, hK.isPreconnected⟩,
        ← pieces_union hcl hK.isCompact.isClosed disjoint_sdiff_left,
        sdiff_union_of_subset hKsub]
    change pieces (T.curve \ K) ⊂ _
    rw [h1, union_singleton]
    refine ssubset_insert fun h2 => ?_
    obtain ⟨z, hz⟩ := hK.nonempty
    exact (subset_of_mem_pieces h2 hz).2 hz

/-- **Induction over the circles of a smoothing.** -/
theorem induction_circles {P : DiskCob3 B → Prop}
    (h0 : ∀ S : DiskCob3 B, S.IsCircleFree → P S)
    (h1 : ∀ {S T : DiskCob3 B} {D : Set ℂ}, AddsDisc S T D → P S → P T) (T : DiskCob3 B) : P T := by
  induction hn : (pieces T.curve).ncard using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    by_cases hT : T.IsCircleFree
    · exact h0 T hT
    · obtain ⟨S, D, h, hS⟩ := exists_addsDisc_of_not_isCircleFree hT
      exact h1 h (ih _ (hn ▸ hS) S rfl)

end BarNatan.DiskCob3
