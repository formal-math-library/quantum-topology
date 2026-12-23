/-
A cap below trees of models on the circles of its corners.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Fins
import Canon.Lemmas.DiscEmbedding.Grope.StoreyLoops.Induction
import Canon.Lemmas.DiscEmbedding.HandleModel.ChildModels
import Canon.Lemmas.DiscEmbedding.HandleModel.ThinFamilies

/-!
# A cap under what stands on its corners

The circles of the corners of a cap miss its boundary circle. So if the cap with its filled
corners has thin models of a stage with children read on these circles, thin trees on them of
what meets the cap and the corners only in them give thin trees one longer on the cap.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.toFun_ne_loop_line`: the boundary is off the circles.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.hasThinModels_cap_of_children`: the longer trees.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open BingWhitehead (StageKind)

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace PlumbedDiscs.CornerPlan

variable {ι : Type} {D : PlumbedDiscs J M ι} (P : D.CornerPlan)

/-- The boundary circles of the discs miss the circles of the corners. -/
theorem toFun_ne_loop_line {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ D.pairs) {i : ι} {x : ℂ}
    (hx : ‖x‖ = 1) (t : ℝ) : D.toFun i (x, 0) ≠ P.loop pq ((t : ℂ), 0) := by
  intro he
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  have h0 : ‖(0 : ℂ)‖ < D.radius := by simpa using D.radius_pos
  have hin : ∀ {q a : ℂ}, ‖q‖ + D.radius < 1 → ‖a‖ < D.radius → ‖q + a‖ < 1 :=
    fun {q a} hq ha => by linarith [norm_add_le q a]
  rcases row_or_box t with ⟨n, hn⟩ | ⟨n, hn⟩
  · rw [P.loop_line_row h (n := n) ⟨by linarith [hn.1], by linarith [hn.2]⟩] at he
    obtain ⟨-, rfl⟩ := P.row_eq_cases h (P.stripPos_mem hn) hx.le he.symm
    have hσ := P.stripPos_mem hn
    linarith [P.norm_lt pq h (stripPos P.scale P.len (t - n))
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩]
  · rw [P.loop_line_box h (n := n) ⟨hn.1, by linarith [hn.2]⟩, Prod.mk_add_mk, zero_add] at he
    obtain ⟨ha, hb⟩ :=
      P.norm_box_lt (τ := 4 * (t - n) - 2) ⟨by linarith [hn.1], by linarith [hn.2]⟩
    have hlt := hin (D.norm_pairs pq h).1 (ha.trans_le htr)
    rcases eq_cases (mem_closedBall_zero_iff.2 hlt.le) (mem_closedBall_zero_iff.2 hx.le)
        (hb.trans_le htr) h0 he.symm with
      ⟨-, e, -⟩ | ⟨pq', h', ⟨-, -, -, e⟩ | ⟨-, -, e, -⟩⟩
    · rw [← e] at hx
      linarith
    · rw [e] at hx
      linarith [hin (D.norm_pairs pq' h').2
        (((norm_sheetFlip _ _).trans_lt (hb.trans_le htr)) : ‖sheetFlip (D.sign pq') _‖ < _)]
    · rw [e] at hx
      linarith [hin (D.norm_pairs pq' h').1
        (((norm_sheetFlip _ _).trans_lt (hb.trans_le htr)) : ‖sheetFlip (D.sign pq') _‖ < _)]

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]

/-- **A cap below trees on its corners**: thin models of the cap with children on the circles of
the corners and thin trees there give thin trees one longer. -/
theorem hasThinModels_cap_of_children {End : LeafCondition M} {L : List StageKind}
    (hEnd : IsSigmaClosed End) (i : ι) {C : ℂ × ℂ → M} (hC : IsTube J circlePeriods C)
    (hcol : D.HasCollar i C) {w : ℝ}
    (htube : ∀ pq ∈ D.pairs, IsTube J circlePeriods (P.circle w pq))
    (hcap : HasChildModels StageKind.whitehead (fun _ _ => True) (fun _ : Unit => C)
      (fun k : {pq // pq ∈ D.pairs ∧ pq.1.1 = i} => P.circle w k.1)
      (D.disc i ∪ ⋃ k : {pq // pq ∈ D.pairs ∧ pq.1.1 = i}, P.fin k.1))
    {K : {pq // pq ∈ D.pairs ∧ pq.1.1 = i} → Set M} (hK : ∀ k, IsCompact (K k))
    (hKd : Pairwise (Disjoint on K))
    (hKX : ∀ k, K k ∩ (D.disc i ∪ P.fins) = range fun s : ℝ => P.circle w k.1 ((s : ℂ), 0))
    (hKcol : ∀ k, ∃ δ > (0 : ℝ), ∀ z v : ℂ, |z.im| < δ → ‖v‖ < δ →
      P.circle w k.1 (z, v) ∈ K k → z.im = 0 ∧ v.im = 0 ∧ 0 ≤ v.re)
    (h : ∀ k, HasThinModels End L (fun _ : Unit => P.circle w k.1) (K k)) :
    HasThinModels End (StageKind.whitehead :: L) (fun _ : Unit => C)
      (D.disc i ∪ ⋃ k, P.fin k.1 ∪ K k) := by
  have : Finite {pq // pq ∈ D.pairs ∧ pq.1.1 = i} :=
    (D.pairs.finite_toSet.subset fun _ hp => hp.1).to_subtype
  rw [show D.disc i ∪ (⋃ k, P.fin k.1 ∪ K k) =
      (D.disc i ∪ ⋃ k : {pq // pq ∈ D.pairs ∧ pq.1.1 = i}, P.fin k.1) ∪ ⋃ k, K k by
    rw [iUnion_union_distrib, union_assoc]]
  have hdisc : IsCompact (D.disc i) :=
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn fun x hx =>
      (D.contMDiffAt_disc i ((mem_closedBall_zero_iff.1 hx).trans_lt one_lt_two)).1
        |>.continuousAt.continuousWithinAt
  refine hcap.hasThinModels_cons hEnd (fun _ => hC) (fun k => htube k.1 k.2.1)
    (hdisc.union (isCompact_iUnion fun k => P.isCompact_fin k.2.1)) (isCompact_iUnion hK)
    (fun _ t ht => ?_) ?_ (fun k => ?_)
    (HasThinModels.iUnion (isSigmaClosed_hasStageModels hEnd L) (fun k => htube k.1 k.2.1) hK hKd
      (fun k => (hKX k).superset.trans inter_subset_left) h)
  · obtain ⟨k, hk⟩ := mem_iUnion.1 ht
    obtain ⟨x, hx, he⟩ := hcol.rim_eq.superset (mem_range_self t)
    obtain ⟨s, hs⟩ :=
      (hKX k).subset ⟨hk, Or.inl ⟨x, sphere_subset_closedBall hx, he⟩⟩
    exact P.toFun_ne_loop_line k.2.1 (mem_sphere_zero_iff_norm.1 hx) s
      (he.trans (hs.symm.trans (P.circle_line w s)))
  · rintro y ⟨hy, hy'⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    refine mem_iUnion.2 ⟨k, (hKX k).subset ⟨hk, hy'.imp_right fun hf => ?_⟩⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 hf
    exact mem_iUnion₂.2 ⟨l.1, l.2.1, hl⟩
  · obtain ⟨δ, hδ, hd⟩ := hKcol k
    -- near a circle the others are away
    obtain ⟨δ', hδ', hd'⟩ := exists_disjoint_tubeBox_of_isClosed (htube k.1 k.2.1)
      (isClosed_iUnion_of_finite fun l : {l // l ≠ k} => (hK l.1).isClosed) fun t ht => by
        obtain ⟨l, hl⟩ := mem_iUnion.1 ht
        exact disjoint_left.1 (hKd l.2) hl ((hKX k).superset ⟨t, rfl⟩).1
    refine ⟨min δ δ', lt_min hδ hδ', fun z v hz hv hm => ?_⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 hm
    obtain rfl : l = k := by_contra fun hne => disjoint_left.1 hd'
      ⟨(z, v), ⟨hz.le.trans (min_le_right _ _), hv.le.trans (min_le_right _ _)⟩, rfl⟩
      (mem_iUnion.2 ⟨⟨l, hne⟩, hl⟩)
    exact hd z v (hz.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _)) hl

end PlumbedDiscs.CornerPlan

end DiscEmbedding
