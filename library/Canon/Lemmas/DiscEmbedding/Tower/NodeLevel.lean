/-
A level of the chain of rounds.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StoreyCollar
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Next
import Canon.Lemmas.DiscEmbedding.HandleModel.ThinFamilies
import Canon.Lemmas.DiscEmbedding.Tower.Hung

/-!
# A level of the chain of rounds

What stands on a cap of a round is its filled corners with the parts standing on their circles.
So thin models on the circles of the corners and thin models of the caps with their filled
corners give thin models on the circles of the round, longer by the storey and the caps.

## Main results

* `DiscEmbedding.Round.exists_thinModels`: thin models on the circles of a round.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open BingWhitehead (StageKind)

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]

/-- **A level of the chain**: thin models on the circles of the corners of a round give thin
models on its circles, longer by the storey and the caps. -/
theorem Round.exists_thinModels {End : LeafCondition M} {L : List StageKind}
    (hEnd : IsSigmaClosed End)
    (hstage : ∀ {X : Set M} {ι : Type} [Finite ι] (T : TubedDiscs J M ι) (C : ι → ℂ × ℂ → M),
      T.StagesAttachedTo X → (∀ k, IsTube J circlePeriods (C k)) → (∀ k, T.HasCollar k (C k)) →
      (∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X) → HasStageMaps T C)
    (hkink : ∀ {ι : Type} {D : PlumbedDiscs J M ι} (P : D.CornerPlan), D.IsBalancedSelf →
      ∀ (i : ι) (C : ℂ × ℂ → M), IsTube J circlePeriods C → D.HasCollar i C → ∀ w > (0 : ℝ),
      (∀ pq ∈ D.pairs, IsTube J circlePeriods (P.circle w pq)) →
      HasChildModels StageKind.whitehead (fun _ _ => True) (fun _ : Unit => C)
        (fun k : {pq // pq ∈ D.pairs ∧ pq.1.1 = i} => P.circle w k.1)
        (D.disc i ∪ ⋃ k : {pq // pq ∈ D.pairs ∧ pq.1.1 = i}, P.fin k.1))
    {X : Set M} {κ : Type} [Finite κ] {C : κ → ℂ × ℂ → M} {n m : ℕ} (R : Round J X C n m)
    (hC : ∀ k, IsTube J circlePeriods (C k)) {K' : R.index → Set M}
    (hK : ∀ k, IsCompact (K' k)) (hKd : Pairwise (Disjoint on K'))
    (hKX : ∀ k, K' k ∩ R.top = range fun s : ℝ => R.circle k ((s : ℂ), 0))
    (hKcol : ∀ k, ∃ δ > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ → R.circle k (z, w) ∈ K' k →
      z.im = 0 ∧ w.im = 0 ∧ 0 ≤ w.re)
    (h : ∀ k, HasThinModels End L (fun _ : Unit => R.circle k) (K' k)) :
    ∃ K : κ → Set M, (∀ k, IsCompact (K k)) ∧ Pairwise (Disjoint on K) ∧
      (∀ k, K k ∩ X = range fun s : ℝ => C k ((s : ℂ), 0)) ∧
      (∀ k, ∃ δ > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ → C k (z, w) ∈ K k →
        z.im = 0 ∧ w.im = 0 ∧ 0 ≤ w.re) ∧
      (⋃ k, K k) = R.body ∪ (⋃ d, (R.plan d).fins) ∪ ⋃ k, K' k ∧
      ∀ k, HasThinModels End (List.replicate n StageKind.bing ++ StageKind.whitehead :: L)
        (fun _ : Unit => C k) (K k) := by
  classical
  have := R.finite_index
  obtain ⟨K₀, hS, hd, hc, hKX₀, hdiscs, -, -, hbal, -⟩ :=
    IsStorey.exists_components_hung.{0, _, _, _, 0} R.storey
  -- the corner of a circle with what stands on it, and the disc it hangs on
  let G : R.index → Set M := fun k => (R.plan (R.slot k).1).rowLoop (R.slot k).2.1
  let Q : R.index → Set M := fun k => R.cornerFin k ∪ K' k
  let o : R.index → Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1 := fun k =>
    ⟨(R.slot k).1.1, (R.slot k).2.1.1.1⟩
  have hlineQ : ∀ k, (range fun s : ℝ => R.circle k ((s : ℂ), 0)) ⊆ R.cornerFin k ∪ G k :=
    fun k => by
      rw [R.circle_axis]
      exact (R.plan (R.slot k).1).range_loop_subset (R.slot k).2.2
  have hQS : ∀ k, Q k ∩ (R.body ∪ X) ⊆ G k := fun k => by
    rintro y ⟨hy | hy, hy'⟩
    · exact R.cornerFin_inter k ⟨hy, hy'⟩
    · have hyl := (hKX k).subset ⟨hy, hy'.elim (fun h => Or.inl (Or.inr h))
        fun h => Or.inl (Or.inl h)⟩
      exact (hlineQ k hyl).elim (fun h => R.cornerFin_inter k ⟨h, hy'⟩) id
  have hfinK : ∀ k k', R.cornerFin k ∩ K' k' ⊆ range fun s : ℝ => R.circle k' ((s : ℂ), 0) :=
    fun k k' y hy => (hKX k').subset ⟨hy.2, Or.inr (by
      rw [R.iUnion_cornerFin]
      exact mem_iUnion.2 ⟨k, hy.1⟩)⟩
  have hQd : Pairwise (Disjoint on Q) := fun k k' hkk => disjoint_left.2 fun y hy hy' => by
    rcases hy with hy | hy <;> rcases hy' with hy' | hy'
    · exact disjoint_left.1 (R.disjoint_cornerFin hkk) hy (Or.inl hy')
    · exact disjoint_left.1 (R.disjoint_cornerFin hkk) hy (Or.inr (hfinK k k' ⟨hy, hy'⟩))
    · exact disjoint_left.1 (R.disjoint_cornerFin hkk.symm) hy' (Or.inr (hfinK k' k ⟨hy', hy⟩))
    · exact disjoint_left.1 (hKd hkk) hy hy'
  have hQc : ∀ k, IsCompact (Q k) := fun k =>
    ((R.plan _).isCompact_fin (R.slot k).2.2).union (hK k)
  have hGopen : ∀ k, G k ⊆ (fun x : ℂ => (o k).1.2.toFun (o k).2 (x, 0)) '' ball 0 1 :=
    fun k => by
      rintro _ ⟨r, hr, rfl⟩
      exact mem_image_of_mem _
        (mem_ball_zero_iff.2 ((R.plan _).norm_lt _ (R.slot k).2.2 r hr))
  let Z : (Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1) → Set M := fun s =>
    ⋃ k : {k // o k = s}, Q k
  have hZ : ∀ s, s.1 ∈ R.caps → IsCompact (Z s) ∧
      Z s ∩ (R.body ∪ X) ⊆ (fun x : ℂ => s.1.2.toFun s.2 (x, 0)) '' ball 0 1 := fun s _ => by
    refine ⟨isCompact_iUnion fun k => hQc k, ?_⟩
    rintro y ⟨hy, hy'⟩
    obtain ⟨⟨k, rfl⟩, hyk⟩ := mem_iUnion.1 hy
    exact hGopen k (hQS k ⟨hyk, hy'⟩)
  have hZd : ∀ s t, s.1 ∈ R.caps → t.1 ∈ R.caps → s ≠ t → Disjoint (Z s) (Z t) :=
    fun s t _ _ hst => disjoint_iUnion_left.2 fun k => disjoint_iUnion_right.2 fun k' =>
      hQd fun e => hst (by rw [← k.2, ← k'.2, e])
  have hcapX : ∀ s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1, s.1 ∈ R.caps → ∀ y ∈ Z s,
      y ∉ X := fun s hs y hy hyX => by
    obtain ⟨x, hx, rfl⟩ := (hZ s hs).2 ⟨hy, Or.inr hyX⟩
    exact R.storey.toFun_cap_notMem _ hs _ x hx hyX
  have hcap : ∀ s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1, s.1 ∈ R.caps →
      ∀ C' : ℂ × ℂ → M, IsTube J circlePeriods C' → s.1.2.HasCollar s.2 C' →
        HasThinModels End (StageKind.whitehead :: L) (fun _ : Unit => C')
          (s.1.2.disc s.2 ∪ Z s) := by
    rintro ⟨d, i⟩ hs C' hC' hcol
    let e : {pq // pq ∈ d.2.pairs ∧ pq.1.1 = i} → R.index := fun pq =>
      R.slot.symm ⟨⟨d, hs⟩, ⟨pq.1, pq.2.1⟩⟩
    have he : ∀ pq, R.slot (e pq) = ⟨⟨d, hs⟩, ⟨pq.1, pq.2.1⟩⟩ := fun pq =>
      R.slot.apply_symm_apply _
    have hcirc : ∀ pq, R.circle (e pq) = (R.plan ⟨d, hs⟩).circle R.width pq.1 := fun pq => by
      rw [Round.circle, he]
    have hfin : ∀ pq, R.cornerFin (e pq) = (R.plan ⟨d, hs⟩).fin pq.1 := fun pq => by
      rw [Round.cornerFin, he]
    have hset : (d.2.disc i ∪ ⋃ pq, (R.plan ⟨d, hs⟩).fin pq.1 ∪ K' (e pq)) =
        d.2.disc i ∪ Z ⟨d, i⟩ := by
      refine congrArg (d.2.disc i ∪ ·) (Subset.antisymm
        (iUnion_subset fun pq => ?_) (iUnion_subset fun k => ?_))
      · rw [← hfin pq]
        refine subset_iUnion_of_subset ⟨e pq, ?_⟩ subset_rfl
        simp only [o]
        rw [he]
        exact Sigma.ext rfl (heq_of_eq pq.2.2)
      · suffices ∀ (a : Σ d : {d // d ∈ R.caps}, {pq // pq ∈ d.1.2.pairs}),
            (⟨a.1.1, a.2.1.1.1⟩ : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1) = ⟨d, i⟩ →
              Q (R.slot.symm a) ⊆ ⋃ pq, (R.plan ⟨d, hs⟩).fin pq.1 ∪ K' (e pq) by
          have := this _ k.2
          rwa [R.slot.symm_apply_apply] at this
        rintro ⟨⟨d', hd'⟩, ⟨pq, hpq⟩⟩ hk
        simp only [Sigma.mk.inj_iff] at hk
        obtain ⟨rfl, hi⟩ := hk
        refine subset_iUnion_of_subset ⟨pq, hpq, eq_of_heq hi⟩ ?_
        rw [← hfin]
    rw [← hset]
    have htube : ∀ pq ∈ d.2.pairs,
        IsTube J circlePeriods ((R.plan ⟨d, hs⟩).circle R.width pq) := fun pq hpq => by
      have := R.isTube_circle (R.slot.symm ⟨⟨d, hs⟩, ⟨pq, hpq⟩⟩)
      rwa [R.slot.apply_symm_apply] at this
    have hinj : Pairwise (Disjoint on fun pq => K' (e pq)) := fun a b hab => hKd fun h' => hab <| by
      have h2 := eq_of_heq (Sigma.mk.inj_iff.1
        ((he a).symm.trans ((congrArg R.slot h').trans (he b)))).2
      exact Subtype.ext (Subtype.mk.inj h2)
    refine (R.plan ⟨d, hs⟩).hasThinModels_cap_of_children hEnd i hC' hcol htube
      (hkink _ (hbal d hs).1 i C' hC' hcol _ R.width_pos htube) (fun pq => hK (e pq)) hinj
      (fun pq => ?_) (fun pq => by simpa only [hcirc] using hKcol (e pq))
      fun pq => by simpa only [hcirc] using h (e pq)
    rw [← hcirc]
    refine Subset.antisymm (fun y hy => (hKX (e pq)).subset ⟨hy.1, hy.2.elim (fun hd' => ?_)
      fun hf => Or.inr (mem_iUnion.2 ⟨_, hf⟩)⟩) fun y hy => ⟨((hKX (e pq)).superset hy).1, ?_⟩
    · exact Or.inl (Or.inr ((subset_iUnion d.2.disc i).trans (hbal d hs).2 hd'))
    · have hmem := hlineQ (e pq) hy
      simp only [G] at hmem
      rw [hfin, he] at hmem
      exact hmem.symm.imp (fun hg => pq.2.2 ▸ (R.plan ⟨d, hs⟩).rowLoop_subset_disc pq.2.1 hg)
        fun hf => mem_iUnion₂.2 ⟨_, pq.2.1, hf⟩
  -- the parts of the lower storey with what stands on their caps
  let K : κ → Set M := fun k => K₀ k ∪
    ⋃ s ∈ {s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1 |
      s.1 ∈ R.caps ∧ s.1.2.disc s.2 ⊆ K₀ k}, Z s
  have hKS : ∀ k, K₀ k ⊆ R.body := fun k => hS ▸ subset_iUnion K₀ k
  have hQall : ∀ s, Z s ⊆ ⋃ k, Q k := fun s => iUnion_subset fun k => subset_iUnion Q k.1
  have hKc : ∀ k, IsCompact (K k) := fun k => by
    refine ((hc k).union (isCompact_iUnion hQc)).of_isClosed_subset ?_
      (union_subset_union_right _ (iUnion₂_subset fun s _ => hQall s))
    refine (hc k).isClosed.union ?_
    have : (⋃ s ∈ {s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1 |
        s.1 ∈ R.caps ∧ s.1.2.disc s.2 ⊆ K₀ k}, Z s) =
          ⋃ j : {j // (o j).1.2.disc (o j).2 ⊆ K₀ k}, Q j := by
      refine Subset.antisymm (iUnion₂_subset fun s hs => iUnion_subset fun j => ?_)
        (iUnion_subset fun j => subset_iUnion₂_of_subset (o j) ⟨(R.slot j).1.2, j.2⟩
          (subset_iUnion_of_subset ⟨j.1, rfl⟩ subset_rfl))
      obtain ⟨j, rfl⟩ := j
      exact subset_iUnion_of_subset ⟨j, hs.2⟩ subset_rfl
    rw [this]
    exact isClosed_iUnion_of_finite fun j => (hQc j).isClosed
  refine ⟨K, hKc, fun k l hkl => ?_, fun k => ?_, fun k => ?_, ?_, fun k => ?_⟩
  · have hin : ∀ k l, k ≠ l → ∀ s ∈ {s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1 |
        s.1 ∈ R.caps ∧ s.1.2.disc s.2 ⊆ K₀ k}, Disjoint (Z s) (K₀ l) :=
      fun k l hkl s hs => disjoint_left.2 fun y hy hy' => by
        obtain ⟨x, hx, rfl⟩ := (hZ s hs.1).2 ⟨hy, Or.inl (hKS l hy')⟩
        exact disjoint_left.1 (hd hkl) (hs.2 ⟨x, ball_subset_closedBall hx, rfl⟩) hy'
    refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨hd hkl,
      disjoint_iUnion₂_right.2 fun s hs => (hin l k hkl.symm s hs).symm⟩,
      disjoint_union_right.2 ⟨disjoint_iUnion₂_left.2 fun s hs => hin k l hkl s hs,
        disjoint_iUnion₂_left.2 fun s hs => disjoint_iUnion₂_right.2 fun t ht =>
          hZd s t hs.1 ht.1 ?_⟩⟩
    rintro rfl
    exact disjoint_left.1 (hd hkl) (hs.2 ⟨0, mem_closedBall_self zero_le_one, rfl⟩)
      (ht.2 ⟨0, mem_closedBall_self zero_le_one, rfl⟩)
  · rw [union_inter_distrib_right, hKX₀ k, union_eq_left]
    rintro y ⟨hy, hyX⟩
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
    exact absurd hyX (hcapX s hs.1 y hys)
  · obtain ⟨δ, hδ, hcol⟩ := R.storey.exists_collar hC k
    obtain ⟨δ', hδ', hout⟩ := (hC k).exists_circle_mem
      (isClosed_iUnion_of_finite fun j => (hQc j).isClosed).isOpen_compl fun s hs => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hs
        exact hcapX (o j) (R.slot j).1.2 _ (mem_iUnion.2 ⟨⟨j, rfl⟩, hj⟩)
          ((hKX₀ k).superset ⟨s, rfl⟩).2
    refine ⟨min δ δ', lt_min hδ hδ', fun z w hz hw hm => hm.elim (fun hm => hcol z w
      (hz.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _)) (hKS k hm)) fun hm => ?_⟩
    obtain ⟨s, -, hms⟩ := mem_iUnion₂.1 hm
    exact absurd (hQall s hms) (hout z w (hz.trans_le (min_le_right _ _))
      (hw.trans_le (min_le_right _ _)))
  · rw [R.iUnion_cornerFin, union_assoc, ← iUnion_union_distrib, hS]
    refine Subset.antisymm (iUnion_subset fun k => union_subset_union (subset_iUnion K₀ k)
      (iUnion₂_subset fun s _ => hQall s)) (union_subset (iUnion_mono fun k => subset_union_left)
        (iUnion_subset fun j => ?_))
    obtain ⟨l, hl⟩ := (hdiscs _ (R.slot j).1.2).2 (o j).2
    refine subset_iUnion_of_subset l (subset_union_of_subset_right ?_ _)
    refine subset_iUnion₂_of_subset (o j) ?_ (subset_iUnion_of_subset ⟨j, rfl⟩ subset_rfl)
    exact ⟨(R.slot j).1.2, hl⟩
  · exact R.storey.hasThinModels_component hEnd hstage hC hZ hZd hcap hS hd hc hKX₀ k

end DiscEmbedding
