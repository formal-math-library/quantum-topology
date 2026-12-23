/-
Thin models circle by circle.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StoreyRestrict
import Canon.Lemmas.DiscEmbedding.HandleModel.StoreyEmbedding

/-!
# Thin models circle by circle

Compact sets which are apart have disjoint neighbourhoods, so thin models on each of finitely
many circles make thin models on all of them. As a storey restricts to one circle, and its cap
discs meet at most in their rims, a circle of a storey has thin models as soon as each cap disc
has them with what stands on it.

## Main results

* `DiscEmbedding.HasThinModels.iUnion`: apart circles.
* `DiscEmbedding.IsStorey.eq_of_mem_cap_inside`: a point is inside one cap disc at most.
* `DiscEmbedding.IsStorey.hasThinModels_component`: one circle of a storey.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open BingWhitehead (StageKind)

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A point is inside at most one cap disc of a storey. -/
theorem IsStorey.eq_of_mem_cap_inside.{u} {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C n P S) :
    ∀ s t : Σ d : (Σ ι : Type u, PlumbedDiscs J M ι), d.1, s.1 ∈ P → t.1 ∈ P → ∀ y,
      y ∈ (fun x : ℂ => s.1.2.toFun s.2 (x, 0)) '' ball 0 1 →
      y ∈ (fun x : ℂ => t.1.2.toFun t.2 (x, 0)) '' ball 0 1 → s = t := by
  induction h with
  | @caps X ι _ C D _ _ hD =>
    rintro ⟨d, i⟩ ⟨d', j⟩ hd hd' _ ⟨x, hx, rfl⟩ ⟨z, hz, he⟩
    obtain rfl : d = ⟨ι, D⟩ := hd
    obtain rfl : d' = ⟨ι, D⟩ := hd'
    have h0 : ‖(0 : ℂ)‖ < D.radius := by simpa using D.radius_pos
    rcases PlumbedDiscs.eq_cases (ball_subset_closedBall hz) (ball_subset_closedBall hx) h0 h0 he
      with ⟨rfl, -⟩ | ⟨pq, hpq, ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩⟩
    · rfl
    · obtain rfl : j = i := h1.symm.trans ((hD.1 pq hpq).trans h2)
      rfl
    · obtain rfl : j = i := h1.symm.trans ((hD.1 pq hpq).symm.trans h2)
      rfl
  | @stage X ι _ C n A B PA PB T _ _ _ _ hA hB ihA ihB =>
    have key : ∀ s t : Σ d : (Σ ι : Type u, PlumbedDiscs J M ι), d.1, s.1 ∈ PA → t.1 ∈ PB → ∀ y,
        y ∈ (fun x : ℂ => s.1.2.toFun s.2 (x, 0)) '' ball 0 1 →
        y ∉ (fun x : ℂ => t.1.2.toFun t.2 (x, 0)) '' ball 0 1 := fun s t hs ht y hys hyt =>
      (hB.mem_of_mem_cap_inside y (mem_iUnion₂.2 ⟨t.1, ht, mem_iUnion.2 ⟨t.2, hyt⟩⟩)).2
        (Or.inr (hA.mem_of_mem_cap_inside y (mem_iUnion₂.2 ⟨s.1, hs, mem_iUnion.2 ⟨s.2, hys⟩⟩)).1)
    rintro s t (hs | hs) (ht | ht) y hys hyt
    exacts [ihA s t hs ht y hys hyt, (key s t hs ht y hys hyt).elim,
      (key t s ht hs y hyt hys).elim, ihB s t hs ht y hys hyt]

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]

omit [CompleteSpace EM] [IsManifold J ∞ M] in
/-- **Thin models on apart circles make thin models on all.** -/
theorem HasThinModels.iUnion {End : LeafCondition M} {L : List StageKind}
    (hEnd : IsSigmaClosed (HasStageModels End L)) {ι : Type} [Finite ι] {C : ι → ℂ × ℂ → M}
    (hC : ∀ k, IsTube J circlePeriods (C k)) {K : ι → Set M} (hK : ∀ k, IsCompact (K k))
    (hKd : Pairwise (Disjoint on K))
    (hcore : ∀ k, (range fun s : ℝ => C k ((s : ℂ), 0)) ⊆ K k)
    (h : ∀ k, HasThinModels End L (fun _ : Unit => C k) (K k)) :
    HasThinModels End L C (⋃ k, K k) := by
  obtain ⟨O, hO, hOd⟩ := exists_pairwise_disjoint_nhds hK hKd
  choose κ₀ hκ₀ hmod using h
  have hev : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ k, κ ∈ Ioc 0 (κ₀ k) ∧ tubeBox (C k) κ ⊆ O k := by
    refine Filter.eventually_all.2 fun k => Filter.Eventually.and (Ioc_mem_nhdsGT (hκ₀ k)) ?_
    obtain ⟨δ, hδ, hmem⟩ := (hC k).exists_circle_mem (hO k).1 fun s =>
      (hO k).2 (hcore k ⟨s, rfl⟩)
    filter_upwards [Ioo_mem_nhdsGT hδ] with κ hκ
    rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
    exact hmem p.1 p.2 (h1.trans_lt hκ.2) (h2.trans_lt hκ.2)
  obtain ⟨κ₁, hκ₁, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  refine ⟨κ₁, hκ₁, fun κ hκ W hW hKW => ?_⟩
  choose η₀ hη₀ hη using fun k => hmod k κ (hsmall hκ k).1 (W ∩ O k) (hW.inter (hO k).1)
    fun y hy => ⟨hKW (mem_iUnion.2 ⟨k, hy⟩), (hO k).2 hy⟩
  have hev' : ∀ᶠ η in 𝓝[>] (0 : ℝ), (∀ k, η ∈ Ioc 0 (η₀ k)) ∧ 3 * η ≤ κ := by
    refine Filter.Eventually.and (Filter.eventually_all.2 fun k => Ioc_mem_nhdsGT (hη₀ k)) ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < κ / 3 by linarith [hκ.1])] with η hη'
    linarith [hη'.2]
  obtain ⟨η₁, hη₁, hηsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev'
  refine ⟨η₁, hη₁, fun η hη' σ hσ ν hν => ?_⟩
  obtain ⟨hη₀', hηκ⟩ := hηsmall hη'
  have hlow : ∀ k, lowBox (C k) κ σ ⊆ O k := fun k =>
    (lowBox_subset_tubeBox _ _ _).trans (hsmall hκ k).2
  refine hEnd ι (fun _ => Unit) ι (Equiv.sigmaPUnit ι)
    (fun k _ => socketReading (C k) η σ (ν k)) _ _ _
    (fun k => (W ∩ O k) \ lowBox (C k) κ σ) (fun k => K k \ lowBox (C k) κ σ) inferInstance
    (fun _ => inferInstance) (fun k _ z _ => rfl)
    (fun k l hkl => (hOd hkl).mono (sdiff_subset.trans inter_subset_right)
      (sdiff_subset.trans inter_subset_right))
    (fun k y hy => ⟨hy.1.1, fun hm => ?_⟩) (fun k l _ => ?_) ?_ fun k => ?_
  · obtain ⟨l, hl⟩ := mem_iUnion.1 hm
    obtain rfl : k = l := by_contra fun hne => disjoint_left.1 (hOd hne) hy.1.2 (hlow l hl)
    exact hy.2 hl
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hm
    have hl := socketReading_mem_lowBox (C k) hσ hηκ (hν k) hz
    obtain rfl : k = l := by_contra fun hne => disjoint_left.1 (hOd hne) (hlow k hl) hm.1.2
    exact hm.2 hl
  · rintro y ⟨hy, hyl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨k, hk, fun h' => hyl (mem_iUnion.2 ⟨k, h'⟩)⟩
  · have := hη k η (hη₀' k) σ hσ (fun _ => ν k) fun _ => hν k
    simpa only [iUnion_const] using this

/-- **One circle of a storey has thin models**, if each cap disc has with what stands on it. -/
theorem IsStorey.hasThinModels_component {End : LeafCondition M} {L : List StageKind}
    (hEnd : IsSigmaClosed End)
    (hstage : ∀ {X : Set M} {ι : Type} [Finite ι] (T : TubedDiscs J M ι) (C : ι → ℂ × ℂ → M),
      T.StagesAttachedTo X → (∀ k, IsTube J circlePeriods (C k)) → (∀ k, T.HasCollar k (C k)) →
      (∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X) → HasStageMaps T C)
    {X : Set M} {ι : Type} [Finite ι] {C : ι → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C n P S)
    (hC : ∀ k, IsTube J circlePeriods (C k))
    {Z : (Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1) → Set M}
    (hZ : ∀ s, s.1 ∈ P → IsCompact (Z s) ∧
      Z s ∩ (S ∪ X) ⊆ (fun x : ℂ => s.1.2.toFun s.2 (x, 0)) '' ball 0 1)
    (hZd : ∀ s t, s.1 ∈ P → t.1 ∈ P → s ≠ t → Disjoint (Z s) (Z t))
    (hcap : ∀ s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1, s.1 ∈ P →
      ∀ C' : ℂ × ℂ → M, IsTube J circlePeriods C' → s.1.2.HasCollar s.2 C' →
        HasThinModels End L (fun _ : Unit => C') (s.1.2.disc s.2 ∪ Z s))
    {K : ι → Set M} (hS : S = ⋃ k, K k) (hKd : Pairwise (Disjoint on K))
    (hKc : ∀ k, IsCompact (K k))
    (hKX : ∀ k, K k ∩ X = range fun s : ℝ => C k ((s : ℂ), 0)) (k : ι) :
    HasThinModels End (List.replicate n StageKind.bing ++ L) (fun _ : Unit => C k)
      (K k ∪ ⋃ s ∈ {s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1 |
        s.1 ∈ P ∧ s.1.2.disc s.2 ⊆ K k}, Z s) := by
  classical
  obtain ⟨P', hP', hsub, hbody⟩ :=
    h.restrict hS hKd hKc hKX (fun _ : Unit => k) (injective_of_subsingleton _)
  simp only [iUnion_const] at hP' hbody
  choose par hparP inc hinc hpar using hsub
  obtain ⟨_, -, -, -, -, hfin, -, -, hsupp, -⟩ :=
    IsStorey.exists_components_hung.{0, _, _, _, 0} hP'
  -- the disc of the storey which a disc of the part is
  let up : ∀ s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1, s.1 ∈ P' →
      Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1 :=
    fun s hs => ⟨par s.1 hs, inc s.1 hs s.2⟩
  have hfun : ∀ (s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1) (hs : s.1 ∈ P'),
      s.1.2.toFun s.2 = (up s hs).1.2.toFun (up s hs).2 := fun s hs => by
    show s.1.2.toFun s.2 = _
    rw [hpar s.1 hs]
    rfl
  have hdisc : ∀ (s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1) (hs : s.1 ∈ P'),
      s.1.2.disc s.2 = (up s hs).1.2.disc (up s hs).2 := fun s hs => by
    show (fun x : ℂ => s.1.2.toFun s.2 (x, 0)) '' closedBall 0 1 = _
    rw [hfun s hs]
    rfl
  have hup : ∀ (s t : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1) hs ht,
      up s hs = up t ht → s = t := fun s t hs ht he => by
    refine hP'.eq_of_mem_cap_inside s t hs ht _ ⟨0, mem_ball_self one_pos, rfl⟩
      ⟨0, mem_ball_self one_pos, ?_⟩
    show t.1.2.toFun t.2 (0, 0) = s.1.2.toFun s.2 (0, 0)
    rw [hfun s hs, hfun t ht, he]
  have hK : ∀ (s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1),
      s.1 ∈ P' → s.1.2.disc s.2 ⊆ K k := fun s hs =>
    (subset_iUnion s.1.2.disc s.2).trans (hsupp s.1 hs).2
  have hKS : K k ⊆ S := hS ▸ subset_iUnion K k
  let Z' : (Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1) → Set M :=
    fun s => if hs : s.1 ∈ P' then Z (up s hs) else ∅
  have hZ' : ∀ (s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1) (hs : s.1 ∈ P'),
      Z' s = Z (up s hs) := fun s hs => dif_pos hs
  have hZp : ∀ (s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1),
      s.1 ∈ P' → IsCompact (Z' s) ∧
      Z' s ∩ (K k ∪ X) ⊆ (fun x : ℂ => s.1.2.toFun s.2 (x, 0)) '' ball 0 1 := fun s hs => by
    obtain ⟨h1, h2⟩ := hZ (up s hs) (hparP s.1 hs)
    rw [hZ' s hs, hfun s hs]
    exact ⟨h1, (inter_subset_inter_right _ (union_subset_union_left X hKS)).trans h2⟩
  have hZpd : ∀ (s t : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1),
      s.1 ∈ P' → t.1 ∈ P' → s ≠ t → Disjoint (Z' s) (Z' t) :=
    fun s t hs ht hne => by
      rw [hZ' s hs, hZ' t ht]
      exact hZd _ _ (hparP s.1 hs) (hparP t.1 ht) fun he => hne (hup s t hs ht he)
  have hunion : (⋃ s ∈ {s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1 | s.1 ∈ P'}, Z' s) =
      ⋃ s ∈ {s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1 |
        s.1 ∈ P ∧ s.1.2.disc s.2 ⊆ K k}, Z s := by
    refine Subset.antisymm (iUnion₂_subset fun s hs => ?_) (iUnion₂_subset fun s hs => ?_)
    · rw [hZ' s hs]
      exact subset_biUnion_of_mem (u := Z)
        (⟨hparP s.1 hs, (hdisc s hs).symm.trans_subset (hK s hs)⟩ : _ ∧ _)
    · set y := s.1.2.toFun s.2 (0, 0)
      have hys : y ∈ (fun x : ℂ => s.1.2.toFun s.2 (x, 0)) '' ball 0 1 :=
        ⟨0, mem_ball_self one_pos, rfl⟩
      have hy : y ∈ K k := hs.2 ⟨0, mem_closedBall_self zero_le_one, rfl⟩
      have hin : y ∈ ⋃ d ∈ P', ⋃ i, (fun x : ℂ => d.2.toFun i (x, 0)) '' ball 0 1 :=
        by_contra fun hno => ((hbody.subset ⟨hy, hno⟩).1).2
          (mem_iUnion₂.2 ⟨s.1, hs.1, mem_iUnion.2 ⟨s.2, hys⟩⟩)
      obtain ⟨d, hd, hyd⟩ := mem_iUnion₂.1 hin
      obtain ⟨i, hi⟩ := mem_iUnion.1 hyd
      have he : up ⟨d, i⟩ hd = s := h.eq_of_mem_cap_inside _ _ (hparP d hd) hs.1 y
        (by rwa [hfun ⟨d, i⟩ hd] at hi) hys
      refine fun z hz => mem_iUnion₂.2 ⟨⟨d, i⟩, hd, ?_⟩
      rw [hZ' ⟨d, i⟩ hd, he]
      exact hz
  rw [← hunion]
  refine hP'.hasThinModels hEnd hstage Z' (fun _ => hC k) hZp hZpd fun {X' κ' C'} D hD hX' hC'
    hcol hbal => ?_
  have : Finite κ' := (hfin _ hD).1
  have hDd : Pairwise (Disjoint on D.disc) := fun i j hij => disjoint_left.2 fun y hy hy' => by
    obtain ⟨x, hx, hxy⟩ := hy
    obtain ⟨z, hz, hzy⟩ := hy'
    have h0 : ‖(0 : ℂ)‖ < D.radius := by simpa using D.radius_pos
    rcases PlumbedDiscs.eq_cases hx hz h0 h0 (hxy.trans hzy.symm) with
      ⟨e, -⟩ | ⟨pq, hpq, ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩⟩
    exacts [hij e, hij (h1.symm.trans ((hbal.1 pq hpq).trans h2)),
      hij (h1.symm.trans ((hbal.1 pq hpq).symm.trans h2))]
  have hsub' : ∀ i j, i ≠ j → Disjoint (D.disc i) (Z' ⟨⟨κ', D⟩, j⟩) := fun i j hij =>
    disjoint_left.2 fun y hy hy' => disjoint_left.1 (hDd hij) hy (image_mono ball_subset_closedBall
      ((hZp ⟨⟨κ', D⟩, j⟩ hD).2 ⟨hy', Or.inl (hK ⟨⟨κ', D⟩, i⟩ hD hy)⟩))
  rw [show D.support ∪ ⋃ i, Z' ⟨⟨κ', D⟩, i⟩ = ⋃ i, D.disc i ∪ Z' ⟨⟨κ', D⟩, i⟩ from
    (iUnion_union_distrib _ _).symm]
  refine HasThinModels.iUnion (isSigmaClosed_hasStageModels hEnd L) hC'
    (fun i => ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn fun x hx =>
      (D.contMDiffAt_disc i ((mem_closedBall_zero_iff.1 hx).trans_lt one_lt_two)).1
        |>.continuousAt.continuousWithinAt).union (hZp ⟨⟨κ', D⟩, i⟩ hD).1)
    (fun i j hij => disjoint_union_left.2
      ⟨disjoint_union_right.2 ⟨hDd hij, hsub' i j hij⟩,
        disjoint_union_right.2 ⟨(hsub' j i hij.symm).symm,
          hZpd _ _ hD hD fun e => hij (eq_of_heq (Sigma.mk.inj_iff.1 e).2)⟩⟩)
    (fun i => ((hcol i).rim_eq.symm.subset.trans
      (image_mono sphere_subset_closedBall)).trans subset_union_left) fun i => ?_
  rw [hZ' ⟨⟨κ', D⟩, i⟩ hD, hdisc ⟨⟨κ', D⟩, i⟩ hD]
  refine hcap _ (hparP _ hD) (C' i) (hC' i) ?_
  have := hcol i
  rw [show D = (par _ hD).2.comap (inc _ hD) (hinc _ hD) from hpar _ hD] at this
  exact this

end DiscEmbedding
