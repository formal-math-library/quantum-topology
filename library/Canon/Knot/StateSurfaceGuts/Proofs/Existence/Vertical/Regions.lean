/-
The regions of a submanifold in the balls of a disc system, cut by the walls of its frontier.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Normal
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.BallChambers
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Cutting
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.CutSphere
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Walls
import Canon.Lemmas.Topology.FiniteUnionComponents

/-!
# The regions in the balls

Let a closed set, equal to the closure of its interior, be a product in the slabs of height two
and let its frontier fall into walls in the balls.  Each ball is cut by these walls into chambers;
a wall has the set on one side only, so the chambers inside the set are disjoint and are its
regions.  These are balls, finitely many, with the frontier and the sphere of the cut on their
spheres.

## Main results

* `SkeinStructure.Guts.DiscSystem.mem_closure_interior_inter_cut`
* `SkeinStructure.Guts.Walls.exists_regions`
* `SkeinStructure.Guts.Walls.finite_regions`
-/

open Set Topology Metric BallCut
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
  {C R : Set X}

omit [T2Space X] in
/-- A ball lies in the closure of itself less a part of its sphere. -/
theorem subset_closure_ball_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A T S : Set X} (h : IsBallPair E A T) (hS : A ∩ S ⊆ T) : A ⊆ closure (A \ S) := by
  obtain ⟨a, ha⟩ := h
  intro x hx
  have hd : a ⟨x, hx⟩ ∈ closure {v : closedBall (0 : E) 1 | ‖(v : E)‖ < 1} := by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage,
      show Subtype.val '' {v : closedBall (0 : E) 1 | ‖(v : E)‖ < 1} = ball (0 : E) 1 from ?_,
      closure_ball _ one_ne_zero]
    · exact (a ⟨x, hx⟩).2
    · ext v
      exact ⟨fun ⟨w, hw, e⟩ => e ▸ mem_ball_zero_iff.2 hw,
        fun hv => ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, rfl⟩⟩
  have := image_closure_subset_closure_image
    (continuous_subtype_val.comp a.symm.continuous) ⟨_, hd, rfl⟩
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply] at this
  refine closure_mono ?_ this
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨(a.symm v).2, fun hvS => ?_⟩
  have := (ha (a.symm v)).1 (hS ⟨(a.symm v).2, hvS⟩)
  rw [a.apply_symm_apply] at this
  exact (ne_of_lt hv) this

namespace DiscSystem

/-- A set equal to the closure of its interior and a product in the slabs of height two is such a
closure within the balls. -/
theorem mem_closure_interior_inter_cut (hcl : closure (interior C) = C)
    (hprod : ∀ i z (t : ℝ), |t| ≤ 2 → (D.slab i (z, t) ∈ C ↔ D.slab i (z, 0) ∈ C))
    {y : X} (hy : y ∈ C ∩ D.cut) : y ∈ closure (interior C ∩ D.cut) := by
  have hyI : y ∈ closure (interior C) := hcl.symm ▸ hy.1
  by_cases hs : ∀ i b z, D.side i b z ≠ y
  · have := isOpen_interior.inter_closure (t := interior C)
      (show y ∈ interior D.cut ∩ closure (interior C) from ⟨mem_interior_cut hy.2 hs, hyI⟩)
    exact closure_mono (show interior D.cut ∩ interior C ⊆ interior C ∩ D.cut from
      fun x hx => ⟨hx.2, interior_subset hx.1⟩) this
  push Not at hs
  obtain ⟨i, b, z, rfl⟩ := hs
  have hopen := D.isOpenEmbedding_slab i
  let T : Set (closedBall (0 : ℂ) 1) := {v | D.slab i (v, 0) ∈ C}
  have hpre : D.slab i ⁻¹' interior C ∩ univ ×ˢ Ioo (-2 : ℝ) 2 =
      interior T ×ˢ Ioo (-2 : ℝ) 2 := by
    rw [hopen.isOpenMap.preimage_interior_eq_interior_preimage hopen.continuous]
    conv_lhs => rw [← (isOpen_univ.prod isOpen_Ioo).interior_eq, ← interior_inter]
    rw [show D.slab i ⁻¹' C ∩ univ ×ˢ Ioo (-2 : ℝ) 2 = T ×ˢ Ioo (-2 : ℝ) 2 from ?_,
      interior_prod_eq, isOpen_Ioo.interior_eq]
    ext ⟨v, t⟩
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, true_and, T, mem_ofPred_eq]
    exact and_congr_left fun ht => hprod i v t (abs_le.2 ⟨ht.1.le, ht.2.le⟩)
  have hb : height b ∈ Ioo (-2 : ℝ) 2 := by cases b <;> norm_num [height]
  have hz : (z, height b) ∈ closure (interior T ×ˢ Ioo (-2 : ℝ) 2) := by
    rw [← hpre, inter_comm]
    refine (isOpen_univ.prod isOpen_Ioo).inter_closure ⟨⟨mem_univ _, hb⟩, ?_⟩
    rw [← hopen.isOpenMap.preimage_closure_eq_closure_preimage hopen.continuous]
    exact hyI
  rw [closure_prod_eq] at hz
  refine closure_mono ?_ (image_closure_subset_closure_image
    (hopen.continuous.comp (Continuous.prodMk_left (height b))) ⟨z, hz.1, rfl⟩)
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨(hpre.symm.subset (mk_mem_prod hv hb)).1, side_mem_cut i b v⟩

end DiscSystem

namespace Walls

variable {K : Chords D (frontier C ∪ R)} (𝒲 : Walls K)

omit [T2Space X] in
/-- A wall that meets the frontier lies in it. -/
theorem range_subset_frontier (hR : IsClosed R) (hCR : Disjoint (frontier C) R)
    {k : Fin 𝒲.count} {p : I × I} (h : 𝒲.wall k p ∈ frontier C) :
    range (𝒲.wall k) ⊆ frontier C := by
  have hL := isPreconnected_range (𝒲.wall k).continuous
  have hsub : range (𝒲.wall k) ⊆ frontier C ∪ R := fun x hx =>
    (𝒲.iUnion_wall.subset (mem_iUnion.2 ⟨k, hx⟩)).1
  exact (isPreconnected_iff_subset_of_disjoint_closed.1 hL (frontier C) R isClosed_frontier hR hsub
    (by rw [hCR.inter_eq, inter_empty])).resolve_right
      fun h' => disjoint_left.1 hCR h (h' (mem_range_self p))

omit [T2Space X] in
/-- A point of the frontier in the balls is on a wall in the frontier. -/
theorem exists_frontier_wall (hR : IsClosed R) (hCR : Disjoint (frontier C) R) {y : X}
    (hy : y ∈ frontier C ∩ D.cut) :
    ∃ k, y ∈ range (𝒲.wall k) ∧ range (𝒲.wall k) ⊆ frontier C := by
  obtain ⟨k, p, rfl⟩ := mem_iUnion.1 (𝒲.iUnion_wall.symm.subset ⟨Or.inl hy.1, hy.2⟩)
  exact ⟨k, mem_range_self p, 𝒲.range_subset_frontier hR hCR hy.1⟩

omit [T2Space X] in
/-- A collar of a wall with a given closed set off it is shrunk off that set. -/
theorem exists_collar_disjoint (k : Fin 𝒲.count) {A : Set X} (hA : IsClosed A)
    (hd : Disjoint (range (𝒲.wall k)) A) :
    ∃ c : closedBall (0 : ℂ) 1 × ℝ → X, IsEmbedding c ∧ range c ⊆ D.cut ∧
      IsOpen (Subtype.val ⁻¹' range c : Set D.cut) ∧
      (range fun z => c (z, 0)) = range (𝒲.wall k) ∧ Disjoint (range c) A := by
  obtain ⟨c, hc, hsub, hopen, hmid⟩ := 𝒲.collar k
  obtain ⟨δ, hδ, hδA⟩ := exists_pos_of_disjoint hc.continuous hA fun z hz =>
    disjoint_left.1 hd (hmid.subset (mem_range_self z)) hz
  have hj : IsOpenEmbedding fun p : closedBall (0 : ℂ) 1 × ℝ => (p.1, δ / 4 * squeeze 2 p.2) :=
    IsOpenEmbedding.id.prodMap ((Homeomorph.mulLeft₀ (δ / 4) (by linarith)).isOpenEmbedding.comp
      (isOpenEmbedding_squeeze one_lt_two))
  refine ⟨fun p => c (p.1, δ / 4 * squeeze 2 p.2), hc.comp hj.isEmbedding,
    (range_subset_iff.2 fun p => hsub (mem_range_self _)), ?_, ?_, ?_⟩
  · let c' : closedBall (0 : ℂ) 1 × ℝ → D.cut := fun p => ⟨c p, hsub (mem_range_self p)⟩
    have hc' : IsOpenEmbedding c' := by
      refine ⟨hc.codRestrict D.cut _, ?_⟩
      convert hopen using 1
      ext ⟨x, hx⟩
      simp [c']
    convert (hc'.comp hj).isOpen_range using 1
    ext ⟨x, hx⟩
    simp [c']
  · rw [← hmid]
    simp [squeeze_of_abs_le (show |(0 : ℝ)| ≤ 1 by simp)]
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩
    refine hδA p.1 _ ?_
    rw [abs_mul, abs_of_pos (by linarith : 0 < δ / 4)]
    nlinarith [abs_squeeze_lt one_lt_two p.2, abs_nonneg (squeeze 2 p.2)]

variable (hcl : closure (interior C) = C)
  (hprod : ∀ i z (t : ℝ), |t| ≤ 2 → (D.slab i (z, t) ∈ C ↔ D.slab i (z, 0) ∈ C))
  (hR : IsClosed R) (hCR : Disjoint (frontier C) R)

include hcl hprod hR hCR in
/-- **The chamber of a region.**  The region of a point is a ball, one of finitely many in its
ball of the cut, and a closed set meeting the ball and the walls of the frontier in connected sets
meets it in one. -/
theorem exists_regions [ConnectedSpace X] (hX : TopManifold.IsTopologicalManifold 3 X)
    (hm : 0 < m) {x₀ : X} (hx₀ : x₀ ∈ D.cut) :
    ∃ 𝒦 : Finset (Set X), ∀ x ∈ C ∩ connectedComponentIn D.cut x₀, D.region C x ∈ 𝒦 ∧
      IsBallPair (ℂ × ℝ) (D.region C x) (D.cutSphere ∪ frontier C) ∧
      ∀ F : Set X, IsClosed F → IsPreconnected (F ∩ connectedComponentIn D.cut x₀) →
        (∀ k, range (𝒲.wall k) ⊆ frontier C → IsPreconnected (F ∩ range (𝒲.wall k))) →
        IsPreconnected (F ∩ D.region C x) := by
  classical
  set B := connectedComponentIn D.cut x₀ with hB
  have hCcl : IsClosed C := hcl ▸ isClosed_closure
  have hBball := D.isBallPair_cutSphere hX hx₀
  have hBsub : B ⊆ D.cut := connectedComponentIn_subset _ _
  -- the discs in the ball
  let ι := {k : Fin 𝒲.count // range (𝒲.wall k) ⊆ frontier C ∧ 𝒲.wall k (0, 0) ∈ B}
  let others : Fin 𝒲.count → Set X := fun k => ⋃ l ∈ {l | l ≠ k}, range (𝒲.wall l)
  have hothers : ∀ k, IsClosed (others k) := fun k => (toFinite _).isClosed_biUnion fun l _ =>
    (isCompact_range (𝒲.wall l).continuous).isClosed
  choose c hc hcsub hcopen hcmid hcoff using fun k : ι => 𝒲.exists_collar_disjoint k.1
    (hothers k.1) (disjoint_iUnion₂_right.2 fun l hl => 𝒲.disjoint_wall (Ne.symm hl))
  have hpre : PreconnectedSpace (closedBall (0 : ℂ) 1) := isPreconnected_iff_preconnectedSpace.1
    (convex_closedBall (0 : ℂ) 1).isPreconnected
  have hinB : ∀ k, range (c k) ⊆ B := fun k => by
    obtain ⟨z, hz⟩ := (hcmid k).symm.subset (mem_range_self ((0 : I), (0 : I)))
    rw [hB, connectedComponentIn_eq k.2.2, ← hz]
    exact (isPreconnected_range (hc k).continuous).subset_connectedComponentIn
      (mem_range_self (z, 0)) (hcsub k)
  have hopenB : ∀ k, IsOpen (Subtype.val ⁻¹' range (c k) : Set B) := fun k =>
    (hcopen k).preimage (continuous_inclusion hBsub)
  have hcn : ∀ k p, c k p ∈ D.cutSphere ↔ ‖(p.1 : ℂ)‖ = 1 := fun k p => by
    refine mem_sphere_iff_of_isOpenEmbedding hBball (c := fun p => ⟨c k p, hinB k ⟨p, rfl⟩⟩)
      ⟨(hc k).codRestrict B _, ?_⟩ p
    convert hopenB k using 1
    ext ⟨v, hv⟩
    simp
  obtain ⟨𝒦, hpair, hU, hmeet, hconn⟩ := exists_chambers hBball c hc hinB hopenB hcn
    fun k l h => by
      show Disjoint (range fun z => c k (z, 0)) (range fun z => c l (z, 0))
      rw [hcmid, hcmid]
      exact 𝒲.disjoint_wall fun e => h (Subtype.ext e)
  simp only [hcmid] at hpair hmeet hconn
  set Wf := ⋃ k : ι, range (𝒲.wall k.1) with hWf
  -- the frontier in the ball is on the walls
  have hfrB : frontier C ∩ B = Wf := by
    refine Subset.antisymm (fun y hy => ?_) (iUnion_subset fun k => subset_inter k.2.1 ?_)
    · obtain ⟨k, hk, hkf⟩ := 𝒲.exists_frontier_wall hR hCR ⟨hy.1, hBsub hy.2⟩
      refine mem_iUnion.2 ⟨⟨k, hkf, ?_⟩, hk⟩
      rw [hB, connectedComponentIn_eq hy.2]
      exact (isPreconnected_range (𝒲.wall k).continuous).subset_connectedComponentIn hk
        (fun v hv => (𝒲.iUnion_wall.subset (mem_iUnion.2 ⟨k, hv⟩)).2) (mem_range_self _)
    · rw [← hcmid k]
      rintro _ ⟨z, rfl⟩
      exact hinB k (mem_range_self _)
  have hKB : ∀ L ∈ 𝒦, L ⊆ B := fun L hL v hv =>
    hU.subset (mem_iUnion₂.2 ⟨L, hL, hv⟩)
  have hdense : ∀ L ∈ 𝒦, L ⊆ closure (L \ Wf) := fun L hL =>
    subset_closure_ball_diff (hpair L hL) fun v hv => Or.inr hv.2
  -- a chamber is inside or outside
  have hside : ∀ L ∈ 𝒦, L ⊆ C ∨ Disjoint (interior C) L := by
    intro L hL
    have hpre : IsPreconnected (L \ Wf) :=
      isPreconnected_ball_diff (hpair L hL) fun v hv => Or.inr hv.2
    have hcov : L \ Wf ⊆ interior C ∪ Cᶜ := fun v hv => by
      by_contra hn
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
      exact hv.2 (hfrB.subset ⟨⟨subset_closure hn.2, hn.1⟩, hKB L hL hv.1⟩)
    have hapart : L \ Wf ∩ (interior C ∩ Cᶜ) = ∅ := by
      rw [(disjoint_compl_right.mono_left interior_subset).inter_eq, inter_empty]
    rcases (isPreconnected_iff_subset_of_disjoint.1 hpre (interior C) Cᶜ isOpen_interior
      hCcl.isOpen_compl hcov hapart) with h | h
    · exact Or.inl ((hdense L hL).trans
        (closure_minimal (h.trans interior_subset) hCcl))
    · refine Or.inr (disjoint_left.2 fun v hv hvL => ?_)
      by_cases hvW : v ∈ Wf
      · exact (hfrB.symm.subset hvW).1.2 hv
      · exact h ⟨hvL, hvW⟩ (interior_subset hv)
  let 𝒞 : Finset (Set X) := 𝒦.filter fun L => L ⊆ C
  have hclosed : ∀ L ∈ 𝒦, IsClosed L := fun L hL => (hpair L hL).isClosed
  -- the chambers inside fill the part of the set in the ball
  have hfill : C ∩ B ⊆ ⋃ L ∈ 𝒞, L := by
    have hcl' : IsClosed (⋃ L ∈ 𝒞, L) := isClosed_biUnion_finset fun L hL =>
      hclosed L (Finset.mem_filter.1 hL).1
    have hin : interior C ∩ B ⊆ ⋃ L ∈ 𝒞, L := fun v hv => by
      obtain ⟨L, hL, hvL⟩ := mem_iUnion₂.1 (hU.symm.subset hv.2)
      exact mem_iUnion₂.2 ⟨L, Finset.mem_filter.2 ⟨hL,
        (hside L hL).resolve_right fun h => disjoint_left.1 h hv.1 hvL⟩, hvL⟩
    refine fun y hy => closure_minimal hin hcl' ?_
    have hy' := D.mem_closure_interior_inter_cut hcl hprod ⟨hy.1, hBsub hy.2⟩
    -- near a point of a ball the cut is the ball
    have : LocallyPathConnectedSpace X :=
      TopManifold.IsTopologicalManifold.locallyPathConnectedSpace hX
    obtain ⟨N, hN, hNB⟩ : ∃ N ∈ 𝓝 y, N ∩ D.cut ⊆ B := by
      have hrest : IsClosed (⋃ Q ∈ {Q | Q ∈ connectedComponentIn D.cut '' D.cut ∧ Q ≠ B}, Q) := by
        refine Set.Finite.isClosed_biUnion ?_ fun Q hQ => ?_
        · exact (D.finite_balls hX hm).subset fun Q hQ => hQ.1
        · obtain ⟨⟨v, hv, rfl⟩, -⟩ := hQ
          exact (D.isBallPair_cutSphere hX hv).isClosed
      refine ⟨_, hrest.isOpen_compl.mem_nhds fun h => ?_, fun v hv => ?_⟩
      · obtain ⟨Q, ⟨⟨v, hv, rfl⟩, hne⟩, hyQ⟩ := mem_iUnion₂.1 h
        exact hne ((connectedComponentIn_eq hyQ).trans (connectedComponentIn_eq hy.2).symm)
      · by_contra hvB
        exact hv.1 (mem_iUnion₂.2 ⟨_, ⟨⟨v, hv.2, rfl⟩,
          fun e => hvB (e ▸ mem_connectedComponentIn hv.2)⟩, mem_connectedComponentIn hv.2⟩)
    rw [mem_closure_iff_nhds] at hy' ⊢
    intro U hU'
    obtain ⟨v, hv, hvI, hvc⟩ := hy' (U ∩ N) (Filter.inter_mem hU' hN)
    exact ⟨v, hv.1, hvI, hNB ⟨hv.2, hvc⟩⟩
  -- two of them do not meet
  have hdisj : (𝒞 : Set (Set X)).PairwiseDisjoint id := by
    intro L hL L' hL' hne
    obtain ⟨hLK, hLC⟩ := Finset.mem_filter.1 hL
    obtain ⟨hLK', hLC'⟩ := Finset.mem_filter.1 hL'
    refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨k, hyk⟩ := mem_iUnion.1 (hmeet L hLK L' hLK' hne ⟨hy, hy'⟩)
    obtain ⟨z₀, hz₀⟩ := (hcmid k).symm.subset hyk
    let half : Bool → Set X := fun e =>
      c k '' (univ ×ˢ (if e then Ioi (0 : ℝ) else Iio 0))
    have hhalf : ∀ e, ∃ L₀ ∈ 𝒦, half e ⊆ L₀ ∧ ∀ M ∈ 𝒦, (half e ∩ M).Nonempty → M = L₀ := by
      intro e
      have hp : IsPreconnected (half e) := (isPreconnected_univ.prod
        (by cases e <;> simp [isPreconnected_Iio, isPreconnected_Ioi])).image _
          (hc k).continuous.continuousOn
      have hoff : Disjoint (half e) Wf := by
        refine disjoint_left.2 ?_
        rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ hw
        obtain ⟨l, hl⟩ := mem_iUnion.1 hw
        by_cases hlk : l = k
        · subst hlk
          obtain ⟨z', hz'⟩ := (hcmid l).symm.subset hl
          have := congrArg Prod.snd ((hc l).injective hz')
          cases e <;> simp only [Bool.false_eq_true, if_false, if_true, mem_Iio, mem_Ioi] at ht <;>
            simp only at this <;> linarith
        · exact disjoint_left.1 (hcoff k) (mem_range_self _)
            (mem_iUnion₂.2 ⟨l.1, fun e => hlk (Subtype.ext e), hl⟩)
      have hone : ∀ M ∈ 𝒦, (half e ∩ M).Nonempty → half e ⊆ M := by
        intro M hM hne
        let rest : Set X := ⋃ M' ∈ {M' | M' ∈ 𝒦 ∧ M' ≠ M}, M'
        have hrest : IsClosed rest := ((Finset.finite_toSet 𝒦).subset fun M' h => h.1
          ).isClosed_biUnion fun M' h => hclosed M' h.1
        refine (isPreconnected_iff_subset_of_disjoint_closed.1 hp M rest (hclosed M hM) hrest
          (fun v hv => ?_) ?_).resolve_right fun h => ?_
        · obtain ⟨M', hM', hvM'⟩ := mem_iUnion₂.1 (hU.symm.subset
            (hinB k (image_subset_range _ _ hv)))
          by_cases e' : M' = M
          · exact Or.inl (e' ▸ hvM')
          · exact Or.inr (mem_iUnion₂.2 ⟨M', ⟨hM', e'⟩, hvM'⟩)
        · refine eq_empty_of_forall_notMem fun v hv => ?_
          obtain ⟨M', hM', hvM'⟩ := mem_iUnion₂.1 hv.2.2
          exact disjoint_left.1 hoff hv.1 (hmeet M hM M' hM'.1 (Ne.symm hM'.2) ⟨hv.2.1, hvM'⟩)
        · obtain ⟨v, hv, hvM⟩ := hne
          obtain ⟨M', hM', hvM'⟩ := mem_iUnion₂.1 (h hv)
          exact disjoint_left.1 hoff hv (hmeet M hM M' hM'.1 (Ne.symm hM'.2) ⟨hvM, hvM'⟩)
      obtain ⟨v, hv⟩ : (half e).Nonempty := by
        cases e
        exacts [⟨_, ⟨z₀, -1⟩, ⟨mem_univ _, by simp⟩, rfl⟩, ⟨_, ⟨z₀, 1⟩, ⟨mem_univ _, by simp⟩, rfl⟩]
      obtain ⟨L₀, hL₀, hvL₀⟩ := mem_iUnion₂.1 (hU.symm.subset (hinB k (image_subset_range _ _ hv)))
      refine ⟨L₀, hL₀, hone L₀ hL₀ ⟨v, hv, hvL₀⟩, fun M hM hne => ?_⟩
      by_contra hM'
      exact disjoint_left.1 hoff hv
        (hmeet M hM L₀ hL₀ hM' ⟨hone M hM hne hv, hvL₀⟩)
    choose L₀ hL₀ hhalfL huniq using hhalf
    -- both chambers reach into the collar off the walls
    have hget : ∀ M ∈ 𝒦, y ∈ M → ∃ e, L₀ e = M := by
      intro M hM hyM
      obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 (hcopen k)
      have hyO : y ∈ O := by
        have : (⟨y, hBsub (hKB M hM hyM)⟩ : D.cut) ∈ Subtype.val ⁻¹' range (c k) :=
          ⟨_, hz₀⟩
        rwa [← hOeq] at this
      obtain ⟨v, hvO, hvM, hvW⟩ := mem_closure_iff.1 (hdense M hM hyM) O hO hyO
      obtain ⟨⟨z, t⟩, rfl⟩ : v ∈ range (c k) := by
        have : (⟨v, hBsub (hKB M hM hvM)⟩ : D.cut) ∈ Subtype.val ⁻¹' O := hvO
        rwa [hOeq] at this
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · exact ⟨false, (huniq false M hM ⟨_, ⟨_, ⟨mem_univ _, by simpa using ht⟩, rfl⟩, hvM⟩).symm⟩
      · exact absurd (mem_iUnion.2 ⟨k, (hcmid k).subset ⟨z, rfl⟩⟩) hvW
      · exact ⟨true, (huniq true M hM ⟨_, ⟨_, ⟨mem_univ _, by simpa using ht⟩, rfl⟩, hvM⟩).symm⟩
    obtain ⟨e, he⟩ := hget L hLK hy
    obtain ⟨e', he'⟩ := hget L' hLK' hy'
    have hall : range (c k) ⊆ C := by
      rintro _ ⟨⟨z, t⟩, rfl⟩
      have hboth : ∀ d, L₀ d ⊆ C := fun d => by
        have hee : e' = !e := by
          rcases e <;> rcases e' <;>
            first | rfl | exact absurd (he.symm.trans he') hne
        cases d <;> cases e <;> subst hee <;>
          first
            | (rw [he]; exact hLC) | (rw [Bool.not_false] at he'; rw [he']; exact hLC')
            | (rw [Bool.not_true] at he'; rw [he']; exact hLC')
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · exact hboth false (hhalfL false ⟨_, ⟨mem_univ _, by simpa using ht⟩, rfl⟩)
      · exact hCcl.frontier_subset (k.2.1 ((hcmid k).subset ⟨z, rfl⟩))
      · exact hboth true (hhalfL true ⟨_, ⟨mem_univ _, by simpa using ht⟩, rfl⟩)
    -- the middle of the wall would be inside
    let o : I × I := (⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩)
    have hoW : 𝒲.wall k.1 o ∈ range (c k) := by
      obtain ⟨z, hz⟩ := (hcmid k).symm.subset (mem_range_self o)
      exact ⟨_, hz⟩
    have hint : 𝒲.wall k.1 o ∈ interior D.cut :=
      DiscSystem.mem_interior_cut (hcsub k hoW)
      fun i b z hz => by
        rcases 𝒲.side_end k.1 o i b z hz.symm with h | h <;>
          exact absurd (congrArg Subtype.val h) (by norm_num [o])
    obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 (hcopen k)
    refine (k.2.1 (mem_range_self o)).2
      (mem_interior.2 ⟨O ∩ interior D.cut, fun v hv => hall ?_, hO.inter isOpen_interior, ?_, hint⟩)
    · have : (⟨v, interior_subset hv.2⟩ : D.cut) ∈ Subtype.val ⁻¹' O := hv.1
      rwa [hOeq] at this
    · have : (⟨𝒲.wall k.1 o, hcsub k hoW⟩ : D.cut) ∈ Subtype.val ⁻¹' range (c k) := hoW
      rwa [← hOeq] at this
  refine ⟨𝒦, fun x hx => ?_⟩
  obtain ⟨L, hL, hxL⟩ := mem_iUnion₂.1 (hfill hx)
  obtain ⟨hLK, hLC⟩ := Finset.mem_filter.1 hL
  have hreg : D.region C x = L := by
    have hCB : connectedComponentIn (C ∩ B) x = L := by
      rw [show C ∩ B = ⋃ M : 𝒞, (M : Set X) from ?_]
      · exact connectedComponentIn_iUnion_eq_of_pairwise_disjoint (K := fun M : 𝒞 => (M : Set X))
          (fun M => (hpair M (Finset.mem_filter.1 M.2).1).isConnected)
          (fun M => hclosed M (Finset.mem_filter.1 M.2).1)
          (fun M M' h => hdisj M.2 M'.2 fun e => h (Subtype.ext e)) (i := ⟨L, hL⟩) hxL
      · refine Subset.antisymm (hfill.trans (iUnion₂_subset fun M hM => ?_)) ?_
        · exact subset_iUnion (fun M : 𝒞 => (M : Set X)) ⟨M, hM⟩
        · exact iUnion_subset fun M => subset_inter (Finset.mem_filter.1 M.2).2
            (hKB M (Finset.mem_filter.1 M.2).1)
    rw [← hCB]
    refine Subset.antisymm ?_ (connectedComponentIn_mono _ (inter_subset_inter_right _ hBsub))
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ⟨hx.1, hBsub hx.2⟩) fun v hv => ?_
    have hv' := connectedComponentIn_subset _ _ hv
    refine ⟨hv'.1, ?_⟩
    rw [hB, connectedComponentIn_eq hx.2]
    exact connectedComponentIn_mono _ inter_subset_right hv
  rw [hreg]
  refine ⟨hLK, isBallPair_of_forall_iff (hpair L hLK) fun v hv => ?_,
    fun F hF hFB hFW => hconn F hF hFB (fun k => hFW k.1 k.2.1) L hLK⟩
  have : v ∈ Wf ↔ v ∈ frontier C := by rw [← hfrB]; exact ⟨And.left, fun h => ⟨h, hKB L hLK hv⟩⟩
  simp only [mem_union, ← this, hWf]

include 𝒲 hcl hprod hR hCR in
/-- There are finitely many regions. -/
theorem finite_regions [ConnectedSpace X] (hX : TopManifold.IsTopologicalManifold 3 X)
    (hm : 0 < m) : (D.region C '' (C ∩ D.cut)).Finite := by
  have := (D.finite_balls hX hm).to_subtype
  have := Fintype.ofFinite (connectedComponentIn D.cut '' D.cut)
  choose g hg using fun B : connectedComponentIn D.cut '' D.cut => B.2
  choose 𝒦 h𝒦 using fun B => 𝒲.exists_regions hcl hprod hR hCR hX hm (hg B).1
  refine (Finset.finite_toSet (Finset.univ (α := ↥(connectedComponentIn D.cut '' D.cut))
    |>.biUnion 𝒦)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  let B : ↥(connectedComponentIn D.cut '' D.cut) := ⟨_, x, hx.2, rfl⟩
  refine Finset.mem_biUnion.2 ⟨B, Finset.mem_univ _, (h𝒦 B x ⟨hx.1, ?_⟩).1⟩
  rw [(hg B).2]
  exact mem_connectedComponentIn hx.2

end Walls

end SkeinStructure.Guts

end
