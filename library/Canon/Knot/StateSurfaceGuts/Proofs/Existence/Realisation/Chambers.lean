/-
The walls cut the balls into chambers, one of them at each region.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Shells
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.BallChambers
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Walls
import Canon.Lemmas.SkeinStructure.Guts.SquareRim

/-!
# The chambers of the walls

The walls cut the balls of the disc system into finitely many chambers, balls with the sides, the
boundary and the middles of the walls on their spheres, which meet only in these middles.  Off
the middles the members of a region, its discs in the faces, the negative halves of its walls and
the rectangles over its held gaps form a connected set, so one chamber holds the shell of the
region and these halves.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_wallChambers`
* `SkeinStructure.Guts.DiscSystem.exists_shellChamber`
-/

open Set Metric Topology BallCut
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
  {M : Mating D} {W : WallFamily M}

/-- A wall and that of the mate of its gap have one middle. -/
theorem range_middle_mate (W : WallFamily M) (q : D.gaps) :
    (range fun a => W.wall (M.mate q) (a, 0)) = range fun a => W.wall q (a, 0) := by
  have key : ∀ q : D.gaps, (range fun a => W.wall (M.mate q) (a, 0)) ⊆
      range fun a => W.wall q (a, 0) := by
    rintro q _ ⟨⟨a, u⟩, rfl⟩
    exact ⟨(unitInterval.symm a, turn (M.rev q) u), (W.wall_mate q a u 0).symm⟩
  refine (key q).antisymm ?_
  have h := key (M.mate q)
  rwa [M.mate_mate] at h

/-- A point of a wall off its middle is on no middle. -/
theorem wall_notMem_middles {q : D.gaps} {p : (I × I) × ℝ} (hp : p.2 ≠ 0) :
    W.wall q p ∉ middles W := by
  intro h
  obtain ⟨q', ⟨a, u⟩, he⟩ := mem_iUnion.1 h
  simp only at he
  rcases eq_or_ne q' q with rfl | h1
  · exact hp (congrArg Prod.snd ((W.isEmbedding_wall q').injective he)).symm
  rcases eq_or_ne q' (M.mate q) with rfl | h2
  · rw [W.wall_mate] at he
    exact hp (congrArg Prod.snd ((W.isEmbedding_wall q).injective he)).symm
  exact disjoint_left.1 (W.disjoint_wall q q' h1 h2) ⟨_, rfl⟩ ⟨_, he⟩

/-- **The walls cut the balls into chambers.** -/
theorem exists_wallChambers (hX : IsPared P) (hm : 0 < m) (W : WallFamily M) :
    ∃ 𝒦 : Finset (Set X), (∀ K ∈ 𝒦, IsBallPair (ℂ × ℝ) K (D.cutSphere ∪ middles W)) ∧
      (⋃ K ∈ 𝒦, K) = D.cut ∧ ∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, K ≠ K' → K ∩ K' ⊆ middles W := by
  classical
  have := hX.t2Space
  have := hX.connectedSpace
  obtain ⟨sq, -⟩ := exists_squareChart
  have := Fintype.ofFinite D.gaps
  let num := Fintype.equivFin D.gaps
  let mid : D.gaps → Set X := fun q => range fun a => W.wall q (a, 0)
  have hself : ∀ q, W.wall q ((0, 0), 0) = D.gapSide q 0 0 := fun q => by
    rw [W.wall_left, W.width_zero]
  have hball : ∀ B ∈ connectedComponentIn D.cut '' D.cut, ∃ 𝒦 : Finset (Set X),
      (∀ K ∈ 𝒦, IsBallPair (ℂ × ℝ) K (D.cutSphere ∪ middles W)) ∧ (⋃ K ∈ 𝒦, K) = B ∧
        ∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, K ≠ K' → K ∩ K' ⊆ middles W := by
    rintro B ⟨x, hx, rfl⟩
    set B := connectedComponentIn D.cut x with hB
    let ι := {q : D.gaps // D.gapSide q 0 0 ∈ B ∧ num q < num (M.mate q)}
    have hin : ∀ q : D.gaps, D.gapSide q 0 0 ∈ B → range (W.wall q) ⊆ B := fun q hq => by
      rw [hB, connectedComponentIn_eq hq]
      exact W.range_wall_subset q
    -- the middles in the ball are those of the chosen walls
    have hcover : middles W ∩ B ⊆ ⋃ q : ι, mid q.1 := by
      rintro y ⟨hy, hyB⟩
      obtain ⟨q, hq⟩ := mem_iUnion.1 hy
      have hqB : D.gapSide q 0 0 ∈ B := by
        obtain ⟨a, rfl⟩ := hq
        have hc := W.range_wall_subset q ⟨(a, 0), rfl⟩
        rw [hB, connectedComponentIn_eq hyB, ← connectedComponentIn_eq hc]
        exact mem_connectedComponentIn (side_mem_cut _ _ _)
      rcases lt_trichotomy (num q) (num (M.mate q)) with h | h | h
      · exact mem_iUnion.2 ⟨⟨q, hqB, h⟩, hq⟩
      · exact absurd (congrArg (fun q : D.gaps => q.1.1) (num.injective h).symm) (M.mate_side_ne q)
      · have hy' : y ∈ range fun a => W.wall (M.mate q) (a, 0) :=
          (range_middle_mate W q).symm ▸ hq
        refine mem_iUnion.2 ⟨⟨M.mate q, ?_, by rwa [M.mate_mate]⟩, hy'⟩
        rw [← hself]
        obtain ⟨p, hp⟩ := (range_middle_mate W q).subset ⟨((0 : I), (0 : I)), rfl⟩
        have hp' : W.wall q (p, 0) = W.wall (M.mate q) ((0, 0), 0) := hp
        rw [← hp']
        exact hin q hqB ⟨(p, 0), rfl⟩
    have hBall := D.isBallPair_cutSphere hX.isManifold hx
    let c : ι → closedBall (0 : ℂ) 1 × ℝ → X := fun q p => W.wall q.1 (sq.symm p.1, p.2)
    have hc : ∀ q, IsEmbedding (c q) := fun q =>
      (W.isEmbedding_wall q.1).comp (sq.symm.prodCongr (Homeomorph.refl ℝ)).isEmbedding
    have hcr : ∀ q, range (c q) = range (W.wall q.1) := fun q =>
      (sq.symm.prodCongr (Homeomorph.refl ℝ)).surjective.range_comp (W.wall q.1)
    have hcB : ∀ q : ι, range (c q) ⊆ B := fun q => (hcr q).subset.trans (hin q.1 q.2.1)
    have hopen : ∀ q, IsOpen (Subtype.val ⁻¹' range (c q) : Set B) := fun q => by
      rw [hcr]
      exact (W.isOpen_wall q.1).preimage (continuous_inclusion (connectedComponentIn_subset _ _))
    have hcn : ∀ q p, c q p ∈ D.cutSphere ↔ ‖(p.1 : ℂ)‖ = 1 := fun q p => by
      refine mem_sphere_iff_of_isOpenEmbedding hBall (c := fun p => ⟨c q p, hcB q ⟨p, rfl⟩⟩)
        ⟨(hc q).codRestrict B _, ?_⟩ p
      convert hopen q using 1
      ext ⟨v, hv⟩
      simp
    have hcmid : ∀ q : ι, (range fun z => c q (z, 0)) = mid q.1 := fun q =>
      sq.symm.surjective.range_comp fun a => W.wall q.1 (a, 0)
    obtain ⟨𝒦, hpair, hU, hmeet, -⟩ := exists_chambers hBall c hc hcB hopen hcn fun q q' hne => by
      show Disjoint (range fun z => c q (z, 0)) (range fun z => c q' (z, 0))
      refine (W.disjoint_wall q.1 q'.1 (fun e => hne (Subtype.ext e.symm)) fun e => ?_).mono ?_ ?_
      · have h1 := q.2.2
        have h2 := q'.2.2
        rw [e, M.mate_mate] at h2
        exact lt_asymm h1 h2
      all_goals exact range_subset_iff.2 fun z => ⟨_, rfl⟩
    simp only [hcmid] at hpair hmeet
    have hsub : (⋃ q : ι, mid q.1) ⊆ middles W := iUnion_subset fun q =>
      subset_iUnion (fun q => mid q) q.1
    refine ⟨𝒦, fun K hK => isBallPair_of_forall_iff (hpair K hK) fun y hy => ?_, hU,
      fun K hK K' hK' hne => (hmeet K hK K' hK' hne).trans hsub⟩
    exact or_congr_right ⟨fun h => hsub h,
      fun h => hcover ⟨h, hU.subset (mem_iUnion₂.2 ⟨K, hK, hy⟩)⟩⟩
  choose! 𝒦 h𝒦 hU hmeet using hball
  let ℬ := (D.finite_balls hX.isManifold hm).toFinset
  have hmemB : ∀ {B}, B ∈ ℬ ↔ B ∈ connectedComponentIn D.cut '' D.cut :=
    (D.finite_balls hX.isManifold hm).mem_toFinset
  refine ⟨ℬ.biUnion 𝒦, fun K hK => ?_, ?_, fun K hK K' hK' hne x hx => ?_⟩
  · obtain ⟨B, hB, hK⟩ := Finset.mem_biUnion.1 hK
    exact h𝒦 B (hmemB.1 hB) K hK
  · refine Subset.antisymm (iUnion₂_subset fun K hK => ?_) fun x hx => ?_
    · obtain ⟨B, hB, hK⟩ := Finset.mem_biUnion.1 hK
      obtain ⟨y, -, rfl⟩ := hmemB.1 hB
      exact fun v hv => connectedComponentIn_subset _ _
        ((hU _ (hmemB.1 hB)).subset (mem_iUnion₂.2 ⟨K, hK, hv⟩))
    · obtain ⟨K, hK, hxK⟩ := mem_iUnion₂.1
        ((hU _ ⟨x, hx, rfl⟩).symm.subset (mem_connectedComponentIn hx))
      exact mem_iUnion₂.2 ⟨K, Finset.mem_biUnion.2 ⟨_, hmemB.2 ⟨x, hx, rfl⟩, hK⟩, hxK⟩
  · obtain ⟨B, hB, hK⟩ := Finset.mem_biUnion.1 hK
    obtain ⟨B', hB', hK'⟩ := Finset.mem_biUnion.1 hK'
    obtain rfl : B = B' := by
      have h1 := (hU B (hmemB.1 hB)).subset (mem_iUnion₂.2 ⟨K, hK, hx.1⟩)
      have h2 := (hU B' (hmemB.1 hB')).subset (mem_iUnion₂.2 ⟨K', hK', hx.2⟩)
      obtain ⟨y, -, rfl⟩ := hmemB.1 hB
      obtain ⟨y', -, rfl⟩ := hmemB.1 hB'
      exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
    exact hmeet B (hmemB.1 hB) K hK K' hK' hne hx

/-- A connected set off the middles that meets a chamber lies in it. -/
theorem subset_of_chambers [T2Space X] {𝒦 : Finset (Set X)}
    (hK : ∀ K ∈ 𝒦, IsBallPair (ℂ × ℝ) K (D.cutSphere ∪ middles W))
    (hU : (⋃ K ∈ 𝒦, K) = D.cut) (hmeet : ∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, K ≠ K' → K ∩ K' ⊆ middles W)
    {Y : Set X} (hY : IsPreconnected Y) (hYc : Y ⊆ D.cut) (hYm : Disjoint Y (middles W))
    {K : Set X} (hK' : K ∈ 𝒦) (hne : (Y ∩ K).Nonempty) : Y ⊆ K := by
  let rest : Set X := ⋃ K' ∈ {K' | K' ∈ 𝒦 ∧ K' ≠ K}, K'
  have hrest : IsClosed rest := ((Finset.finite_toSet 𝒦).subset fun K' h => h.1
    ).isClosed_biUnion fun K' h => (hK K' h.1).isClosed
  have hoff : ∀ v ∈ Y, v ∈ K → v ∉ rest := fun v hv hvK hvr => by
    obtain ⟨K₂, hK₂, hv₂⟩ := mem_iUnion₂.1 hvr
    exact disjoint_left.1 hYm hv (hmeet K hK' K₂ hK₂.1 (Ne.symm hK₂.2) ⟨hvK, hv₂⟩)
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hY K rest (hK K hK').isClosed hrest
    (fun v hv => ?_) ?_).resolve_right fun h => ?_
  · obtain ⟨K₂, hK₂, hv₂⟩ := mem_iUnion₂.1 (hU.symm.subset (hYc hv))
    by_cases e : K₂ = K
    exacts [Or.inl (e ▸ hv₂), Or.inr (mem_iUnion₂.2 ⟨K₂, ⟨hK₂, e⟩, hv₂⟩)]
  · exact eq_empty_of_forall_notMem fun v hv => hoff v hv.1 hv.2.1 hv.2.2
  · obtain ⟨v, hv, hvK⟩ := hne
    exact hoff v hv hvK (h hv)

/-- Connected sets that each meet a given connected set make a connected set with it. -/
theorem isPreconnected_union_iUnion {ι : Type*} {C : Set X} {A : ι → Set X}
    (hC : IsPreconnected C) (hA : ∀ k, IsPreconnected (A k)) (h : ∀ k, (A k ∩ C).Nonempty) :
    IsPreconnected (C ∪ ⋃ k, A k) := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  have key : ∀ x ∈ C ∪ ⋃ k, A k, ∃ t, x ∈ t ∧ C ⊆ t ∧ t ⊆ (C ∪ ⋃ k, A k) ∧ IsPreconnected t := by
    rintro x (hx | hx)
    · exact ⟨C, hx, subset_rfl, subset_union_left, hC⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      obtain ⟨v, hv, hvC⟩ := h k
      exact ⟨C ∪ A k, Or.inr hk, subset_union_left,
        union_subset_union_right _ (subset_iUnion A k), hC.union v hvC hv (hA k)⟩
  obtain ⟨t, hxt, hCt, ht, htc⟩ := key x hx
  obtain ⟨t', hyt, hCt', ht', htc'⟩ := key y hy
  by_cases hCne : C.Nonempty
  · obtain ⟨v, hv⟩ := hCne
    exact ⟨t ∪ t', union_subset ht ht', Or.inl hxt, Or.inr hyt,
      htc.union v (hCt hv) (hCt' hv) htc'⟩
  · exfalso
    rcases hx with hx | hx
    · exact hCne ⟨x, hx⟩
    · obtain ⟨k, -⟩ := mem_iUnion.1 hx
      obtain ⟨v, -, hvC⟩ := h k
      exact hCne ⟨v, hvC⟩

/-- The image of an embedded disc less the middles is connected when these meet it on its rim
only, and the disc lies in its closure. -/
theorem isPreconnected_disc_diff {f : closedBall (0 : ℂ) 1 → X} (hf : Continuous f)
    (h : ∀ z, f z ∈ middles W → ‖(z : ℂ)‖ = 1) :
    IsPreconnected (range f \ middles W) ∧ range f ⊆ closure (range f \ middles W) := by
  have hval : Subtype.val '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} = ball (0 : ℂ) 1 := by
    ext z
    exact ⟨fun ⟨w, hw, e⟩ => e ▸ mem_ball_zero_iff.2 hw,
      fun hz => ⟨⟨z, ball_subset_closedBall hz⟩, mem_ball_zero_iff.1 hz, rfl⟩⟩
  have hO : IsPreconnected (f '' {z | ‖(z : ℂ)‖ < 1}) := IsPreconnected.image
    (IsInducing.subtypeVal.isPreconnected_image.1 (hval ▸ (convex_ball _ _).isPreconnected))
    f hf.continuousOn
  have hsub : f '' {z | ‖(z : ℂ)‖ < 1} ⊆ range f \ middles W := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, rfl⟩, fun hm => (ne_of_lt (show ‖(z : ℂ)‖ < 1 from hz)) (h z hm)⟩
  have hcl : range f ⊆ closure (f '' {z | ‖(z : ℂ)‖ < 1}) := by
    rintro _ ⟨z, rfl⟩
    refine image_closure_subset_closure_image hf ⟨z, ?_, rfl⟩
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage, hval,
      closure_ball _ one_ne_zero]
    exact z.2
  exact ⟨hO.subset_closure hsub (sdiff_subset.trans hcl), hcl.trans (closure_mono hsub)⟩

/-- **The chamber of a region.**  One chamber holds the shell of the region and the negative
halves of its walls. -/
theorem exists_shellChamber (hX : IsPared P) (hD : D.IsPrime) (L : Links W)
    {𝒦 : Finset (Set X)} (hK : ∀ K ∈ 𝒦, IsBallPair (ℂ × ℝ) K (D.cutSphere ∪ middles W))
    (hU : (⋃ K ∈ 𝒦, K) = D.cut) (hmeet : ∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, K ≠ K' → K ∩ K' ⊆ middles W)
    {Φ : Set (Set X)} (hΦ : Φ ∈ D.regions) :
    ∃ K ∈ 𝒦, regionShell L Φ ⊆ K ∧
      ∀ (q : D.gaps) (p : (I × I) × ℝ), D.gapRegion q = Φ → p.2 ≤ 0 → W.wall q p ∈ K := by
  classical
  have := hX.t2Space
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  -- the sections less the middles
  let Mem := {p : (Fin m × Bool) × Set (Σ i, Fin (D.sides i)) //
    p.2 ∈ D.cellsOn p.1.1 ∧ D.cellFaces p.1.2 p.2 = Φ}
  choose e he her herim using fun p : Mem => exists_sectionChart hD p.2.1
  let S : Mem → Set X := fun p => range (fun z => D.side p.1.1.1 p.1.1.2 (e p z)) \ middles W
  have hSm : ∀ (p : Mem) z, D.side p.1.1.1 p.1.1.2 (e p z) ∈ middles W → ‖(z : ℂ)‖ = 1 := by
    intro p z h
    obtain ⟨q, ⟨a, u⟩, hq⟩ := mem_iUnion.1 h
    obtain ⟨g, v, hw, -, -, hz⟩ :=
      exists_gap_of_middle_eq_side (w := p.1.1) L (u := u) (a := a) hq
    have hg : g.1.2.1 ∈ D.cellsOn p.1.1.1 := hw ▸ g.2.1
    have hV : g.1.2.1 = p.1.2 := eq_of_mem_cellSection hX hD hg p.2.1 h0 h0
      (gapPiece_mem_cellSection hD hg g.2.2 v) (hz ▸ (her p).subset (mem_range_self z))
    have hfr : e p z ∈ e p '' {z | ‖(z : ℂ)‖ = 1} := by
      rw [herim, hz, ← hV]
      exact (pieces_subset_frontier hX hD hg g.2.2 v).2
    obtain ⟨z', hz', hzz⟩ := hfr
    exact (he p).injective hzz ▸ hz'
  have hS := fun p : Mem =>
    isPreconnected_disc_diff ((continuous_side _ _).comp (he p).continuous) (hSm p)
  -- the discs in the faces less the middles
  let H : Φ → Set X := fun F => range (M.hull Φ F) \ middles W
  have hH := fun F : Φ => isPreconnected_disc_diff (W := W) (M.hull Φ F).continuous fun z h => by
    obtain ⟨q, a, hq⟩ := mem_iUnion.1 h
    obtain ⟨z', hz', hzz⟩ := (middle_mem_hull hD L hΦ F.2 ⟨z, hq.symm⟩).2
    exact (M.isEmbedding_hull hΦ F.2).1.injective (hzz.trans hq) ▸ hz'
  obtain ⟨w₀, V₀, hV₀, hf₀⟩ := id hΦ
  let p₀ : Mem := ⟨(w₀, V₀), hV₀, hf₀⟩
  -- a middle of an arc of a member at an edge is common
  have hjoin : ∀ (p : Mem) (F : Φ), (H F ∩ S p).Nonempty := by
    rintro ⟨⟨w, V⟩, hV, hf⟩ ⟨F, hF⟩
    obtain ⟨x, hx, rfl⟩ := (hf.symm ▸ hF : F ∈ D.cellFaces w.2 V)
    let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hoff : D.side w.1 w.2 (D.edgeInterval V x half) ∉ middles W := by
      intro h
      obtain ⟨q, ⟨a, u⟩, hq⟩ := mem_iUnion.1 h
      obtain ⟨g, v, hw, -, -, hz⟩ := exists_gap_of_middle_eq_side (w := w) L (u := u) (a := a) hq
      have hg : g.1.2.1 ∈ D.cellsOn w.1 := hw ▸ g.2.1
      obtain rfl : g.1.2.1 = V := eq_of_mem_cellSection hX hD hg hV h0 h0
        (gapPiece_mem_cellSection hD hg g.2.2 v) (hz ▸ edgeInterval_mem_cellSection hD hV hx half)
      rcases edgeInterval_eq_gapPiece hD hV.1 hx g.2.2 hz with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;>
        exact absurd (congrArg Subtype.val h) (by norm_num [half])
    refine ⟨_, ⟨?_, hoff⟩, ?_, hoff⟩
    · have := image_subset_range _ _ (side_edgeInterval_mem_hull hD M hV hx half)
      rw [show D.cellFaces w.2 V = Φ from hf] at this
      exact this
    · obtain ⟨z, hz⟩ := (her ⟨(w, V), hV, hf⟩).symm.subset
        (edgeInterval_mem_cellSection hD hV hx half)
      exact ⟨z, by simp only [hz]⟩
  let Y₁ := S p₀ ∪ ⋃ F, H F
  have hY₁ : IsPreconnected Y₁ :=
    isPreconnected_union_iUnion (hS p₀).1 (fun F => (hH F).1) (hjoin p₀)
  let Y₂ := Y₁ ∪ ⋃ p, S p
  have hY₂ : IsPreconnected Y₂ := by
    refine isPreconnected_union_iUnion hY₁ (fun p => (hS p).1) fun p => ?_
    obtain ⟨s, hs⟩ := nonempty_of_ncard_ne_zero (s := V₀)
      (by have := two_le_ncard_of_mem_cells hD hV₀.1; omega)
    obtain ⟨v, hv, hv'⟩ := hjoin p ⟨D.edgeFace s.1 w₀.2 s.2, hf₀ ▸ ⟨s, hs, rfl⟩⟩
    exact ⟨v, hv', Or.inr (mem_iUnion.2 ⟨_, hv⟩)⟩
  -- the halves of walls and the rectangles
  let G := {g : D.memberGaps // D.cellFaces g.1.1.2 g.1.2.1 = Φ}
  let A : G → Set X := fun g => if h : D.HoldsGap g.1.1.2.1 g.1.1.2.2 then range (L.link g.1)
    else W.wall ⟨g.1.1, g.1.2.1, g.1.2.2, h⟩ '' (univ ×ˢ Iio (0 : ℝ))
  have hAneg : ∀ (g : G) (h : ¬ D.HoldsGap g.1.1.2.1 g.1.1.2.2),
      A g = W.wall ⟨g.1.1, g.1.2.1, g.1.2.2, h⟩ '' (univ ×ˢ Iio (0 : ℝ)) := fun g h => dif_neg h
  have hAheld : ∀ (g : G), D.HoldsGap g.1.1.2.1 g.1.1.2.2 → A g = range (L.link g.1) :=
    fun g h => dif_pos h
  have hnegoff : ∀ q : D.gaps,
      Disjoint (W.wall q '' (univ ×ˢ Iio (0 : ℝ))) (middles W) := fun q => disjoint_left.2 <| by
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    exact wall_notMem_middles (ne_of_lt hp)
  have hAoff : ∀ g, Disjoint (A g) (middles W) := fun g => by
    by_cases h : D.HoldsGap g.1.1.2.1 g.1.1.2.2
    · rw [hAheld g h, disjoint_left]
      rintro _ ⟨p, rfl⟩ hp
      exact (link_mem_middles_iff L g.1 p).1 hp h
    · rw [hAneg g h]
      exact hnegoff _
  have hAc : ∀ g, IsPreconnected (A g) := fun g => by
    by_cases h : D.HoldsGap g.1.1.2.1 g.1.1.2.2
    · rw [hAheld g h]
      exact isPreconnected_range (L.link g.1).continuous
    · rw [hAneg g h]
      exact (isPreconnected_univ.prod isPreconnected_Iio).image _
        (W.isEmbedding_wall _).continuous.continuousOn
  have hwidth : ∀ {t : ℝ}, t < 0 → W.width t < 0 := fun ht =>
    W.width_zero ▸ W.strictMono_width ht
  have hA : ∀ g, (A g ∩ Y₂).Nonempty := fun g => by
    let p : Mem := ⟨(g.1.1.1, g.1.1.2.1), g.1.2.1, g.2⟩
    have hmemS : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ D.cellSection g.1.1.1.1 g.1.1.2.1 0 →
        D.side g.1.1.1.1 g.1.1.1.2 z ∉ middles W → D.side g.1.1.1.1 g.1.1.1.2 z ∈ Y₂ := by
      intro z hz hoff
      obtain ⟨z', rfl⟩ := (her p).symm.subset hz
      exact Or.inr (mem_iUnion.2 ⟨p, ⟨z', rfl⟩, hoff⟩)
    by_cases h : D.HoldsGap g.1.1.2.1 g.1.1.2.2
    · refine ⟨L.link g.1 (0, 0), hAheld g h ▸ mem_range_self _, ?_⟩
      have hoff := fun h' => (link_mem_middles_iff L g.1 (0, 0)).1 h' h
      rw [L.link_zero] at hoff ⊢
      exact hmemS _ (gapPiece_mem_cellSection hD g.1.2.1 g.1.2.2 _) hoff
    · let q : D.gaps := ⟨g.1.1, g.1.2.1, g.1.2.2, h⟩
      have hmem : W.wall q ((0, 0), -1) ∈ A g := by
        rw [hAneg g h]
        exact ⟨((0, 0), -1), ⟨mem_univ _, show (-1 : ℝ) < 0 by norm_num⟩, rfl⟩
      refine ⟨_, hmem, ?_⟩
      have hoff := disjoint_left.1 (hAoff g) hmem
      rw [W.wall_left, gapSide] at hoff ⊢
      refine hmemS _ ⟨(D.gapPoint q (W.width (-1)) 0).2, fun s hs _ => ?_⟩ hoff
      have hpos := (chordMap_gapChord_pos hD q.2.1.1 (s := s) hs q.2.2.1 h0 (W.abs_width_le _)
        (Or.inl (hwidth (show (-1 : ℝ) < 0 by norm_num))) 0).le
      rw [q.2.1.2 s hs] at hpos
      simpa only [gapPoint] using hpos
  let Y := Y₂ ∪ ⋃ g, A g
  have hY : IsPreconnected Y := isPreconnected_union_iUnion hY₂ hAc hA
  have hYm : Disjoint Y (middles W) := by
    simp only [Y, Y₂, Y₁, disjoint_union_left, disjoint_iUnion_left]
    exact ⟨⟨⟨disjoint_sdiff_left, fun F => disjoint_sdiff_left⟩, fun p => disjoint_sdiff_left⟩,
      hAoff⟩
  have hYc : Y ⊆ D.cut := by
    refine union_subset (union_subset (union_subset ?_ (iUnion_subset fun F => ?_))
      (iUnion_subset fun p => ?_)) (iUnion_subset fun g => ?_)
    · exact sdiff_subset.trans (range_subset_iff.2 fun z => side_mem_cut _ _ _)
    · exact sdiff_subset.trans fun x hx => (regionShell_subset hX L hΦ
        (Or.inl (Or.inr (mem_iUnion₂.2 ⟨F.1, F.2, hx⟩)))).1
    · exact sdiff_subset.trans (range_subset_iff.2 fun z => side_mem_cut _ _ _)
    · by_cases h : D.HoldsGap g.1.1.2.1 g.1.1.2.2
      · exact hAheld g h ▸ range_subset_iff.2 (L.link_mem_cut g.1)
      · rw [hAneg g h]
        exact fun x hx => connectedComponentIn_subset _ _
          (W.range_wall_subset _ (image_subset_range _ _ hx))
  obtain ⟨y, hy⟩ : Y.Nonempty := by
    obtain ⟨s, hs⟩ := nonempty_of_ncard_ne_zero (s := V₀)
      (by have := two_le_ncard_of_mem_cells hD hV₀.1; omega)
    exact (hjoin p₀ ⟨D.edgeFace s.1 w₀.2 s.2, hf₀ ▸ ⟨s, hs, rfl⟩⟩).mono fun v hv =>
      Or.inl (Or.inl (Or.inl hv.2))
  obtain ⟨K, hK', hyK⟩ := mem_iUnion₂.1 (hU.symm.subset (hYc hy))
  have hYK : closure Y ⊆ K := closure_minimal
    (subset_of_chambers hK hU hmeet hY hYc hYm hK' ⟨y, hy, hyK⟩) (hK K hK').isClosed
  have hwall : ∀ (q : D.gaps) (p : (I × I) × ℝ), D.gapRegion q = Φ → p.2 ≤ 0 →
      W.wall q p ∈ K := by
    rintro q ⟨a, t⟩ hq ht
    refine hYK (map_mem_closure (f := fun t => W.wall q (a, t)) (s := Iio (0 : ℝ))
      ((W.isEmbedding_wall q).continuous.comp (Continuous.prodMk_right a))
      (by rwa [closure_Iio, mem_Iic]) fun t' ht' => ?_)
    refine Or.inr (mem_iUnion.2 ⟨⟨⟨q.1, q.2.1, q.2.2.1⟩, hq⟩, ?_⟩)
    rw [hAneg _ q.2.2.2]
    exact ⟨(a, t'), ⟨mem_univ _, ht'⟩, rfl⟩
  refine ⟨K, hK', ?_, hwall⟩
  rintro x ((hx | hx) | hx)
  · obtain ⟨w, V, z, hV, hf, hz, rfl⟩ := hx
    obtain ⟨z', rfl⟩ := (her ⟨(w, V), hV, hf⟩).symm.subset hz
    exact hYK (closure_mono (fun v hv => Or.inl (Or.inr (mem_iUnion.2 ⟨_, hv⟩)))
      ((hS ⟨(w, V), hV, hf⟩).2 ⟨z', rfl⟩))
  · obtain ⟨F, hF, hx⟩ := mem_iUnion₂.1 hx
    exact hYK (closure_mono (fun v hv => Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨_, hv⟩))))
      ((hH ⟨F, hF⟩).2 hx))
  · obtain ⟨g, hg, ⟨a, u⟩, rfl⟩ := mem_iUnion₂.1 hx
    by_cases h : D.HoldsGap g.1.2.1 g.1.2.2
    · exact hYK (subset_closure (Or.inr (mem_iUnion.2 ⟨⟨g, hg⟩, by
        rw [hAheld _ h]; exact mem_range_self _⟩)))
    · rw [L.link_eq_wall g ⟨g.1, g.2.1, g.2.2, h⟩ a u rfl]
      exact hwall _ _ hg le_rfl

end SkeinStructure.Guts.DiscSystem

end
