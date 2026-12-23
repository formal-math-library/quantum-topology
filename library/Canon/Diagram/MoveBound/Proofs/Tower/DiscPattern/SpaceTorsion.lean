/-
No involutions in the groups of compact manifolds in space.
-/
import Canon.Bridge.Proofs.KneserMilnor.BallCoordinates
import Canon.Bridge.Proofs.KneserMilnor.Sides
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.TorsionFree
import Canon.Lemmas.Manifold3.IrreducibleSubset
import Canon.Manifold3.TopologicalHaken.Proofs.TorsionFree.Split
import Canon.Other.Proofs.Lemmas.Manifold.LocalAgreement
import Canon.Other.Proofs.Lemmas.Manifold.Radial.Squeeze

/-!
# No involutions in the groups of compact manifolds in space

A compact manifold in the 3-sphere, not all of it, is irreducible or has a sphere with points
outside the manifold on both sides.  An involution of its group is conjugate into one side of
that sphere, whose group is the group of the manifold with the other side filled by a ball; the
filled manifold has fewer frontier components, so the involution is trivial.  The manifold need
not be irreducible, as the cut complement of a compression is not.

## Main results

* `LowDimensionalTopology.Tower.exists_chart_of_bicollar_sphere`: a bicollared sphere of space is the
  sphere of coordinates.
* `LowDimensionalTopology.Tower.eq_one_of_mul_self_in_space`: no involutions.
-/

open Set Metric Function Topology
open Canon NormalSurfaces.Haken
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Manifold

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **A bicollared sphere of space is the sphere of coordinates.** -/
theorem exists_chart_of_bicollar_sphere
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : IsOpenEmbedding c) :
    ∃ g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding g ∧
      g '' sphere 0 1 = range fun v => c (v, 0) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let d : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioo (-1 : ℝ) 1 → EuclideanSpace ℝ (Fin 3) :=
    fun q => c (q.1, q.2)
  have hd : IsOpenEmbedding d :=
    hc.comp (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
  obtain ⟨B, hB, hfr, hin, hout, hcl, -⟩ := Canon.exists_ball_of_collar hrank hd
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere hrank 0 1)
  -- a half of the collar is inside or outside
  have hhalf : ∀ J : Set ℝ, IsPreconnected J → (0 : ℝ) ∉ J →
      c '' (univ ×ˢ J) ⊆ interior B ∨ c '' (univ ×ˢ J) ⊆ Bᶜ := fun J hJ h0 => by
    refine ((isPreconnected_univ.prod hJ).image c hc.continuous.continuousOn).subset_or_subset
      isOpen_interior hB.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
      fun x hx => or_iff_not_imp_left.2 fun hi hxB => ?_
    obtain ⟨u, hu⟩ := hfr.subset ⟨subset_closure hxB, hi⟩
    obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hx
    have h2 : (0 : ℝ) = q.2 := congrArg Prod.snd (hc.injective hu)
    exact h0 (h2.symm ▸ hq)
  let v₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hv₀ : c (v₀, 0) ∈ frontier B := hfr.symm.subset ⟨v₀, rfl⟩
  have hsplit : ∀ O : Set (EuclideanSpace ℝ (Fin 3)), c (v₀, 0) ∈ closure O →
      Disjoint O (frontier B) → ∃ v t, t ≠ 0 ∧ c (v, t) ∈ O := fun O hO hdis => by
    obtain ⟨_, ⟨⟨v, t⟩, rfl⟩, hxO⟩ := mem_closure_iff.1 hO _ hc.isOpen_range ⟨_, rfl⟩
    exact ⟨v, t, fun ht => disjoint_left.1 hdis hxO (hfr.symm.subset ⟨v, by subst ht; rfl⟩),
      hxO⟩
  obtain ⟨v₁, t₁, ht₁, h₁⟩ := hsplit (interior B)
    (by rw [hcl]; exact hB.isClosed.frontier_subset hv₀) disjoint_interior_frontier
  obtain ⟨v₂, t₂, ht₂, h₂⟩ := hsplit Bᶜ (frontier_compl B ▸ hv₀).1
    (disjoint_compl_left.mono_right hB.isClosed.frontier_subset)
  -- the sign of the inside
  obtain ⟨σ, hσ, hpos, hneg⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ v t, 0 < t → c (v, σ * t) ∈ interior B) ∧ ∀ v t, t < 0 → c (v, σ * t) ∉ B := by
    have hp := hhalf (Ioi 0) isPreconnected_Ioi (by simp)
    have hn := hhalf (Iio 0) isPreconnected_Iio (by simp)
    have hmem : ∀ v t (J : Set ℝ), t ∈ J → c (v, t) ∈ c '' (univ ×ˢ J) :=
      fun v t J ht => ⟨(v, t), ⟨mem_univ _, ht⟩, rfl⟩
    rcases hp with hp | hp <;> rcases hn with hn | hn
    · exact absurd (interior_subset (lt_or_gt_of_ne ht₂ |>.elim
        (fun h => hn (hmem _ _ _ h)) fun h => hp (hmem _ _ _ h))) h₂
    · exact ⟨1, .inl rfl, fun v t ht => hp (hmem _ _ _ (by simpa using ht)),
        fun v t ht => hn (hmem _ _ _ (by simpa using ht))⟩
    · exact ⟨-1, .inr rfl, fun v t ht => hn (hmem _ _ _ (by simpa using ht)),
        fun v t ht => hp (hmem _ _ _ (by simpa using ht))⟩
    · exact absurd (interior_subset h₁) (lt_or_gt_of_ne ht₁ |>.elim
        (fun h => hn (hmem _ _ _ h)) fun h => hp (hmem _ _ _ h))
  let e : Ioo (-1 : ℝ) 1 → ℝ := fun s => σ * s
  have he : IsOpenEmbedding e := by
    have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    exact (Homeomorph.mulLeft₀ σ hσ0).isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal
  obtain ⟨g, hg, -, hgB⟩ := KneserMilnor.exists_coordinates_ball
    (d := fun q => c (q.1, e q.2)) (hc.comp (IsOpenEmbedding.id.prodMap he)) hB isOpen_univ
    (subset_univ _) (hfr.trans (congrArg range (funext fun v => by simp [e, d])))
    (fun v s hs => hneg v s hs) fun v s hs => hpos v s hs
  refine ⟨g, hg, ?_⟩
  rw [← hfr, ← frontier_closedBall (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero,
    show closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 = g ⁻¹' B by
      rw [← hgB, preimage_image_eq _ hg.injective],
    ← hg.isOpenMap.preimage_frontier_eq_frontier_preimage hg.continuous,
    image_preimage_eq_of_subset (hB.isClosed.frontier_subset.trans
      (hgB ▸ image_subset_range _ _))]

variable {X : Type} [TopologicalSpace X]

/-- Coordinates about a ball whose sphere is inside a set, with values there or in the ball. -/
theorem exists_shrunk_chart {g : EuclideanSpace ℝ (Fin 3) → X} (hg : IsOpenEmbedding g)
    {R : Set X} (hS : g '' sphere 0 1 ⊆ interior R) :
    ∃ g' : EuclideanSpace ℝ (Fin 3) → X, IsOpenEmbedding g' ∧
      g' '' ball 0 1 = g '' ball 0 1 ∧ g' '' closedBall 0 1 = g '' closedBall 0 1 ∧
      range g' ⊆ R ∪ g '' closedBall 0 1 ∧
      ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ ∀ v, ρ < ‖v‖ → g' v ∈ R := by
  obtain ⟨ε, hε, hsub⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
      1).exists_cthickening_subset_open
    ((isOpen_ball.union (isOpen_interior.preimage hg.continuous)))
    (fun v hv => (mem_closedBall_zero_iff.1 hv).lt_or_eq.imp mem_ball_zero_iff.2 fun h =>
      hS ⟨v, mem_sphere_zero_iff_norm.2 h, rfl⟩)
  rw [cthickening_closedBall hε.le zero_le_one] at hsub
  obtain ⟨φ, hφ, hfix, hlt, -⟩ := Canon.exists_isOpenEmbedding_squeeze (n := 3) hε
  have hin : ∀ v, 1 ≤ ‖v‖ → g (φ v) ∈ interior R := fun v hv => by
    rcases hsub (mem_closedBall_zero_iff.2 (by linarith [hlt v] : ‖φ v‖ ≤ ε + 1)) with h | h
    · have hn := mem_ball_zero_iff.1 h
      rw [hφ.injective (hfix (φ v) hn.le)] at hn
      linarith
    · exact h
  have himg : ∀ T ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, (g ∘ φ) '' T = g '' T :=
    fun T hT => image_congr fun v hv => congrArg g (hfix v (mem_closedBall_zero_iff.1 (hT hv)))
  have hK : IsClosed ((g ∘ φ) ⁻¹' (interior R)ᶜ) :=
    isOpen_interior.isClosed_compl.preimage (hg.comp hφ).continuous
  obtain ⟨ρ, ⟨hρ, hρ1⟩, hball⟩ := exists_pos_lt_subset_ball one_pos hK
    fun v hv => mem_ball_zero_iff.2 (not_le.1 fun h => hv (hin v h))
  refine ⟨g ∘ φ, hg.comp hφ, himg _ ball_subset_closedBall, himg _ subset_rfl, ?_, ρ, hρ, hρ1,
    fun v hv => interior_subset (not_not.1 fun h => lt_asymm hv (mem_ball_zero_iff.1 (hball h)))⟩
  rintro _ ⟨v, rfl⟩
  rcases le_or_gt ‖v‖ 1 with h | h
  · exact .inr ⟨v, mem_closedBall_zero_iff.2 h, congrArg g (hfix v h).symm⟩
  · exact .inl (interior_subset (hin v h.le))

variable {R : Set SphereThree} {g : EuclideanSpace ℝ (Fin 3) → SphereThree}
  (hg : IsOpenEmbedding g) (hR : IsCompact R) (hman : IsTopologicalManifoldWithBoundary 3 R)
  (hcon : IsConnected R) (hS : g '' sphere 0 1 ⊆ interior R)
include hg hR hman hcon hS

/-- A manifold in the 3-sphere with a ball filled in is one, and if some of the ball was outside
it its frontier is covered by fewer connected sets. -/
theorem exists_filled (hout : ∃ x ∈ g '' ball 0 1, x ∉ R) {C : Finset (Set SphereThree)}
    (hC : ∀ s ∈ C, IsPreconnected s ∧ s ⊆ frontier R) (hcov : frontier R ⊆ ⋃₀ ↑C) :
    IsTopologicalManifoldWithBoundary 3 ↥(R ∪ g '' closedBall 0 1) ∧
      IsConnected (R ∪ g '' closedBall 0 1) ∧
      ∃ C' : Finset (Set SphereThree), C'.card < C.card ∧
        (∀ s ∈ C', IsPreconnected s ∧ s ⊆ frontier (R ∪ g '' closedBall 0 1)) ∧
        frontier (R ∪ g '' closedBall 0 1) ⊆ ⋃₀ ↑C' := by
  classical
  set M := R ∪ g '' closedBall 0 1
  have hK : IsClosed (g '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image hg.continuous).isClosed
  have hint : g '' closedBall 0 1 ⊆ interior M := by
    rintro _ ⟨v, hv, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with h | h
    · exact interior_maximal ((image_mono ball_subset_closedBall).trans subset_union_right)
        (hg.isOpenMap _ isOpen_ball) ⟨v, mem_ball_zero_iff.2 h, rfl⟩
    · exact interior_mono subset_union_left (hS ⟨v, mem_sphere_zero_iff_norm.2 h, rfl⟩)
  have hsame : M ∩ (g '' closedBall 0 1)ᶜ = R ∩ (g '' closedBall 0 1)ᶜ := by
    rw [union_inter_distrib_right, inter_compl_self, union_empty]
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have huniv : IsTopologicalManifoldWithBoundary 3 (univ : Set SphereThree) :=
    ((TopManifold.IsTopologicalManifold.of_chartedSpace_euclideanSpace (n := 3)
      (X := SphereThree)).toOther).of_homeomorph (Homeomorph.Set.univ _).symm
  refine ⟨isTopologicalManifoldWithBoundary_of_locally_eq fun x hx => ?_, ?_, ?_⟩
  · by_cases hxK : x ∈ g '' closedBall 0 1
    · exact ⟨interior M, univ, isOpen_interior, hint hxK, by
        rw [univ_inter, inter_eq_right.2 interior_subset], huniv⟩
    · exact ⟨_, R, hK.isOpen_compl, hxK, hsame, hman⟩
  · obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 3)))
      (r := 1)).2 zero_le_one
    exact hcon.union ⟨g u, interior_subset (hS ⟨u, hu, rfl⟩), u, sphere_subset_closedBall hu, rfl⟩
      (((convex_closedBall _ _).isConnected ⟨0, mem_closedBall_self zero_le_one⟩).image g
        hg.continuous.continuousOn)
  -- the frontier inside the ball is lost
  have hfrM : frontier M = frontier R ∩ (g '' closedBall 0 1)ᶜ := by
    refine Subset.antisymm (fun x hx => ⟨?_, fun h => hx.2 (hint h)⟩) ?_
    · have hxK : x ∉ g '' closedBall 0 1 := fun h => hx.2 (hint h)
      rw [hR.isClosed.frontier_eq]
      rw [(hR.isClosed.union hK).frontier_eq] at hx
      exact ⟨hx.1.resolve_right hxK, fun h => hx.2 (interior_mono subset_union_left h)⟩
    · rintro x ⟨hx, hxK⟩
      refine ⟨subset_closure (.inl (hR.isClosed.frontier_subset hx)), fun h => hx.2 ?_⟩
      exact interior_maximal ((inter_subset_inter_left _ interior_subset).trans
        (hsame.subset.trans inter_subset_left)) (isOpen_interior.inter hK.isOpen_compl) ⟨h, hxK⟩
  obtain ⟨x₀, ⟨v₀, hv₀, rfl⟩, hx₀⟩ := hout
  obtain ⟨z, hzb, hzf⟩ : (g '' ball 0 1 ∩ frontier R).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hne
    have hsplit : g '' ball 0 1 ⊆ interior R ∪ Rᶜ := fun y hy =>
      or_iff_not_imp_right.2 fun h => by_contra fun h' =>
        disjoint_left.1 hne hy ⟨subset_closure (not_not.1 h), h'⟩
    rcases (((convex_ball _ _).isPreconnected).image g hg.continuous.continuousOn).subset_or_subset
      isOpen_interior hR.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
      hsplit with h | h
    · exact hx₀ (interior_subset (h ⟨v₀, hv₀, rfl⟩))
    · obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 3)))
        (r := 1)).2 zero_le_one
      obtain ⟨w, hw, hwb⟩ := mem_closure_iff.1
        (by rw [closure_ball _ one_ne_zero]; exact sphere_subset_closedBall hu :
          u ∈ closure (ball (0 : EuclideanSpace ℝ (Fin 3)) 1))
        _ (isOpen_interior.preimage hg.continuous) (hS ⟨u, hu, rfl⟩)
      exact h ⟨w, hwb, rfl⟩ (interior_subset hw)
  have hkeep : ∀ s ∈ C, (s ∩ (g '' closedBall 0 1)ᶜ).Nonempty → s ⊆ (g '' closedBall 0 1)ᶜ :=
    fun s hs hne => by
      refine (hC s hs).1.subset_left_of_subset_union hK.isOpen_compl
        (hg.isOpenMap _ isOpen_ball)
        (disjoint_compl_left.mono_right (image_mono ball_subset_closedBall)) (fun y hy => ?_) hne
      refine or_iff_not_imp_left.2 fun h => ?_
      obtain ⟨v, hv, rfl⟩ := not_not.1 h
      exact ⟨v, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hv).lt_of_ne fun h1 =>
        ((hC s hs).2 hy).2 (hS ⟨v, mem_sphere_zero_iff_norm.2 h1, rfl⟩)), rfl⟩
  refine ⟨C.filter fun s => s ⊆ (g '' closedBall 0 1)ᶜ, ?_, fun s hs => ?_, fun y hy => ?_⟩
  · obtain ⟨s, hs, hzs⟩ := hcov hzf
    exact Finset.card_lt_card (Finset.filter_ssubset.2
      ⟨s, hs, fun h => h hzs (image_mono ball_subset_closedBall hzb)⟩)
  · obtain ⟨hs, hsK⟩ := Finset.mem_filter.1 hs
    exact ⟨(hC s hs).1, hfrM ▸ subset_inter (hC s hs).2 hsK⟩
  · rw [hfrM] at hy
    obtain ⟨s, hs, hys⟩ := hcov hy.1
    exact ⟨s, Finset.mem_filter.2 ⟨hs, hkeep s hs ⟨y, hys, hy.2⟩⟩, hys⟩

omit hR hman hcon in
/-- A loop of square one off a ball is null when the manifold with the ball filled has no
involutions, and what is off the ball is path connected. -/
theorem eq_one_of_loop_off_ball
    (hM : IsTopologicalManifoldWithBoundary 3 ↥(R ∪ g '' closedBall 0 1))
    (hMc : IsConnected (R ∪ g '' closedBall 0 1))
    (ih : ∀ (z : ↥(R ∪ g '' closedBall 0 1)) (q : FundamentalGroup _ z), q * q = 1 → q = 1) :
    IsPathConnected (R \ g '' ball 0 1) ∧
      ∀ (x : R) (l : Path x x), (∀ t, (l t : SphereThree) ∉ g '' ball 0 1) →
        FundamentalGroup.fromPath (qmk l) * FundamentalGroup.fromPath (qmk l) = 1 →
        FundamentalGroup.fromPath (qmk l) = 1 := by
  obtain ⟨g₁, hg₁, hball, -, hrange, -⟩ := exists_shrunk_chart hg hS
  let gz : EuclideanSpace ℝ (Fin 3) → ↥(R ∪ g '' closedBall 0 1) :=
    fun v => ⟨g₁ v, hrange ⟨v, rfl⟩⟩
  have hgz : IsOpenEmbedding gz := ⟨hg₁.isEmbedding.codRestrict _ _, by
    rw [show range gz = Subtype.val ⁻¹' range g₁ from Set.ext fun z =>
      ⟨fun ⟨v, hv⟩ => ⟨v, congrArg Subtype.val hv⟩, fun ⟨v, hv⟩ => ⟨v, Subtype.ext hv⟩⟩]
    exact hg₁.isOpen_range.preimage continuous_subtype_val⟩
  have hzball : ∀ z, z ∈ gz '' ball 0 1 ↔ (z : SphereThree) ∈ g '' ball 0 1 := fun z => by
    rw [← hball]
    exact ⟨fun ⟨v, hv, e⟩ => ⟨v, hv, congrArg Subtype.val e⟩,
      fun ⟨v, hv, e⟩ => ⟨v, hv, Subtype.ext e⟩⟩
  have hsub : ∀ z : ↥(R ∪ g '' closedBall 0 1), z ∈ (gz '' ball 0 1)ᶜ → (z : SphereThree) ∈ R :=
    fun z hz => z.2.elim id fun ⟨v, hv, e⟩ => by
      rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with h | h
      · exact absurd ((hzball z).2 ⟨v, mem_ball_zero_iff.2 h, e⟩) hz
      · exact e ▸ interior_subset (hS ⟨v, mem_sphere_zero_iff_norm.2 h, rfl⟩)
  have himg : Subtype.val '' (gz '' ball 0 1)ᶜ = R \ g '' ball 0 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun z hz =>
      ⟨hsub z hz, fun h => hz ((hzball z).2 h)⟩) fun z hz =>
      ⟨⟨z, .inl hz.1⟩, fun h => hz.2 ((hzball _).1 h), rfl⟩
  obtain ⟨cs, -⟩ := Manifold3.exists_smoothStructure_halfSpace
    (TopManifold.IsTopologicalManifold.ofOther hM)
  let := cs
  have : ConnectedSpace ↥(R ∪ g '' closedBall 0 1) := isConnected_iff_connectedSpace.1 hMc
  obtain ⟨hpc, hbij⟩ := bijective_map_compl_ball (𝓡∂ 3) hgz
  refine ⟨himg ▸ hpc.image continuous_subtype_val, fun x l hl hll => ?_⟩
  let inc : C(R, ↥(R ∪ g '' closedBall 0 1)) :=
    ⟨inclusion subset_union_left, continuous_inclusion subset_union_left⟩
  let back : C(↥(gz '' ball 0 1)ᶜ, R) := ⟨fun z => ⟨z.1.1, hsub z.1 z.2⟩, by fun_prop⟩
  have hmem : ∀ t, inc (l t) ∈ (gz '' ball 0 1)ᶜ := fun t h => hl t ((hzball _).1 h)
  let x' : ↥(gz '' ball 0 1)ᶜ := ⟨inc x, by simpa using hmem 0⟩
  let l' : Path x' x' := ⟨⟨fun t => ⟨inc (l t), hmem t⟩, by fun_prop⟩,
    Subtype.ext (congrArg inc l.source), Subtype.ext (congrArg inc l.target)⟩
  have h0 : FundamentalGroup.map inc x (FundamentalGroup.fromPath (qmk l)) = 1 :=
    ih _ _ (by rw [← map_mul, hll, map_one])
  have h1 : FundamentalGroup.fromPath (qmk l') = 1 := (hbij x').1 (h0.trans (map_one _).symm)
  exact (congrArg (FundamentalGroup.map back x') h1).trans (map_one _)

omit hg hR hman hcon hS in
/-- A compact connected proper submanifold of the 3-sphere whose frontier is covered by `n`
connected sets has no involutions in its group. -/
theorem eq_one_of_mul_self_sphereThree (n : ℕ) : ∀ (R : Set SphereThree), IsCompact R →
    IsTopologicalManifoldWithBoundary 3 R → IsConnected R → R ≠ univ →
    (∃ C : Finset (Set SphereThree), C.card ≤ n ∧
      (∀ s ∈ C, IsPreconnected s ∧ s ⊆ frontier R) ∧ frontier R ⊆ ⋃₀ ↑C) →
    ∀ (y : R) (q : FundamentalGroup R y), q * q = 1 → q = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro R hR hman hcon hne ⟨C, hn, hC, hcov⟩ y q hq
  obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem R).1 hne
  -- read in space from a point outside
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let e := stereographic' 3 p
  have hsrc : e.symm.source = univ := by simp [e]
  have hι : IsOpenEmbedding e.symm := e.symm.isOpenEmbedding hsrc
  have hrange : range e.symm = {p}ᶜ := by
    rw [← image_univ, ← hsrc, e.symm.image_source_eq_target]
    simp [e]
  have hRr : R ⊆ range e.symm := hrange ▸ fun x hx (h : x = p) => hp (h ▸ hx)
  set R₀ := e.symm ⁻¹' R
  have hR₀ : IsCompact R₀ := hι.isEmbedding.isCompact_preimage' hR hRr
  let η : R₀ ≃ₜ R := (hι.isEmbedding.homeomorphImage R₀).trans
    (Homeomorph.setCongr (image_preimage_eq_of_subset hRr))
  have hman₀ := TopManifold.IsTopologicalManifold.ofOther (hman.of_homeomorph η.symm)
  have : ConnectedSpace R := isConnected_iff_connectedSpace.1 hcon
  have := hman.locallyPathConnectedSpace
  have : PathConnectedSpace R := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace R₀ := η.symm.surjective.pathConnectedSpace η.symm.continuous
  by_cases hirr : Manifold3.IsIrreducible R₀
  · exact (FundamentalGroup.map_homeomorph_bijective η.symm y).1
      ((eq_one_of_mul_self_piece_in_space hR₀ hman₀ hirr
        (by rw [← map_mul, hq, map_one])).trans (map_one _).symm)
  -- a sphere with points outside on both sides
  rw [Manifold3.IsIrreducible] at hirr
  push Not at hirr
  obtain ⟨c, hc, hno⟩ := hirr
  have hc' : IsOpenEmbedding fun q => (c q : EuclideanSpace ℝ (Fin 3)) :=
    Manifold3.isOpenEmbedding_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 3)) rfl
      (fun q => ⟨OpenPartialHomeomorph.refl _, mem_univ q⟩)
      (continuous_subtype_val.comp hc.continuous) (Subtype.val_injective.comp hc.injective)
  obtain ⟨g₀, hg₀, hsph⟩ := exists_chart_of_bicollar_sphere hc'
  have hin₀ : g₀ '' sphere 0 1 ⊆ interior R₀ := hsph ▸ (range_comp_subset_range
    (fun v => (v, (0 : ℝ))) fun q => (c q : EuclideanSpace ℝ (Fin 3))).trans
      (interior_maximal (range_subset_iff.2 fun q => (c q).2) hc'.isOpen_range)
  obtain ⟨v₁, hv₁, hv₁R⟩ : ∃ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, g₀ v ∉ R₀ := by
    by_contra hall
    push Not at hall
    let f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) :=
      fun v => g₀ v
    have himg : ∀ P : EuclideanSpace ℝ (Fin 3) → Prop, (∀ v, P v → ‖v‖ ≤ 1) →
        f '' {v | P v.1} = g₀ '' {v | P v} := fun P hP => Set.ext fun z =>
      ⟨fun ⟨v, hv, h⟩ => ⟨v.1, hv, h⟩,
        fun ⟨v, hv, h⟩ => ⟨⟨v, mem_closedBall_zero_iff.2 (hP v hv)⟩, hv, h⟩⟩
    refine hno (Manifold3.exists_ball_subtype_of_range_subset
      (f := f) (hg₀.isEmbedding.comp IsEmbedding.subtypeVal) ?_ ?_ ?_)
    · rw [himg (fun v => ‖v‖ < 1) fun v hv => hv.le]
      exact hg₀.isOpenMap _ (isOpen_lt continuous_norm continuous_const)
    · rw [himg (fun v => ‖v‖ = 1) fun v hv => hv.le, ← range_comp,
        show {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ = 1} = sphere 0 1 by ext; simp]
      exact hsph
    · rintro _ ⟨⟨v, hv⟩, rfl⟩
      rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with h | h
      · exact hall v (mem_ball_zero_iff.2 h)
      · exact interior_subset (hin₀ ⟨v, mem_sphere_zero_iff_norm.2 h, rfl⟩)
  set g := e.symm ∘ g₀
  have hg : IsOpenEmbedding g := hι.comp hg₀
  have hS : g '' sphere 0 1 ⊆ interior R := by
    rw [image_comp]
    refine (image_mono hin₀).trans (interior_maximal ?_ (hι.isOpenMap _ isOpen_interior))
    exact (image_mono interior_subset).trans (image_preimage_subset _ _)
  obtain ⟨k, hk, -, hkb, hks⟩ := KneserMilnor.exists_ball_compl (Homeomorph.refl _) hg
  have hkS : k '' sphere 0 1 ⊆ interior R := hks ▸ hS
  have hkball : k '' ball 0 1 = (g '' closedBall 0 1)ᶜ := by
    rw [show ball (0 : EuclideanSpace ℝ (Fin 3)) 1 = closedBall 0 1 \ sphere 0 1 from
      closedBall_sdiff_sphere.symm, image_sdiff hk.injective, hkb, hks, ← ball_union_sphere,
      image_union, compl_union, sdiff_eq]
  -- both fillings have smaller frontier
  have key : ∀ {f : EuclideanSpace ℝ (Fin 3) → SphereThree}, IsOpenEmbedding f →
      f '' sphere 0 1 ⊆ interior R → ∀ x₀ ∈ f '' ball 0 1, x₀ ∉ R →
      (∃ x₁ ∉ f '' closedBall 0 1, x₁ ∉ R) →
      IsPathConnected (R \ f '' ball 0 1) ∧
        ∀ (x : R) (l : Path x x), (∀ t, (l t : SphereThree) ∉ f '' ball 0 1) →
          FundamentalGroup.fromPath (qmk l) * FundamentalGroup.fromPath (qmk l) = 1 →
          FundamentalGroup.fromPath (qmk l) = 1 := by
    intro f hf hfS x₀ hx₀ hx₀R ⟨x₁, hx₁, hx₁R⟩
    obtain ⟨hm, hc, C', hlt, hC', hcov'⟩ := exists_filled hf hR hman hcon hfS ⟨x₀, hx₀, hx₀R⟩
      hC hcov
    exact eq_one_of_loop_off_ball hf hfS hm hc (IH C'.card (hlt.trans_le hn) _
      (hR.union ((isCompact_closedBall 0 1).image hf.continuous)) hm hc
      (fun h => (h.symm.subset (mem_univ x₁)).elim hx₁R hx₁) ⟨C', le_rfl, hC', hcov'⟩)
  have hx₁ : g v₁ ∈ g '' ball 0 1 := mem_image_of_mem g hv₁
  have hpK : p ∉ g '' closedBall 0 1 := fun ⟨v, _, h⟩ =>
    (hrange.subset ⟨g₀ v, rfl⟩ : e.symm (g₀ v) ∈ ({p}ᶜ : Set _)) h
  obtain ⟨hGpc, hG⟩ := key hg hS _ hx₁ hv₁R ⟨p, hpK, hp⟩
  obtain ⟨hKpc, hK⟩ := key hk hkS p (hkball.symm.subset hpK) hp
    ⟨g v₁, fun h => (hkb.subset h) hx₁, hv₁R⟩
  -- the involution is conjugate to a loop on one side
  obtain ⟨g₁, hg₁, hball, hcball, hrange₁, ρ, hρ, hρ1, hρR⟩ := exists_shrunk_chart hg hS
  let gz : EuclideanSpace ℝ (Fin 3) → ↥(R ∪ g '' closedBall 0 1) :=
    fun v => ⟨g₁ v, hrange₁ ⟨v, rfl⟩⟩
  have hgz : IsOpenEmbedding gz := ⟨hg₁.isEmbedding.codRestrict _ _, by
    rw [show range gz = Subtype.val ⁻¹' range g₁ from Set.ext fun z =>
      ⟨fun ⟨v, hv⟩ => ⟨v, congrArg Subtype.val hv⟩, fun ⟨v, hv⟩ => ⟨v, Subtype.ext hv⟩⟩]
    exact hg₁.isOpen_range.preimage continuous_subtype_val⟩
  have hzimg : ∀ T, ∀ z, z ∈ gz '' T ↔ (z : SphereThree) ∈ g₁ '' T := fun T z =>
    ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, congrArg Subtype.val h⟩,
      fun ⟨v, hv, h⟩ => ⟨v, hv, Subtype.ext h⟩⟩
  set A : Set ↥(R ∪ g '' closedBall 0 1) := Subtype.val ⁻¹' R
  let a : A ≃ₜ R :=
    { toFun := fun z => ⟨z.1.1, z.2⟩
      invFun := fun z => ⟨⟨z.1, .inl z.2⟩, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hout : (gz '' ball 0 1)ᶜ ⊆ A := fun z hz => z.2.elim id fun ⟨v, hv, h⟩ => by
    rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with h' | h'
    · exact absurd ((hzimg _ z).2 (hball.symm ▸ ⟨v, mem_ball_zero_iff.2 h', h⟩)) hz
    · show (z : SphereThree) ∈ R
      exact h ▸ interior_subset (hS ⟨v, mem_sphere_zero_iff_norm.2 h', rfl⟩)
  have hSp : IsPathConnected (gz '' ball 0 1)ᶜ := by
    rw [Topology.IsInducing.subtypeVal.isPathConnected_iff]
    convert hGpc using 1
    refine Subset.antisymm (image_subset_iff.2 fun z hz =>
      ⟨hout hz, fun h => hz ((hzimg _ z).2 (hball.symm ▸ h))⟩) fun z hz =>
      ⟨⟨z, .inl hz.1⟩, fun h => hz.2 (hball ▸ (hzimg _ _).1 h), rfl⟩
  have hUp : IsPathConnected (Subtype.val ⁻¹' (gz '' closedBall 0 1) : Set A) := by
    rw [(IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).isInducing.isPathConnected_iff]
    convert hKpc using 1
    ext z
    rw [hkball, sdiff_compl]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, hcball.subset ((hzimg _ _).1 hw)⟩
    · rintro ⟨hzR, hz⟩
      exact ⟨⟨⟨z, .inl hzR⟩, hzR⟩, (hzimg _ _).2 (hcball.symm ▸ hz), rfl⟩
  obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 3)))
    (r := 1)).2 zero_le_one
  have hu1 : ρ < ‖u‖ := by rwa [mem_sphere_zero_iff_norm.1 hu]
  let x : A := ⟨gz u, hρR u hu1⟩
  have hxO : (x : ↥(R ∪ g '' closedBall 0 1)) ∈ (gz '' ball 0 1)ᶜ := fun ⟨v, hv, h⟩ =>
    (mem_ball.1 (hgz.injective h ▸ hv)).ne (mem_sphere.1 hu)
  have hAc : IsConnected A := isConnected_iff_connectedSpace.2
    (a.symm.surjective.connectedSpace a.symm.continuous)
  have hA : IsCompact A := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 subset_union_left]
    exact hR
  have hcentre : ∀ r : FundamentalGroup A x, r * r = 1 → r = 1 := fun r hr => by
    obtain ⟨h, l, hl, rfl, hll⟩ := exists_conj_loop_of_involution hgz hA hAc
      (hman.of_homeomorph a.symm) hρ hρ1 (fun v hv => hρR v hv) hout hUp hSp
      ⟨u, sphere_subset_closedBall hu, rfl⟩ hxO hr
    have hmap : FundamentalGroup.map (a : C(A, R)) x (FundamentalGroup.fromPath (qmk l)) = 1 := by
      have hsq := congrArg (FundamentalGroup.map (a : C(A, R)) x) hll
      rw [map_mul, map_one] at hsq
      rcases hl with hl | hl
      · refine hK (a x) (l.map a.continuous) (fun t ht => ?_) hsq
        have := hcball ▸ (hzimg _ _).1 (hl ⟨t, rfl⟩)
        exact (hkball ▸ ht : _) this
      · exact hG (a x) (l.map a.continuous)
          (fun t ht => hl ⟨t, rfl⟩ ((hzimg _ _).2 (hball.symm ▸ ht))) hsq
    rw [(FundamentalGroup.map_homeomorph_bijective a x).1 (hmap.trans (map_one _).symm), mul_one,
      mul_inv_cancel]
  let σ := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y (a x)
  refine σ.injective ((FundamentalGroup.map_homeomorph_bijective a.symm (a x)).1
    ((hcentre _ ?_).trans (map_one _).symm) |>.trans (map_one σ).symm)
  have h2 := congrArg (FundamentalGroup.map (a.symm : C(R, A)) (a x)) (congrArg σ hq)
  rw [map_mul, map_mul, map_one, map_one] at h2
  exact h2

omit hg hR hman hcon hS in
/-- **No involutions in the group of a compact manifold in space**, irreducible or not. -/
theorem eq_one_of_mul_self_in_space {M : Type} [TopologicalSpace M] [CompactSpace M]
    (hman : TopManifold.IsTopologicalManifold 3 M)
    (hemb : ∃ e : M → EuclideanSpace ℝ (Fin 3), IsEmbedding e)
    (p : M) (g : FundamentalGroup M p) (hg : g * g = 1) : g = 1 := by
  classical
  obtain ⟨e, he⟩ := hemb
  have := hman.toOther.locallyPathConnectedSpace
  set K := connectedComponent p
  have hK : IsClopen K := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  refine NormalSurfaces.Haken.Hierarchy.eq_one_of_mul_self_of_isClopen_range
    (j := (⟨Subtype.val, continuous_subtype_val⟩ : C(K, M))) IsEmbedding.subtypeVal
    (by simpa using hK) (fun y q hq => ?_) ⟨⟨p, mem_connectedComponent⟩, rfl⟩ hg
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.1.isCompact
  have : ConnectedSpace K := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hKman := hman.toOther.of_isOpenEmbedding hK.2.isOpenEmbedding_subtypeVal
  let f : K → EuclideanSpace ℝ (Fin 3) := e ∘ Subtype.val
  have hf : IsEmbedding f := he.comp IsEmbedding.subtypeVal
  let R₀ := range f
  have hR₀ : IsCompact R₀ := isCompact_range hf.continuous
  let j : K → SphereThree := toSphereThree ∘ f
  have hj : IsEmbedding j := isOpenEmbedding_toSphereThree.isEmbedding.comp hf
  let η : K ≃ₜ range j := hj.toHomeomorph
  have hfr : frontier (range j) = toSphereThree '' frontier R₀ := by
    rw [show R₀ = toSphereThree ⁻¹' range j by
      rw [range_comp, preimage_image_eq _ isOpenEmbedding_toSphereThree.injective],
      ← isOpenEmbedding_toSphereThree.isOpenMap.preimage_frontier_eq_frontier_preimage
        isOpenEmbedding_toSphereThree.continuous, image_preimage_eq_of_subset]
    exact (isCompact_range hj.continuous).isClosed.frontier_subset.trans
      (range_comp_subset_range _ _)
  have hB := (hKman.of_homeomorph hf.toHomeomorph)
  have hbd := image_manifoldBoundary_eq_frontier (n := 3) finrank_euclideanSpace_fin hR₀.isClosed
  set B := manifoldBoundary 3 (range f)
  have : CompactSpace B := isCompact_iff_compactSpace.1 (IsEmbedding.subtypeVal.isCompact_iff.2
    (hbd ▸ hR₀.of_isClosed_subset isClosed_frontier hR₀.isClosed.frontier_subset))
  have hBman := (TopManifold.IsTopologicalManifold.ofOther hB).isTopologicalManifold_boundary
  rw [(TopManifold.IsTopologicalManifold.ofOther hB).boundary_eq_other] at hBman
  have := hBman.toOther.finite_connectedComponents
  let _ : Fintype (ConnectedComponents B) := Fintype.ofFinite _
  let F : B → SphereThree := fun b => toSphereThree b.1.1
  refine (FundamentalGroup.map_homeomorph_bijective η y).1 ((eq_one_of_mul_self_sphereThree _
    (range j) (isCompact_range hj.continuous) (hKman.of_homeomorph η)
    (isConnected_range hj.continuous) (fun h => ?_)
    ⟨Finset.univ.image fun k : ConnectedComponents B => F '' (ConnectedComponents.mk ⁻¹' {k}),
      le_rfl, fun s hs => ?_, fun z hz => ?_⟩ _ _
    (by rw [← map_mul, hq, map_one])).trans (map_one _).symm)
  · obtain ⟨w, hw⟩ := h.symm.subset (mem_univ SphereThree.northPole)
    exact range_toSphereThree.subset ⟨f w, rfl⟩ hw
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe k
    rw [connectedComponents_preimage_singleton]
    refine ⟨isPreconnected_connectedComponent.image _ (isOpenEmbedding_toSphereThree.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).continuousOn, ?_⟩
    rintro _ ⟨b', -, rfl⟩
    exact hfr.symm.subset ⟨_, hbd.subset ⟨b'.1, b'.2, rfl⟩, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := hfr.subset hz
    obtain ⟨b, hb, rfl⟩ := hbd.symm.subset hw
    exact ⟨_, Finset.mem_coe.2 (Finset.mem_image.2 ⟨ConnectedComponents.mk ⟨b, hb⟩,
      Finset.mem_univ _, rfl⟩), ⟨b, hb⟩, rfl, rfl⟩

end LowDimensionalTopology.Tower
