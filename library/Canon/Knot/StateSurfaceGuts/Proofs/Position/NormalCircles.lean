/-
Bands straightened against discs without circles.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalCircles.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular

/-!
# Removing the circles of straight bands

Bands straight against a disc system in a pared manifold meet the discs in arcs and circles.  An
isotopy with compact support in the interior, away from the arcs, removes the circles; the bands
stay straight, since near the arcs nothing moves.

Route: in the interior the discs and the bands cross in the circles off the arcs, the circles die
in the discs and the bands are injective on fundamental groups, so the engine of null circles
applies.

## Main results

* `SkeinStructure.Guts.exists_isotopy_of_isIsotopicToIdRel`
* `SkeinStructure.Guts.IsBandFamily.exists_circles_removed`
-/

open Set Metric Function Topology
open Canon (HasPlaneCharts IsIsotopicToIdRel)
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type} [TopologicalSpace X] {P : Set X} {m : ℕ}

/-- A homeomorphism that fixes a point keeps it in or out of an image. -/
private theorem mem_image_of_fixed_iff {T : Set X} {e : X ≃ₜ X} {x : X} (hx : e x = x) :
    x ∈ e '' T ↔ x ∈ T := by
  conv_lhs => rw [← hx]
  exact e.injective.mem_set_image

/-- An isotopy relative to a set of a compact Hausdorff space, read stage by stage. -/
theorem exists_isotopy_of_isIsotopicToIdRel [T2Space X] [CompactSpace X] {A : Set X} {f : X ≃ₜ X}
    (hf : IsIsotopicToIdRel A f) :
    ∃ h : I → X ≃ₜ X, Continuous (fun p : I × X => h p.1 p.2) ∧ h 0 = Homeomorph.refl X ∧
      h 1 = f ∧ ∀ t, ∀ x ∈ A, h t x = x := by
  obtain ⟨K, hK, hKA⟩ := hf.exists_homotopy
  refine ⟨fun t => Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (hK t)) (K.continuous.comp (continuous_const.prodMk continuous_id)),
    K.continuous, Homeomorph.ext fun x => K.apply_zero x, Homeomorph.ext fun x => K.apply_one x,
    hKA⟩

/-- The middle discs in the interior are simply connected. -/
theorem DiscSystem.nullhomotopic_middle (hN : IsOpen (TopManifold.boundary 3 X)ᶜ)
    (D : DiscSystem P m)
    (γ : C(Circle, (Subtype.val ⁻¹' D.middle : Set ↥(TopManifold.boundary 3 X)ᶜ))) :
    γ.Nullhomotopic := by
  obtain ⟨-, Φ, -, -, -⟩ := D.exists_interior_discs hN
  let δ : C(Circle, Σ _ : Fin m, ball (0 : ℂ) 1) := (Φ.symm : C(_, _)).comp γ
  obtain ⟨i, hi⟩ : ∃ i, ∀ u, (δ u).1 = i := by
    refine ⟨(δ 1).1, fun u => ?_⟩
    exact PreconnectedSpace.constant inferInstance (f := fun u => (δ u).1)
      ((continuous_sigma fun i => continuous_const).comp δ.continuous)
  have : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  have hδ' : Continuous fun u => (δ u).2 :=
    (continuous_sigma fun _ : Fin m => continuous_id).comp δ.continuous
  let pt : C(Circle, ball (0 : ℂ) 1) := ⟨fun u => (δ u).2, hδ'⟩
  let emb : C(ball (0 : ℂ) 1, (Subtype.val ⁻¹' D.middle : Set ↥(TopManifold.boundary 3 X)ᶜ)) :=
    (Φ : C(_, _)).comp (⟨fun z => ⟨i, z⟩,
      @continuous_sigmaMk _ (fun _ : Fin m => ball (0 : ℂ) 1) _ i⟩ :
        C(ball (0 : ℂ) 1, Σ _ : Fin m, ball (0 : ℂ) 1))
  have h : γ = emb.comp pt := ContinuousMap.ext fun u => by
    show γ u = Φ ⟨i, (δ u).2⟩
    rw [show (⟨i, (δ u).2⟩ : Σ _ : Fin m, ball (0 : ℂ) 1) = δ u from Sigma.ext (hi u).symm HEq.rfl]
    exact (Φ.apply_symm_apply _).symm
  rw [h]
  exact ((id_nullhomotopic _).comp_left pt).comp_right emb

/-- **Circles removed.** An isotopy fixing the boundary makes straight bands straight with arcs
alone. -/
theorem IsBandFamily.exists_circles_removed (hX : IsPared P) (D : DiscSystem P m) {k l : ℕ}
    {a : Fin k → C(Circle × I, X)} {q : Fin l → C(I × I, X)} (H : IsBandFamily P a q)
    (hS : D.IsStraight (bandUnion a q)) :
    ∃ h : I → X ≃ₜ X, KeepsSet P h ∧ (∀ t, ∀ x ∈ TopManifold.boundary 3 X, h t x = x) ∧
      D.IsStraight (h 1 '' bandUnion a q) ∧
      D.arcPart (h 1 '' bandUnion a q) = h 1 '' bandUnion a q ∩ D.middle := by
  classical
  have := hX.t2Space
  have := hX.compactSpace
  have hsub := hX.subset_boundary
  have hN := isOpen_compl_boundary hX.isManifold
  obtain ⟨ε, hε, hwidth⟩ := hS.exists_width
  choose na nb α γ hα hγ hαα hγγ hαγ hend hcirc htr using hS.arcs
  let A : Fin m → Set (closedBall (0 : ℂ) 1) := fun i => ⋃ j, range (α i j)
  choose κ hκ hκ1 hκd hκ0 hκr using fun i =>
    exists_circle_annuli (hγ i) (hγγ i) (hαγ i) (hcirc i)
  have hZ : ∀ i z, D.slab i (z, 0) ∈ bandUnion a q ↔ z ∈ A i ∨ ∃ j u, κ i j (u, 0) = z := fun i z => by
    rw [show D.slab i (z, 0) ∈ bandUnion a q ↔ z ∈ A i ∪ ⋃ j, range (γ i j) from
      Set.ext_iff.1 (htr i) z, mem_union]
    refine or_congr Iff.rfl (mem_iUnion.trans (exists_congr fun j => ?_))
    rw [← hκr i j]
    rfl
  have hκA : ∀ i j u, κ i j (u, 0) ∉ A i := fun i j u h => by
    obtain ⟨j', hj'⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hαγ i j' j) hj' ((hκr i j).le ⟨u, rfl⟩)
  obtain ⟨C, hC⟩ := exists_crossing hX.isManifold hsub D H hε hwidth hκ hκ1 hκd hκA
    (fun i j p hp => hκ0 i j p ((Set.ext_iff.1 (htr i) _).1 hp)) hZ
  set N : Set X := (TopManifold.boundary 3 X)ᶜ
  set S : Set ↥N := Subtype.val ⁻¹' D.middle
  set T : Set ↥N := Subtype.val ⁻¹' bandUnion a q
  set G₀ : Set X := ⋃ i, (fun z => D.slab i (z, 0)) '' A i with hG₀
  set G : Set ↥N := Subtype.val ⁻¹' G₀
  have hslab : ∀ i, Continuous fun z => D.slab i (z, 0) := fun i =>
    (D.isOpenEmbedding_slab i).continuous.comp (continuous_id.prodMk continuous_const)
  have hAc : ∀ i, IsCompact (A i) := fun i =>
    isCompact_iUnion fun j => isCompact_range (α i j).continuous
  have hG₀c : IsCompact G₀ := isCompact_iUnion fun i => (hAc i).image (hslab i)
  have hG₀T : ∀ x ∈ G₀, x ∈ bandUnion a q ∧ x ∈ D.middle := fun x hx => by
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx
    exact ⟨(hZ i z).2 (.inl hz), DiscSystem.slab_mem_middle_iff.2 rfl⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥N := by
    have hch : ∀ x : ↥N, ∃ e : OpenPartialHomeomorph ↥N (EuclideanSpace ℝ (Fin 3)), x ∈ e.source := by
      intro x
      obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)),
          (x : X) ∈ Ψ.source := not_not.1 ((hX.isManifold.mem_boundary_iff x).not.1 x.2)
      have : Nonempty ↥N := ⟨x⟩
      exact ⟨(hN.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans Ψ, by simpa using hΨ⟩
    choose e he using hch
    exact { atlas := range e, chartAt := e, mem_chart_source := he,
            chart_mem_atlas := mem_range_self }
  have hSch : HasPlaneCharts S := fun x => by
    obtain ⟨-, Φ, -, -, -⟩ := D.exists_interior_discs hN
    set w := Φ.symm x
    have hj : IsOpenEmbedding (fun z : ball (0 : ℂ) 1 => Φ ⟨w.1, z⟩) :=
      Φ.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk
    have : Nonempty (ball (0 : ℂ) 1) := ⟨w.2⟩
    refine ⟨(hj.toOpenPartialHomeomorph _).symm.trans
      (isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _), ?_⟩
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target, IsOpenEmbedding.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ]
    exact ⟨w.2, Φ.apply_symm_apply x⟩
  have hTch : HasPlaneCharts T := (H.exists_interior_collar hX.isManifold hsub).1
  have hB : IsClosed (bandUnion a q) :=
    ((isClosed_iUnion_of_finite fun i => (isCompact_range (a i).continuous).isClosed).union
      (isClosed_iUnion_of_finite fun j => (isCompact_range (q j).continuous).isClosed))
  -- the arcs run out of every compact set
  have hGout : ∀ x ∈ G, ∃ B ⊆ G, x ∈ B ∧ IsPreconnected B ∧ ∀ K, IsCompact K → ¬ B ⊆ K := by
    intro x hx
    obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.1 hx
    obtain ⟨j, s₀, rfl⟩ := mem_iUnion.1 hz
    set U : Set I := {s | (0 : ℝ) < s ∧ (s : ℝ) < 1}
    have hoff : ∀ s, D.slab i (α i j s, 0) ∈ N ↔ s ∈ U := fun s => by
      show _ ∉ TopManifold.boundary 3 X ↔ _
      rw [D.slab_mem_boundary_iff, hend i j s, not_or]
      exact ⟨fun h => ⟨s.2.1.lt_of_ne fun e => h.1 (Subtype.ext e.symm),
          s.2.2.lt_of_ne fun e => h.2 (Subtype.ext e)⟩,
        fun h => ⟨fun e => h.1.ne' (congrArg Subtype.val e), fun e => h.2.ne (congrArg Subtype.val e)⟩⟩
    let F : U → ↥N := fun s => ⟨D.slab i (α i j s, 0), (hoff _).2 s.2⟩
    have hF : Continuous F :=
      (((hslab i).comp (α i j).continuous).comp continuous_subtype_val).subtype_mk _
    have hUc : IsPreconnected U := by
      rw [← IsInducing.subtypeVal.isPreconnected_image,
        show Subtype.val '' U = Ioo (0 : ℝ) 1 from ?_]
      · exact isPreconnected_Ioo
      ext t
      exact ⟨fun ⟨s, hs, e⟩ => e ▸ hs, fun ht => ⟨⟨t, ht.1.le, ht.2.le⟩, ht, rfl⟩⟩
    have := Subtype.preconnectedSpace hUc
    have hzx' : D.slab i (α i j s₀, 0) = x := hzx
    refine ⟨range F, ?_, ⟨⟨s₀, (hoff s₀).1 (by rw [hzx']; exact x.2)⟩, Subtype.ext hzx'⟩,
      isPreconnected_range hF, fun K hK hsubK => ?_⟩
    · rintro _ ⟨s, rfl⟩
      exact mem_iUnion.2 ⟨i, _, mem_iUnion.2 ⟨j, mem_range_self _⟩, rfl⟩
    have hcl : IsClosed ((fun s => D.slab i (α i j s, 0)) ⁻¹' (Subtype.val '' K)) :=
      (hK.image continuous_subtype_val).isClosed.preimage ((hslab i).comp (α i j).continuous)
    have h0 : (0 : I) ∈ closure U := by
      rw [closure_subtype, show Subtype.val '' U = Ioo (0 : ℝ) 1 from ?_, closure_Ioo zero_ne_one]
      · exact ⟨le_rfl, zero_le_one⟩
      ext t
      exact ⟨fun ⟨s, hs, e⟩ => e ▸ hs, fun ht => ⟨⟨t, ht.1.le, ht.2.le⟩, ht, rfl⟩⟩
    obtain ⟨y, -, hy⟩ := closure_minimal (t := (fun s => D.slab i (α i j s, 0)) ⁻¹' (Subtype.val '' K))
      (fun s hs => ⟨F ⟨s, hs⟩, hsubK (mem_range_self _), rfl⟩) hcl h0
    have hy' : (y : X) = D.slab i (α i j 0, 0) := hy
    exact lt_irrefl (0 : ℝ) ((hoff 0).1 (by rw [← hy']; exact y.2)).1
  obtain ⟨K, ψ, hK, hKG, hψ, hgood⟩ := exists_push_circles (N := ↥N)
    (isIrreducible_compl_boundary hX.isManifold hX.isIrreducible) (S := S) (T := T) (G := G)
    hSch hTch (hB.preimage continuous_subtype_val) (hG₀c.isClosed.preimage continuous_subtype_val)
    (fun x hx => (hG₀T _ hx).2) (fun x hx => (hG₀T _ hx).1) hGout
    (fun x hx => H.not_isCompact_connectedComponentIn hsub hx)
    (fun γ' _ => D.nullhomotopic_middle hN γ') (H.discsRetreat hsub) C hC
  obtain ⟨F, hF, hFin, hFout⟩ :=
    hψ.exists_extend (j := (Subtype.val : ↥N → X)) hN.isOpenEmbedding_subtypeVal hK subset_rfl
  obtain ⟨h, hc, h0, h1, hfix⟩ := exists_isotopy_of_isIsotopicToIdRel hF
  have hfix' : ∀ t, ∀ x, x ∉ Subtype.val '' K → h t x = x := fun t x hx => hfix t x (.inl hx)
  have hbd : ∀ t, ∀ x ∈ TopManifold.boundary 3 X, h t x = x := fun t x hx => hfix' t x
    fun ⟨y, _, hy⟩ => y.2 (hy.symm ▸ hx)
  have hkeep : KeepsSet P h := ⟨hc, h0, fun t => by
    rw [image_congr fun x hx => hbd t x (hsub hx), image_id']⟩
  set T' := h 1 '' bandUnion a q
  -- the meetings with the middle discs are the arcs
  have hmid : ∀ i z, D.slab i (z, 0) ∈ T' ↔ z ∈ A i := by
    intro i z
    by_cases hb : D.slab i (z, 0) ∈ TopManifold.boundary 3 X
    · rw [mem_image_of_fixed_iff (hbd 1 _ hb), hZ]
      refine or_iff_left fun ⟨j, u, hz⟩ => ?_
      have := (D.slab_mem_boundary_iff i _).1 hb
      exact (hκ1 i j (u, 0)).ne (hz ▸ this)
    · set x : ↥N := ⟨_, hb⟩
      have hxS : x ∈ S := DiscSystem.slab_mem_middle_iff.2 rfl
      have e : D.slab i (z, 0) ∈ T' ↔ x ∈ ψ '' T := by
        constructor
        · rintro ⟨y, hy, hyx⟩
          have hyN : y ∈ N := fun hyb => hb (hyx ▸ (hbd 1 y hyb).symm ▸ hyb)
          refine ⟨⟨y, hyN⟩, hy, Subtype.ext ?_⟩
          show _ = D.slab i (z, 0)
          rw [← hyx, h1]
          exact (hFin ⟨y, hyN⟩).symm
        · rintro ⟨y, hy, hyx⟩
          refine ⟨y, hy, ?_⟩
          rw [h1, hFin, hyx]
      have e' : x ∈ ψ '' T ↔ x ∈ G :=
        ⟨fun h => hgood.subset ⟨hxS, h⟩, fun h => (hgood.superset h).2⟩
      rw [e, e']
      show D.slab i (z, 0) ∈ G₀ ↔ _
      refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, z, h, rfl⟩⟩
      obtain ⟨i', z', hz', he⟩ := mem_iUnion.1 h
      have he' : D.slab i' (z', 0) = D.slab i (z, 0) := he
      obtain ⟨rfl, heq⟩ := DiscSystem.eq_of_slab_eq he'
      exact (Prod.mk.inj heq).1 ▸ hz'
  -- near the arcs nothing moves
  have hband : IsClosed T' := (h 1).isClosedMap _ hB
  have hKx : IsClosed (Subtype.val '' K : Set X) := (hK.image continuous_subtype_val).isClosed
  have hnear : ∀ i, ∃ δ > (0 : ℝ), ∀ z t, |t| ≤ δ →
      (D.slab i (z, t) ∈ T' ↔ z ∈ A i) := by
    intro i
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    set U : Set SlabModel := {p | D.slab i p ∉ Subtype.val '' K ∧ p.1 ∉ ⋃ j, range (γ i j)}
    have hU : IsOpen U := (hKx.isOpen_compl.preimage (D.isOpenEmbedding_slab i).continuous).inter
      ((isClosed_iUnion_of_finite fun j => (isCompact_range (γ i j).continuous).isClosed).isOpen_compl
        |>.preimage continuous_fst)
    have hAU : A i ×ˢ ({0} : Set ℝ) ⊆ U := by
      rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
      refine ⟨fun ⟨y, hy, hyx⟩ => hKG hy (mem_iUnion.2 ⟨i, z, hz, hyx.symm⟩), fun h => ?_⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      obtain ⟨j', hj'⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hαγ i j j') hj hj'
    set bad : Set SlabModel := D.slab i ⁻¹' T' ∩ Uᶜ
    have hbad : IsClosed bad :=
      (hband.preimage (D.isOpenEmbedding_slab i).continuous).inter hU.isClosed_compl
    have hoff : (univ : Set (closedBall (0 : ℂ) 1)) ×ˢ ({0} : Set ℝ) ⊆ badᶜ := by
      rintro ⟨z, t⟩ ⟨-, rfl : t = 0⟩ ⟨hzT, hzU⟩
      exact hzU (hAU ⟨(hmid i z).1 hzT, rfl⟩)
    obtain ⟨V₁, W₁, -, hW₁, hV₁, h0W₁, hbox⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hbad.isOpen_compl hoff
    obtain ⟨V₂, W₂, -, hW₂, hV₂, h0W₂, hbox'⟩ :=
      generalized_tube_lemma (hAc i) isCompact_singleton hU hAU
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hW₁.inter hW₂) 0 ⟨h0W₁ rfl, h0W₂ rfl⟩
    refine ⟨min (δ / 2) ε, lt_min (by linarith) hε, fun z t ht => ?_⟩
    have htW : t ∈ W₁ ∩ W₂ := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      linarith [min_le_left (δ / 2) ε])
    have hin : (z, t) ∈ U → (D.slab i (z, t) ∈ T' ↔ z ∈ A i) := fun hzt => by
      rw [mem_image_of_fixed_iff (hfix' 1 _ hzt.1), hwidth i z t (ht.trans (min_le_right _ _)), hZ]
      refine or_iff_left fun ⟨j, u, hz⟩ => hzt.2 (mem_iUnion.2 ⟨j, ?_⟩)
      exact (hκr i j).le ⟨u, hz⟩
    refine ⟨fun h' => ?_, fun h' => (hin (hbox' ⟨hV₂ h', htW.2⟩)).2 h'⟩
    by_cases hzt : (z, t) ∈ U
    · exact (hin hzt).1 h'
    · exact absurd ⟨h', hzt⟩ (hbox ⟨hV₁ (mem_univ z), htW.1⟩)
  choose δ hδ hδ' using hnear
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ : ∃ δ₀ > (0 : ℝ), ∀ i, δ₀ ≤ δ i := by
    rcases Finset.univ.eq_empty_or_nonempty (α := Fin m) with he | hne
    · exact ⟨1, one_pos, fun i => absurd (Finset.mem_univ i) (he ▸ Finset.notMem_empty i)⟩
    obtain ⟨i₀, -, h⟩ := Finset.univ.exists_min_image δ hne
    exact ⟨δ i₀, hδ i₀, fun i => h i (Finset.mem_univ i)⟩
  refine ⟨h, hkeep, hbd, ⟨fun i z hz h0 h' => ?_, ⟨δ₀, hδ₀, fun i z t ht => ?_⟩, fun i => ?_⟩, ?_⟩
  · exact hS.notMem_corner i z hz h0
      ((mem_image_of_fixed_iff (hbd 1 _ ((D.slab_mem_boundary_iff i _).2 hz))).1 h')
  · rw [hδ' i z t (ht.trans (hδ₀' i)), hmid]
  · refine ⟨na i, 0, α i, Fin.elim0, hα i, fun j => j.elim0, hαα i, fun j => j.elim0,
      fun _ j => j.elim0, hend i, fun j => j.elim0, ?_⟩
    ext z
    simp only [iUnion_of_empty, union_empty]
    exact hmid i z
  · refine subset_antisymm (fun x hx => hx.1) fun x hx => ⟨hx, ?_⟩
    obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hx.2
    obtain rfl : t = 0 := ht
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 ((hmid i z).1 hx.1)
    refine ⟨D.slab i (α i j 0, 0), ?_, (D.slab_mem_boundary_iff i _).2 ((hend i j 0).2 (.inl rfl))⟩
    refine (isPreconnected_range ((hslab i).comp (α i j).continuous)).subset_connectedComponentIn
      ⟨s, rfl⟩ ?_ ⟨0, rfl⟩
    rintro _ ⟨s', rfl⟩
    exact ⟨(hmid i _).2 (mem_iUnion.2 ⟨j, mem_range_self s'⟩), DiscSystem.slab_mem_middle_iff.2 rfl⟩

end SkeinStructure.Guts

end
