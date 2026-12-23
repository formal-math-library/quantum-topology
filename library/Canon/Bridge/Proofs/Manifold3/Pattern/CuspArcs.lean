/-
No arcs of a lifted rim across a kept strip.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.CuspPieces

/-!
# No arcs across a kept strip

Let a nontrivial element keep a lifted cusp component and a lifted piece beside the surface that
reaches it.  A lifted surface that met a side of the component would cross the strip in a compact
set from edge to edge.  Near the point where its rim leaves the cusp part both of its sides are on
the edge, so the two rays of the edge are on different sides.  But the piece reaches over the
crossing, or the far translates of the crossing are in its closure on both rays.

## Main results

* `Manifold3.Pattern.MeetsCusp.isPreconnected_component_inter_region`: one component in a region.
* `Manifold3.Pattern.MeetsCusp.add_zsmul_mem_pull_region`: a kept region moves along.
* `Manifold3.Pattern.MeetsCusp.forall_not_mem_side`: no arcs.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Filter Function Topology TopManifold Canon
open scoped Pointwise

namespace Manifold3.Pattern.MeetsCusp

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X} {C : TwoSidedCut X}
  {K D : Set X} (h : MeetsCusp C p K D) (hp : IsUniversalCover p) (w₀ : W)
  [LocallyPathConnectedSpace W] [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  {w : W} (χ : CuspPlane p (connectedComponentIn (p ⁻¹' K) w) D (closure (boundary 3 X \ K)))

include h in
/-- **One component in a region.** -/
theorem isPreconnected_component_inter_region (v : Piece (p w₀) C.surfaceᶜ) :
    IsPreconnected (connectedComponentIn (p ⁻¹' K) w ∩ C.region hp w₀ v) := by
  refine C.isPreconnected_inter_region hp w₀ (IsSplitting.exists_nhds_loops_null h.isManifold)
    isPreconnected_connectedComponentIn (fun e => ?_) v
  obtain ⟨z, hz, rfl⟩ := hp.exists_pieceAt_eq w₀ e
  rw [← C.connectedComponentIn_preimage_surface hp w₀ hz, inter_comm]
  exact h.once z w

omit [LocallyPathConnectedSpace W] [T2Space X] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] in
/-- **A kept region moves along** with every multiple of the shift. -/
theorem add_zsmul_mem_pull_region {g : MulAction.stabilizer (deckTransformations p)
      (connectedComponentIn (p ⁻¹' K) w)} {v : Piece (p w₀) C.surfaceᶜ}
    (hgv : g.1 ∈ MulAction.stabilizer (deckTransformations p) (C.region hp w₀ v)) {x : ℝ × ℝ}
    (hx : x ∈ χ.pull (C.region hp w₀ v)) (n : ℤ) :
    x + n • χ.shift g ∈ χ.pull (C.region hp w₀ v) := by
  have hm := χ.add_shift_mem_pull hx (g ^ n)
  rw [χ.shift_zpow] at hm
  rwa [show (g ^ n).1 • C.region hp w₀ v = C.region hp w₀ v from
    MulAction.mem_stabilizer_iff.1 (Subgroup.coe_zpow _ g n ▸ Subgroup.zpow_mem _ hgv n)] at hm

include h χ in
/-- **No arcs**: a lifted surface meets no side of a component kept with a piece that reaches
it. -/
theorem forall_not_mem_side {g : MulAction.stabilizer (deckTransformations p)
      (connectedComponentIn (p ⁻¹' K) w)} (hg : g ≠ 1) {v : Piece (p w₀) C.surfaceᶜ}
    (hgv : g.1 ∈ MulAction.stabilizer (deckTransformations p) (C.region hp w₀ v))
    (hne : (connectedComponentIn (p ⁻¹' K) w ∩ C.region hp w₀ v).Nonempty)
    {e : Piece (p w₀) C.surface} {y : W}
    (hy : y ∈ connectedComponentIn (p ⁻¹' K) w ∩ hp.pieceSet w₀ e) : p y ∉ D := by
  intro hyD
  have := hp.simplyConnectedSpace
  have := (h.isManifold.toOther.of_isCoveringMap hp.isCoveringMap).t2Space
  have hloc := IsSplitting.exists_nhds_loops_null h.isManifold
  -- the component is a strip
  have hI : χ.levels = Icc (-1) 1 := by
    obtain ⟨x, hx⟩ := χ.exists_eq hy.1
    rcases χ.levels_cases with hl | hl
    · exact absurd ((χ.mem_side x).1 (hx ▸ hyD)) (by simp [hl])
    · exact hl
  have hne' : χ.levels ≠ univ := fun e => by
    have h2 : (2 : ℝ) ∈ χ.levels := e ▸ mem_univ _
    rw [hI] at h2
    linarith [h2.2]
  have hfr : frontier χ.levels = {-1, 1} := by rw [hI]; exact frontier_Icc (by norm_num)
  set J := connectedComponentIn (p ⁻¹' (C.surface ∩ K)) y with hJdef
  have hyK : p y ∈ K := connectedComponentIn_subset (p ⁻¹' K) w hy.1
  have hyT : p y ∈ C.surface ∩ K := ⟨hy.2.1, hyK⟩
  have hJ := TwoSidedCut.inter_pieceSet_eq hp w₀ h.once hy.1 hy.2
  have hyJ : y ∈ J := mem_connectedComponentIn (F := p ⁻¹' (C.surface ∩ K)) hyT
  obtain ⟨a₁, b₁, hab, hsides⟩ : ∃ a b, J ∩ p ⁻¹' D = {a, b} ∧
      connectedComponentIn (p ⁻¹' D) a ≠ connectedComponentIn (p ⁻¹' D) b :=
    (h.span y hyT).resolve_left fun hd => disjoint_left.1 hd hyJ hyD
  have hmem : ∀ {u}, u ∈ J ∩ p ⁻¹' D → ∃ x : ↥((univ : Set ℝ) ×ˢ χ.levels),
      (χ.chart x : W) = u ∧ (x.1.2 = -1 ∨ x.1.2 = 1) := fun {u} hu => by
    obtain ⟨x, hx⟩ := χ.exists_eq (hJ.ge hu.1).1
    exact ⟨x, hx, by simpa [hfr] using (χ.mem_side x).1 (hx ▸ hu.2)⟩
  obtain ⟨xa, hxa, hla⟩ := hmem (hab.ge (mem_insert a₁ {b₁}))
  obtain ⟨xb, hxb, hlb⟩ := hmem (hab.ge (mem_insert_of_mem a₁ rfl))
  have hlev : xa.1.2 ≠ xb.1.2 := fun heq => by
    refine hsides (connectedComponentIn_eq (IsPreconnected.subset_connectedComponentIn
      (χ.isPreconnected_push (isPreconnected_univ.prod (isPreconnected_singleton (x := xa.1.2)))
        fun z hz => ⟨mem_univ _, (show z.2 = xa.1.2 from hz.2) ▸ xa.2.2⟩)
      (hxa ▸ χ.mem_push (show xa.1 ∈ univ ×ˢ {xa.1.2} from ⟨trivial, rfl⟩) xa.2) ?_
      (hxb ▸ χ.mem_push (show xb.1 ∈ univ ×ˢ {xa.1.2} from ⟨trivial, heq.symm⟩) xb.2)))
    rintro _ ⟨z, ⟨-, hz⟩, hd, rfl⟩
    refine (χ.mem_side ⟨z, hd⟩).2 ?_
    rw [hfr, show z.2 = xa.1.2 from hz]
    exact hla
  -- it is compact
  have hstab : ∀ c : MulAction.stabilizer (deckTransformations p)
      (connectedComponentIn (p ⁻¹' K) w), c.1 • a₁ ∈ J → c = 1 := fun c hc => by
    have haD : p a₁ ∈ D := (hab.ge (mem_insert a₁ {b₁})).2
    have hcm : c.1 • a₁ ∈ J ∩ p ⁻¹' D := ⟨hc, show p (c.1 • a₁) ∈ D from (c.1.2 a₁).symm ▸ haD⟩
    have hca := χ.smul_chart c xa ⟨xa.1 + χ.shift c, χ.add_shift_mem xa.2 c⟩ rfl
    rw [hxa] at hca
    rcases hab.le hcm with h1 | h1
    · exact Subtype.ext (TorusTheorem.eq_one_of_smul_eq hp h1)
    · exfalso
      refine hlev ?_
      have hx : (⟨xa.1 + χ.shift c, χ.add_shift_mem xa.2 c⟩ : ↥((univ : Set ℝ) ×ˢ χ.levels)) = xb :=
        χ.chart.injective (Subtype.ext (hca.trans (h1.trans hxb.symm)))
      rw [← hx]
      simp [χ.shift_snd hne' c]
  have : LocallyPathConnectedSpace ↥(C.surface ∩ K) := h.locallyPathConnected
  have hfree : ∀ c : deckTransformations p, ∀ z ∈ J, c • z ∈ J → c = 1 := fun c z hz hcz => by
    have hcJ : c • J = J := by
      rw [hJdef, connectedComponentIn_eq hz, deckTransformations.smul_connectedComponentIn
        (A := C.surface ∩ K) c (connectedComponentIn_subset (p ⁻¹' (C.surface ∩ K)) y hz),
        ← connectedComponentIn_eq hcz, ← connectedComponentIn_eq hz]
    have hcQ := smul_component_eq (hJ.ge hz).1 (hJ.ge hcz).1
    have h1 := hstab ⟨c, hcQ⟩ (hcJ.le (smul_mem_smul_set (hab.ge (mem_insert a₁ {b₁})).1))
    exact congrArg Subtype.val h1
  have hJc : IsCompact J := hp.isCompact_connectedComponentIn
    (C.isCompact.inter_right h.isClosed_cusp) hyT hfree
  -- the point where the rim leaves
  obtain ⟨a, haJ, haleave⟩ :
      ∃ a ∈ J, a ∈ closure (p ⁻¹' ((C.surface ∩ boundary 3 X) \ K)) := by
    by_contra! hstay
    have hrim := TwoSidedCut.component_rim_eq hp h.surface h.isClosed_cusp h.cusp_subset hyT hstay
    exact h.not_isCompact_rim χ hp ⟨hyT.1, h.cusp_subset hyK⟩
      (hrim ▸ fun z hz => (hJ.ge hz).1) (hrim.symm ▸ hJc)
  have hout : p a ∈ closure ((C.surface ∩ boundary 3 X) \ K) :=
    map_mem_closure hp.isCoveringMap.continuous haleave fun u hu => hu
  have haD : p a ∈ D := h.rim_frontier ⟨⟨(hJ.ge haJ).2.1,
    connectedComponentIn_subset (p ⁻¹' K) w (hJ.ge haJ).1⟩,
    closure_mono (sdiff_subset_sdiff_left inter_subset_right) hout⟩
  obtain ⟨x₀, hx₀, hl₀⟩ := hmem ⟨haJ, haD⟩
  -- both sides are on the edge near it
  have hboth : ∀ u, C.minus e = u ∨ C.plus e = u →
      (x₀ : ℝ × ℝ) ∈ closure (χ.pull (p ⁻¹' D ∩ hp.pieceSet w₀ u)) := by
    intro u hu
    refine χ.mem_closure_pull (hx₀.symm ▸ mem_closure_iff_nhds.2 fun N hN => ?_)
    obtain ⟨O, hO, hOQ⟩ := h.exists_nhds_component hp (hJ.ge haJ).1
    have hae := (hJ.ge haJ).2
    obtain ⟨φ, haφ, hφ⟩ := hp.isCoveringMap.isLocalHomeomorph a
    set G := interior (N ∩ O) ∩ C.slab hp w₀ e ∩ φ.source
    have hGo : IsOpen G := (isOpen_interior.inter (C.isOpen_slab hp w₀ e)).inter φ.open_source
    have haG : a ∈ G := ⟨⟨mem_interior_iff_mem_nhds.2 (inter_mem hN hO),
      ⟨C.surface_subset_range hae.1, (C.edgeOver_of_mem hp w₀ hae.1).trans hae.2⟩⟩, haφ⟩
    have hGimg : IsOpen (φ '' G) :=
      φ.isOpen_image_of_subset_source hGo inter_subset_right
    set R := C.surface ∩ boundary 3 X
    have := (C.hasArcs_rim h.surface).locallyConnectedSpace
    have haR : p a ∈ R := ⟨hae.1, h.cusp_subset (h.side_subset haD)⟩
    let f : R × ℝ → X := fun r => C.collar (⟨r.1, r.1.2.1⟩, r.2)
    have hf : Continuous f := C.isOpenEmbedding.continuous.comp (by fun_prop)
    have hf0 : f (⟨p a, haR⟩, 0) ∈ φ '' G :=
      ⟨a, haG, ((congrFun hφ a).symm.trans (C.collar_zero ⟨p a, hae.1⟩).symm :)⟩
    obtain ⟨V₀, hV₀, T, hT, hVT⟩ := mem_nhds_prod_iff.1 (hf.continuousAt.preimage_mem_nhds
      (hGimg.mem_nhds hf0))
    obtain ⟨V, ⟨hVo, haV, hVc⟩, hVV⟩ :=
      (LocallyConnectedSpace.open_connected_basis (⟨p a, haR⟩ : R)).mem_iff.1 hV₀
    have hfb : ∀ r, f r ∈ boundary 3 X := fun r => (C.collar_mem_boundary_iff_surface h.surface _ _).2
      ((C.mem_boundary_iff h.surface ⟨r.1, r.1.2.1⟩).1 r.1.2.2)
    -- rim next to the point outside the cusp part
    obtain ⟨Vx, hVx, hVxV⟩ := isOpen_induced_iff.1 hVo
    obtain ⟨_, hy₁V, hy₁⟩ := mem_closure_iff.1 hout Vx hVx
      ((Set.ext_iff.1 hVxV ⟨p a, haR⟩).2 haV)
    set y₁ : R := ⟨_, hy₁.1⟩
    -- and inside
    obtain ⟨y₂, hy₂V, hy₂K, hy₂out⟩ :
        ∃ y₂ ∈ V, (y₂ : X) ∈ K ∧ (y₂ : X) ∉ closure (boundary 3 X \ K) := by
      by_contra! hall
      have hsub : ∀ u ∈ J, p u ∈ Vx → u ∈ ({a₁, b₁} : Set W) := fun u hu huV => by
        have huT : p u ∈ C.surface ∩ K := connectedComponentIn_subset (p ⁻¹' (C.surface ∩ K)) y hu
        refine hab.le ⟨hu, h.rim_frontier ⟨huT, ?_⟩⟩
        exact hall ⟨p u, huT.1, h.cusp_subset huT.2⟩
          ((Set.ext_iff.1 hVxV ⟨p u, huT.1, h.cusp_subset huT.2⟩).1 huV) huT.2
      have hJne : ∃ b ∈ J, b ≠ a := by
        by_contra! hJ1
        exact hsides (congrArg _ ((hJ1 a₁ (hab.ge (mem_insert a₁ {b₁})).1).trans
          (hJ1 b₁ (hab.ge (mem_insert_of_mem a₁ rfl)).1).symm))
      obtain ⟨b, hbJ, hba⟩ := hJne
      have hVW : p ⁻¹' Vx ∈ 𝓝 a := (hVx.preimage hp.isCoveringMap.continuous).mem_nhds
        ((Set.ext_iff.1 hVxV ⟨p a, haR⟩).2 haV)
      set F : Set W := ({a₁, b₁} : Set W) \ {a}
      have hFc : IsClosed F := ((finite_singleton b₁).insert a₁ |>.sdiff).isClosed
      obtain ⟨u, huJ, hu1, hu2⟩ := isPreconnected_connectedComponentIn (x := y)
        (F := p ⁻¹' (C.surface ∩ K)) (interior (p ⁻¹' Vx) \ F) {a}ᶜ
        (isOpen_interior.sdiff hFc) isOpen_compl_singleton
        (fun u hu => by
          by_cases hua : u = a
          · exact .inl ⟨hua ▸ mem_interior_iff_mem_nhds.2 hVW, fun hF => hF.2 hua⟩
          · exact .inr hua)
        ⟨a, haJ, mem_interior_iff_mem_nhds.2 hVW, fun hF => hF.2 rfl⟩ ⟨b, hbJ, hba⟩
      exact hu1.2 ⟨hsub u huJ (interior_subset hu1.1 :), hu2⟩
    have hev₁ : ∀ᶠ t in 𝓝 (0 : ℝ), f (y₁, t) ∉ K := by
      have hc : Continuous fun t : ℝ => f (y₁, t) := hf.comp (by fun_prop)
      refine hc.continuousAt.eventually (h.isClosed_cusp.isOpen_compl.mem_nhds ?_)
      show C.collar (⟨y₁.1, y₁.2.1⟩, 0) ∉ K
      rw [C.collar_zero]
      exact hy₁.2
    have hev₂ : ∀ᶠ t in 𝓝 (0 : ℝ), f (y₂, t) ∈ K := by
      have hc : Continuous fun t : ℝ => f (y₂, t) := hf.comp (by fun_prop)
      have := hc.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds
        (show f (y₂, 0) ∉ closure (boundary 3 X \ K) by
          show C.collar (⟨y₂.1, y₂.2.1⟩, 0) ∉ _
          rw [C.collar_zero]
          exact hy₂out))
      filter_upwards [this] with t ht
      exact by_contra fun hK => ht (subset_closure ⟨hfb _, hK⟩)
    obtain ⟨σ, hσ, hside⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ z (hz : p z ∈ range C.collar),
        C.edgeOver hp w₀ z hz = e → 0 < σ * C.height z hz → z ∈ C.region hp w₀ u := by
      rcases hu with hu | hu
      · exact ⟨-1, by norm_num, fun z hz hze ht =>
          (C.mem_region_iff_of_mem_slab hp w₀ hz hze).2 (.inl ⟨by linarith, hu⟩)⟩
      · exact ⟨1, one_ne_zero, fun z hz hze ht =>
          (C.mem_region_iff_of_mem_slab hp w₀ hz hze).2 (.inr ⟨by linarith, hu⟩)⟩
    obtain ⟨t, ⟨htT, ht₁, ht₂⟩, ht⟩ :
        ∃ t, (t ∈ T ∧ f (y₁, t) ∉ K ∧ f (y₂, t) ∈ K) ∧ 0 < σ * t := by
      have hs : Tendsto (fun s => σ⁻¹ * s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero σ⁻¹)).mono_left
          nhdsWithin_le_nhds
      obtain ⟨s, hs', hpos⟩ := ((hs.eventually ((eventually_mem_set.2 hT).and (hev₁.and hev₂))).and
        self_mem_nhdsWithin).exists
      exact ⟨σ⁻¹ * s, hs', by rwa [← mul_assoc, mul_inv_cancel₀ hσ, one_mul]⟩
    have hlift : ∀ r ∈ V, ∃ z ∈ G, φ.symm (f (r, t)) = z ∧ p z = f (r, t) := fun r hr => by
      obtain ⟨z, hz, hze⟩ := hVT (mk_mem_prod (hVV hr) htT)
      exact ⟨z, hz, by rw [← hze, φ.left_inv hz.2], (congrFun hφ z).trans hze⟩
    set U := (fun r => φ.symm (f (r, t))) '' V
    have hUc : IsPreconnected U := hVc.isPreconnected.image _ <|
      φ.continuousOn_symm.comp (hf.comp (by fun_prop)).continuousOn fun r hr => by
        obtain ⟨z, hz, hze⟩ := hVT (mk_mem_prod (hVV hr) htT)
        exact hze ▸ φ.map_source hz.2
    have hUG : ∀ z ∈ U, z ∈ G ∧ z ∈ hp.pieceSet w₀ u ∧ p z ∈ boundary 3 X := by
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨z, hzG, hze, hpz⟩ := hlift r hr
      rw [show (fun r => φ.symm (f (r, t))) r = z from hze]
      obtain ⟨hzr, hzedge⟩ := hzG.1.2
      have hheight : C.height z hzr = t :=
        congrArg Prod.snd (C.isOpenEmbedding.injective ((C.collar_coord ⟨_, hzr⟩).trans hpz) :
          C.coord ⟨_, hzr⟩ = (⟨r, r.2.1⟩, t))
      refine ⟨hzG, (hside z hzr hzedge (hheight.symm ▸ ht)).resolve_right fun h' => ?_,
        hpz ▸ hfb _⟩
      have h0 := (C.height_eq_zero_iff hzr).2 h'.1
      rw [hheight] at h0
      rw [h0, mul_zero] at ht
      exact lt_irrefl 0 ht
    have hy₁' : y₁ ∈ V := (Set.ext_iff.1 hVxV y₁).1 hy₁V
    have hUK : (U ∩ p ⁻¹' K).Nonempty := by
      obtain ⟨z, -, hze, hpz⟩ := hlift y₂ hy₂V
      exact ⟨z, ⟨y₂, hy₂V, hze⟩, show p z ∈ K from hpz ▸ ht₂⟩
    have hUO : (U ∩ p ⁻¹' closure (boundary 3 X \ K)).Nonempty := by
      obtain ⟨z, -, hze, hpz⟩ := hlift y₁ hy₁'
      exact ⟨z, ⟨y₁, hy₁', hze⟩, subset_closure ⟨hpz ▸ hfb _, fun hK => ht₁ (hpz ▸ hK)⟩⟩
    obtain ⟨z, hzU, hzK, hzO⟩ := isPreconnected_closed_iff.1 hUc _ _
      (h.isClosed_cusp.preimage hp.isCoveringMap.continuous)
      (isClosed_closure.preimage hp.isCoveringMap.continuous) (fun z hz => by
        by_cases hzK : p z ∈ K
        · exact .inl hzK
        · exact .inr (subset_closure ⟨(hUG z hz).2.2, hzK⟩)) hUK hUO
    obtain ⟨hzG, hzu, -⟩ := hUG z hzU
    have hzN : z ∈ N ∩ O := interior_subset hzG.1.1
    have hzQ := hOQ ⟨hzN.2, hzK⟩
    obtain ⟨xz, hxz⟩ := χ.exists_eq hzQ
    refine ⟨z, hzN.1, hzQ, ?_, hzu⟩
    rw [mem_preimage, ← hxz]
    exact (χ.mem_side xz).2 ((χ.mem_outer xz).1 (hxz.symm ▸ hzO))
  -- the two rays of the edge
  set u₀ := x₀.1.1
  set t₀ := x₀.1.2
  have ht₀ : t₀ ∈ χ.levels := x₀.2.2
  have hedge : ∀ x ∈ χ.pull (hp.pieceSet w₀ e), x.2 = t₀ → x = x₀.1 := by
    rintro x ⟨hd, hxe⟩ hx2
    have hxD : p (χ.chart ⟨x, hd⟩) ∈ D := by
      rw [χ.mem_side, hfr, show x.2 = t₀ from hx2]
      exact hl₀
    have hu : ∀ u ∈ J ∩ p ⁻¹' D, ∀ xu : ↥((univ : Set ℝ) ×ˢ χ.levels), (χ.chart xu : W) = u →
        xu.1.2 = t₀ → xu = xa ∧ xa.1.2 = t₀ ∨ xu = xb ∧ xb.1.2 = t₀ := by
      intro u hu xu hxu ht
      rcases hab.le hu with h1 | h1
      · obtain rfl : xu = xa := χ.chart.injective (Subtype.ext (hxu.trans (h1.trans hxa.symm)))
        exact .inl ⟨rfl, ht⟩
      · obtain rfl : xu = xb := χ.chart.injective (Subtype.ext (hxu.trans (h1.trans hxb.symm)))
        exact .inr ⟨rfl, ht⟩
    rcases hu _ ⟨hJ.le ⟨(χ.chart _).2, hxe⟩, hxD⟩ ⟨x, hd⟩ rfl hx2 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
      rcases hu a ⟨haJ, haD⟩ x₀ hx₀ rfl with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
    · exact congrArg Subtype.val (h1.trans h2.symm)
    · exact absurd (h1'.trans h2'.symm) hlev
    · exact absurd (h2'.trans h1'.symm) hlev
    · exact congrArg Subtype.val (h1.trans h2.symm)
  have hray : ∀ S : Set ℝ, IsPreconnected S → u₀ ∉ S →
      Disjoint (χ.push (S ×ˢ {t₀})) (C.region hp w₀ (C.minus e)) ∨
        Disjoint (χ.push (S ×ˢ {t₀})) (C.region hp w₀ (C.plus e)) := fun S hS hu₀ => by
    refine C.disjoint_region_of_disjoint_pieceSet hp w₀ hloc (χ.isPreconnected_push
      (hS.prod isPreconnected_singleton) fun z hz => ⟨mem_univ _, (show z.2 = t₀ from hz.2) ▸ ht₀⟩)
      (χ.disjoint_push (disjoint_left.2 fun z hz hze => hu₀ ?_))
    have hz' := hedge z hze hz.2
    exact (show z.1 = u₀ from congrArg Prod.fst hz') ▸ hz.1
  have hnear : ∀ u, C.minus e = u ∨ C.plus e = u →
      (χ.push (Iio u₀ ×ˢ {t₀}) ∩ C.region hp w₀ u).Nonempty ∨
        (χ.push (Ioi u₀ ×ˢ {t₀}) ∩ C.region hp w₀ u).Nonempty := by
    intro u hu
    obtain ⟨x, hx1, ⟨hd, hxD, hxu⟩⟩ := mem_closure_iff.1 (hboth u hu)
      {z : ℝ × ℝ | |z.2 - t₀| < 1} (isOpen_lt (by fun_prop) continuous_const) (by simp [t₀])
    have hx2 : x.2 = t₀ := by
      have hm := (χ.mem_side ⟨x, hd⟩).1 hxD
      rw [hfr] at hm
      have hx1' : |x.2 - t₀| < 1 := hx1
      rw [abs_lt] at hx1'
      rcases hm with hm | hm <;> rcases hl₀ with hl | hl <;>
        simp only [mem_singleton_iff, t₀] at hm hl hx1' ⊢ <;> linarith [hx1'.1, hx1'.2]
    have hne₀ : x.1 ≠ u₀ := fun h1 => by
      have hxx : (⟨x, hd⟩ : ↥((univ : Set ℝ) ×ˢ χ.levels)) = x₀ := Subtype.ext (Prod.ext h1 hx2)
      rw [hxx, hx₀] at hxu
      exact hxu.1 (hJ.ge haJ).2.1
    rcases lt_or_gt_of_ne hne₀ with h1 | h1
    · exact .inl ⟨_, χ.mem_push (show x ∈ Iio u₀ ×ˢ {t₀} from ⟨h1, hx2⟩) hd, .inl hxu⟩
    · exact .inr ⟨_, χ.mem_push (show x ∈ Ioi u₀ ×ˢ {t₀} from ⟨h1, hx2⟩) hd, .inl hxu⟩
  -- the translation
  have hm : (χ.shift g).1 ≠ 0 := fun h0 =>
    χ.shift_ne_zero hg (Prod.ext h0 (χ.shift_snd hne' g))
  obtain ⟨zr, hzr⟩ := hne
  obtain ⟨xr, hxr⟩ := χ.exists_eq hzr.1
  have hend : C.minus e = v ∨ C.plus e = v := by
    by_cases hd : (χ.pull (C.region hp w₀ v) ∩ χ.pull (hp.pieceSet w₀ e)).Nonempty
    · obtain ⟨x, ⟨hdx, hxv⟩, _, hxe⟩ := hd
      exact C.eq_end_of_mem_region hp w₀ hxe hxv
    exfalso
    have hKc : IsCompact (χ.pull (hp.pieceSet w₀ e)) := χ.isCompact_pull (hJ.symm ▸ hJc)
    obtain ⟨B, hB⟩ := hKc.isBounded.exists_norm_le
    obtain ⟨⟨n₁, hn₁⟩, n₂, hn₂⟩ := exists_int_mul_lt_and_lt hm (|B| + |xr.1.1| + 1)
    have hxv : xr.1 ∈ χ.pull (C.region hp w₀ v) := ⟨xr.2, hxr.symm ▸ hzr.2⟩
    have hbound : ∀ z ∈ χ.pull (hp.pieceSet w₀ e), z.1 ∈ Icc (-|B|) |B| := fun z hz => by
      have h1 := (norm_fst_le z).trans ((hB z hz).trans (le_abs_self B))
      rw [Real.norm_eq_abs, abs_le] at h1
      exact h1
    have hend : ∀ u ∈ J ∩ p ⁻¹' D, ∀ xu : ↥((univ : Set ℝ) ×ˢ χ.levels), (χ.chart xu : W) = u →
        xu.1 ∈ χ.pull (hp.pieceSet w₀ e) := fun u hu xu hxu =>
      ⟨xu.2, show (χ.chart xu : W) ∈ _ from hxu.symm ▸ (hJ.ge hu.1).2⟩
    have hpa := hend _ (hab.ge (mem_insert a₁ {b₁})) xa hxa
    have hpb := hend _ (hab.ge (mem_insert_of_mem a₁ rfl)) xb hxb
    obtain ⟨P, hP, hP2, Q', hQ', hQ2⟩ : ∃ P ∈ χ.pull (hp.pieceSet w₀ e), P.2 = -1 ∧
        ∃ Q' ∈ χ.pull (hp.pieceSet w₀ e), Q'.2 = 1 := by
      rcases hla with hla | hla <;> rcases hlb with hlb | hlb
      · exact absurd (hla.trans hlb.symm) hlev
      · exact ⟨_, hpa, hla, _, hpb, hlb⟩
      · exact ⟨_, hpb, hlb, _, hpa, hla⟩
      · exact absurd (hla.trans hlb.symm) hlev
    have := abs_nonneg B
    refine not_isPreconnected_across (U := χ.pull (C.region hp w₀ v))
      hKc.isClosed (χ.isPreconnected_pull (hJ.symm ▸ isPreconnected_connectedComponentIn))
      hP hP2 hQ' hQ2
      (fun z hz => ⟨mem_univ _, hI ▸ (χ.pull_subset _ hz).2⟩)
      (disjoint_left.2 fun z hz hz' => hd ⟨z, hz, hz'⟩) hbound
      (add_zsmul_mem_pull_region hp w₀ χ hgv hxv n₁)
      (add_zsmul_mem_pull_region hp w₀ χ hgv hxv n₂) ?_ ?_
      (χ.isPreconnected_pull (h.isPreconnected_component_inter_region hp w₀ v))
    · rw [Prod.fst_add, Prod.smul_fst, zsmul_eq_mul]
      linarith [neg_abs_le xr.1.1, le_abs_self xr.1.1]
    · rw [Prod.fst_add, Prod.smul_fst, zsmul_eq_mul]
      linarith [neg_abs_le xr.1.1, le_abs_self xr.1.1]
  have hfar : ∀ n : ℤ, ∀ S : Set ℝ, u₀ + n * (χ.shift g).1 ∈ S →
      (χ.push (S ×ˢ {t₀}) ∩ C.region hp w₀ v).Nonempty := by
    intro n S hn
    have hx : x₀.1 ∈ χ.pull (C.region hp w₀ v) := ⟨x₀.2, show (χ.chart x₀ : W) ∈ _ from
      hx₀.symm ▸ C.pieceSet_subset_region hp w₀ hend (hJ.ge haJ).2⟩
    obtain ⟨hd, hr⟩ := add_zsmul_mem_pull_region hp w₀ χ hgv hx n
    refine ⟨_, χ.mem_push (show x₀.1 + n • χ.shift g ∈ S ×ˢ {t₀} from ⟨?_, ?_⟩) hd, hr⟩
    · simpa [zsmul_eq_mul, u₀] using hn
    · simp [zsmul_eq_mul, χ.shift_snd hne' g, t₀]
  obtain ⟨⟨n₁, hn₁⟩, n₂, hn₂⟩ := exists_int_mul_lt_and_lt hm 0
  obtain ⟨zl, hzl, hzlv⟩ := hfar n₁ (Iio u₀) (by simp only [mem_Iio]; linarith)
  obtain ⟨zg, hzg, hzgv⟩ := hfar n₂ (Ioi u₀) (by simp only [mem_Ioi]; linarith)
  have hl := hray (Iio u₀) isPreconnected_Iio (lt_irrefl u₀)
  have hg' := hray (Ioi u₀) isPreconnected_Ioi (lt_irrefl u₀)
  rcases hend with hv | hv
  · have h1 := hl.resolve_left fun hd => disjoint_left.1 hd hzl (hv.symm ▸ hzlv)
    have h2 := hg'.resolve_left fun hd => disjoint_left.1 hd hzg (hv.symm ▸ hzgv)
    rcases hnear (C.plus e) (.inr rfl) with hn | hn
    · exact hn.ne_empty h1.inter_eq
    · exact hn.ne_empty h2.inter_eq
  · have h1 := hl.resolve_right fun hd => disjoint_left.1 hd hzl (hv.symm ▸ hzlv)
    have h2 := hg'.resolve_right fun hd => disjoint_left.1 hd hzg (hv.symm ▸ hzgv)
    rcases hnear (C.minus e) (.inl rfl) with hn | hn
    · exact hn.ne_empty h1.inter_eq
    · exact hn.ne_empty h2.inter_eq

end Manifold3.Pattern.MeetsCusp

end
