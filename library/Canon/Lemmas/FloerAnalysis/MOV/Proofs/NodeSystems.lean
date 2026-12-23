/-
Systems on the middle surface of a node, which a planar cut kills, are joined off the knot.
-/
import Canon.Bridge.Proofs.Surface.Genus
import Canon.Lemmas.FloerAnalysis.MOV.IsotopyTrans
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Exchange
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.NodeCurves
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.NodeCut
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.NodeSurface
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SameSideDiagrams

/-!
# Systems bounding discs below a node are joined

Let a node carry a knot.  Its middle surface has a cut which kills every circle that bounds a
disc below off the knot.  A system of such circles is a cut system of the surface without
the two feet.  It is joined to the cut by isotopies and exchanges, and exchanges are chains of
isotopies and handleslides.

This is bookkeeping of the proof.

## Main results

* `FloerAnalysis.MOV.systemsJoined_of_killed`, `FloerAnalysis.MOV.hasJoinedSystems`.
-/

noncomputable section

open Set Function Topology Canon TopologicalSpace
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℝ, ℂ) ∞ X] {S : Type} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  (d : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ S) (U : Opens S) {n : ℕ}

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] in
/-- An open set is in the closure of what is left of it off finitely many points. -/
private theorem subset_closure_sdiff {O A : Set X} (hO : IsOpen O) (hA : A.Finite) :
    O ⊆ closure (O \ A) := by
  have : ∀ x : X, (𝓝[≠] x).NeBot := fun x => ⟨fun h => not_isOpen_singleton (chartAt ℂ x x) (by
    simpa using (chartAt ℂ x).isOpen_image_of_subset_source
      ((isOpen_singleton_iff_punctured_nhds x).2 h)
      (singleton_subset_iff.2 (mem_chart_source ℂ x)))⟩
  refine ((Dense.sdiff_finite dense_univ hA).open_subset_closure_inter hO).trans
    (closure_mono fun p hp => ⟨hp.1, hp.2.2⟩)

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space S] [IsManifold (𝓡 2) ∞ S] in
/-- An open connected set which holds the missing points stays connected in the open part. -/
private theorem isConnected_lift (hfin : (d ⁻¹' (U : Set S)ᶜ).Finite)
    (hne : (d ⁻¹' (U : Set S)ᶜ).Nonempty) {O : Set X} (hO : IsOpen O) (hOc : IsPreconnected O)
    (hsub : d ⁻¹' (U : Set S)ᶜ ⊆ O) : IsConnected (Subtype.val ⁻¹' (d '' O) : Set U) := by
  set A := d ⁻¹' (U : Set S)ᶜ
  have himg : Subtype.val '' (Subtype.val ⁻¹' (d '' O) : Set U) = d '' (O \ A) := by
    ext p
    simp only [image_preimage_eq_inter_range, mem_inter_iff, mem_image, Set.mem_sdiff]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, c, hc⟩
      exact ⟨q, ⟨hq, fun h => h (hc ▸ c.2)⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hA⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, ⟨d q, not_not.1 hA⟩, rfl⟩
  refine ⟨?_, IsInducing.subtypeVal.isPreconnected_image.1 (himg ▸ ?_)⟩
  · obtain ⟨q, hq⟩ := hne
    obtain ⟨r, hr, hrA⟩ := closure_nonempty_iff.1 ⟨q, subset_closure_sdiff hO hfin (hsub hq)⟩
    exact ⟨⟨d r, not_not.1 hrA⟩, r, hr, rfl⟩
  · exact (Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
      (Module.one_lt_rank_of_one_lt_finrank (one_lt_two.trans_eq
        Complex.finrank_real_complex.symm)) hO hOc
      (fun x _ => BoundarylessManifold.isInteriorPoint) hfin).image d
      d.contMDiff.continuous.continuousOn

/-- The system `γ` of the surface lies over the cut system `x` of the open part. -/
private def LiesOver (x : CutVertex n U) (γ : Fin n → Circle → X) : Prop :=
  IsSystem (d ⁻¹' (U : Set S)ᶜ) γ ∧ ∀ i, Subtype.val '' (x.curve i).range = d '' range (γ i)

/-- A system of as many circles as the cut systems have lies over a cut system. -/
private theorem exists_cutVertex (hfin : (d ⁻¹' (U : Set S)ᶜ).Finite)
    (hne : (d ⁻¹' (U : Set S)ᶜ).Nonempty) (o : ManifoldOrientation (𝓡 2) U) (x : CutVertex n U)
    {γ : Fin n → Circle → X} (hγ : IsSystem (d ⁻¹' (U : Set S)ᶜ) γ) :
    ∃ y, LiesOver d U y γ := by
  have hU : ∀ i u, d (γ i u) ∈ U := fun i u => not_not.1 fun h =>
    disjoint_left.1 (hγ.disjoint_avoid i) (mem_range_self u) h
  choose z hz using fun i => exists_simpleClosedCurve
    (exists_push d U (hγ.isSmoothEmbedding i) (hU i))
  have hval : ∀ i, Subtype.val '' (z i).range = d '' range (γ i) := fun i => by
    rw [hz i, ← range_comp, ← range_comp]
    rfl
  have hpre : ∀ i, (z i).range = Subtype.val ⁻¹' (d '' range (γ i)) := fun i => by
    rw [← hval, preimage_image_eq _ Subtype.val_injective]
  have hcut : IsCutSystem z := by
    refine ⟨fun i j hij => ?_, ?_⟩
    · simp only [hpre]
      exact ((disjoint_image_iff d.injective).2 (hγ.disjoint hij)).preimage _
    · have hO : IsOpen (⋃ i, range (γ i))ᶜ := (isClosed_iUnion_of_finite fun i =>
        (isCompact_range (hγ.isSmoothEmbedding i).contMDiff.continuous).isClosed).isOpen_compl
      convert isConnected_lift d U hfin hne hO hγ.isPreconnected_compl (fun p hp h => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (hγ.disjoint_avoid i) hi hp) using 1
      simp only [hpre]
      rw [← preimage_iUnion, ← image_iUnion, ← preimage_compl,
        ← image_compl_eq (show Bijective d from d.bijective)]
  exact ⟨CutVertex.ofCutSystem o x hcut, hγ, hval⟩

/-- Every cut system has a system over it. -/
private theorem exists_liesOver (hfin : (d ⁻¹' (U : Set S)ᶜ).Finite) (y : CutVertex n U) :
    ∃ γ, LiesOver d U y γ := by
  choose g hg hgr using fun i => exists_circle (y.curve i)
  set γ : Fin n → Circle → X := fun i u => d.symm (g i u : S)
  have hsm : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i) := fun i =>
    isSmoothEmbedding_pull d U (hg i)
  have hr : ∀ i, range (γ i) = d.symm '' (Subtype.val '' (y.curve i).range) := fun i => by
    rw [← hgr, ← range_comp, ← range_comp]
    rfl
  have hval : ∀ i, Subtype.val '' (y.curve i).range = d '' range (γ i) := fun i => by
    rw [hr, image_image d]
    simp only [Diffeomorph.apply_symm_apply, image_id']
  have havoid : ∀ i, Disjoint (range (γ i)) (d ⁻¹' (U : Set S)ᶜ) := fun i => by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ h
    exact h (by simp [γ])
  refine ⟨γ, ⟨hsm, fun i j hij => ?_, havoid, ?_⟩, hval⟩
  · simp only [hr]
    exact (disjoint_image_iff d.symm.injective).2
      ((disjoint_image_iff Subtype.val_injective).2 (y.isCutSystem.1 hij))
  · have hO : IsOpen (⋃ i, range (γ i))ᶜ := (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hsm i).contMDiff.continuous).isClosed).isOpen_compl
    set C := d.symm '' (Subtype.val '' (⋃ i, (y.curve i).range)ᶜ)
    have hC : C = (⋃ i, range (γ i))ᶜ \ (d ⁻¹' (U : Set S)ᶜ) := by
      ext p
      simp only [C, hr, mem_image, mem_compl_iff, mem_iUnion, Set.mem_sdiff, mem_preimage,
        SetLike.mem_coe, not_not]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        refine ⟨fun ⟨i, _, ⟨q', hq', rfl⟩, h⟩ => hq ⟨i, ?_⟩, by simp⟩
        rwa [← Subtype.val_injective (d.symm.injective h)]
      · rintro ⟨hp, hpU⟩
        exact ⟨d p, ⟨⟨d p, hpU⟩, fun ⟨i, hi⟩ => hp ⟨i, _, ⟨_, hi, rfl⟩, d.symm_apply_apply p⟩,
          rfl⟩, d.symm_apply_apply p⟩
    refine IsPreconnected.subset_closure
      ((y.isCutSystem.2.isPreconnected.image _ continuous_subtype_val.continuousOn).image _
        d.symm.contMDiff.continuous.continuousOn) (hC.subset.trans sdiff_subset) ?_
    change _ ⊆ closure C
    rw [hC]
    exact subset_closure_sdiff hO hfin

/-- Systems over neighbours are joined. -/
private theorem systemsJoined_step [CompactSpace X] [IsManifold 𝓘(ℂ) ω X]
    (hX : Surface.IsOfType X n 0 0) {reach : Set U → Prop}
    (hfeet : ∀ C, reach C → (U : Set S)ᶜ ⊆ closure (Subtype.val '' C)) {y y' : CutVertex n U}
    (h : y.IsIsotopyStep y' ∨ ∃ i, IsReachExchange reach i y y') {γ γ' : Fin n → Circle → X}
    (hγ : LiesOver d U y γ) (hγ' : LiesOver d U y' γ') :
    SystemsJoined (d ⁻¹' (U : Set S)ᶜ) γ γ' := by
  have hback : ∀ {z : CutVertex n U} {δ : Fin n → Circle → X}, LiesOver d U z δ →
      ∀ i, range (δ i) = d ⁻¹' (Subtype.val '' (z.curve i).range) := fun hδ i => by
    rw [hδ.2]
    exact (d.injective.preimage_image _).symm
  rcases h with ⟨h, σ, ⟨Φ, hΦ, -, h0, h1, -⟩, hσ⟩ | ⟨j, ⟨hd, hl⟩, C, hC, hCr, hCd⟩
  · have hU : ∀ i u, d (γ i u) ∈ U := fun i u => not_not.1 fun h =>
      disjoint_left.1 (hγ.1.disjoint_avoid i) (mem_range_self u) h
    set g : Fin n → Circle → U := fun i u => ⟨d (γ i u), hU i u⟩
    have hg := fun i => exists_push d U (hγ.1.isSmoothEmbedding i) (hU i)
    have hgr : ∀ i, range (g i) = (y.curve i).range := fun i =>
      Subtype.val_injective.image_injective (by rw [hγ.2, ← range_comp, ← range_comp]; rfl)
    refine .single ⟨hγ.1, hγ'.1, .inl ⟨fun i p => d.symm (Φ p.1 (g i p.2) : S), fun i => ?_, ?_, ?_,
      fun t _ => ⟨fun i => ⟨isSmoothEmbedding_pull d U ((hg i).diffeomorph_comp (Φ t)), ?_⟩,
        fun i k hik => ?_⟩⟩⟩
    · exact d.symm.contMDiff.comp (contMDiff_subtype_val.comp
        (hΦ.comp (contMDiff_fst.prodMk ((hg i).contMDiff.comp contMDiff_snd))))
    · simp [h0, g, Function.comp_def]
    · refine Eq.trans (congrArg range (funext fun i => ?_)) (σ.surjective.range_comp (range ∘ γ'))
      simp only [Function.comp_apply]
      rw [hback hγ', ← hσ, ← hgr, h1, ← range_comp h, ← range_comp, ← d.symm_image_eq_preimage,
        ← range_comp]
      rfl
    · refine disjoint_left.2 ?_
      rintro _ ⟨u, rfl⟩ hu
      exact hu (by simp)
    · refine disjoint_left.2 ?_
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      have := (Φ t).injective (Subtype.val_injective (d.symm.injective hv))
      exact disjoint_left.1 (hγ.1.disjoint hik) (mem_range_self u)
        ⟨v, d.injective (congrArg Subtype.val this)⟩
  · refine IsExchange.systemsJoined hX ⟨hγ.1, hγ'.1, j, fun l hlj => ?_, ?_,
      d ⁻¹' (Subtype.val '' C ∪ (U : Set S)ᶜ), ?_, preimage_mono subset_union_right, ?_⟩
    · rw [hback hγ, hback hγ', hl l hlj]
    · rw [hback hγ, hback hγ']
      exact ((disjoint_image_iff Subtype.val_injective).2 hd.symm).preimage d
    · rw [← d.symm_image_eq_preimage]
      exact ((hC.image _ continuous_subtype_val.continuousOn).subset_closure subset_union_left
        (union_subset subset_closure (hfeet C hCr))).image _
          d.symm.contMDiff.continuous.continuousOn
    · simp only [hback hγ, hback hγ', ← preimage_iUnion, ← preimage_union, ← image_iUnion,
        ← image_union]
      refine (disjoint_union_left.2 ⟨(disjoint_image_iff Subtype.val_injective).2 hCd,
        disjoint_left.2 fun p hp => ?_⟩).preimage d
      rintro ⟨q, -, rfl⟩
      exact hp q.2

/-- **Killed systems are joined.** Systems of as many circles as the genus whose traces in the
open part a planar cut kills are joined off the missing points, when the sets which reach have
them in their closure. -/
theorem systemsJoined_of_killed [CompactSpace X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X]
    (hX : Surface.IsOfType X n 0 0) (hfin : (d ⁻¹' (U : Set S)ᶜ).Finite)
    (hne : (d ⁻¹' (U : Set S)ᶜ).Nonempty) (o : ManifoldOrientation (𝓡 2) U) {reach : Set U → Prop}
    (hreach : IsEndProperty reach)
    (hfeet : ∀ C, reach C → (U : Set S)ᶜ ⊆ closure (Subtype.val '' C)) {x : CutVertex n U}
    {Q : PlanarCut U (Fin n)} (hQ : IsCutBy x reach Q) {γ γ' : Fin n → Circle → X}
    (hγ : IsSystem (d ⁻¹' (U : Set S)ᶜ) γ) (hγ' : IsSystem (d ⁻¹' (U : Set S)ᶜ) γ')
    (hk : ∀ i, Killed Q.walls.cocycle (Subtype.val ⁻¹' (d '' range (γ i))))
    (hk' : ∀ i, Killed Q.walls.cocycle (Subtype.val ⁻¹' (d '' range (γ' i)))) :
    SystemsJoined (d ⁻¹' (U : Set S)ᶜ) γ γ' := by
  have : ConnectedSpace U := by
    have := isConnected_lift d U hfin hne isOpen_univ isPreconnected_univ (subset_univ _)
    rw [image_univ, (show Surjective d from d.surjective).range_eq, preimage_univ] at this
    exact connectedSpace_iff_univ.2 this
  obtain ⟨γx, hγx⟩ := exists_liesOver d U hfin x
  suffices key : ∀ {δ}, IsSystem (d ⁻¹' (U : Set S)ᶜ) δ →
      (∀ i, Killed Q.walls.cocycle (Subtype.val ⁻¹' (d '' range (δ i)))) →
      SystemsJoined (d ⁻¹' (U : Set S)ᶜ) γx δ from (key hγ hk).symm.trans (key hγ' hk')
  intro δ hδ hδk
  obtain ⟨y, hy⟩ := exists_cutVertex d U hfin hne o x hδ
  have hyk : ∀ i, Killed Q.walls.cocycle (y.curve i).range := fun i => by
    simpa [← hy.2 i, preimage_image_eq _ Subtype.val_injective] using hδk i
  suffices ∀ z, ReachJoined reach x z → ∀ {ε}, LiesOver d U z ε →
      SystemsJoined (d ⁻¹' (U : Set S)ᶜ) γx ε from
    this y (reachJoined_of_killed o hQ hreach y hyk) hy
  intro z hz
  induction hz with
  | refl =>
    intro ε hε
    refine .single ⟨hγx.1, hε.1, .inl (hγx.1.isSmoothCircleIsotopy
      (congrArg range (funext fun i => ?_)))⟩
    exact d.injective.image_injective ((hε.2 i).symm.trans (hγx.2 i))
  | @tail a b _ hs ih =>
    intro ε hε
    obtain ⟨εa, hεa⟩ := exists_liesOver d U hfin a
    exact (ih hεa).trans (systemsJoined_step d U hX hfeet hs hεa hε)

/-- Diffeomorphisms of the middle surface without the feet which move only points of a compact
set keep the sets reaching the feet. -/
theorem isEndProperty_reachesFeet {M : ClosedOrientedManifold 3} {H : HeegaardFlow M}
    (m : H.MiddleSurface) (K : Circle → M.carrier) : IsEndProperty (ReachesFeet m K) :=
  isEndProperty_reaches (V := knotFreeSurface m K) disjoint_compl_right

/-- A smooth embedding onto the frontier of the low side of a node is the level of the middle
surface after a diffeomorphism. -/
theorem exists_diffeomorph_level {M : ClosedOrientedManifold 3} {N : SplittingNode M} {S : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] {e : S → M.carrier}
    (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ e)
    (hrange : range e = frontier N.middle.lowSide) :
    ∃ d : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ N.middle.surface.carrier, ∀ x, N.middle.collar (d x, 0) = e x := by
  set m := N.middle
  have hlev : ∀ x, ∃ y, m.collar (y, 0) = e x := fun x => by
    obtain ⟨⟨y, t⟩, ⟨-, rfl : t = 0⟩, h⟩ :=
      (hrange.trans m.closure_lowSide.1).subset (mem_range_self x)
    exact ⟨y, h⟩
  have hsur : ∀ y, ∃ x, e x = m.collar (y, 0) := fun y =>
    (hrange.trans m.closure_lowSide.1).ge ⟨(y, 0), ⟨trivial, rfl⟩, rfl⟩
  choose p hp using hlev
  choose q hq using hsur
  have hpf : p = Prod.fst ∘ m.coords ∘ e := funext fun x => by simp [← hp]
  let d : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ m.surface.carrier :=
    { toFun := p
      invFun := q
      left_inv := fun x => he.isEmbedding.injective ((hq _).trans (hp x))
      right_inv := fun y => congrArg Prod.fst (m.injective ((hp _).trans (hq y)))
      contMDiff_toFun := fun x => hpf ▸ contMDiffAt_fst.comp x
        ((m.contMDiffAt_coords ⟨_, hp x⟩).comp x (he.contMDiff x))
      contMDiff_invFun := contMDiff_of_smoothEmbedding_comp he
        ((funext hq : e ∘ q = fun y => m.collar (y, 0)).symm ▸
          m.isLocalDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)) }
  exact ⟨d, hp⟩

/-- **Systems bounding discs on one side.** Nodes which carry knots have joined systems. -/
theorem hasJoinedSystems : HasJoinedSystems := by
  intro M N K hK P e hk he hrange γ γ' hγ hγ' hnull hnull'
  set m := N.middle
  obtain ⟨d, hd⟩ := exists_diffeomorph_level he hrange
  have hPd : P.d = P.genus := by have := P.d_add_one; omega
  have hcard : P.d = (N.flow.zeros 1).card := by
    have hn := m.isSurfaceOfType.of_homeomorph d.toHomeomorph.symm
    obtain ⟨x⟩ : Nonempty P.Surface := inferInstance
    obtain ⟨a⟩ := P.isOfType.nonempty_addEquiv_abelianization_of_closed x
    obtain ⟨b⟩ := hn.firstHomology x
    have := (a.symm.trans b).toIntLinearEquiv.finrank_eq
    simp only [Module.finrank_fin_fun] at this
    omega
  obtain ⟨x, Q, hQ, hkill⟩ : ∃ (x : CutVertex P.d (knotFreeSurface m K))
      (Q : PlanarCut (knotFreeSurface m K) (Fin P.d)), IsCutBy x (ReachesFeet m K) Q ∧
        ∀ c : Circle → knotFreeSurface m K, IsEmbedding c →
          (∃ D : C(Metric.closedBall (0 : ℂ) 1, M.carrier),
            range D ⊆ closure m.lowSide \ range K ∧
              ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
                D ζ = m.collar (((c u : knotFreeSurface m K) : m.surface.carrier), 0)) →
          Killed Q.walls.cocycle (range c) := by
    rw [hcard]
    exact hasKillingCut m hK
  have hfeet : ((knotFreeSurface m K : Opens m.surface.carrier) : Set m.surface.carrier)ᶜ =
      {m.upperFoot K, m.lowerFoot K} := compl_compl _
  have havoid : e ⁻¹' range K =
      d ⁻¹' ((knotFreeSurface m K : Opens m.surface.carrier) : Set m.surface.carrier)ᶜ := by
    ext y
    rw [hfeet, mem_preimage, ← hd, m.collar_mem_range_iff hK]
    rfl
  have killed : ∀ {δ : Fin P.d → Circle → P.Surface}, IsSystem (e ⁻¹' range K) δ →
      (∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier),
        range F ⊆ closure m.lowSide \ range K ∧
        ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (δ i u)) →
      ∀ i, Killed Q.walls.cocycle (Subtype.val ⁻¹' (d '' range (δ i))) := fun {δ} hδ hδd i => by
    have hU : ∀ u, d (δ i u) ∈ knotFreeSurface m K := fun u => not_not.1 fun h =>
      disjoint_left.1 (hδ.disjoint_avoid i) (mem_range_self u) (havoid.symm.subset h)
    obtain ⟨F, hF, hFc⟩ := hδd i
    have := hkill (fun u => ⟨d (δ i u), hU u⟩)
      (exists_push d _ (hδ.isSmoothEmbedding i) hU).isEmbedding
      ⟨F, hF, fun ζ u hu => (hFc ζ u hu).trans (hd _).symm⟩
    convert this using 1
    rw [← range_comp, ← preimage_image_eq (range _) Subtype.val_injective, ← range_comp]
    rfl
  have := m.connectedSpace
  rw [havoid]
  refine systemsJoined_of_killed d _ (hPd ▸ P.isOfType) ?_ ?_
    (m.surface.orientation.restrict _) (isEndProperty_reachesFeet m K)
    (fun C hC => hfeet.subset.trans hC) hQ (havoid ▸ hγ) (havoid ▸ hγ') (killed hγ hnull)
    (killed hγ' hnull')
  · rw [hfeet]
    exact (toFinite _).preimage d.injective.injOn
  · rw [hfeet]
    exact ⟨d.symm (m.upperFoot K), Or.inl (d.apply_symm_apply _)⟩

end FloerAnalysis.MOV

end
