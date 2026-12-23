/-
A part of a closed manifold made of two slit bounding manifolds.
-/
import Canon.Lemmas.BordismPresentation.Signature.LocalCycleDense
import Canon.Lemmas.BordismPresentation.Signature.SeamClosed
import Canon.Lemmas.BordismPresentation.Signature.SeamSignatureIn
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# A slit union inside a closed manifold

Let `V` be a closed oriented 4-manifold and let `a`, `a'` carry bounding manifolds `W`, `W'`
into it.  If an open `U ⊆ V` is the image of `W` and `W'` slit along a closed part `S` of their
common boundary, identified exactly along the rest of the boundary, `a` preserving and `a'`
reversing the orientations, then the signature of `U` is that of `W` minus that of `W'`.
Nothing is asked of the smooth structure of `V` along the seam.

## Main results

* `BordismPresentation.SignatureLayer.exists_isOpenEmbedding_of_fibres`.
* `BordismPresentation.SignatureLayer.signatureIn_eq_sub_of_slit`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module AlgebraicTopology BordismB TopologicalSpace

noncomputable section

namespace BordismPresentation.SignatureLayer

/-- Two maps of a compact space with the same fibres over two open sets identify the open
sets. -/
theorem exists_isOpenEmbedding_of_fibres {X A B : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace A] [T2Space A] [TopologicalSpace B] [T2Space B] (π : C(X, A)) (σ : C(X, B))
    (hπ : Surjective π) {U₀ : Opens A} {U : Set B} (hU : IsOpen U) (hUσ : U ⊆ range σ)
    (hmem : ∀ x, σ x ∈ U ↔ π x ∈ U₀)
    (hfib : ∀ x x', π x ∈ U₀ → π x' ∈ U₀ → (π x = π x' ↔ σ x = σ x')) :
    ∃ e : C(U₀, B), Topology.IsOpenEmbedding e ∧ range e = U ∧
      ∀ x (hx : π x ∈ U₀), e ⟨π x, hx⟩ = σ x := by
  classical
  let g : U₀ → B := fun v => σ (hπ v.1).choose
  have hg : ∀ x (hx : π x ∈ U₀), g ⟨π x, hx⟩ = σ x := fun x hx =>
    (hfib _ _ (by rw [(hπ (π x)).choose_spec]; exact hx) hx).1 (hπ (π x)).choose_spec
  have hrange : range g = U := by
    ext b
    constructor
    · rintro ⟨⟨v, hv⟩, rfl⟩
      obtain ⟨x, rfl⟩ := hπ v
      rw [hg x hv]
      exact (hmem x).2 hv
    · intro hb
      obtain ⟨x, rfl⟩ := hUσ hb
      exact ⟨⟨π x, (hmem x).1 hb⟩, hg x _⟩
  have hcont : Continuous g := continuous_iff_isClosed.2 fun C hC => by
    have h : g ⁻¹' C = Subtype.val ⁻¹' (π '' (σ ⁻¹' C)) := by
      ext ⟨v, hv⟩
      obtain ⟨x, rfl⟩ := hπ v
      constructor
      · intro hx
        exact ⟨x, by rwa [mem_preimage, hg x hv] at hx, rfl⟩
      · rintro ⟨x', hx', he⟩
        rw [mem_preimage, hg x hv, (hfib x x' hv (by rw [he]; exact hv)).1 he.symm]
        exact hx'
    rw [h]
    exact (((hC.preimage σ.continuous).isCompact.image π.continuous).isClosed).preimage
      continuous_subtype_val
  refine ⟨⟨g, hcont⟩, ?_, hrange, hg⟩
  show Topology.IsOpenEmbedding g
  refine .of_continuous_injective_isOpenMap hcont ?_ ?_
  · rintro ⟨v, hv⟩ ⟨v', hv'⟩ he
    obtain ⟨x, rfl⟩ := hπ v
    obtain ⟨x', rfl⟩ := hπ v'
    rw [hg x hv, hg x' hv'] at he
    exact Subtype.ext ((hfib x x' hv hv').2 he)
  · intro O hO
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
    have h : g '' (Subtype.val ⁻¹' O') = U ∩ (σ '' (π ⁻¹' O')ᶜ)ᶜ := by
      ext b
      constructor
      · rintro ⟨⟨v, hv⟩, hvO, rfl⟩
        obtain ⟨x, rfl⟩ := hπ v
        rw [hg x hv]
        refine ⟨(hmem x).2 hv, fun ⟨x', hx', he⟩ => hx' ?_⟩
        have hx'U : π x' ∈ U₀ := (hmem x').1 (he ▸ (hmem x).2 hv)
        show π x' ∈ O'
        rw [(hfib x' x hx'U hv).2 he]
        exact hvO
      · rintro ⟨hb, hb'⟩
        obtain ⟨x, rfl⟩ := hUσ hb
        exact ⟨⟨π x, (hmem x).1 hb⟩, not_not.1 fun h => hb' ⟨x, h, rfl⟩, hg x _⟩
    rw [h]
    exact hU.inter
      ((hO'.preimage π.continuous).isClosed_compl.isCompact.image
        σ.continuous).isClosed.isOpen_compl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P} {P' : Type} [TopologicalSpace P'] [ChartedSpace H P']
  [IsManifold I ∞ P'] {o' : Manifold.Orientation I P'}
  {W : Bounding I P o} {W' : Bounding I P' o'}
  {V : Type} [TopologicalSpace V] [T2Space V] [CompactSpace V]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) V] [IsManifold ((𝓡∂ 1).prod I) ∞ V]
  {oV : Manifold.Orientation ((𝓡∂ 1).prod I) V}

/-- A map which agrees after a local diffeomorphism with another preserves the orientations as
that one does. -/
theorem mdifferentiableAt_and_preservesAt_of_comp {M N L : Type} [TopologicalSpace M]
    [TopologicalSpace N] [TopologicalSpace L] {HM : Type} [TopologicalSpace HM]
    {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    {IM : ModelWithCorners ℝ EM HM} [ChartedSpace HM M] [IsManifold IM ∞ M]
    [ChartedSpace HM N] [IsManifold IM ∞ N] [ChartedSpace HM L] [IsManifold IM ∞ L]
    {oM : Manifold.Orientation IM M} {oN : Manifold.Orientation IM N}
    {oL : Manifold.Orientation IM L} {j : M → N} {g : N → L} {f : M → L} {x : M}
    (hj : IsLocalDiffeomorphAt IM IM ∞ j x) (hjo : oM.PreservesAt oN j x)
    (hf : MDifferentiableAt IM IM f x) (hfo : oM.PreservesAt oL f x)
    (heq : ∀ᶠ z in 𝓝 x, g (j z) = f z) :
    MDifferentiableAt IM IM g (j x) ∧ oN.PreservesAt oL g (j x) := by
  have hev : g =ᶠ[𝓝 (j x)] f ∘ hj.localInverse := by
    have ht : Tendsto hj.localInverse (𝓝 (j x)) (𝓝 x) := by
      have h := hj.localInverse_contMDiffAt.continuousAt
      rwa [ContinuousAt, hj.localInverse_left_inv hj.localInverse_mem_target] at h
    filter_upwards [hj.localInverse_eventuallyEq_right, ht.eventually heq] with y hy hy'
    rw [comp_apply, ← hy', show j (hj.localInverse y) = y from hy]
  have hd : MDifferentiableAt IM IM hj.localInverse (j x) :=
    hj.localInverse_contMDiffAt.mdifferentiableAt (by simp)
  have hx : hj.localInverse (j x) = x := hj.localInverse_left_inv hj.localInverse_mem_target
  have hio : oN.PreservesAt oM hj.localInverse (j x) := by
    refine Manifold.Orientation.PreservesAt.of_comp_right hjo ?_ hd
      (hj.contMDiffAt.mdifferentiableAt (by simp))
    exact (Manifold.Orientation.preservesAt_id oM x).congr_of_eventuallyEq
      hj.localInverse_eventuallyEq_left.symm
  rw [← hx] at hf hfo
  exact ⟨(hf.comp (j x) hd).congr_of_eventuallyEq hev,
    (hfo.comp hio hf hd).congr_of_eventuallyEq hev.symm⟩

/-- The points of the interior of a bounding manifold are dense. -/
theorem dense_core (W : Bounding I P o) : Dense W.core := by
  intro w
  by_cases hw : w ∈ W.core
  · exact subset_closure hw
  obtain ⟨⟨t, x⟩, ht, rfl⟩ := W.boundary_eq.le (not_not.1 hw)
  obtain rfl : t = Manifold.halfLineMk 0 := by
    rw [← Manifold.halfLineMk_coord t, show Manifold.halfLineCoord t = 0 from ht]
  have hc : Tendsto (fun s : ℝ => W.collar (Manifold.halfLineMk s, x)) (𝓝[>] 0)
      (𝓝 (W.collar (Manifold.halfLineMk 0, x))) :=
    ((W.isOpenEmbedding_collar.continuous.comp (Manifold.continuous_halfLineMk.prodMk
      continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto hc
    (eventually_mem_nhdsWithin.mono fun s hs => W.collar_mem_core hs x)

/-- **The signature of a slit union.** -/
theorem signatureIn_eq_sub_of_slit (hE : finrank ℝ E = 3)
    (hO : IsOrientation fun (z : singularChain V 4) x => Manifold.IsLocalCycleAt oV z x)
    (hV : ∀ v : V, ((𝓡∂ 1).prod I).IsInteriorPoint v) (φ : P ≃ₘ^∞⟮I, I⟯ P')
    (hφ : o.Preserves o' φ) {S : Set P} (hS : IsClosed S) {a : C(W.carrier, V)}
    {a' : C(W'.carrier, V)} {U : Set V} (hU : IsOpen U) (hUr : U ⊆ range a ∪ range a')
    (hmem : ∀ w, a w ∈ U ↔ ∀ x ∈ S, w ≠ W.collar (Manifold.halfLineMk 0, x))
    (hmem' : ∀ w, a' w ∈ U ↔ ∀ x ∈ S, w ≠ W'.collar (Manifold.halfLineMk 0, φ x))
    (hai : Injective a) (hai' : Injective a')
    (hagree : ∀ w w', a w ∈ U → (a w = a' w' ↔ ∃ x, w = W.collar (Manifold.halfLineMk 0, x) ∧
      w' = W'.collar (Manifold.halfLineMk 0, φ x)))
    (hd : ∀ w ∈ W.core, IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ a w ∧
      W.orientation.PreservesAt oV a w)
    (hd' : ∀ w ∈ W'.core, IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ a' w ∧
      (-W'.orientation).PreservesAt oV a' w) {s s' : ℤ}
    (hs : Manifold.IsSignature 1 W.orientation s)
    (hs' : Manifold.IsSignature 1 W'.orientation s') :
    signatureIn hO (k := 1 + 1) rfl U = s - s' := by
  have := W.compactSpace_boundary
  have : BoundarylessManifold I P := ⟨W.isInteriorPoint_boundary⟩
  obtain ⟨V₁, _, _, _, _, _, hV₁, oV₁, k, k', hk⟩ :=
    Bounding.exists_isSeamGluing W W' φ hφ
  obtain ⟨⟨hkc, hkc'⟩, ⟨hki, hki'⟩, ⟨hkcov, hkagree⟩, hkl, hkl', -⟩ := id hk
  have hVint : ∀ v : V₁, ((𝓡∂ 1).prod I).IsInteriorPoint v := fun v =>
    BoundarylessManifold.isInteriorPoint
  have hO₁ : IsOrientation fun (z : singularChain V₁ 4) x => Manifold.IsLocalCycleAt oV₁ z x :=
    Manifold.isOrientation_isLocalCycleAt oV₁ (Bounding.finrank_model hE) (by norm_num) hVint
  let π : C(W.carrier ⊕ W'.carrier, V₁) := ⟨Sum.elim k k', hkc.sumElim hkc'⟩
  let σ : C(W.carrier ⊕ W'.carrier, V) := ⟨Sum.elim a a', a.continuous.sumElim a'.continuous⟩
  have hπ : Surjective π := fun v => by
    rcases hkcov.ge (mem_univ v) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    exacts [⟨Sum.inl w, rfl⟩, ⟨Sum.inr w, rfl⟩]
  let U₀ : Opens V₁ := ⟨((fun x => k (W.collar (Manifold.halfLineMk 0, x))) '' S)ᶜ,
    (hS.isCompact.image (hkc.comp (W.isOpenEmbedding_collar.continuous.comp
      (by fun_prop)))).isClosed.isOpen_compl⟩
  have hbd : ∀ {x y : P}, W.collar (Manifold.halfLineMk 0, x) =
      W.collar (Manifold.halfLineMk 0, y) → x = y :=
    fun h => (Prod.ext_iff.1 (W.injective_collar h)).2
  have hsig : ∀ x, σ x ∈ U ↔ π x ∈ U₀ := by
    rintro (w | w)
    · refine (hmem w).trans ⟨fun h ⟨x, hx, he⟩ => h x hx (hki he).symm,
        fun h x hx he => h ⟨x, hx, congrArg k he.symm⟩⟩
    · refine (hmem' w).trans ⟨fun h ⟨x, hx, he⟩ => ?_, fun h x hx he => ?_⟩
      · obtain ⟨y, hxy, rfl⟩ := (hkagree _ _).1 he
        exact h y (hbd hxy ▸ hx) rfl
      · exact h ⟨x, hx, (hkagree _ _).2 ⟨x, rfl, he⟩⟩
  have hUσ : U ⊆ range σ := fun v hv => by
    rcases hUr hv with ⟨w, rfl⟩ | ⟨w, rfl⟩
    exacts [⟨Sum.inl w, rfl⟩, ⟨Sum.inr w, rfl⟩]
  have hfib : ∀ x x', π x ∈ U₀ → π x' ∈ U₀ → (π x = π x' ↔ σ x = σ x') := by
    rintro (w | w) (w' | w') hx hx'
    · exact ⟨fun h => congrArg a (hki h), fun h => congrArg k (hai h)⟩
    · exact (hkagree w w').trans (hagree w w' ((hsig (Sum.inl w)).2 hx)).symm
    · exact eq_comm.trans ((hkagree w' w).trans
        (hagree w' w ((hsig (Sum.inl w')).2 hx')).symm) |>.trans eq_comm
    · exact ⟨fun h => congrArg a' (hki' h), fun h => congrArg k' (hai' h)⟩
  obtain ⟨e, he, her, hev⟩ := exists_isOpenEmbedding_of_fibres π σ hπ hU hUσ hsig hfib
  -- the dense set where everything is smooth
  let D : Set V₁ := k '' W.core ∪ k' '' W'.core
  have hD : Dense D := fun v => by
    rcases hkcov.ge (mem_univ v) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact closure_mono subset_union_left
        (image_closure_subset_closure_image hkc ⟨w, dense_core W w, rfl⟩)
    · exact closure_mono subset_union_right
        (image_closure_subset_closure_image hkc' ⟨w, dense_core W' w, rfl⟩)
  have hUint : ∀ u : U₀, ((𝓡∂ 1).prod I).IsInteriorPoint u := fun u =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 (hVint _)
  have hO₀ : IsOrientation fun (z : singularChain U₀ 4) x =>
      Manifold.IsLocalCycleAt (oV₁.restrictOpens U₀) z x :=
    Manifold.isOrientation_isLocalCycleAt _ (Bounding.finrank_model hE) (by norm_num) hUint
  have : LocallyConnectedSpace V₁ := by
    have hI := ((𝓡∂ 1).prod I).isClosedEmbedding.isEmbedding.toHomeomorph
    have := ((𝓡∂ 1).prod I).convex_range.locallyPathConnectedSpace
    have := hI.locallyConnectedSpace
    exact ChartedSpace.locallyConnectedSpace (ModelProd (EuclideanHalfSpace 1) H) V₁
  have : LocallyConnectedSpace U₀ := U₀.2.locallyConnectedSpace
  let val₁ : C(U₀, V₁) := ⟨Subtype.val, continuous_subtype_val⟩
  have hval : Topology.IsOpenEmbedding val₁ := U₀.2.isOpenEmbedding_subtypeVal
  have hor₁ : MapsOrientation val₁
      (fun (z : singularChain U₀ 4) x => Manifold.IsLocalCycleAt (oV₁.restrictOpens U₀) z x)
      fun (z : singularChain V₁ 4) x => Manifold.IsLocalCycleAt oV₁ z x :=
    mapsOrientation_of_dense (Bounding.finrank_model hE) (Bounding.finrank_model hE) (by norm_num)
      hUint hVint hval dense_univ fun u _ =>
      ⟨(contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero u,
        oV₁.restrictOpens_preserves U₀ u⟩
  have hor : MapsOrientation e
      (fun (z : singularChain U₀ 4) x => Manifold.IsLocalCycleAt (oV₁.restrictOpens U₀) z x)
      fun (z : singularChain V 4) x => Manifold.IsLocalCycleAt oV z x := by
    refine mapsOrientation_of_dense (Bounding.finrank_model hE) (Bounding.finrank_model hE)
      (by norm_num) hUint hV he (hD.preimage hval.isOpenMap) ?_
    classical
    -- `e` extended to the whole manifold
    let g : V₁ → V := fun v => if hv : v ∈ U₀ then e ⟨v, hv⟩ else σ (hπ v).choose
    have hge : ∀ u : U₀, g u = e u := fun u => dif_pos u.2
    suffices h : ∀ v ∈ D, v ∈ U₀ → MDifferentiableAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) g v ∧
        oV₁.PreservesAt oV g v by
      intro u hu
      obtain ⟨hgd, hgo⟩ := h u hu u.2
      have hde := (contMDiff_subtype_val (n := 1) (U := U₀)
        (I := (𝓡∂ 1).prod I)).mdifferentiable one_ne_zero u
      have hfun : g ∘ Subtype.val = (e : U₀ → V) := funext hge
      rw [← hfun]
      exact ⟨hgd.comp u hde,
        hgo.comp (oV₁.restrictOpens_preserves U₀ u) hgd hde⟩
    rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) hvU
    · have hw' := hkl w (notMem_collar_image_of_mem_core W hw)
      refine mdifferentiableAt_and_preservesAt_of_comp hw'.1 hw'.2
        ((hd w hw).1.mdifferentiableAt (by simp)) (hd w hw).2 ?_
      filter_upwards [hkc.continuousAt.preimage_mem_nhds (U₀.2.mem_nhds hvU)] with z hz
      exact (hge ⟨k z, hz⟩).trans (hev (Sum.inl z) hz)
    · have hw' := hkl' w fun ⟨p, hp, hpw⟩ => hw (by
        rw [← hpw]
        exact W'.boundary_eq.ge ⟨(p.1, φ p.2), hp, rfl⟩)
      refine mdifferentiableAt_and_preservesAt_of_comp hw'.1 hw'.2
        ((hd' w hw).1.mdifferentiableAt (by simp)) (hd' w hw).2 ?_
      filter_upwards [hkc'.continuousAt.preimage_mem_nhds (U₀.2.mem_nhds hvU)] with z hz
      exact (hge ⟨k' z, hz⟩).trans (hev (Sum.inr z) hz)
  rw [← her, signatureIn_range_eq hO hO₁ hO₀ (by norm_num) rfl even_two he hor hval hor₁,
    show range val₁ = (U₀ : Set V₁) from Subtype.range_val,
    show (U₀ : Set V₁) = ((fun x => k (W.collar (Manifold.halfLineMk 0, x))) '' S)ᶜ from rfl,
    signatureIn_compl_seam_eq hk hO₁ hS,
    signatureIn_univ_eq_sub_of_isSeamGluing hk hO₁ hE hs hs' hVint]

end BordismPresentation.SignatureLayer
