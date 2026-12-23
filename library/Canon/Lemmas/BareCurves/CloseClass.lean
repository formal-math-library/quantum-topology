/-
Bare maps that are close off finitely many points have the same class.
-/
import Canon.Lemmas.BareCurves.Collapse
import Canon.Lemmas.BareCurves.ExactApproach
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.FurtherProofs.SkeinCount.CurveClass
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicRestrict
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Canon.Lemmas.StatementNotions.OpenModuli.BorderedSurface

/-!
# The class of a bare map that is close to another off finitely many points

Up to chains near the boundary and near a finite set `P`, a fundamental cycle of a surface is
determined by what it is elsewhere.  A bare map `u` that is close to `v` off `P` is homotopic to `v`
there, and sends the rest of its domain near `v P`.  So the images of the fundamental cycles are
homologous up to a small neighbourhood of the Lagrangian and of `v P`, hence relative to the
Lagrangian.

## Main results

* `BareCurves.mdifferentiableAt_of_injective`: injective holomorphic maps.
* `BareCurves.homologousRel_push`: fundamental cycles off a compact set.
* `BareCurves.exists_hasClass_of_isCloseOff`: the classes agree.
-/

open AlgebraicTopology Function Set Filter Topology TopologicalSpace
open BorderedRiemannSurface (IsHolomorphic)
open EuclideanHalfSpace SkeinCount
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves

section Surfaces

variable {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T]

omit [BorderedRiemannSurface S] [BorderedRiemannSurface T] in
/-- A map that is holomorphic on an open set is so on the smaller ones. -/
theorem isHolomorphic_of_le {U V : Opens S} (hUV : U ≤ V) {f : S → T}
    (hf : IsHolomorphic fun p : V => f p) : IsHolomorphic fun p : U => f p := by
  refine ⟨hf.1.comp (continuous_inclusion hUV), fun e he e' he' => ?_⟩
  obtain ⟨x, hx⟩ := mem_iUnion.1 he
  obtain rfl := mem_singleton_iff.1 hx
  set c := chartAt (EuclideanHalfSpace 2) (x : S)
  let e₁ := c.subtypeRestr (s := U) ⟨x⟩
  let e₂ := c.subtypeRestr (s := V) ⟨inclusion hUV x⟩
  have h : ∀ y ∈ e₁.target, y ∈ e₂.target ∧ ((e₂.symm y : V) : S) = (e₁.symm y : U) := by
    intro y hy
    have h1 := congrArg Subtype.val (c.subtypeRestr_symm_eqOn_of_le ⟨x⟩ ⟨inclusion hUV x⟩ hUV hy)
    refine ⟨?_, h1⟩
    have h2 := c.map_subtype_source (s := V) ⟨inclusion hUV x⟩ (x := inclusion hUV (e₁.symm y))
      (by simpa [e₁] using e₁.map_target hy)
    have h3 : c (inclusion hUV (e₁.symm y) : V) = y := e₁.right_inv hy
    rwa [h3] at h2
  refine ((hf.2 e₂ (chart_mem_atlas _ (⟨x, hUV x.2⟩ : V)) e' he').mono fun z hz => ⟨hz.1,
    (h _ hz.2.1).1, ?_⟩).congr fun z hz => ?_
  · have := hz.2.2
    rw [mem_preimage, mem_preimage] at this ⊢
    rwa [(h _ hz.2.1).2]
  · simp only [comp_apply]
    rw [← (h _ hz.2.1).2]

omit [BorderedRiemannSurface S] [BorderedRiemannSurface T] in
/-- An injective holomorphic map is differentiable at the interior points, with an injective
differential. -/
theorem mdifferentiableAt_of_injective {f : S → T} (hf : IsHolomorphic f) (hi : Injective f) {p : S}
    (hp : (𝓡∂ 2).IsInteriorPoint p) :
    MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f p ∧ Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f p) := by
  set c := chartAt (EuclideanHalfSpace 2) p
  set d := chartAt (EuclideanHalfSpace 2) (f p)
  set w : EuclideanSpace ℝ (Fin 2) := extChartAt (𝓡∂ 2) p p
  let U : Set ℂ := {z | 0 < z.im ∧ ofComplex z ∈ c.target ∩ c.symm ⁻¹' (f ⁻¹' d.source)}
  let g : ℂ → ℂ := toComplex ∘ (d ∘ f ∘ c.symm) ∘ ofComplex
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_im).inter
    ((c.isOpen_inter_preimage_symm (d.open_source.preimage hf.1)).preimage continuous_ofComplex)
  have hw : planeEquiv w ∈ U := by
    have hw : w ∈ interior (range (𝓡∂ 2)) := hp
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at hw
    have h0 : ofComplex (planeEquiv w) = c p := ofComplex_toComplex (c p)
    refine ⟨hw, ?_⟩
    rw [h0]
    refine ⟨c.map_source (mem_chart_source _ p), ?_⟩
    rw [mem_preimage, mem_preimage, c.left_inv (mem_chart_source _ p)]
    exact mem_chart_source _ (f p)
  have hg : DifferentiableOn ℂ g U := hf.2 c (chart_mem_atlas _ p) d (chart_mem_atlas _ (f p))
  have hgi : InjOn g U := fun y hy z hz h => by
    have h1 := d.injOn hy.2.2 hz.2.2 ((LeftInverse.injective ofComplex_toComplex) h)
    have h2 := congrArg toComplex (c.symm.injOn hy.2.1 hz.2.1 (hi h1))
    rwa [toComplex_ofComplex hy.1.le, toComplex_ofComplex hz.1.le] at h2
  have hne := StableMappingClass.Moduli.deriv_ne_zero_of_injOn hU hg hgi hw
  have hd := ((hg.differentiableAt (hU.mem_nhds hw)).hasFDerivAt.restrictScalars ℝ)
  have hD := (planeEquiv.symm.hasFDerivAt.comp _ hd).comp w planeEquiv.hasFDerivAt
  have hF : writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) p f = (planeEquiv.symm ∘ g) ∘ planeEquiv := by
    funext v
    have h : ofComplex (planeEquiv v) = (𝓡∂ 2).symm v :=
      congrArg (𝓡∂ 2).symm (planeEquiv.symm_apply_apply v)
    show _ = planeEquiv.symm (toComplex (d (f (c.symm (ofComplex (planeEquiv v))))))
    rw [h]
    exact (planeEquiv.symm_apply_apply _).symm
  rw [← hF] at hD
  have hm : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) f p _ := ⟨hf.1.continuousAt, hD.hasFDerivWithinAt⟩
  refine ⟨hm.mdifferentiableAt, ?_⟩
  rw [hm.mfderiv]
  refine planeEquiv.symm.injective.comp (Injective.comp (fun y z h => ?_) planeEquiv.injective)
  simpa [fderiv_eq_smul_deriv, hne] using h

/-- A chain that represents the orientation of a surface on `A` is carried by an injective
holomorphic map to a fundamental cycle, up to chains off the image of `A`. -/
theorem homologousRel_push [CompactSpace T] {f : C(S, T)} (hf : IsHolomorphic f) (hi : Injective f)
    {A : Set S} (hA : ∀ p ∈ A, (𝓡∂ 2).IsInteriorPoint p) {B : Set T} (hB : IsOpen B)
    (hTB : (𝓡∂ 2).boundary T ⊆ B) (hAB : ∀ p ∉ A, f p ∈ B) (hBA : ∀ q ∉ B, ∃ p ∈ A, f p = q)
    {ν : singularChain S 2} (hν : singularChainBoundary S 2 ν ∈ singularChainsIn S Aᶜ 1)
    (hν' : ∀ p ∈ A, Manifold.IsLocalCycleAt (BorderedRiemannSurface.orientation S) ν p)
    {z : singularChain T 2}
    (hz : Manifold.IsFundamentalCycle (BorderedRiemannSurface.orientation T) z) :
    HomologousRel B (singularChainPush 2 f ν) z := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hint : ∀ q ∈ Bᶜ, (𝓡∂ 2).IsInteriorPoint q := fun q hq =>
    ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint q).resolve_right fun h => hq (hTB h)
  have h := (Manifold.isLocallyDetected_of_isInteriorPoint (I := 𝓡∂ 2) hn
    hB.isClosed_compl.isCompact hint).2 (z - singularChainPush 2 f ν) ?_ fun q hq => ?_
  · rw [compl_compl] at h
    exact .of_sub h
  · rw [compl_compl, map_sub, singularChainBoundary_singularChainPush]
    exact Submodule.sub_mem _ (singularChainsIn_mono hTB _ hz.2.1)
      (singularChainPush_mem_singularChainsIn _ f hAB hν)
  · obtain ⟨p, hp, rfl⟩ := hBA q hq
    obtain ⟨hd, hinj⟩ := mdifferentiableAt_of_injective hf hi (hA p hp)
    obtain ⟨w, u, hu, hw⟩ := (Manifold.IsLocalCycleAt.push hn f (hA p hp) (hint _ hq) hd
      (preservesAt_orientation hf (hA p hp) hd hinj) (fun y hy => hi hy) (hν' p hp)).homologousRel
        hn (hint _ hq) (hz.2.2 _ (hint _ hq))
    exact ⟨-w, -u, Submodule.neg_mem _ hu, by rw [map_neg, hw]; abel⟩

end Surfaces

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M]

/-- A homotopy that stays in `Y` over the boundary of a chain carries it to homologous chains, up to
chains of `Y`. -/
theorem homologousRel_homotopySlice {Z : Type} [TopologicalSpace Z] (F : C(unitInterval × Z, X))
    {B : Set Z} {Y : Set X} (hF : ∀ p ∈ B, ∀ t, F (t, p) ∈ Y) {ν : singularChain Z 2}
    (hν : singularChainBoundary Z 2 ν ∈ singularChainsIn Z B 1) :
    HomologousRel Y (singularChainPush 2 (homotopySlice F 0) ν)
      (singularChainPush 2 (homotopySlice F 1) ν) :=
  ⟨prismOperator F 2 ν, prismOperator F 1 (singularChainBoundary Z 2 ν),
    prismOperator_mem_singularChainsIn F 1 hF hν, singularChainBoundary_prismOperator_succ F 1 ν⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

variable (E F) in
include E F in
/-- **Bare maps that are close to a bare map off finitely many points have its class.** -/
theorem exists_hasClass_of_isCloseOff [T4Space X] {i : M → X} (hi : IsClosedEmbedding i)
    (v : BareMap (range i)) (P : Finset v.carrier) :
    ∃ W : Set v.carrier, IsOpen W ∧ ↑P ⊆ W ∧
      ∃ U : Set (v.carrier × X), IsOpen U ∧ (∀ p, (p, v.toFun p) ∈ U) ∧
        ∀ (u : BareMap (range i)) (ψ : v.carrier → u.carrier), BareMap.IsExactOff W U ψ →
          ∀ A, HasClass (range i) u.toFun A → HasClass (range i) v.toFun A := by
  have hK : IsCompact (range v.toFun) := isCompact_range v.continuous_toFun
  obtain ⟨N, Γ, hN, hKN, hΓ, hΓ1, hΓx⟩ := exists_shortPaths E hK
  obtain ⟨Y, hY, hKY, hYi⟩ := exists_homologousRel_range E F hi hK
    (P.finite_toSet.image v.toFun) (image_subset_range _ _)
  -- neighbourhoods of the boundary and of `P`
  have hC : IsClosed ((𝓡∂ 2).boundary v.carrier ∪ P) :=
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).union P.finite_toSet.isClosed
  obtain ⟨W', hW', hCW', hWY⟩ := normal_exists_closure_subset hC (hY.preimage v.continuous_toFun) <|
    union_subset (fun p hp => hKY (Or.inl ⟨v.mapsTo_boundary hp, mem_range_self p⟩))
      fun p hp => hKY (Or.inr (mem_image_of_mem _ hp))
  obtain ⟨W, hW, hCW, hWW⟩ := normal_exists_closure_subset hC hW' hCW'
  -- the neighbourhood of the graph
  have hv : Continuous fun q : v.carrier × X => v.toFun q.1 :=
    v.continuous_toFun.comp continuous_fst
  let N' : Set (v.carrier × X) := (fun q => (v.toFun q.1, q.2)) ⁻¹' N
  have hN' : IsOpen N' := hN.preimage (hv.prodMk continuous_snd)
  let Z : Set (v.carrier × X) := {q | ∀ t, (q, t) ∈ N' ×ˢ univ ∩
    (fun q : (v.carrier × X) × unitInterval => Γ ((v.toFun q.1.1, q.1.2), q.2)) ⁻¹' Y}
  have hZ : IsOpen Z := isOpen_setOf_forall_mem <| ContinuousOn.isOpen_inter_preimage
    (hΓ.comp (((hv.comp continuous_fst).prodMk (continuous_snd.comp continuous_fst)).prodMk
      continuous_snd).continuousOn fun q hq => ⟨hq.1, trivial⟩)
      (hN'.prod isOpen_univ) hY
  refine ⟨W, hW, subset_union_right.trans hCW, N' ∩ (Prod.fst ⁻¹' (closure W')ᶜ ∪ Z) ∩
    Prod.snd ⁻¹' ((range i)ᶜ ∪ Y), (hN'.inter ((isClosed_closure.isOpen_compl.preimage
      continuous_fst).union hZ)).inter ((hi.isClosed_range.isOpen_compl.union hY).preimage
        continuous_snd), fun p => ?_, fun u ψ h A hA => ?_⟩
  · refine ⟨⟨hKN _ (mem_range_self p), ?_⟩, ?_⟩
    · refine (em (p ∈ closure W')).symm.imp_right fun hp t =>
        ⟨⟨hKN _ (mem_range_self p), trivial⟩, ?_⟩
      show Γ ((v.toFun p, v.toFun p), t) ∈ Y
      rw [hΓx _ _ (hKN _ (mem_range_self p))]
      exact hWY hp
    · exact (em (v.toFun p ∈ range i)).symm.imp_right fun hp => hKY (Or.inl ⟨hp, mem_range_self p⟩)
  obtain ⟨⟨O, hO, hψ, hψ'⟩, h1, h2⟩ := h
  -- the part of the domain off `W`
  let O' : Opens v.carrier := ⟨(closure W)ᶜ, isClosed_closure.isOpen_compl⟩
  have hO' : O' ≤ O := fun p hp => hO fun hp' => hp (subset_closure hp')
  have := StatementNotions.OpenModuli.borderedRiemannSurface_opens O'
  let A' : Set O' := {p | (p : v.carrier) ∉ W'}
  have hA' : IsCompact A' := by
    refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    convert hW'.isClosed_compl.isCompact using 1
    ext p
    exact ⟨fun ⟨q, hq, h⟩ => h ▸ hq, fun hp => ⟨⟨p, fun h => hp (hWW h)⟩, hp, rfl⟩⟩
  have hAi : ∀ p ∈ A', (𝓡∂ 2).IsInteriorPoint p := fun p hp =>
    ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint (p : v.carrier)).resolve_right fun h =>
      hp (hCW' (Or.inl h))
  obtain ⟨ν, hν, hν'⟩ := Manifold.exists_forall_isLocalCycleAt
    (BorderedRiemannSurface.orientation O') finrank_euclideanSpace_fin hA' hAi
  let ι : C(O', v.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(O', u.carrier) := ⟨fun p => ψ p, hψ.continuous.comp (continuous_inclusion hO')⟩
  obtain ⟨hu, hu', z, hz, rfl⟩ := hasClass_iff.1 hA
  obtain ⟨y, hy⟩ := Manifold.exists_isFundamentalCycle_surface
    (BorderedRiemannSurface.orientation v.carrier)
  have hq : ∀ q, ∃ p, (p, u.toFun q) ∈ N' ∩ (Prod.fst ⁻¹' (closure W')ᶜ ∪ Z) ∩
      Prod.snd ⁻¹' ((range i)ᶜ ∪ Y) ∧ (p ∉ W → ψ p = q) := fun q => by
    by_cases hq : q ∈ ψ '' Wᶜ
    · obtain ⟨p, hp, rfl⟩ := hq
      exact ⟨p, h1 p hp, fun _ => rfl⟩
    · obtain ⟨p, hp, hpq⟩ := h2 q hq
      exact ⟨p, hpq, fun h => (h hp).elim⟩
  have hY1 : ∀ p x, (p, x) ∈ N' ∩ (Prod.fst ⁻¹' (closure W')ᶜ ∪ Z) → p ∈ closure W' → x ∈ Y := by
    intro p x hp hp'
    have := ((hp.2.resolve_left (not_not.2 hp')) 1).2
    rwa [mem_preimage, (hΓ1 _ hp.1).2] at this
  have hvy : HomologousRel Y (singularChainPush 2 ⟨v.toFun, v.continuous_toFun⟩
      (singularChainPush 2 ι ν)) (singularChainPush 2 ⟨v.toFun, v.continuous_toFun⟩ y) := by
    refine HomologousRel.push ⟨v.toFun, v.continuous_toFun⟩ (S := W') (T := Y)
      (fun p hp => hWY (subset_closure hp)) (homologousRel_push (f := ι) ?_ Subtype.val_injective
        hAi hW' (subset_union_left.trans hCW') (fun p hp => not_not.1 hp)
          (fun q hq => ⟨⟨q, fun h => hq (hWW h)⟩, hq, rfl⟩) hν hν' hy)
    exact isHolomorphic_comp_coe (f := id)
      ⟨continuous_id, BorderedRiemannSurface.isHolomorphicInside⟩ O'
  have huz : HomologousRel Y (singularChainPush 2 ⟨u.toFun, hu⟩ (singularChainPush 2 f ν))
      (singularChainPush 2 ⟨u.toFun, hu⟩ z) := by
    refine HomologousRel.push ⟨u.toFun, hu⟩ (S := u.toFun ⁻¹' Y) (fun p hp => hp)
      (homologousRel_push (f := f) (isHolomorphic_of_le hO' hψ')
        (hψ.injective.comp (inclusion_injective hO')) hAi (hY.preimage hu) (fun q hq' => ?_)
          (fun p hp => ?_) (fun q hq' => ?_) hν hν' hz)
    · obtain ⟨p, hp, -⟩ := hq q
      exact hp.2.resolve_left (not_not.2 (hu' hq'))
    · exact hY1 p _ (h1 p fun h => p.2 (subset_closure h)).1 (subset_closure (not_not.1 hp))
    · obtain ⟨p, hp, hpq⟩ := hq q
      have hpW : p ∉ closure W' := fun h => hq' (hY1 p _ hp.1 h)
      have hpW' : p ∉ closure W := fun h => hpW (subset_closure (hWW h))
      exact ⟨⟨p, hpW'⟩, fun h => hpW (subset_closure h), hpq fun h => hpW' (subset_closure h)⟩
  have hF : HomologousRel Y (singularChainPush 2 ⟨v.toFun, v.continuous_toFun⟩
      (singularChainPush 2 ι ν)) (singularChainPush 2 ⟨u.toFun, hu⟩ (singularChainPush 2 f ν)) := by
    have hN1 : ∀ p : O', (v.toFun p, u.toFun (f p)) ∈ N := fun p =>
      (h1 p fun h => p.2 (subset_closure h)).1.1
    let F : C(unitInterval × O', X) := ⟨fun q => Γ ((v.toFun q.2, u.toFun (f q.2)), q.1),
      hΓ.comp_continuous ((((v.continuous_toFun.comp continuous_subtype_val).comp
        continuous_snd).prodMk ((hu.comp f.continuous).comp continuous_snd)).prodMk continuous_fst)
          fun q => ⟨hN1 q.2, trivial⟩⟩
    have h0 : homotopySlice F 0 = (⟨v.toFun, v.continuous_toFun⟩ : C(_, _)).comp ι :=
      ContinuousMap.ext fun p => (hΓ1 _ (hN1 p)).1
    have h1' : homotopySlice F 1 = (⟨u.toFun, hu⟩ : C(_, _)).comp f :=
      ContinuousMap.ext fun p => (hΓ1 _ (hN1 p)).2
    rw [← singularChainPush_comp, ← singularChainPush_comp, ← h0, ← h1']
    refine homologousRel_homotopySlice F (B := A'ᶜ) (fun p hp t => ?_) hν
    exact (((h1 p fun h => p.2 (subset_closure h)).1.2.resolve_left
      (not_not.2 (subset_closure (not_not.1 hp)))) t).2
  refine hasClass_iff.2 ⟨v.continuous_toFun, v.mapsTo_boundary, y, hy, ?_⟩
  exact relChainClass_eq_of_homologousRel (push_mem hu hu' hz) (hYi _ _ (push_mem hu hu' hz)
    (push_mem _ v.mapsTo_boundary hy) ((huz.symm.trans hF.symm).trans hvy))

end BareCurves
