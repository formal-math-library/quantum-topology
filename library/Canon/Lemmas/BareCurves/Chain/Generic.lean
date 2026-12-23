/-
Lemmas only: boundaries that are nowhere tangent to a field, and transversality to a four-chain.
-/
import Canon.Lemmas.BareCurves.Chain.Basic
import Canon.Lemmas.BareCurves.ChainPosition
import Canon.Lemmas.BareCurves.Position.Compact
import Canon.Lemmas.BareCurves.Position.CompactChain
import Canon.Lemmas.BareCurves.Position.Parallel
import Canon.Lemmas.Manifold.FieldAlongMap

/-!
# Curves transverse to a four-chain are generic

Almost all curves near a clean one have a boundary that is nowhere tangent to a given vector field
of the threefold.  Those near such a curve are almost all transverse to a given four-chain.

## Main results

* `BareCurves.isGeneric_isAcross`: the boundary and a vector field.
* `BareCurves.isGeneric_isTransverse`: the curve and a four-chain.
-/

open Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

section Diffeo

variable {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T] (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) {u : T → X}

/-- A diffeomorphism keeps the direction of the boundary, up to a factor. -/
theorem exists_edgeDeriv_comp {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) :
    ∃ c : ℝ, c ≠ 0 ∧ edgeDeriv E (u ∘ e) p = c • edgeDeriv E u (e p) := by
  set D := surfaceDeriv e p with hD
  have hin (v : EuclideanSpace ℝ (Fin 2)) (hv : 0 ≤ v 0) : 0 ≤ D v 0 := by
    let : ChartedSpace (EuclideanHalfSpace (1 + 1)) T :=
      inferInstanceAs (ChartedSpace (EuclideanHalfSpace 2) T)
    refine Manifold.mfderiv_apply_zero_nonneg (m := 1) (W := T) (e.mdifferentiable (by simp) p)
      ((BorderedRiemannSurface.apply_mem_boundary_iff e p).2 hp) ?_
    have hr := extChartAt_target_subset_range p (mem_extChartAt_target (I := 𝓡∂ 2) p)
    rw [range_modelWithCornersEuclideanHalfSpace] at hr ⊢
    exact add_nonneg hr hv
  have h0 : D (EuclideanSpace.single 1 1) 0 = 0 :=
    le_antisymm (by simpa using hin (-EuclideanSpace.single 1 1) (by simp)) (hin _ (by simp))
  have h1 : D (EuclideanSpace.single 1 1) =
      D (EuclideanSpace.single 1 1) 1 • EuclideanSpace.single 1 1 := by
    ext k
    fin_cases k <;> simp [h0]
  refine ⟨D (EuclideanSpace.single 1 1) 1, fun h2 => ?_, ?_⟩
  · have h3 := DFunLike.congr_fun (surfaceDeriv_symm_comp e p) (EuclideanSpace.single 1 1)
    rw [ContinuousLinearMap.comp_apply, ← hD, h1, h2, zero_smul, map_zero] at h3
    simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h3
  · rw [edgeDeriv, curveDeriv_comp, ContinuousLinearMap.comp_apply, ← hD, h1, map_smul]
    simp [edgeDeriv]

/-- A diffeomorphism keeps the independence of the direction of the boundary. -/
theorem linearIndependent_edgeDeriv_comp {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) {x : E}
    (h : LinearIndependent ℝ ![edgeDeriv E u (e p), x]) :
    LinearIndependent ℝ ![edgeDeriv E (u ∘ e) p, x] := by
  obtain ⟨c, hc, h1⟩ := exists_edgeDeriv_comp (E := E) e (u := u) hp
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  rw [h1, smul_smul] at hst
  exact (h _ _ hst).imp_left fun h => (mul_eq_zero.1 h).resolve_right hc

/-- A diffeomorphism keeps the transversality to a chain. -/
theorem isTransverse_comp [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {i : M → X} {J : EndoField E X} {o : Orientation (𝓡 3) M} {a : ∀ m : M, TangentSpace (𝓡 3) m}
    {C : FourChain J i o a} (h : C.IsTransverse u) : C.IsTransverse (u ∘ e) where
  contMDiff := h.contMDiff.comp e.contMDiff
  exists_linearIndependent p hp := by
    obtain ⟨m, hm, hl⟩ := h.exists_linearIndependent (e p)
      ((BorderedRiemannSurface.apply_mem_boundary_iff e p).2 hp)
    exact ⟨m, hm, linearIndependent_edgeDeriv_comp e hp hl⟩
  notMem_range p hp := h.notMem_range (e p)
    ((BorderedRiemannSurface.apply_mem_interior_iff e p).2 hp)
  surjective_sumDeriv p hp x hx y := by
    obtain ⟨⟨b, b'⟩, rfl⟩ := h.surjective_sumDeriv (e p)
      ((BorderedRiemannSurface.apply_mem_interior_iff e p).2 hp) x hx y
    obtain ⟨b'', hb⟩ := (range_curveDeriv_comp (E := E) (u := u) (e := e) p).ge ⟨b, rfl⟩
    exact ⟨(b'', b'), congrArg (· + _) hb⟩

end Diffeo

variable {M : Type} {i : M → X}

section Clean

variable {u : BareMap (range i)} (hu : IsClean E u)

include hu

/-- Clean curves are immersed. -/
theorem IsClean.curveDeriv_ne_zero (p : u.carrier) : curveDeriv (E := E) u.toFun p ≠ 0 := fun h =>
  (PiLp.single_eq_zero_iff _ _).not.2 one_ne_zero
    (hu.2.2.1 p ((DFunLike.congr_fun h (EuclideanSpace.single 0 1)).trans
      (map_zero (curveDeriv (E := E) u.toFun p)).symm))

/-- Clean curves have no nodes. -/
theorem IsClean.nodes_eq_empty : nodes i u.toFun = ∅ :=
  eq_empty_of_forall_notMem fun p => by
    rintro (⟨q, hqp, hq⟩ | ⟨hp, hp'⟩)
    exacts [hqp (hu.2.1 hq), hu.2.2.2 p hp hp']

end Clean

variable [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A part of a family of maps. -/
theorem IsMapFamily.mono {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {J : V → EndoField E X}
    {U U' : Set V} {w : V → S → X} (h : IsMapFamily J i U w) (hU' : IsOpen U') (hU : U' ⊆ U) :
    IsMapFamily J i U' w where
  finrank_eq := h.finrank_eq
  isSmoothEmbedding := h.isSmoothEmbedding
  isClosed_range := h.isClosed_range
  isOpen := hU'
  isSmoothFamily z hz := h.isSmoothFamily z (hU hz)
  isTotallyReal z hz := h.isTotallyReal z (hU hz)
  contMDiffOn := h.contMDiffOn.mono (prod_mono_left hU)
  mapsTo z hz := h.mapsTo z (hU hz)
  isHolomorphic z hz := h.isHolomorphic z (hU hz)
  injective_or z hz := h.injective_or z (hU hz)

variable [FiniteDimensional ℝ E] [T2Space X]

section Near

open NearMaps

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {J₀ : EndoField E X} {u : S → X}
  (hu : IsMapFamily (fun _ : Fin 0 → ℝ => J₀) i univ fun _ => u)

include hu

/-- The maps near a map without nodes have none. -/
theorem eventually_nodes_eq_empty (h : nodes i u = ∅) (hd : ∀ p, curveDeriv (E := E) u p ≠ 0) :
    ∀ᶠ v in nearMaps E i u, nodes i v.1 = ∅ := by
  have h1 : ∀ᶠ v in nearMaps E i u, ∀ P : S × S, v.1 P.1 = v.1 P.2 → P.1 = P.2 := by
    refine eventually_forall_of_nhds fun ⟨p, q⟩ => ?_
    rcases eq_or_ne p q with rfl | hpq
    · exact eventually_eq_of_eq hu (hd p)
    · exact (eventually_ne hu fun hp => h.le (.inl ⟨p, hpq, hp⟩ : q ∈ nodes i u)).mono
        fun r hr hr' => (hr hr').elim
  have h2 : ∀ᶠ v in nearMaps E i u, ∀ p, v.1 p ∈ range i → p ∈ (𝓡∂ 2).boundary S := by
    refine eventually_forall_of_nhds fun p => ?_
    by_cases hp : p ∈ (𝓡∂ 2).boundary S
    · exact eventually_mem_boundary hu hp (hd p)
    · have hp' := ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).2 hp
      exact (((tendsC1_nearMaps hu).tendsto (mem_univ p)).eventually
        (hu.isClosed_range.isOpen_compl.mem_nhds fun hi => h.le (.inr ⟨hp', hi⟩ : p ∈ nodes i u)
          )).mono fun q hq hq' => (hq hq').elim
  filter_upwards [h1, h2] with v h1 h2
  refine eq_empty_of_forall_notMem ?_
  rintro p (⟨q, hqp, hq⟩ | ⟨hp, hp'⟩)
  · exact hqp (h1 (q, p) hq)
  · exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 hp (h2 p hp')

/-- If the boundary of `u` is nowhere tangent to a vector field, neither are those of the maps near
`u`. -/
theorem eventually_linearIndependent_threefoldDeriv [IsManifold (𝓡 3) ∞ M]
    {a : ∀ m : M, TangentSpace (𝓡 3) m}
    (ha : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun m => (⟨m, a m⟩ : TangentBundle (𝓡 3) M))
    (h : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = u p →
      LinearIndependent ℝ ![edgeDeriv E u p, threefoldDeriv i m (a m)]) :
    ∀ᶠ v in nearMaps E i u, ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = v.1 p →
      LinearIndependent ℝ ![edgeDeriv E v.1 p, threefoldDeriv i m (a m)] := by
  refine (eventually_forall_of_isCompact (D := fun v p => p ∈ (𝓡∂ 2).boundary S → ∀ m, i m = v.1 p →
    LinearIndependent ℝ ![edgeDeriv E v.1 p, threefoldDeriv i m (a m)])
      ((𝓡∂ 2).isClosed_boundary (M := S) (n := ∞) (by simp)).isCompact fun p hp => ?_).mono
        fun v hv p hp => hv p hp hp
  obtain ⟨m, hm⟩ := hu.mapsTo 0 (mem_univ _) hp
  obtain ⟨g, hg, hg'⟩ := exists_contMDiff_mfderiv_eq_id (E' := E) (u p)
  have hgd := hg.mdifferentiable (n := ∞) (by simp)
  have hud := (hu.contMDiff (mem_univ 0)).mdifferentiable (n := ∞) (by simp)
  have hi := hu.isSmoothEmbedding.contMDiff
  let D (x : X) : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x
  have h1 {v : S → X} (hv : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, E) v) (p) :
      edgeDeriv E (g ∘ v) p = D (v p) (edgeDeriv E v p) :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L (EuclideanSpace.single 1 (1 : ℝ)))
      (mfderiv_comp p (hgd _) (hv p))
  have h1' (m) : threefoldDeriv (g ∘ i) m (a m) = D (i m) (threefoldDeriv i m (a m)) :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E => L (a m))
      (mfderiv_comp m (hgd _) (hi.mdifferentiable (by simp) m))
  have h2 := (tendsC1_nearMaps hu).comp (hg.of_le (by simp))
    (fun v => v.2.1.mdifferentiable (by simp)) hud
  have hF : Continuous fun m => threefoldDeriv (E := E) (g ∘ i) m (a m) :=
    continuousOn_univ.1 (contMDiffOn_mfderiv_apply isOpen_univ (hg.comp hi).contMDiffOn
      ha.contMDiffOn).continuousOn
  have h3 : ∀ᶠ x in 𝓝 (edgeDeriv E (g ∘ u) p, threefoldDeriv (E := E) (g ∘ i) m (a m)),
      LinearIndependent ℝ ![x.1, x.2] := by
    refine (isOpen_setOfPred_linearIndependent.preimage (f := fun x : E × E => ![x.1, x.2])
      (by fun_prop)).mem_nhds ?_
    rw [h1 hud, h1', hm, show D (u p) = ContinuousLinearMap.id ℝ E from hg']
    exact h p hp m hm
  obtain ⟨O, hO, O', hO', hOO⟩ := mem_nhds_prod_iff.1 h3
  have h4 := hF.continuousAt.preimage_mem_nhds hO'
  rw [hu.isSmoothEmbedding.isEmbedding.isInducing.nhds_eq_comap m, hm] at h4
  obtain ⟨N, hN, hNO⟩ := h4
  filter_upwards [h2.eventually_edge hO, ((tendsC1_nearMaps hu).tendsto (mem_univ p)).eventually hN]
    with q h5 h6 hq m' hm'
  obtain ⟨c, hc, h7 : c • edgeDeriv E (g ∘ q.1.1) q.2 ∈ O⟩ := h5 hq
  have h7' : threefoldDeriv (E := E) (g ∘ i) m' (a m') ∈ O' := hNO (show i m' ∈ N from hm' ▸ h6)
  have h8 := LinearIndependent.pair_iff.1 (hOO (mk_mem_prod h7 h7'))
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  refine (h8 (s * c⁻¹) t ?_).imp_left fun h => (mul_eq_zero.1 h).resolve_right (inv_ne_zero hc)
  rw [smul_smul, inv_mul_cancel_right₀ hc, h1 (q.1.2.1.mdifferentiable (by simp)), h1', ← hm',
    ← map_smul, ← map_smul, ← map_add, hst, map_zero]

end Near

variable [SecondCountableTopology X] [IsManifold (𝓡 3) ∞ M] {J : EndoField E X}
  {a : ∀ m : M, TangentSpace (𝓡 3) m}
  (ha : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun m => (⟨m, a m⟩ : TangentBundle (𝓡 3) M))

include ha

/-- **Boundaries that are nowhere tangent to a given vector field are generic.** -/
theorem isGeneric_isAcross (ha0 : ∀ m, a m ≠ 0) :
    IsGeneric J i (fun _ => True) (IsAcross E a) := by
  intro u hu _ hu'
  refine ⟨_, ((𝓡∂ 2).isClosed_boundary (M := u.carrier) (n := ∞) (by simp)).isCompact, .inl le_rfl,
    fun N U w h h0 hw hv => ⟨U, h.isOpen.mem_nhds h0, ?_⟩⟩
  filter_upwards [h.ae_linearIndependent volume
    LipschitzWith.id.locallyLipschitz.locallyLipschitzOn le_rfl ha ha0
    fun z hz p hp m _ _ => hv z hz p hp] with z h2 hz v e he p hp m hm
  have h3 : v.toFun = w z ∘ e.symm := funext fun q => by simp [← he]
  rw [h3]
  exact linearIndependent_edgeDeriv_comp e.symm hp (h2 z hz rfl (e.symm p)
    ((BorderedRiemannSurface.apply_mem_boundary_iff e.symm p).2 hp) m (hm.trans (congrFun h3 p)))

/-- **Curves transverse to a given four-chain are generic** near those with a boundary that is
nowhere tangent to the vector field of the chain. -/
theorem isGeneric_isTransverse {o : Orientation (𝓡 3) M} (C : FourChain J i o a) :
    IsGeneric J i (IsAcross E a) fun u => C.IsTransverse u.toFun := by
  intro u hu hua hu'
  obtain ⟨T, hT, hTc, hT'⟩ := exists_isCompact_chain C hu' hua
  refine ⟨T, hTc, .inr hT, fun N U w h h0 hw hv => ?_⟩
  have h1 : ∀ᶠ z in 𝓝 (0 : Fin N → ℝ), nodes i (w z) = ∅ ∧
      ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ∀ m, i m = w z p →
        LinearIndependent ℝ ![edgeDeriv E (w z) p, threefoldDeriv i m (a m)] :=
    h.eventually_of_nearMaps h0 (P := fun v => nodes i v = ∅ ∧
      ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ∀ m, i m = v p →
        LinearIndependent ℝ ![edgeDeriv E v p, threefoldDeriv i m (a m)])
      (hw ▸ (eventually_nodes_eq_empty hu' hu.nodes_eq_empty hu.curveDeriv_ne_zero).and
        (eventually_linearIndependent_threefoldDeriv hu' ha hua))
  obtain ⟨O, hO, hO', hO0⟩ := eventually_nhds_iff.1 (h1.and (hT' _ U w h 0 h0 hw))
  refine ⟨_, (hO'.inter h.isOpen).mem_nhds ⟨hO0, h0⟩, ?_⟩
  filter_upwards [(h.mono (hO'.inter h.isOpen) inter_subset_right).ae_isTransverse volume C
    contDiffOn_id le_rfl (fun z hz => (hO z hz.1).1.1) (fun z hz => (hO z hz.1).1.2)
    fun z hz p hp x hx _ => hv z hz.2 p ((hO z hz.1).2 p hp ⟨x, hx.symm⟩)] with z h3 hz v e he
  rw [show v.toFun = w z ∘ e.symm from funext fun q => by simp [← he]]
  exact isTransverse_comp e.symm (h3 z hz rfl)

end BareCurves
