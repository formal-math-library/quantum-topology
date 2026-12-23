/-
The fibres of holomorphic bare maps are totally disconnected.
-/
import Canon.Lemmas.BareCurves.CriticalPoints

/-!
# The fibres of holomorphic maps

A holomorphic map of a surface with boundary takes each value on a totally disconnected set if it
is constant on no component of the surface.  Inside, the points with a given value are isolated.  If
the map were constant on an arc of the boundary, its derivative would vanish there, and the constant
would continue it to a solution on the other side of the arc, against unique continuation.

## Main results

* `BareCurves.contDiffOn_of_half`: a map of class `C¹` on a half plane and constant on the other
  half.
* `BareCurves.isTotallyDisconnected_preimage`: the fibres of holomorphic bare maps are totally
  disconnected.
-/

open EuclideanHalfSpace Filter FloerAnalysis Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Half planes have unique derivatives. -/
private theorem uniqueDiffOn_half {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    UniqueDiffOn ℝ (U ∩ {z : ℝ × ℝ | 0 ≤ z.1}) := by
  rw [inter_comm, show {z : ℝ × ℝ | 0 ≤ z.1} = Ici 0 ×ˢ univ by ext; simp]
  exact ((uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ).inter hU

/-- A map that is of class `C¹` on a half plane, constant on the other half and without derivative
on the line between them is of class `C¹`. -/
theorem contDiffOn_of_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {a : E} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (h₁ : ContDiffOn ℝ 1 f (U ∩ {z | 0 ≤ z.1})) (h₂ : ∀ z ∈ U, z.1 ≤ 0 → f z = a)
    (h₃ : ∀ z ∈ U, z.1 = 0 → fderivWithin ℝ f (U ∩ {z | 0 ≤ z.1}) z = 0) :
    ContDiffOn ℝ 1 f U ∧ ∀ z ∈ U, fderiv ℝ f z =
      if 0 ≤ z.1 then fderivWithin ℝ f (U ∩ {z | 0 ≤ z.1}) z else 0 := by
  have hc₁ : IsClosed {z : ℝ × ℝ | 0 ≤ z.1} := isClosed_le continuous_const continuous_fst
  have hc₂ : IsClosed {z : ℝ × ℝ | z.1 ≤ 0} := isClosed_le continuous_fst continuous_const
  have hs : U ∩ {z | 0 ≤ z.1} ∪ U ∩ {z | z.1 ≤ 0} = U := by
    rw [← inter_union_distrib_left]
    exact inter_eq_left.2 fun z _ => le_total 0 z.1
  let D (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] E :=
    if 0 ≤ z.1 then fderivWithin ℝ f (U ∩ {z | 0 ≤ z.1}) z else 0
  have hD₂ (z) (hz : z ∈ U ∩ {z | z.1 ≤ 0}) : D z = 0 := by
    by_cases h : 0 ≤ z.1
    · exact (if_pos h).trans (h₃ z hz.1 (le_antisymm hz.2 h))
    · exact if_neg h
  have hD (z) (hz : z ∈ U) : HasFDerivAt f (D z) z := by
    refine HasFDerivWithinAt.hasFDerivAt (s := U) (hs ▸ HasFDerivWithinAt.union ?_ ?_)
      (hU.mem_nhds hz)
    · by_cases h : 0 ≤ z.1
      · rw [show D z = _ from if_pos h]
        exact (h₁.differentiableOn (by simp) z ⟨hz, h⟩).hasFDerivWithinAt
      · exact .of_notMem_closure fun h' => h (closure_minimal inter_subset_right hc₁ h')
    · by_cases h : z.1 ≤ 0
      · rw [hD₂ z ⟨hz, h⟩]
        exact (hasFDerivWithinAt_const a z _).congr (fun y hy => h₂ y hy.1 hy.2) (h₂ z hz h)
      · exact .of_notMem_closure fun h' => h (closure_minimal inter_subset_right hc₂ h')
  refine ⟨?_, fun z hz => (hD z hz).fderiv⟩
  rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun z hz => (hD z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  refine ContinuousOn.congr ?_ fun z hz => (hD z hz).fderiv
  intro z hz
  rw [← hs]
  refine continuousWithinAt_union.2 ⟨?_, ?_⟩
  · by_cases h : 0 ≤ z.1
    · exact ((h₁.continuousOn_fderivWithin (uniqueDiffOn_half hU) le_rfl).congr
        fun y hy => if_pos hy.2) z ⟨hz, h⟩
    · exact continuousWithinAt_of_notMem_closure fun h' =>
        h (closure_minimal inter_subset_right hc₁ h')
  · by_cases h : z.1 ≤ 0
    · exact (continuousOn_const.congr hD₂) z ⟨hz, h⟩
    · exact continuousWithinAt_of_notMem_closure fun h' =>
        h (closure_minimal inter_subset_right hc₂ h')

section Coordinates

variable {S : Type} [TopologicalSpace S] {c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
  {z : ℝ × ℝ}

/-- Below the edge the point is that of the edge. -/
theorem edgePoint_of_nonpos (hz : z.1 ≤ 0) : edgePoint c z = edgePoint c (0, z.2) := by
  refine congrArg c.symm (Subtype.ext (PiLp.ext fun i => ?_))
  fin_cases i <;> simp [EuclideanHalfSpace.ofComplex, modelWithCornersEuclideanHalfSpace, hz]

/-- The coordinates of a point. -/
private def edgeCoord (c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)) (p : S) : ℝ × ℝ :=
  ((c p).toComplex.im, -(c p).toComplex.re)

private theorem edgeCoord_edgePoint (hz : z ∈ edgeDomain c) : edgeCoord c (edgePoint c z) = z := by
  rw [edgeCoord, toComplex_edgePoint hz]
  simp

private theorem edgePoint_edgeCoord {p : S} (hp : p ∈ c.source) :
    edgePoint c (edgeCoord c p) = p := by
  obtain ⟨z, hz, rfl⟩ := exists_edgePoint_eq hp
  rw [edgeCoord_edgePoint hz]

private theorem continuousOn_edgeCoord : ContinuousOn (edgeCoord c) c.source := by
  have h := Canon.Models.CayleyDisc.continuous_toComplex.comp_continuousOn c.continuousOn
  exact (Complex.continuous_im.comp_continuousOn h).prodMk
    (Complex.continuous_re.comp_continuousOn h).neg

/-- The points near `edgePoint c z` have coordinates near `z`. -/
private theorem nhds_edgePoint_le (hz : z ∈ edgeDomain c) :
    𝓝 (edgePoint c z) ≤ map (edgePoint c) (𝓝 z) := by
  intro A hA
  have hp := edgePoint_mem_source hz
  filter_upwards [(continuousOn_edgeCoord.continuousAt
    (c.open_source.mem_nhds hp)).preimage_mem_nhds ((edgeCoord_edgePoint hz).symm ▸ mem_map.1 hA),
    c.open_source.mem_nhds hp] with s hs hs'
  rw [← edgePoint_edgeCoord hs']
  exact hs

end Coordinates

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {v : S → X}
  {J' : S → EndoField E X}

/-- **The points with a given value** near a point, in a chart of the surface. -/
private theorem eventually_eq_or_ne (hJ : ∀ p, IsAlmostComplexStructure (J' p))
    (hJ' : ∀ p, ∀ᶠ q in 𝓝 (p, v p), J' q.1 q.2 = J' p q.2) (hv : ∀ p, IsHolomorphicAt v J' p)
    {c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)} (hc : c ∈ atlas (EuclideanHalfSpace 2) S)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ edgeDomain c)
    (h₀ : ∀ᶠ z in 𝓝 z₀, z.1 ≤ 0 → v (edgePoint c z) = v (edgePoint c z₀)) :
    (∀ᶠ z in 𝓝 z₀, v (edgePoint c z) = v (edgePoint c z₀)) ∨
      ∀ᶠ z in 𝓝[≠] z₀, v (edgePoint c z) ≠ v (edgePoint c z₀) := by
  have hvc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v := fun p => (hv p).1
  set p := edgePoint c z₀
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (v p)
  have hpe := mem_chart_source E (v p)
  set e := chartAt E (v p)
  let f (z : ℝ × ℝ) : E := e (v (edgePoint c z))
  have hcz := continuousAt_edgePoint hz₀
  have hvz : ContinuousAt (fun z => v (edgePoint c z)) z₀ := hvc.continuous.continuousAt.comp hcz
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 (show ∀ᶠ z in 𝓝 z₀,
      (0 ≤ z.1 → z ∈ edgeDomain c) ∧ (z.1 ≤ 0 → v (edgePoint c z) = v p) ∧
        v (edgePoint c z) ∈ e.source ∧
          J' (edgePoint c z) (v (edgePoint c z)) = J' p (v (edgePoint c z)) by
    filter_upwards [continuous_edge.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds hz₀.2),
      h₀, hvz.preimage_mem_nhds (e.open_source.mem_nhds hpe),
      (hcz.prodMk hvz).eventually (hJ' p)] with z h₁ h₂ h₃ h₄ using
        ⟨fun h => ⟨h, h₁⟩, h₂, h₃, h₄⟩)
  set s := U ∩ {z : ℝ × ℝ | 0 ≤ z.1} with hs
  have hf : ContDiffOn ℝ ∞ f s :=
    ((contMDiffOn_of_mem_maximalAtlas he).comp (hvc.comp_contMDiffOn ((contMDiffOn_edgePoint
      (IsManifold.subset_maximalAtlas hc)).mono fun z hz => (hU z hz.1).1 hz.2))
        fun z hz => (hU z hz.1).2.2.1).contDiffOn
  -- the structure in the chart
  let K (y : E) : E →L[ℝ] E := chartCoeff e (fun _ => J' p) (0, y)
  have hK : ContDiffOn ℝ ∞ K e.target := by
    have h := contDiffOn_chartCoeff_of_contMDiffOn (K := fun _ => J' p) (s := univ) he
      ((hJ p).contMDiff.comp_contMDiffOn (f := fun q : (ℝ × ℝ) × E => e.symm q.2)
        ((contMDiffOn_symm_of_mem_maximalAtlas he).comp
          (contDiff_snd (E := ℝ × ℝ)).contMDiff.contMDiffOn fun q hq => hq.2))
    exact h.comp (contDiff_prodMk_right (0 : ℝ × ℝ)).contDiffOn fun y hy => ⟨mem_univ _, hy⟩
  have hK2 (y) (hy : y ∈ e.target) (w : E) : K y (K y w) = -w :=
    chartCoeff_sq he hy (fun w => congrArg (fun T => T w) ((hJ p).comp_self _)) w
  have heq (z) (hz : z ∈ U) (hz0 : 0 < z.1) :
      fderiv ℝ f z (1, 0) + K (f z) (fderiv ℝ f z (0, 1)) = 0 := by
    obtain ⟨h1, -, h3, h4⟩ := hU z hz
    have h := ((isHolomorphicAt_edgePoint_iff hc he hvc.continuous (fun p => (hJ p).comp_self)
      (h1 hz0.le) hz0 h3).1 (hv _)).2
    have h5 : J' (edgePoint c z) (e.symm (f z)) = J' p (e.symm (f z)) :=
      (e.left_inv h3).symm ▸ h4
    have h6 : chartCoeff e (fun z => J' (edgePoint c z)) (z, f z) = K (f z) := by
      simp only [K, chartCoeff, h5]
      rfl
    exact h6 ▸ h
  -- the derivative on the edge
  have hfc : ContinuousOn (fderivWithin ℝ f s) s :=
    hf.continuousOn_fderivWithin (uniqueDiffOn_half hUo) (by simp)
  have hedge (z) (hz : z ∈ U) (hz0 : z.1 = 0) : fderivWithin ℝ f s z = 0 := by
    have hzs : z ∈ s := ⟨hz, hz0.ge⟩
    have h1 : fderivWithin ℝ f s z (0, 1) = 0 := by
      let γ (t : ℝ) : ℝ × ℝ := (0, t)
      have hγ : HasDerivAt γ (0, 1) z.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      have hz' : γ z.2 = z := Prod.ext hz0.symm rfl
      have hU' : γ ⁻¹' U ∈ 𝓝 z.2 := hγ.continuousAt.preimage_mem_nhds (hUo.mem_nhds (hz' ▸ hz))
      have h2 : HasDerivWithinAt (f ∘ γ) (fderivWithin ℝ f s z (0, 1)) (γ ⁻¹' U) z.2 :=
        HasFDerivWithinAt.comp_hasDerivWithinAt (t := s) z.2
          (hz' ▸ (hf.differentiableOn (by simp) z hzs).hasFDerivWithinAt) hγ.hasDerivWithinAt
            fun t ht => ⟨ht, le_refl (0 : ℝ)⟩
      refine (h2.hasDerivAt hU').unique ((hasDerivAt_const z.2 (e (v p))).congr_of_eventuallyEq ?_)
      filter_upwards [hU'] with t ht using congrArg e ((hU _ ht).2.1 le_rfl)
    have h2 : fderivWithin ℝ f s z (1, 0) = 0 := by
      have h3 : Tendsto (fun t : ℝ => (t, z.2)) (𝓝[>] 0) (𝓝[s] z) := by
        have h4 : Tendsto (fun t : ℝ => (t, z.2)) (𝓝[>] 0) (𝓝 z) := by
          have h5 : Tendsto (fun t : ℝ => (t, z.2)) (𝓝 0) (𝓝 (0, z.2)) :=
            Continuous.tendsto (by fun_prop) 0
          rw [show ((0 : ℝ), z.2) = z from Prod.ext hz0.symm rfl] at h5
          exact h5.mono_left nhdsWithin_le_nhds
        refine tendsto_nhdsWithin_iff.2 ⟨h4, ?_⟩
        filter_upwards [h4.eventually (hUo.mem_nhds hz), self_mem_nhdsWithin] with t ht ht'
          using ⟨ht, le_of_lt (b := t) ht'⟩
      have h4 : ContinuousWithinAt (fun y => fderivWithin ℝ f s y (1, 0) +
          K (f y) (fderivWithin ℝ f s y (0, 1))) s z :=
        ((hfc z hzs).clm_apply continuousWithinAt_const).add
          (((hK.continuousOn.comp hf.continuousOn fun y hy =>
            e.map_source (hU y hy.1).2.2.1) z hzs).clm_apply
              ((hfc z hzs).clm_apply continuousWithinAt_const))
      have h5 := tendsto_nhds_unique (h4.tendsto.comp h3)
        (tendsto_const_nhds.congr' (f₁ := fun _ => 0) ?_)
      · rwa [h1, map_zero, add_zero] at h5
      · filter_upwards [h3.eventually (self_mem_nhdsWithin (s := s)), self_mem_nhdsWithin]
          with t ht ht'
        have h6 : s ∈ 𝓝 (t, z.2) := inter_mem (hUo.mem_nhds ht.1)
          (mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds ht')
            fun y (hy : 0 < y.1) => hy.le)
        have h7 := heq _ ht.1 ht'
        rw [← fderivWithin_of_mem_nhds h6] at h7
        exact h7.symm
    ext
    · exact h2
    · exact h1
  obtain ⟨hf1, hf2⟩ := contDiffOn_of_half (a := e (v p)) hUo (hf.of_le (by simp))
    (fun z hz hz0 => congrArg e ((hU z hz).2.1 hz0)) hedge
  -- the equation
  let ι : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  have key := HolomorphicCurve.eventually_eq_zero_or_ne (J := fun w => K (f (ι w)))
    (h := fun w => f (ι w) - e (v p)) (U := ι ⁻¹' U) (C := 0) (z₀ := ι.symm z₀)
    (hUo.preimage ι.continuous) ?_ ?_ ?_ ?_ (by simpa using hzU)
  · have hU0 {z} (hz : z ∈ U) : f z - e (v p) = 0 ↔ v (edgePoint c z) = v p :=
      sub_eq_zero.trans (e.injOn.eq_iff (hU z hz).2.2.1 hpe)
    refine key.imp (fun h => ?_) fun h => ?_
    · filter_upwards [ι.symm.continuous.continuousAt.eventually h, hUo.mem_nhds hzU] with z hz hzU
      exact (hU0 hzU).1 (by simpa using hz)
    · rw [eventually_nhdsWithin_iff] at h ⊢
      filter_upwards [ι.symm.continuous.continuousAt.eventually h, hUo.mem_nhds hzU]
        with z hz hzU hz0 h'
      exact hz (by simpa using hz0) (by simpa using (hU0 hzU).2 h')
  · exact (hK.of_le (by simp)).comp (hf1.comp ι.contDiff.contDiffOn fun w hw => hw)
      fun w hw => e.map_source (hU _ hw).2.2.1
  · exact fun w hw => hK2 _ (e.map_source (hU _ hw).2.2.1)
  · exact (hf1.comp ι.contDiff.contDiffOn fun w hw => hw).sub contDiffOn_const
  · intro w hw
    have h1 : fderiv ℝ f (ι w) (1, 0) + K (f (ι w)) (fderiv ℝ f (ι w) (0, 1)) = 0 := by
      by_cases h : 0 < (ι w).1
      · exact heq _ hw h
      · have h2 : fderiv ℝ f (ι w) = 0 := by
          rw [hf2 _ hw]
          split_ifs with h3
          · exact hedge _ hw (le_antisymm (not_lt.1 h) h3)
          · rfl
        simp [h2]
    have h2 : HasFDerivAt (fun w => f (ι w) - e (v p))
        ((fderiv ℝ f (ι w)).comp ι.toContinuousLinearMap) w :=
      (((hf1.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds hw)).hasFDerivAt.comp w
        ι.hasFDerivAt).sub_const _
    rw [h2.fderiv]
    have h3 : ι 1 = (1, 0) := rfl
    have h4 : ι Complex.I = (0, 1) := by simp [ι]
    simp [h3, h4, h1]

/-- **The fibres of holomorphic maps** are totally disconnected. -/
theorem isTotallyDisconnected_preimage {L : Set X} {u : BareMap L} {J' : u.carrier → EndoField E X}
    (hJ : ∀ p, IsAlmostComplexStructure (J' p))
    (hJ' : ∀ p, ∀ᶠ q in 𝓝 (p, u.toFun p), J' q.1 q.2 = J' p q.2) (hu : u.IsHolomorphic J') (x : X) :
    IsTotallyDisconnected (u.toFun ⁻¹' {x}) := by
  have hv (p) : IsHolomorphicAt u.toFun J' p := ⟨hu.1 p, hu.2 p⟩
  have hJc : ContMDiff (𝓡∂ 2) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      fun p : u.carrier => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E)
        (u.toFun p) (J' p (u.toFun p)) := fun p => by
    refine ((hJ p).contMDiff.comp hu.1 p).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_id.prodMk u.continuous_toFun.continuousAt).eventually (hJ' p)]
      with q hq
    exact congrArg (Bundle.TotalSpace.mk' (E →L[ℝ] E) (u.toFun q)) hq
  -- the map is constant near no inner point
  have hconst {p} (hp : p ∈ (𝓡∂ 2).interior u.carrier) (h : ∀ᶠ q in 𝓝 p, u.toFun q = x) :
      False := by
    have := u.neBot_punctured p
    obtain ⟨q, hq, hq'⟩ := ((eventually_injective_curveDeriv_of_isHolomorphic (fun p a =>
      congrArg (fun T => T a) ((hJ p).comp_self _)) hJc hu hp).and
        (eventually_nhdsWithin_of_eventually_nhds h.eventually_nhds)).exists
    have h0 : curveDeriv (E := E) u.toFun q = 0 :=
      (EventuallyEq.mfderiv_eq hq').trans mfderiv_const
    have h1 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) = 0 := hq (by rw [h0]; rfl)
    simpa using congrArg norm h1
  have key {c : OpenPartialHomeomorph u.carrier (EuclideanHalfSpace 2)}
      (hc : c ∈ atlas (EuclideanHalfSpace 2) u.carrier) {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ edgeDomain c)
      (h₀ : ∀ᶠ z in 𝓝 z₀, z.1 ≤ 0 → u.toFun (edgePoint c z) = x)
      (hx : u.toFun (edgePoint c z₀) = x) : ∀ᶠ z in 𝓝[≠] z₀, u.toFun (edgePoint c z) ≠ x := by
    have h := eventually_eq_or_ne hJ hJ' hv hc hz₀ (by rwa [hx])
    rw [hx] at h
    refine h.resolve_left fun h => ?_
    have h1 : Tendsto (fun t : ℝ => (z₀.1 + t, z₀.2)) (𝓝[>] 0) (𝓝 z₀) := by
      have h2 : Tendsto (fun t : ℝ => (z₀.1 + t, z₀.2)) (𝓝 0) (𝓝 (z₀.1 + 0, z₀.2)) :=
        Continuous.tendsto (by fun_prop) 0
      rw [add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨ht, ht'⟩, ht0⟩ := ((h1.eventually (h.eventually_nhds.and
      (continuous_edge.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds hz₀.2)))).and
        self_mem_nhdsWithin).exists
    have ht1 : 0 < z₀.1 + t := add_pos_of_nonneg_of_pos hz₀.1 ht0
    have ht2 : (z₀.1 + t, z₀.2) ∈ edgeDomain c := ⟨ht1.le, ht'⟩
    exact hconst ((edgePoint_mem_interior_iff hc ht2).2 ht1) (nhds_edgePoint_le ht2 ht)
  intro C hC hCp p hp q hq
  by_contra hpq
  -- the inner points of the fibre are isolated
  have hCb : ∀ r ∈ C, r ∉ (𝓡∂ 2).interior u.carrier := fun r hr hri => by
    have hc := chart_mem_atlas (EuclideanHalfSpace 2) r
    obtain ⟨z, hz, hzr⟩ := exists_edgePoint_eq (mem_chart_source (EuclideanHalfSpace 2) r)
    have hz0 : 0 < z.1 := (edgePoint_mem_interior_iff hc hz).1 (hzr.symm ▸ hri)
    have h1 := eventually_nhdsWithin_iff.1 (key hc hz
      ((continuous_fst.continuousAt.eventually_const_lt hz0).mono fun w hw hw' =>
        absurd hw' (not_le.2 hw)) (hzr.symm ▸ hC hr))
    obtain ⟨O, hO, hOo, hrO⟩ := eventually_nhds_iff.1 (show ∀ᶠ s in 𝓝 r, s ≠ r → u.toFun s ≠ x from
      hzr ▸ nhds_edgePoint_le hz (h1.mono fun w hw hw' =>
        hw fun h => hw' (congrArg (edgePoint _) h)))
    obtain ⟨s, hs, hsr⟩ : ∃ s ∈ C, s ≠ r := by
      by_cases h : p = r
      · exact ⟨q, hq, fun h' => hpq (h.trans h'.symm)⟩
      · exact ⟨p, hp, h⟩
    obtain ⟨s, hs, hsO, hsr⟩ := hCp O {r}ᶜ hOo isOpen_compl_singleton
      (fun s _ => or_iff_not_imp_right.2 fun h => (not_not.1 h : s = r) ▸ hrO) ⟨r, hr, hrO⟩
        ⟨s, hs, hsr⟩
    exact hO s hsO hsr (hC hs)
  -- otherwise the fibre contains an arc of the boundary
  have hc := chart_mem_atlas (EuclideanHalfSpace 2) p
  obtain ⟨z, hz, hzp⟩ := exists_edgePoint_eq (mem_chart_source (EuclideanHalfSpace 2) p)
  set c := chartAt (EuclideanHalfSpace 2) p
  have hz0 : z.1 = 0 := le_antisymm (not_lt.1 fun h =>
    hCb p hp (hzp ▸ (edgePoint_mem_interior_iff hc hz).2 h)) hz.1
  have hline : Tendsto (fun t : ℝ => ((0 : ℝ), t)) (𝓝 z.2) (𝓝 z) :=
    Continuous.tendsto' (by fun_prop) _ _ (Prod.ext hz0.symm rfl)
  obtain ⟨a, b, hab, h1⟩ := mem_nhds_iff_exists_Ioo_subset.1 (show
      {t : ℝ | ((0 : ℝ), t) ∈ edgeDomain c ∧ edgePoint c (0, t) ≠ q} ∈ 𝓝 z.2 by
    filter_upwards [hline.eventually (continuous_edge.continuousAt.preimage_mem_nhds
      (c.open_target.mem_nhds hz.2)), hline.eventually ((continuousAt_edgePoint hz).eventually_ne
        (hzp.symm ▸ hpq))] with t ht ht' using ⟨⟨le_refl (0 : ℝ), ht⟩, ht'⟩)
  have h2 : (∀ t ∈ Ioo z.2 b, edgePoint c (0, t) ∈ C) ∨
      ∀ t ∈ Ioo a z.2, edgePoint c (0, t) ∈ C := by
    by_contra! h
    obtain ⟨⟨t₁, ht₁, h₁⟩, t₂, ht₂, h₂⟩ := h
    have hI : Icc t₂ t₁ ⊆ Ioo a b := fun t ht => ⟨ht₂.1.trans_le ht.1, ht.2.trans_lt ht₁.2⟩
    have hK : IsCompact ((fun t : ℝ => edgePoint c (0, t)) '' Icc t₂ t₁) :=
      isCompact_Icc.image_of_continuousOn fun t ht =>
        (ContinuousAt.comp (f := fun t : ℝ => ((0 : ℝ), t)) (continuousAt_edgePoint (h1 (hI ht)).1)
          (by fun_prop)).continuousWithinAt
    have hW : IsOpen (c.source ∩ edgeCoord c ⁻¹' {w | w.2 ∈ Ioo t₂ t₁}) :=
      continuousOn_edgeCoord.isOpen_inter_preimage c.open_source
        (isOpen_Ioo.preimage continuous_snd)
    have hW' {w} (hw : w ∈ edgeDomain c) (hw' : w.2 ∈ Ioo t₂ t₁) :
        edgePoint c w ∈ c.source ∩ edgeCoord c ⁻¹' {w | w.2 ∈ Ioo t₂ t₁} := by
      refine ⟨edgePoint_mem_source hw, ?_⟩
      rw [mem_preimage, edgeCoord_edgePoint hw]
      exact hw'
    have hcov : C ⊆ c.source ∩ edgeCoord c ⁻¹' {w | w.2 ∈ Ioo t₂ t₁} ∪
        ((fun t : ℝ => edgePoint c (0, t)) '' Icc t₂ t₁)ᶜ := fun s hs => by
      refine or_iff_not_imp_right.2 fun hsK => ?_
      obtain ⟨t, ht, rfl⟩ := not_not.1 hsK
      exact hW' (h1 (hI ht)).1
        ⟨ht.1.lt_of_ne fun h => h₂ (h ▸ hs), ht.2.lt_of_ne fun h => h₁ (h ▸ hs)⟩
    obtain ⟨s, hs, ⟨hsc, hsW⟩, hsK⟩ := hCp _ _ hW hK.isClosed.isOpen_compl hcov
      ⟨p, hp, hzp ▸ hW' hz ⟨ht₂.2, ht₁.1⟩⟩ ⟨q, hq, fun ⟨t, ht, h⟩ => (h1 (hI ht)).2 h⟩
    obtain ⟨w, hw, rfl⟩ := exists_edgePoint_eq hsc
    rw [mem_preimage, edgeCoord_edgePoint hw] at hsW
    have hw0 : w.1 = 0 := le_antisymm (not_lt.1 fun h =>
      hCb _ hs ((edgePoint_mem_interior_iff hc hw).2 h)) hw.1
    exact hsK ⟨w.2, Ioo_subset_Icc_self hsW, by rw [← hw0]⟩
  obtain ⟨t', ht'⟩ : ∃ t' : ℝ, ∀ᶠ t in 𝓝 t',
      ((0 : ℝ), t) ∈ edgeDomain c ∧ edgePoint c (0, t) ∈ C := by
    obtain h | h := h2
    · obtain ⟨t', h3, h4⟩ := exists_between hab.2
      refine ⟨t', ?_⟩
      filter_upwards [Ioo_mem_nhds h3 h4] with t ht using ⟨(h1 ⟨hab.1.trans ht.1, ht.2⟩).1, h t ht⟩
    · obtain ⟨t', h3, h4⟩ := exists_between hab.1
      refine ⟨t', ?_⟩
      filter_upwards [Ioo_mem_nhds h3 h4] with t ht using ⟨(h1 ⟨ht.1, ht.2.trans hab.2⟩).1, h t ht⟩
  have h3 := key hc ht'.self_of_nhds.1
    (((continuous_snd.tendsto ((0 : ℝ), t')).eventually ht').mono fun w hw hw0 =>
      (congrArg u.toFun (edgePoint_of_nonpos hw0)).trans (hC hw.2)) (hC ht'.self_of_nhds.2)
  have h4 : Tendsto (fun t : ℝ => ((0 : ℝ), t)) (𝓝[≠] t') (𝓝[≠] (0, t')) :=
    tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto (by fun_prop) t').mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun t ht h => ht (congrArg Prod.snd h)⟩
  obtain ⟨t, ht, ht''⟩ :=
    ((h4.eventually h3).and (eventually_nhdsWithin_of_eventually_nhds ht')).exists
  exact ht (hC ht''.2)

end BareCurves
