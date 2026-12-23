import Canon.CobordismGeneral.FramedFunctions.Proofs.Generic.SmallCriticalClusters
import Canon.CobordismLow.Structured.Proofs.Generic.MoveFamily
import Canon.Lemmas.CobordismLow.Generic.CubicIsolation

/-!
# Isolated critical points of the last time

In a parametrisation of a member near a point, with injective differential, the critical points of
a time are the critical points of that time read in the parameter.  So if at each critical point of
a member some parametrisation has, on every vector of the kernel of the second derivative, a
nonzero cubic term, then the member has finitely many critical points, and they form clusters in
every open cover.  This is the hypothesis over the boundary of the deformation to small clusters.

## Main definitions

* `CobordismGeneral.FramedFunctions.IsMemberChart`: parametrisations of a member near a point.

## Main results

* `CobordismGeneral.FramedFunctions.finite_criticalSlice`.
* `CobordismGeneral.FramedFunctions.hasClustersIn_of_finite`.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.DimensionTwo (criticalPoints isCompact_criticalPoints)
open CobordismLow (eventually_fderiv_ne_zero_of_cubic)
open scoped Topology ContDiff

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n N m : ℕ} {k : Fin n → ℕ} {b : SimplexCategory} {σ : BordismFamily n m k b.len}
  {i₀ : Fin n} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map into the member at a parameter, in finitely many coordinates, which is smooth, sends
zero to a given point and has injective differential there. -/
structure IsMemberChart (σ : BordismFamily n m k b.len) (t : TopologicalSimplex b.len)
    (x : (Fin N → ℝ) × (Fin n → ℝ)) (c : E → (Fin N → ℝ) × (Fin n → ℝ)) : Prop where
  /-- The centre. -/
  apply_zero : c 0 = x
  /-- The values lie in the member. -/
  eventually_mem : ∀ᶠ ξ in 𝓝 (0 : E), inclPoint N (c ξ, t) ∈ σ.total
  /-- The map is smooth. -/
  contDiffAt : ContDiffAt ℝ ∞ c 0
  /-- The differential is injective. -/
  injective : Function.Injective (fderiv ℝ c 0)

omit [FiniteDimensional ℝ E] in
/-- Where a map into a member is differentiable at a critical point, the time read in it has
derivative zero. -/
theorem fderiv_time_eq_zero (hN : ∀ p ∈ σ.total, ∀ j, N ≤ j → p.1.1 j = 0) (hi₀ : ∀ i, i ≤ i₀)
    {t : TopologicalSimplex b.len} {c : E → (Fin N → ℝ) × (Fin n → ℝ)} {ξ : E}
    (hc : DifferentiableAt ℝ c ξ) (hmem : ∀ᶠ η in 𝓝 ξ, inclPoint N (c η, t) ∈ σ.total)
    (hcrit : inclPoint N (c ξ, t) ∈ criticalPoints σ i₀) :
    fderiv ℝ (fun η ↦ (c η).2 i₀) ξ = 0 := by
  let τ : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) i₀).comp (ContinuousLinearMap.snd ℝ _ _)
  refine (τ.hasFDerivAt.comp ξ hc.hasFDerivAt).fderiv.trans (ContinuousLinearMap.ext fun w ↦ ?_)
  by_contra hw
  refine hcrit.2 fun v ↦ ⟨inclLinear n N ((v i₀ / τ (fderiv ℝ c ξ w)) • fderiv ℝ c ξ w), ?_,
    fun j hj ↦ ?_⟩
  · rw [verticalTangent_inclPoint hN]
    refine Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    have hw0 : w ∈ tangentConeAt ℝ {η | inclPoint N (c η, t) ∈ σ.total} ξ := by
      rw [tangentConeAt_congr (t := univ) (by rw [nhdsWithin_univ, nhdsWithin_eq_nhds.2 hmem]),
        tangentConeAt_univ]
      trivial
    exact tangentConeAt_mono (by rintro _ ⟨η, hη, rfl⟩; exact hη)
      (hc.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hw0)
  · rw [le_antisymm (hi₀ j) hj]
    exact div_mul_cancel₀ (v i₀) hw

/-- The critical points of a member near the centre of a parametrisation are values of it, and
are critical in the parameter. -/
theorem IsMemberChart.eventually_exists (hN : CobordismLow.Generic.IsChartBound σ N)
    (hi₀ : ∀ i, i ≤ i₀) (hE : Module.finrank ℝ E = n) {t : TopologicalSimplex b.len}
    {x : (Fin N → ℝ) × (Fin n → ℝ)} {c : E → (Fin N → ℝ) × (Fin n → ℝ)}
    (hc : IsMemberChart σ t x c) {V : Set E} (hV : V ∈ 𝓝 0) :
    ∀ᶠ z in 𝓝 x, inclPoint N (z, t) ∈ criticalPoints σ i₀ →
      ∃ ξ ∈ V, c ξ = z ∧ fderiv ℝ (fun η ↦ (c η).2 i₀) ξ = 0 := by
  have hp : inclPoint N (x, t) ∈ σ.total := hc.apply_zero ▸ hc.eventually_mem.self_of_nhds
  let S : Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len) := inclPoint N ⁻¹' σ.total
  let T := Submodule.span ℝ (tangentConeAt ℝ {e | (e, t) ∈ S} x)
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  let π : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] T := π₀.toContinuousLinearMap
  have hπ : ∀ y : T, π y = y := fun y ↦ DFunLike.congr_fun hπ₀ y
  obtain ⟨O, W, sec, hO, hW, hpW, hsec, hval, huniq⟩ :=
    hN.total.exists_graph (p := (x, t)) hp rfl π hπ
  let g : E → T := fun ξ ↦ π (c ξ)
  have hg : ContDiffAt ℝ 1 g 0 := (π.contDiff.contDiffAt.comp 0 hc.contDiffAt).of_le (by simp)
  have hd := (hc.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hAT : ∀ w, fderiv ℝ c 0 w ∈ T := fun w ↦ Submodule.subset_span (by
    have hw0 : w ∈ tangentConeAt ℝ {η | (c η, t) ∈ S} 0 := by
      rw [tangentConeAt_congr (t := univ) (by
        rw [nhdsWithin_univ]
        exact nhdsWithin_eq_nhds.2 hc.eventually_mem), tangentConeAt_univ]
      trivial
    have h := hd.hasFDerivWithinAt.mapsTo_tangent_cone hw0
    rw [hc.apply_zero] at h
    exact tangentConeAt_mono (by rintro _ ⟨η, hη, rfl⟩; exact hη) h)
  have hAinj : Function.Injective (π.comp (fderiv ℝ c 0)) := fun u v huv ↦ hc.injective (by
    have h := congrArg Subtype.val huv
    simpa [show π (fderiv ℝ c 0 u) = ⟨_, hAT u⟩ from hπ ⟨_, hAT u⟩,
      show π (fderiv ℝ c 0 v) = ⟨_, hAT v⟩ from hπ ⟨_, hAT v⟩] using h)
  let B : E ≃L[ℝ] T := (LinearEquiv.ofInjectiveOfFinrankEq (π.comp (fderiv ℝ c 0)).toLinearMap
    hAinj (hE.trans (hN.total.finrank_span_tangentConeAt (p := (x, t)) hp).symm))
    |>.toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt g (B : E →L[ℝ] T) 0 :=
    hg.hasStrictFDerivAt' ((π.hasFDerivAt.comp 0 hd).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ rfl)) one_ne_zero
  -- near zero the parametrisation is the graph of its projection
  have hgood : ∀ᶠ ξ in 𝓝 0, ξ ∈ V ∧ DifferentiableAt ℝ c ξ ∧ c ξ = sec (g ξ, t) ∧
      inclPoint N (c ξ, t) ∈ σ.total := by
    have hcW : ∀ᶠ ξ in 𝓝 0, (c ξ, t) ∈ W :=
      (hc.contDiffAt.continuousAt.prodMk continuousAt_const).eventually
        (hW.mem_nhds (show (c 0, t) ∈ W by rw [hc.apply_zero]; exact hpW))
    filter_upwards [hV, (hc.contDiffAt.of_le (m := 1) (by simp)).eventually (by simp),
      hc.eventually_mem, hcW] with ξ h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂.differentiableAt one_ne_zero, ((huniq _ h₄ h₃).2).symm, h₃⟩
  have himg : g '' {ξ | ∀ᶠ η in 𝓝 ξ, η ∈ V ∧ DifferentiableAt ℝ c η ∧ c η = sec (g η, t) ∧
      inclPoint N (c η, t) ∈ σ.total} ∈ 𝓝 (π x) := by
    have h0 : g 0 = π x := by simp [g, hc.apply_zero]
    rw [← h0, ← hstrict.map_nhds_eq_of_equiv]
    exact image_mem_map (eventually_eventually_nhds.2 hgood)
  filter_upwards [(Continuous.prodMk_left t).continuousAt.eventually (hW.mem_nhds hpW),
    π.continuous.continuousAt.eventually himg] with z hzW ⟨ξ, hξ, hgξ⟩ hz
  obtain ⟨hξV, hdc, hcξ, -⟩ := hξ.self_of_nhds
  have hcz : c ξ = z := by
    rw [hcξ, hgξ]
    exact (huniq _ hzW hz.1).2
  exact ⟨ξ, hξV, hcz, fderiv_time_eq_zero hN.zero hi₀ hdc (hξ.mono fun η hη ↦ hη.2.2.2)
    (by rw [hcz]; exact hz)⟩

/-- **Finitely many critical points.** If at each critical point of a member a parametrisation has
a nonzero cubic term on every kernel vector, the member has finitely many critical points. -/
theorem finite_criticalSlice (hN : CobordismLow.Generic.IsChartBound σ N) (hi₀ : ∀ i, i ≤ i₀)
    (hE : Module.finrank ℝ E = n) (t : TopologicalSimplex b.len)
    (h : ∀ x, inclPoint N (x, t) ∈ criticalPoints σ i₀ →
      ∃ c : E → (Fin N → ℝ) × (Fin n → ℝ), IsMemberChart σ t x c ∧
        ∀ w ≠ 0, fderiv ℝ (fderiv ℝ fun η ↦ (c η).2 i₀) 0 w = 0 → ∃ (u : E) (r : ℝ), w = r • u ∧
          iteratedDeriv 3 (fun s : ℝ ↦ (c (s • u)).2 i₀) 0 ≠ 0) :
    (criticalSlice σ i₀ t).Finite := by
  let C : Set ((Fin N → ℝ) × (Fin n → ℝ)) := {x | inclPoint N (x, t) ∈ criticalPoints σ i₀}
  have hmem : ∀ e, (e, t) ∈ σ.total → inclPoint N (projLinear n N e, t) = (e, t) := fun e he ↦
    inclPoint_projLinear (p := (e, t)) (hN.zero _ he)
  have he : criticalSlice σ i₀ t = inclLinear n N '' C := by
    refine subset_antisymm ?_ ?_
    · intro e hse
      refine ⟨projLinear n N e, ?_, (congrArg Prod.fst (inclPoint_eq ..)).symm.trans
        (congrArg Prod.fst (hmem e hse.1))⟩
      change inclPoint N (projLinear n N e, t) ∈ criticalPoints σ i₀
      rw [hmem e hse.1]
      exact hse
    · rintro _ ⟨x, hx, rfl⟩
      replace hx : inclPoint N (x, t) ∈ criticalPoints σ i₀ := hx
      rw [inclPoint_eq] at hx
      exact hx
  rw [he]
  refine Finite.image _ ?_
  have hC : IsCompact C := by
    have : C = (fun p : Point n b.len ↦ projLinear n N p.1) ''
        (criticalPoints σ i₀ ∩ Prod.snd ⁻¹' {t}) := by
      refine subset_antisymm (fun x hx ↦ ⟨_, ⟨hx, by simp [inclPoint_eq]⟩,
        by simp [inclPoint_eq, projLinear_inclLinear]⟩) ?_
      rintro _ ⟨⟨e, s⟩, ⟨hes, rfl : s = t⟩, rfl⟩
      change inclPoint N (projLinear n N e, s) ∈ criticalPoints σ i₀
      rw [hmem e hes.1]
      exact hes
    rw [this]
    exact ((isCompact_criticalPoints σ hi₀).inter_right
      (isClosed_singleton.preimage continuous_snd)).image (by fun_prop)
  refine hC.finite (isDiscrete_iff_discreteTopology.2 (discreteTopology_subtype_iff.2 ?_))
  intro x hx
  rw [← disjoint_iff]
  refine disjoint_principal_right.2 ?_
  obtain ⟨c, hc, hcub⟩ := h x hx
  have hcrit : fderiv ℝ (fun η ↦ (c η).2 i₀) 0 = 0 :=
    fderiv_time_eq_zero hN.zero hi₀ (hc.contDiffAt.differentiableAt (by simp))
      hc.eventually_mem (by rw [hc.apply_zero]; exact hx)
  have hf : ContDiffAt ℝ 3 (fun η ↦ (c η).2 i₀) 0 :=
    ((contDiffAt_pi.1 hc.contDiffAt.snd) i₀).of_le (WithTop.coe_le_coe.2 le_top)
  have hiso := eventually_fderiv_ne_zero_of_cubic hf hcrit hcub
  rw [eventually_nhdsWithin_iff] at hiso
  rw [mem_nhdsWithin_iff_eventually]
  filter_upwards [hc.eventually_exists hN hi₀ hE hiso] with z hz hzne hzC
  obtain ⟨ξ, hξ, hcξ, hd⟩ := hz hzC
  exact hξ (fun h0 ↦ hzne (by rw [← hcξ, show ξ = 0 from h0]; exact hc.apply_zero)) hd

/-- Finitely many critical points form clusters in every open cover. -/
theorem hasClustersIn_of_finite {𝒰 : Set (Set (Canon.Bordism.Ambient n))}
    (h𝒰 : ∀ V ∈ 𝒰, IsOpen V) (hcov : ⋃₀ 𝒰 = univ) (hi₀ : ∀ i, i ≤ i₀)
    {t : TopologicalSimplex b.len} (h : (criticalSlice σ i₀ t).Finite) :
    HasClustersIn 𝒰 σ i₀ t :=
  hasClustersIn_of_isTotallyDisconnected h𝒰 hcov hi₀ <|
    totallyDisconnectedSpace_subtype_iff.1 <| by
      have := h.to_subtype
      infer_instance

end CobordismGeneral.FramedFunctions
