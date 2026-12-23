/-
Lemmas only: the curves of charts as nearly holomorphic maps.
-/
import Canon.Lemmas.BareCurves.ChartTopology
import Canon.Lemmas.BareCurves.CriticalPoints
import Canon.Lemmas.BareCurves.MapTopology
import Canon.Lemmas.BareCurves.NearlyHolomorphic

/-!
# The curves of charts

The critical points of the curves of a chart are isolated in the interior.  A chart may have the
time among its parameters.  If one of its curves is holomorphic for structures near `J t`, then the
curves near it are nearly holomorphic at all times near `t`.  So functions that are continuous along
nearly holomorphic maps are continuous along the chart.

## Main results

* `BareCurves.IsMapContinuous.eq_of_isIsomorphic`: such functions at isomorphic maps.
* `BareCurves.IsChart.eventually_injective_curveDeriv`
* `BareCurves.IsChart.eventually_isNearlyHolomorphic`
* `BareCurves.IsMapContinuous.continuousAt_chart`
-/

open Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Functions that are continuous along nearly holomorphic maps have the same values at isomorphic
ones. -/
theorem IsMapContinuous.eq_of_isIsomorphic {T : Type} [TopologicalSpace T]
    {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J : T → EndoField E X} {L : Set X} {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] {G : T → BareMap L → Y} (hG : IsMapContinuous σ J L G) {t : T}
    {u v : BareMap L} (h : u.IsIsomorphic v) (hv : IsNearlyHolomorphic (σ t) (J t) v) :
    G t u = G t v := by
  obtain ⟨e, he, h⟩ := h
  have h1 : pure (t, (⟨v, e⟩ : Σ v : BareMap L, u.carrier → v.carrier)) ≤
      𝓝 t ×ˢ nearly (σ t) (J t) u ∅ := by
    rw [← prod_pure_pure]
    exact prod_mono (pure_le_nhds t) (le_inf (BareMap.pure_le_exactApproach he h ∅)
      (le_principal_iff.2 (mem_pure.2 hv)))
  exact tendsto_nhds_unique ((hG t u ∅).mono_left h1) (tendsto_pure_nhds _ _)

section Chart

variable {P V M : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}
  {u : BareMap (range i)} {J' : P → u.carrier → EndoField E X} {r : ℝ} {y : V → P}
  {v : V → BareMap (range i)} {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier}
  (h : IsChart i u J' r y v θ) {z : V} (hz : z ∈ ball 0 r)

include h hz

/-- The structures of a curve of a chart are the same on each sheet. -/
theorem IsChart.eventually_eq_sheet (q : (v z).carrier) :
    ∀ᶠ x in 𝓝 (q, (v z).toFun q), J' (y z) ((θ z).symm x.1) x.2 = J' (y z) ((θ z).symm q) x.2 := by
  have h1 := (h.isSheetFamily z hz).2 ((θ z).symm q)
  rw [comp_apply, (θ z).apply_symm_apply] at h1
  exact (tendsto_const_nhds.prodMk_nhds (((θ z).symm.continuous.tendsto q).prodMap_nhds
    tendsto_id)).eventually h1

variable [FiniteDimensional ℝ E]

/-- The critical points of the curves of a chart are isolated in the interior. -/
theorem IsChart.eventually_injective_curveDeriv {p : (v z).carrier}
    (hp : p ∈ (𝓡∂ 2).interior (v z).carrier) :
    ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) (v z).toFun q) := by
  have hJ (q : u.carrier) := ((h.isSheetFamily z hz).1 q).isAlmostComplexStructure
  refine eventually_injective_curveDeriv_of_isHolomorphic (fun q a =>
    congrArg (fun L => L a) ((hJ _).comp_self _)) (fun q => ?_) (h.isHolomorphic z hz) hp
  refine (((hJ ((θ z).symm q)).contMDiff.comp (h.isHolomorphic z hz).1) q).congr_of_eventuallyEq ?_
  filter_upwards [(tendsto_id.prodMk_nhds ((v z).continuous_toFun.tendsto q)).eventually
    (h.eventually_eq_sheet hz q)] with x hx
  exact congrArg _ hx

end Chart

section Time

variable {T P V M : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup P]
  [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {σ : T → SymplecticForm 𝓘(ℝ, E) X}
  {J : T → EndoField E X} {t : T} {u : BareMap (range i)} {J' : T × P → u.carrier → EndoField E X}
  {r : ℝ} {y : V → T × P} {v : V → BareMap (range i)}
  {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier} (h : IsChart i u J' r y v θ)

include h

/-- **The curves of a small chart are nearly holomorphic** at all nearby times. -/
theorem IsChart.eventually_isNearlyHolomorphic [FiniteDimensional ℝ E] {z₀ : V}
    (hz₀ : z₀ ∈ ball 0 r) {t₀ : T} (ht₀ : t + (y z₀).1 = t₀) (hJ : IsAlmostComplexStructure (J t₀))
    (hσ : (σ t₀).IsTamed (J t₀)) {ε ε₁ : ℝ} (hε : 0 ≤ ε) (hε₁ : ε < ε₁)
    (hJ' : ∀ p, let x := (v z₀).toFun (θ z₀ p)
      IsWithin (σ t₀) (J t₀) ε x (J' (y z₀) p x) (J t₀ x))
    (hB : ∀ p, ∀ᶠ q : T × X in 𝓝 (t₀, (v z₀).toFun p),
      ∀ B : TangentSpace 𝓘(ℝ, E) q.2 →L[ℝ] TangentSpace 𝓘(ℝ, E) q.2,
        IsWithin (σ t₀) (J t₀) ε₁ q.2 B (J t₀ q.2) →
          IsWithin (σ q.1) (J q.1) (1 / 2) q.2 B (J q.1 q.2) ∧
            ∀ v, (σ q.1).toFun q.2 ![v, J q.1 q.2 v] ≤ 4 * (σ q.1).toFun q.2 ![v, B v]) :
    ∀ᶠ q : V × V in 𝓝 (z₀, z₀),
      IsNearlyHolomorphic (σ (t + (y q.1).1)) (J (t + (y q.1).1)) (v q.2) := by
  have h0 : ball 0 r ∈ 𝓝 z₀ := isOpen_ball.mem_nhds hz₀
  let F (x : V × u.carrier) : X := (v x.1).toFun (θ x.1 x.2)
  let G (q : V × V) (p : u.carrier) : Prop :=
    let s := t + (y q.1).1
    let x := F (q.2, p)
    IsWithin (σ s) (J s) (1 / 2) x (J' (y q.2) p x) (J s x) ∧
      ∀ b, (σ s).toFun x ![b, J s x b] ≤ 4 * (σ s).toFun x ![b, J' (y q.2) p x b]
  have h1 (p : u.carrier) : ∀ᶠ x : (V × V) × u.carrier in 𝓝 ((z₀, z₀), p), G x.1 x.2 := by
    obtain ⟨hs, hs'⟩ := h.isSheetFamily z₀ hz₀
    obtain ⟨O, hO, -, hJO⟩ := hs p
    have hy : Tendsto y (𝓝 z₀) (𝓝 (y z₀)) := (h.contDiffOn.contDiffAt h0).continuousAt
    have hF : Tendsto F (𝓝 (z₀, p)) (𝓝 (F (z₀, p))) :=
      (h.contMDiffOn.contMDiffAt (prod_mem_nhds h0 univ_mem)).continuousAt
    have h2 : Tendsto (fun x : (V × V) × u.carrier => F (x.1.2, x.2)) (𝓝 ((z₀, z₀), p))
        (𝓝 (F (z₀, p))) := hF.comp (Continuous.tendsto' (by fun_prop) _ _ rfl)
    have h3 : Tendsto (fun x : (V × V) × u.carrier => y x.1.2) (𝓝 ((z₀, z₀), p)) (𝓝 (y z₀)) :=
      hy.comp (Continuous.tendsto' (by fun_prop) _ _ rfl)
    have h4 : Tendsto (fun x : (V × V) × u.carrier => t + (y x.1.1).1) (𝓝 ((z₀, z₀), p)) (𝓝 t₀) :=
      ht₀ ▸ ((hy.comp (Continuous.tendsto' (by fun_prop) _ _ rfl)).fst_nhds.const_add t)
    have h5 := eventually_isWithin_of_lt hJ hσ (A := fun e => J' e p) (q₀ := (y z₀, F (z₀, p)))
      (hJO.contMDiffAt (prod_mem_nhds hO univ_mem)) hε hε₁ (hJ' p)
    filter_upwards [(h4.prodMk_nhds h2).eventually (hB (θ z₀ p)), (h3.prodMk_nhds h2).eventually h5,
      (h3.prodMk_nhds ((continuous_snd.tendsto' _ _ rfl).prodMk_nhds h2)).eventually (hs' p)]
      with x h6 h7 h8
    rw [← h8] at h7
    exact h6 _ h7
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually fun p _ => h1 p,
    continuousAt_snd.eventually h0] with q hq hq'
  refine isNearlyHolomorphic_of_forall (h.isHolomorphic _ hq') (fun p =>
    ((h.isSheetFamily _ hq').1 _).isAlmostComplexStructure.comp_self _) fun p => ?_
  obtain ⟨p, rfl⟩ : ∃ p', θ q.2 p' = p := ⟨_, (θ q.2).apply_symm_apply p⟩
  rw [(θ q.2).symm_apply_apply]
  exact hq p (mem_univ _)

/-- Functions of maps are continuous along charts of nearly holomorphic curves. -/
theorem IsMapContinuous.continuousAt_chart [CompleteSpace V] {Y : Type*} [TopologicalSpace Y]
    {G : T → BareMap (range i) → Y} (hG : IsMapContinuous σ J (range i) G) {z : V}
    (hz : z ∈ ball 0 r)
    (hv : ∀ᶠ z' in 𝓝 z, IsNearlyHolomorphic (σ (t + (y z).1)) (J (t + (y z).1)) (v z')) :
    ContinuousAt (fun z => G (t + (y z).1) (v z)) z := by
  obtain ⟨Q, hQ⟩ := h.exists_tendsto hz hv
  have hy : Tendsto (fun z => t + (y z).1) (𝓝 z) (𝓝 (t + (y z).1)) :=
    (h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hz)).continuousAt.tendsto.fst_nhds.const_add t
  have h1 := hG (t + (y z).1) (v z) Q
  have h2 : Tendsto (fun q : T × BareMap (range i) => G q.1 q.2) (𝓝 (t + (y z).1) ×ˢ
      (nearly (σ (t + (y z).1)) (J (t + (y z).1)) (v z) Q).map Sigma.fst)
      (𝓝 (G (t + (y z).1) (v z))) := by
    rw [← map_id (f := 𝓝 (t + (y z).1)), prod_map_map_eq]
    exact h1
  exact h2.comp (hy.prodMk hQ)

end Time

end BareCurves
