/-
Maps near a curve, given by small functions.
-/
import Canon.Lemmas.BareCurves.Linear.BundleFunctions
import Canon.Lemmas.BareCurves.Persistence.FlatCharts
import Canon.Lemmas.BareCurves.Persistence.SmoothFamilies

/-!
# Maps near a curve

When the tangent spaces along a curve with boundary are a summand of a trivial bundle, small
functions give maps near the curve.  Functions that are real at the boundary give maps with boundary
on the threefold.

## Main definition

* `BareCurves.IsAddition`: such maps.  It is for lemmas only.

## Main results

* `BareCurves.exists_isAddition_of_isFlatChartAt`: they exist if the threefold is flat in charts.
* `BareCurves.IsSummand.exists_isAddition`: they exist for curves with boundary.
-/

open Filter Metric Set SkeinCount
open scoped Manifold ContDiff Topology

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {n : ℕ}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {a : S → E →L[ℝ] (Fin n → ℂ)} {b : S → (Fin n → ℂ) →L[ℝ] E} {F : S → (Fin n → ℂ) → X} {ρ : ℝ}

/-- The derivative of the maps `F p` of a vector space. -/
def fibreDeriv (F : S → (Fin n → ℂ) → X) (p : S) (z : Fin n → ℂ) : (Fin n → ℂ) →L[ℝ] E :=
  mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) (F p) z

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- **The chain rule** for maps that depend on a function. -/
theorem curveDeriv_function {z : S → Fin n → ℂ} {p : S}
    (hF : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, E)
      (fun q : S × (Fin n → ℂ) => F q.1 q.2) (p, z p))
    (hz : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) z p) (v : EuclideanSpace ℝ (Fin 2)) :
    curveDeriv (E := E) (fun q => F q (z q)) p v = curveDeriv (fun q => F q (z p)) p v +
      fibreDeriv F p (z p) (mvfderiv (𝓡∂ 2) z p v) := by
  have h1 := mfderiv_comp p hF (mdifferentiableAt_id.prodMk hz)
  have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L v) h1
  refine h2.trans ((mfderiv_prod_eq_add_apply hF).trans ?_)
  have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ×
    (Fin n → ℂ) => L v) ((mdifferentiableAt_id (I := 𝓡∂ 2) (x := p)).mfderiv_prod hz)
  have h4 : (mfderiv (𝓡∂ 2) (𝓡∂ 2) id p v : EuclideanSpace ℝ (Fin 2)) = v := by
    rw [mfderiv_id]
    rfl
  exact congrArg₂ (· + ·)
    (congrArg (curveDeriv (E := E) (fun q => F q (z p)) p) ((congrArg Prod.fst h3).trans h4))
    (congrArg (fibreDeriv (E := E) F p (z p)) (congrArg Prod.snd h3))

/-- The maps `F · (z ·)` near `u`, for small functions `z`, when the tangent spaces along `u` are a
summand of the trivial bundle. -/
structure IsAddition (L : Set X) (u : S → X) (a : S → E →L[ℝ] (Fin n → ℂ))
    (b : S → (Fin n → ℂ) →L[ℝ] E) (F : S → (Fin n → ℂ) → X) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  apply_zero : ∀ p, F p 0 = u p
  contMDiffOn : ContMDiffOn ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, E) ∞
    (fun q : S × (Fin n → ℂ) => F q.1 q.2) (univ ×ˢ ball 0 ρ)
  mem : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ z ∈ ball (0 : Fin n → ℂ) ρ, (∀ k, (z k).im = 0) →
    F p z ∈ L
  apply_proj : ∀ p z, F p (a p (b p z)) = F p z
  hasMFDerivAt : ∀ p, HasMFDerivAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) (F p) 0 (b p)
  eq_zero : ∀ p, ∀ z ∈ ball (0 : Fin n → ℂ) ρ, ∀ e : E, fibreDeriv F p z (a p e) = (0 : E) → e = 0

/-- The derivatives in the directions of the fibre are smooth. -/
theorem contMDiffAt_fibreDeriv [IsManifold (𝓡∂ 2) ∞ S] {q : S × (Fin n → ℂ)}
    (hF : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, E) ∞
      (fun q : S × (Fin n → ℂ) => F q.1 q.2) q) (c : Fin n → ℂ) :
    ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, E).tangent ∞ (fun q : S × (Fin n → ℂ) =>
      (⟨F q.1 q.2, (fibreDeriv F q.1 q.2 c : E)⟩ : TangentBundle 𝓘(ℝ, E) X)) q := by
  have h1 : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ).tangent) ∞
      fun q : S × (Fin n → ℂ) =>
        (q.1, (⟨q.2, c⟩ : TangentBundle 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ))) :=
    contMDiff_fst.prodMk (contMDiff_field_iff.2 fun q =>
      ⟨contMDiffAt_snd, (contMDiffAt_const (c := c)).congr_of_eventuallyEq (.of_forall fun q =>
        congrArg (fun L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) => L c)
          (TangentBundle.coordChange_model_space _ _ _))⟩)
  exact (contMDiffAt_familyDeriv (f := F) (v := (q.1, ⟨q.2, c⟩)) hF).comp q h1.contMDiffAt

/-- The projection of the trivial bundle to the tangent spaces is smooth. -/
theorem IsSummand.contMDiff_comp (h : IsSummand J i u (fun _ => .id ℝ E) a b) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) ∞ fun p => (a p).comp (b p) :=
  fun _ => contMDiffAt_clm fun _ => h.contMDiff _ (h.isSmoothAlong _ contMDiff_const) _

/-- **Small functions give maps** near a map, if the tangent spaces along it are a summand of a
trivial bundle and the set that contains its boundary is flat in charts. -/
theorem exists_isAddition_of_isFlatChartAt [BorderedRiemannSurface S] [CompactSpace S]
    {L : Set X} (hb : ∀ c, IsSmoothAlong u fun p => b p c)
    (hab : ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) ∞ fun p => (a p).comp (b p))
    (hba : ∀ p e, b p (a p e) = e) (hre : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ z : Fin n → ℂ,
      (∀ k, (z k).im = 0) → ∀ k, (a p (b p z) k).im = 0) (hu : MapsTo u ((𝓡∂ 2).boundary S) L)
    (hL : ∀ p, ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X, ∃ T, ∀ᶠ q in 𝓝 p, IsFlatChartAt u b L
      ((𝓡∂ 2).boundary S) {z : Fin n → ℂ | ∀ k, (z k).im = 0} c T q) :
    ∃ F ρ, IsAddition L u a b F ρ := by
  obtain ⟨F, hF⟩ := exists_isMotionAlong hb hu hL
  let Φ (q : S × (Fin n → ℂ)) : S × (Fin n → ℂ) := (q.1, a q.1 (b q.1 q.2))
  have hΦ : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) ∞ Φ :=
    contMDiff_fst.prodMk ((hab.comp contMDiff_fst).clm_apply contMDiff_snd)
  have hΦ0 (p : S) : Φ (p, 0) = (p, 0) := by simp [Φ]
  have hΦt (p : S) : Tendsto Φ (𝓝 (p, 0)) (𝓝 (p, 0)) := by
    have h1 := hΦ.continuous.tendsto (p, 0)
    rwa [hΦ0] at h1
  let F' (p : S) (z : Fin n → ℂ) : X := F (p, a p (b p z))
  have hF's (p : S) : ∀ᶠ q in 𝓝 (p, 0), ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, E) ∞
      (fun q : S × (Fin n → ℂ) => F' q.1 q.2) q := by
    filter_upwards [(hΦt p).eventually (hF.contMDiffAt p)] with q hq
    exact hq.comp q hΦ.contMDiffAt
  have hF'd (p : S) : HasMFDerivAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) (F' p) 0 (b p) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (fun z => a p (b p z)) 0
      ((a p).comp (b p)) := ((a p).comp (b p)).hasMFDerivAt
    have h2 := hF.hasMFDerivAt p
    rw [Pi.one_apply, one_smul] at h2
    have h3 : HasMFDerivAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) (fun v => F (p, v)) (a p (b p 0)) (b p) := by
      rwa [map_zero, map_zero]
    exact (h3.comp (0 : Fin n → ℂ) h1).congr_mfderiv (ContinuousLinearMap.ext fun z => hba p _)
  let Q (z : Fin n → ℂ) (p : S) : Prop := ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, E) ∞
      (fun q : S × (Fin n → ℂ) => F' q.1 q.2) (p, z) ∧
    (p ∈ (𝓡∂ 2).boundary S → (∀ k, (z k).im = 0) → F' p z ∈ L) ∧
    ∀ e : E, fibreDeriv F' p z (a p e) = (0 : E) → e = 0
  have key (p : S) : ∀ᶠ q : S × (Fin n → ℂ) in 𝓝 (p, 0), Q q.2 q.1 := by
    have h1 : F' p 0 = u p := by
      simp only [F', map_zero, hF.apply_zero]
    have hs := (hF's p).self_of_nhds
    let T (q : S × (Fin n → ℂ)) : (Fin n → ℂ) →L[ℝ] E × (Fin n → ℂ) :=
      ((tangentCoordChange 𝓘(ℝ, E) (F' q.1 q.2) (F' p 0) (F' q.1 q.2)).comp
        (fibreDeriv F' q.1 q.2)).prod (.id ℝ (Fin n → ℂ) - (a q.1).comp (b q.1))
    have hT : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ))
        𝓘(ℝ, (Fin n → ℂ) →L[ℝ] E × (Fin n → ℂ)) ∞ T (p, 0) := by
      refine contMDiffAt_clm fun c => ContMDiffAt.prodMk_space
        (contMDiffAt_field_iff.1 (contMDiffAt_fibreDeriv hs c)).2 (contMDiffAt_const.sub ?_)
      exact ((hab.comp contMDiff_fst).clm_apply contMDiff_const) _
    have hTi : Function.Injective (T (p, 0)) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨h2, h3⟩ := Prod.mk.injEq .. ▸ hv
      have h4 : fibreDeriv F' p 0 v = (0 : E) :=
        (tangentCoordChange_self (I := 𝓘(ℝ, E)) (mem_extChartAt_source (F' p 0))).symm.trans h2
      have h5 : v - a p (b p v) = 0 := h3
      rw [fibreDeriv, (hF'd p).mfderiv] at h4
      rwa [h4, map_zero, sub_zero] at h5
    filter_upwards [hF's p, (hΦt p).eventually (hF.mem p),
      hT.continuousAt.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hTi)]
      with q hq hqm hqi
    refine ⟨hq, fun hp hz => hqm hp (hre q.1 hp _ hz), fun e he => ?_⟩
    have h2 : T q (a q.1 e) = 0 := by
      refine Prod.ext ?_ ?_
      · change tangentCoordChange 𝓘(ℝ, E) (F' q.1 q.2) (F' p 0) (F' q.1 q.2)
          (fibreDeriv F' q.1 q.2 (a q.1 e)) = 0
        rw [he, map_zero]
      · change a q.1 e - a q.1 (b q.1 (a q.1 e)) = 0
        rw [hba, sub_self]
    rw [← hba q.1 e, (injective_iff_map_eq_zero _).1 hqi _ h2, map_zero]
  have h1 : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), ∀ p ∈ (univ : Set S), Q z p :=
    isCompact_univ.eventually_forall_of_forall_eventually fun p _ =>
      (continuous_swap.tendsto ((0 : Fin n → ℂ), p)).eventually (key p)
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  exact ⟨F', ρ, hρ, fun p => by simp only [F', map_zero, hF.apply_zero],
    fun q hq => (h2 q.2 hq.2 q.1 hq.1).1.contMDiffWithinAt,
    fun p hp z hz hr => (h2 z hz p (mem_univ p)).2.1 hp hr,
    fun p z => by simp only [F', hba], hF'd, fun p z hz => (h2 z hz p (mem_univ p)).2.2⟩

/-- **Small functions give maps near the curve.** -/
theorem IsSummand.exists_isAddition [BorderedRiemannSurface S] [CompactSpace S]
    [FiniteDimensional ℝ E] (h : IsSummand J i u (fun _ => .id ℝ E) a b)
    (hu : IsBorderedCurve J i u) : ∃ F ρ, IsAddition (range i) u a b F ρ := by
  have hR {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) {m : M} (hm : i m = u p) {z : Fin n → ℂ}
      (hz : ∀ k, (z k).im = 0) : ∃ v, b p z = threefoldDeriv i m v := by
    obtain ⟨v, hv⟩ := (h.real p hp m hm).2 fun k => (z k).re
    refine ⟨v, (congrArg (b p) (funext fun k => ?_)).trans hv⟩
    exact Complex.ext rfl (hz k)
  refine exists_isAddition_of_isFlatChartAt (fun c => h.isSmoothAlong _ contMDiff_const)
    h.contMDiff_comp (fun p e => (h.apply_apply p e).1) (fun p hp z hz k => ?_) hu.mapsTo
    (exists_isFlatChartAt hu.contMDiff.continuous hu.isSmoothEmbedding
      ((𝓡∂ 2).isClosed_boundary (n := 1) (by simp)) hu.mapsTo fun p hp m hm z hz => hR hp hm hz)
  obtain ⟨m, hm⟩ := hu.mapsTo hp
  obtain ⟨v, hv⟩ := hR hp hm hz
  exact (congrArg Complex.im (congrFun (congrArg (a p) hv) k)).trans ((h.real p hp m hm).1 v k)

end BareCurves
