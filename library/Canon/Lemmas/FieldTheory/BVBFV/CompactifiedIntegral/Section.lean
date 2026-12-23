/-
The inverse of a map which identifies the interior of a manifold with the configurations.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationChange
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.PolarModel
import Canon.Lemmas.Manifold.BoundaryCollapse
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Coordinates of a compactified configuration space

Let `C` be a manifold with corners with smooth maps `p`, `r` to the points of `M` and of `N` which
identify its interior with the configurations of distinct points, as the compactified configuration
space of Fulton, MacPherson, Axelrod and Singer does.  Where the differential is injective the
inverse map is smooth, so a product of charts of `M` and `N` gives coordinates of the interior.

## Main definitions

* `BVBFV.configurationDeriv`: the differential of the maps to the points.

## Main results

* `BVBFV.exists_configurationSection`: the coordinates on the interior and their frames.
* `BVBFV.frameSign_eq_configurationSign`: the sign of these frames.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {C : Type*} [TopologicalSpace C] [ChartedSpace H C] [IsManifold J ∞ C]

variable (J) in
/-- The differential of a map to the configurations. -/
def configurationDeriv (p : C → Fin k → M) (r : C → Fin m → N) (z : C) :
    E →L[ℝ] ConfigurationVector n k m :=
  (ContinuousLinearMap.pi fun v =>
    (show E →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv J (𝓡∂ (n + 1)) (fun z => p z v) z)).prod
  (ContinuousLinearMap.pi fun b =>
    (show E →L[ℝ] EuclideanSpace ℝ (Fin n) from mfderiv J (𝓡 n) (fun z => r z b) z))

variable {p : C → Fin k → M} {r : C → Fin m → N} {c : Fin k → M} {e : Fin m → N}
  {u : ConfigurationVector n k m} {z₀ : C}

/-- At an interior point with invertible differential the map has a smooth local inverse. -/
theorem exists_configurationLift (hdim : finrank ℝ E = k * (n + 1) + m * n)
    (hp : ∀ v, ContMDiff J (𝓡∂ (n + 1)) ∞ fun z => p z v)
    (hr : ∀ b, ContMDiff J (𝓡 n) ∞ fun z => r z b) (hz₀ : J.IsInteriorPoint z₀)
    (hL : Function.Injective (configurationDeriv (n := n) J p r z₀))
    (hu : IsInteriorCoordinate c e u) (h1 : p z₀ = configurationBulkPoint c u)
    (h2 : r z₀ = configurationBoundaryPoint e u) :
    ∃ l : ConfigurationVector n k m → C, ContMDiffAt 𝓘(ℝ, ConfigurationVector n k m) J ∞ l u ∧
      l u = z₀ ∧ ∀ᶠ u' in 𝓝 u, p (l u') = configurationBulkPoint c u' ∧
        r (l u') = configurationBoundaryPoint e u' := by
  let Ψ : C → ConfigurationVector n k m := fun z =>
    (fun v => extChartAt (𝓡∂ (n + 1)) (c v) (p z v), fun b => extChartAt (𝓡 n) (e b) (r z b))
  have hs1 : ∀ v, p z₀ v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).source := fun v => by
    rw [h1]
    exact (extChartAt (𝓡∂ (n + 1)) (c v)).map_target (hu.1 v).1
  have hs2 : ∀ b, r z₀ b ∈ (extChartAt (𝓡 n) (e b)).source := fun b => by
    rw [h2]
    exact (extChartAt (𝓡 n) (e b)).map_target (hu.2 b)
  have hev : ∀ᶠ z in 𝓝 z₀, (∀ v, p z v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).source) ∧
      ∀ b, r z b ∈ (extChartAt (𝓡 n) (e b)).source :=
    (eventually_all.2 fun v => (hp v).continuous.continuousAt.eventually
      ((isOpen_extChartAt_source (c v)).mem_nhds (hs1 v))).and
    (eventually_all.2 fun b => (hr b).continuous.continuousAt.eventually
      ((isOpen_extChartAt_source (e b)).mem_nhds (hs2 b)))
  have hΨ : ∀ᶠ z in 𝓝 z₀, ContMDiffAt J 𝓘(ℝ, ConfigurationVector n k m) ∞ Ψ z := by
    filter_upwards [hev] with z hz
    refine ContMDiffAt.prodMk_space (contMDiffAt_pi_space.2 fun v => ?_)
      (contMDiffAt_pi_space.2 fun b => ?_)
    · exact (contMDiffAt_extChartAt' (by rw [← extChartAt_source (𝓡∂ (n + 1))]; exact hz.1 v)).comp
        z (hp v z)
    · exact (contMDiffAt_extChartAt' (by rw [← extChartAt_source (𝓡 n)]; exact hz.2 b)).comp
        z (hr b z)
  have hΨ0 : Ψ z₀ = u := by
    refine Prod.ext (funext fun v => ?_) (funext fun b => ?_)
    · show extChartAt (𝓡∂ (n + 1)) (c v) (p z₀ v) = _
      rw [h1]
      exact (extChartAt (𝓡∂ (n + 1)) (c v)).right_inv (hu.1 v).1
    · show extChartAt (𝓡 n) (e b) (r z₀ b) = _
      rw [h2]
      exact (extChartAt (𝓡 n) (e b)).right_inv (hu.2 b)
  have hΨd := (hΨ.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt
  have hinj : Function.Injective (mfderiv J 𝓘(ℝ, ConfigurationVector n k m) Ψ z₀) := by
    refine (injective_iff_map_eq_zero
      (mfderiv J 𝓘(ℝ, ConfigurationVector n k m) Ψ z₀ : E →L[ℝ] _)).2 fun w hw =>
      (injective_iff_map_eq_zero _).1 hL w (Prod.ext (funext fun v => ?_) (funext fun b => ?_))
    · have h := HasMFDerivAt.comp z₀
        (hΨ0.symm ▸ hasMFDerivAt_configurationBulkPoint hu v :
          HasMFDerivAt 𝓘(ℝ, ConfigurationVector n k m) (𝓡∂ (n + 1))
            (fun u => configurationBulkPoint c u v) (Ψ z₀) _) hΨd
      have hEq : (fun z => p z v) =ᶠ[𝓝 z₀] (fun u => configurationBulkPoint c u v) ∘ Ψ := by
        filter_upwards [hev] with z hz
        exact ((extChartAt (𝓡∂ (n + 1)) (c v)).left_inv (hz.1 v)).symm
      refine (congrArg (fun T : E →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) => T w)
        (h.congr_of_eventuallyEq hEq).mfderiv).trans ?_
      exact (congrArg (fun x : ConfigurationVector n k m => (chartTangent c e (Ψ z₀) x).1 v)
        hw).trans (congrArg (·.1 v) (map_zero (chartTangent c e (Ψ z₀))))
    · have h := HasMFDerivAt.comp z₀
        (hΨ0.symm ▸ hasMFDerivAt_configurationBoundaryPoint hu b :
          HasMFDerivAt 𝓘(ℝ, ConfigurationVector n k m) (𝓡 n)
            (fun u => configurationBoundaryPoint e u b) (Ψ z₀) _) hΨd
      have hEq : (fun z => r z b) =ᶠ[𝓝 z₀] (fun u => configurationBoundaryPoint e u b) ∘ Ψ := by
        filter_upwards [hev] with z hz
        exact ((extChartAt (𝓡 n) (e b)).left_inv (hz.2 b)).symm
      refine (congrArg (fun T : E →L[ℝ] EuclideanSpace ℝ (Fin n) => T w)
        (h.congr_of_eventuallyEq hEq).mfderiv).trans ?_
      exact (congrArg (fun x : ConfigurationVector n k m => (chartTangent c e (Ψ z₀) x).2 b)
        hw).trans (congrArg (·.2 b) (map_zero (chartTangent c e (Ψ z₀))))
  have hfin : finrank ℝ E = finrank ℝ (ConfigurationVector n k m) := by
    rw [hdim, ← Fintype.card_fin (k * (n + 1) + m * n)]
    exact (finrank_eq_card_basis (configurationBasis n k m)).symm
  have hl := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp) hz₀ hΨ
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin (f := (mfderiv J
      𝓘(ℝ, ConfigurationVector n k m) Ψ z₀ : E →L[ℝ] ConfigurationVector n k m).toLinearMap)).1
        hinj⟩
  have hus : u ∈ hl.localInverse.source := hΨ0 ▸ hl.localInverse_mem_source
  have hlu : hl.localInverse u = z₀ := hΨ0 ▸ hl.localInverse_left_inv hl.localInverse_mem_target
  have hlc : ContMDiffAt 𝓘(ℝ, ConfigurationVector n k m) J ∞ hl.localInverse u :=
    hl.localInverse_contMDiffOn.contMDiffAt (hl.localInverse.open_source.mem_nhds hus)
  refine ⟨hl.localInverse, hlc, hlu, ?_⟩
  filter_upwards [hl.localInverse.open_source.mem_nhds hus,
    hlc.continuousAt.eventually (hlu.symm ▸ hev)] with u' hu' hc
  have h := hl.localInverse_right_inv hu'
  refine ⟨funext fun v => ?_, funext fun b => ?_⟩
  · rw [← (extChartAt (𝓡∂ (n + 1)) (c v)).left_inv (hc.1 v)]
    exact congrArg (extChartAt (𝓡∂ (n + 1)) (c v)).symm (congrFun (congrArg Prod.fst h) v)
  · rw [← (extChartAt (𝓡 n) (e b)).left_inv (hc.2 b)]
    exact congrArg (extChartAt (𝓡 n) (e b)).symm (congrFun (congrArg Prod.snd h) b)

variable (n) in
/-- The configurations of distinct points of the interior of `M` and distinct points of `N`, the
latter in the part `P`. -/
def interiorConfigurations (P : Set (Fin m → N)) : Set ((Fin k → M) × (Fin m → N)) :=
  {x | (Function.Injective x.1 ∧ Function.Injective x.2 ∧
    ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x.1 v)) ∧ x.2 ∈ P}

variable {P : Set (Fin m → N)}

omit [IsManifold (𝓡 n) ∞ N] in
/-- Coordinates of distinct points with positive heights are those of a configuration in the
interior. -/
theorem mem_interiorConfigurations (hu : u ∈ configurationTarget c e)
    (hi : IsInteriorCoordinate c e u) (hP : configurationBoundaryPoint e u ∈ P) :
    (configurationBulkPoint c u, configurationBoundaryPoint e u) ∈
      interiorConfigurations (M := M) n P :=
  ⟨⟨hu.2.2.1, hu.2.2.2, fun v =>
    ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => (hi.1 v).2.ne' (by
      have h' := (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero
        ((extChartAt (𝓡∂ (n + 1)) (c v)).map_target (hi.1 v).1)).1 h
      rwa [(extChartAt (𝓡∂ (n + 1)) (c v)).right_inv (hi.1 v).1] at h')⟩, hP⟩

/-- The inverse of a map which identifies the interior with the configurations is smooth, and its
differential carries the coordinate vectors to the frame of the charts. -/
theorem exists_configurationSection [Nonempty C] (hdim : finrank ℝ E = k * (n + 1) + m * n)
    (hp : ∀ v, ContMDiff J (𝓡∂ (n + 1)) ∞ fun z => p z v)
    (hr : ∀ b, ContMDiff J (𝓡 n) ∞ fun z => r z b)
    (hbij : BijOn (fun z => (p z, r z)) (J.interior C) (interiorConfigurations n P))
    (hL : ∀ z ∈ J.interior C, Function.Injective (configurationDeriv (n := n) J p r z))
    (c : Fin k → M) (e : Fin m → N) :
    ∃ g : ConfigurationVector n k m → C, (∀ z ∈ J.interior C, IsInCharts (n := n) c e (p z) (r z) →
        ∃ u ∈ configurationTarget c e, IsInteriorCoordinate c e u ∧
          configurationBoundaryPoint e u ∈ P ∧ g u = z) ∧
      ∀ u ∈ configurationTarget c e, IsInteriorCoordinate c e u →
        configurationBoundaryPoint e u ∈ P → g u ∈ J.interior C ∧
        p (g u) = configurationBulkPoint c u ∧ r (g u) = configurationBoundaryPoint e u ∧
        MDifferentiableAt 𝓘(ℝ, ConfigurationVector n k m) J g u ∧
        ∀ w : ConfigurationVector n k m, configurationDeriv (n := n) J p r (g u)
          (mfderiv 𝓘(ℝ, ConfigurationVector n k m) J g u w) = chartTangent c e u w := by
  have hsec : ∀ x ∈ interiorConfigurations (k := k) (M := M) n P,
      Function.invFunOn (fun z => (p z, r z)) (J.interior C) x ∈ J.interior C ∧
        (p (Function.invFunOn (fun z => (p z, r z)) (J.interior C) x),
          r (Function.invFunOn (fun z => (p z, r z)) (J.interior C) x)) = x := fun x hx =>
    ⟨Function.invFunOn_mem (hbij.surjOn hx), Function.invFunOn_eq (hbij.surjOn hx)⟩
  refine ⟨fun u => Function.invFunOn (fun z => (p z, r z)) (J.interior C)
    (configurationBulkPoint c u, configurationBoundaryPoint e u), fun z hz hin => ?_,
    fun u hu hi hu' => ?_⟩
  · let u : ConfigurationVector n k m :=
      (fun v => extChartAt (𝓡∂ (n + 1)) (c v) (p z v), fun b => extChartAt (𝓡 n) (e b) (r z b))
    have hb : configurationBulkPoint c u = p z :=
      funext fun v => (extChartAt (𝓡∂ (n + 1)) (c v)).left_inv (hin.1 v)
    have hs : configurationBoundaryPoint e u = r z :=
      funext fun b => (extChartAt (𝓡 n) (e b)).left_inv (hin.2 b)
    have ht1 : ∀ v, u.1 v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).target := fun v =>
      (extChartAt (𝓡∂ (n + 1)) (c v)).map_source (hin.1 v)
    have ht2 : ∀ b, u.2 b ∈ (extChartAt (𝓡 n) (e b)).target := fun b =>
      (extChartAt (𝓡 n) (e b)).map_source (hin.2 b)
    have hz' := hbij.mapsTo hz
    refine ⟨u, ⟨ht1, ht2,
      (show Function.Injective (configurationBulkPoint c u) from hb.symm ▸ hz'.1.1),
      (show Function.Injective (configurationBoundaryPoint e u) from hs.symm ▸ hz'.1.2.1)⟩,
      ⟨fun v => ⟨ht1 v, ?_⟩, ht2⟩, hs.symm ▸ hz'.2, ?_⟩
    · have h0 := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) (c v) (ht1 v)
      rw [range_modelWithCornersEuclideanHalfSpace] at h0
      refine lt_of_le_of_ne h0 fun h => ?_
      exact ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hz'.1.2.2 v)
        ((Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (hin.1 v)).2 h.symm)
    · show Function.invFunOn _ _ (configurationBulkPoint c u, configurationBoundaryPoint e u) = z
      rw [hb, hs]
      exact hbij.injOn (hsec _ hz').1 hz (hsec _ hz').2
  · obtain ⟨h1, h2⟩ := hsec _ (mem_interiorConfigurations hu hi hu')
    set z₀ := Function.invFunOn (fun z => (p z, r z)) (J.interior C)
      (configurationBulkPoint c u, configurationBoundaryPoint e u) with hz₀
    have hp0 : p z₀ = configurationBulkPoint c u := congrArg Prod.fst h2
    have hr0 : r z₀ = configurationBoundaryPoint e u := congrArg Prod.snd h2
    obtain ⟨l, hl, hlu, hle⟩ := exists_configurationLift hdim hp hr h1 (hL _ h1) hi hp0 hr0
    have hg : (fun u => Function.invFunOn (fun z => (p z, r z)) (J.interior C)
        (configurationBulkPoint c u, configurationBoundaryPoint e u)) =ᶠ[𝓝 u] l := by
      filter_upwards [hle, hl.continuousAt.eventually
        (((J.isOpen_interior (n := ∞) (by simp)).mem_nhds (hlu.symm ▸ h1)))] with u' hu' hi'
      have hm := hsec _ (hbij.mapsTo hi')
      rw [← hu'.1, ← hu'.2]
      exact hbij.injOn hm.1 hi' hm.2
    have hgd := (hl.mdifferentiableAt (by simp)).congr_of_eventuallyEq hg
    refine ⟨h1, hp0, hr0, hgd, fun w => Prod.ext (funext fun v => ?_) (funext fun b => ?_)⟩
    · have h := HasMFDerivAt.comp u ((hp v _).mdifferentiableAt (by simp)).hasMFDerivAt
        hgd.hasMFDerivAt
      have hEq : (fun u => configurationBulkPoint c u v) =ᶠ[𝓝 u] (fun z => p z v) ∘ fun u =>
          Function.invFunOn (fun z => (p z, r z)) (J.interior C)
            (configurationBulkPoint c u, configurationBoundaryPoint e u) := by
        filter_upwards [hg, hle] with u' hu' hl'
        exact (congrFun ((congrArg p hu').trans hl'.1) v).symm
      exact congrArg (fun T : ConfigurationVector n k m →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) => T w)
        (hasMFDerivAt_unique (h.congr_of_eventuallyEq hEq)
          (hasMFDerivAt_configurationBulkPoint hi v))
    · have h := HasMFDerivAt.comp u ((hr b _).mdifferentiableAt (by simp)).hasMFDerivAt
        hgd.hasMFDerivAt
      have hEq : (fun u => configurationBoundaryPoint e u b) =ᶠ[𝓝 u] (fun z => r z b) ∘ fun u =>
          Function.invFunOn (fun z => (p z, r z)) (J.interior C)
            (configurationBulkPoint c u, configurationBoundaryPoint e u) := by
        filter_upwards [hg, hle] with u' hu' hl'
        exact (congrFun ((congrArg r hu').trans hl'.2) b).symm
      exact congrArg (fun T : ConfigurationVector n k m →L[ℝ] EuclideanSpace ℝ (Fin n) => T w)
        (hasMFDerivAt_unique (h.congr_of_eventuallyEq hEq)
          (hasMFDerivAt_configurationBoundaryPoint hi b))

/-- At a configuration the frame of the charts around its points is the standard basis. -/
theorem configurationFrame_self_eq (x : Fin k → M) (y : Fin m → N)
    (i : Fin (k * (n + 1) + m * n)) :
    configurationFrame x x y y i = configurationBasis n k m i := by
  rw [configurationBasis_apply]
  rcases h : coordinateIndex n k m i with ⟨v, a⟩ | ⟨v, a⟩ <;> simp only [configurationFrame, h]
  · rw [tangentCoordChange_self (mem_extChartAt_source (x v))]
  · rw [tangentCoordChange_self (mem_extChartAt_source (y v))]

/-- The sign of the coordinate frame of the charts at a point over a configuration. -/
theorem frameSign_eq_configurationSign {oM : Manifold.Orientation (𝓡∂ (n + 1)) M}
    {oN : Manifold.Orientation (𝓡 n) N} (hdim : k * (n + 1) + m * n = finrank ℝ E)
    (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) {L : E →L[ℝ] ConfigurationVector n k m}
    (hL : Function.Injective L) {w w' : Fin (k * (n + 1) + m * n) → E}
    (hu : u ∈ configurationBox c e)
    (hw : ∀ i, L (w i) = configurationBasis n k m i)
    (hw' : ∀ i, L (w' i) = chartTangent c e u (configurationBasis n k m i))
    (ho : Manifold.frameSign o (fun i => w (Fin.cast hdim.symm i)) = configurationSign oM oN
      (configurationBulkPoint c u) (configurationBulkPoint c u) (configurationBoundaryPoint e u)
      (configurationBoundaryPoint e u)) :
    Manifold.frameSign o (fun i => w' (Fin.cast hdim.symm i)) = configurationSign oM oN c
      (configurationBulkPoint c u) e (configurationBoundaryPoint e u) := by
  have hov : u ∈ configurationOverlap c (configurationBulkPoint c u) e
      (configurationBoundaryPoint e u) :=
    ⟨hu, fun v => mem_extChartAt_source _, fun b => mem_extChartAt_source _⟩
  have hfin : finrank ℝ E = finrank ℝ (ConfigurationVector n k m) := by
    rw [← hdim, ← Fintype.card_fin (k * (n + 1) + m * n)]
    exact (finrank_eq_card_basis (configurationBasis n k m)).symm
  let L' : E ≃ₗ[ℝ] ConfigurationVector n k m := LinearEquiv.ofBijective L.toLinearMap
    ⟨hL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hL⟩
  let wb := ((configurationBasis n k m).map L'.symm).reindex (finCongr hdim)
  let T : E →ₗ[ℝ] E := L'.symm ∘ₗ (chartTangent c e u).toLinearMap ∘ₗ L'
  have hdet : LinearMap.det T = (transitionDeriv c (configurationBulkPoint c u) e
      (configurationBoundaryPoint e u) u).det := LinearMap.det_conj _ L'.symm
  have hne : LinearMap.det T ≠ 0 := by
    rw [hdet, det_transitionDeriv]
    exact mul_ne_zero
      (Finset.prod_ne_zero_iff.2 fun v _ => Manifold.det_tangentCoordChange_ne_zero' (𝓡∂ (n + 1))
        ((extChartAt (𝓡∂ (n + 1)) (c v)).map_target (hov.1.1 v)) (hov.2.1 v))
      (Finset.prod_ne_zero_iff.2 fun b _ => Manifold.det_tangentCoordChange_ne_zero' (𝓡 n)
        ((extChartAt (𝓡 n) (e b)).map_target (hov.1.2 b)) (hov.2.2 b))
  have h1 : (fun i => w (Fin.cast hdim.symm i)) = ⇑wb := funext fun i => L'.injective (by
    simp [wb]
    exact hw _)
  have h2 : (fun i => w' (Fin.cast hdim.symm i)) = ⇑T ∘ ⇑wb := funext fun i => L'.injective (by
    simp [wb, T]
    exact hw' _)
  rw [configurationSign_eq_transition oM oN hov, ← ho, ← hdet, h1, h2]
  exact Manifold.frameSign_comp_basis o wb T hne

end BVBFV
