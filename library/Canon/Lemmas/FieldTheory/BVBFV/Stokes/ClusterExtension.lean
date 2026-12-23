/-
Factors in blown-up coordinates extend continuously to scale zero.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Model
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterBlowup
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterLocus

/-!
# Factors at a collapsing cluster

Pulled back by the blown-up coordinates at a cluster, each regular factor extends continuously to
scale zero.  Two points of the cluster are lifted to nearby pairs; any other two points stay apart
up to scale zero.

* `BVBFV.injective_configurationPoint`: the points of a configuration in the interior differ.
* `BVBFV.continuousOn_straightValue_comp`: factors at points which stay apart.
* `BVBFV.exists_boundaryExtension`, `BVBFV.exists_interiorExtension`: the extensions.
* `BVBFV.exists_extendedForm`: the extension of a product.
* `BVBFV.exists_boundaryDensity_limit`, `BVBFV.exists_interiorDensity_limit`: the limits defining
  the densities of the faces exist and are continuous.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ} {P : PolarisedManifold n} {x₀ : Fin k → P.M} {y₀ : Fin m → P.N}

/-- The points of a configuration with distinct points off the boundary differ. -/
theorem injective_configurationPoint {v : ConfigurationVector n k m}
    (hv : v ∈ straightInterior P x₀ y₀) :
    Function.Injective
      (configurationPoint P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v)) := by
  have hne : ∀ i b, straightBulk P x₀ v i ≠ P.incl (straightBoundary P y₀ v b) := fun i b h => by
    set e := extChartAt (𝓡∂ (n + 1)) (x₀ i)
    have hsrc : straightBulk P x₀ v i ∈ e.source := e.map_target (hv.1.1.1 i)
    have h0 : e (straightBulk P x₀ v i) 0 = 0 :=
      (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
        (by rwa [extChartAt_source] at hsrc)).1 (h ▸ isBoundaryPoint_incl P _)
    rw [show straightBulk P x₀ v i = e.symm (v.1 i) from rfl, e.right_inv (hv.1.1.1 i)] at h0
    exact (hv.2 i).ne' h0
  intro p q h
  rcases p with i | b <;> rcases q with i' | b'
  · exact congrArg Sum.inl (hv.1.2.2.1 h)
  · exact (hne i b' h).elim
  · exact (hne i' b h.symm).elim
  · exact congrArg Sum.inr (hv.1.2.2.2 (P.isBoundary.2.1.injective h))

/-- A position at a point of the region has nonnegative height. -/
theorem configurationPosition_nonneg {v : ConfigurationVector n k m}
    (hv : v ∈ straightRegion P x₀ y₀) (p : Fin k ⊕ Fin m) :
    0 ≤ configurationPosition p v 0 := by
  have h := extChartAt_target_subset_range (straightCentre P x₀ y₀ p)
    (configurationPosition_mem_target hv p)
  rwa [range_modelWithCornersEuclideanHalfSpace] at h

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Bl : X → ConfigurationVector n k m} {R : Set X}

/-- Regular factors pulled back by a family of configurations are continuous where the two points
of a factor at two points stay apart. -/
theorem continuousOn_straightValue_comp {G : GaugeData n P.M P.N}
    (heta : IsSmoothOnTwoPoints P G.eta) (hBl : ContDiff ℝ 1 Bl)
    (hmaps : MapsTo Bl R (straightRegion P x₀ y₀)) {j : PointFactor n k m P.M P.N}
    (hj : j.IsRegular)
    (hne : ∀ p p', j.pointPair = some (p, p') → ∀ x ∈ R,
      configurationPoint P.incl (straightBulk P x₀ (Bl x)) (straightBoundary P y₀ (Bl x)) p ≠
        configurationPoint P.incl (straightBulk P x₀ (Bl x)) (straightBoundary P y₀ (Bl x)) p') :
    ContinuousOn (fun x => (straightValue P x₀ y₀ G (Bl x) j).compContinuousLinearMap
      (fderiv ℝ Bl x)) R := by
  refine continuousOn_compContinuousLinearMap ?_
    (hBl.continuous_fderiv one_ne_zero).continuousOn
  have hpos : ∀ p : Fin k ⊕ Fin m, ContinuousOn (fun x => configurationPosition p (Bl x)) R :=
    fun p => ((configurationPosition p).continuous.comp hBl.continuous).continuousOn
  have key : ∀ (p p' : Fin k ⊕ Fin m) (q : ℕ) (f : P.PairForm q), IsSmoothOnTwoPoints P f →
      (∀ x ∈ R,
        configurationPoint P.incl (straightBulk P x₀ (Bl x)) (straightBoundary P y₀ (Bl x)) p ≠
          configurationPoint P.incl (straightBulk P x₀ (Bl x)) (straightBoundary P y₀ (Bl x))
            p') →
      ContinuousOn (fun x => straightValue P x₀ y₀ G (Bl x) (PointFactor.pair p p' q f)) R := by
    intro p p' q f hf hapart
    refine continuousOn_compContinuousLinearMap
      ((hf.1 (straightCentre P x₀ y₀ p, straightCentre P x₀ y₀ p')).continuousOn.comp
        ((hpos p).prodMk (hpos p')) fun x hx => ⟨?_, ?_⟩) continuousOn_const
    · rw [extChartAt_prod]
      exact ⟨configurationPosition_mem_target (hmaps hx) p,
        configurationPosition_mem_target (hmaps hx) p'⟩
    · have h := hapart x hx
      rw [straightPoint_eq (hmaps hx), straightPoint_eq (hmaps hx)] at h
      rw [mem_preimage, extChartAt_prod]
      exact h
  cases j with
  | point p q f =>
    exact continuousOn_compContinuousLinearMap
      ((hj (straightCentre P x₀ y₀ p)).continuousOn.comp (hpos p)
        fun x hx => configurationPosition_mem_target (hmaps hx) p) continuousOn_const
  | boundary b q f =>
    exact continuousOn_compContinuousLinearMap
      ((contDiffOn_paramForm P (y₀ b) hj).continuousOn.comp
        ((continuous_apply b).comp (continuous_snd.comp hBl.continuous)).continuousOn
        fun x hx => (hmaps hx).2 b) continuousOn_const
  | edge p p' => exact key p p' n G.eta heta (hne p p' rfl)
  | pair p p' q f => exact key p p' q f hj.2 (hne p p' rfl)

/-- A regular factor at two points with one centre which lift to nearby pairs has a continuous
extension. -/
theorem exists_edgeExtension {G : GaugeData n P.M P.N} (heta : IsSmoothOnTwoPoints P G.eta)
    (hBl : ContDiff ℝ 1 Bl) {j : PointFactor n k m P.M P.N} (hj : j.IsRegular)
    {p p' : Fin k ⊕ Fin m} (hpp : j.pointPair = some (p, p')) {z : P.M}
    (hp : straightCentre P x₀ y₀ p = z) (hp' : straightCentre P x₀ y₀ p' = z)
    {C : X → NearbyPair n} (hC : ∀ x ∈ R, ContDiffAt ℝ 1 C x)
    (hdom : MapsTo C R (nearbyPairDomain P z))
    (hmap : ∀ x ∈ R, ∀ᶠ y in 𝓝 x, nearbyPairMap (C y) =
      (configurationPosition p (Bl y), configurationPosition p' (Bl y)))
    {pos : X → Prop} (hscale : ∀ x ∈ R, pos x → 0 < (C x).2.1 ∧ 0 < (C x).2.2.2.1) :
    ∃ Φ : X → X [⋀^Fin j.degree]→L[ℝ] ℝ, ContinuousOn Φ R ∧ ∀ x ∈ R, pos x →
      Φ x = (straightValue P x₀ y₀ G (Bl x) j).compContinuousLinearMap (fderiv ℝ Bl x) := by
  suffices key : ∀ (q : ℕ) (f : P.PairForm q), IsSmoothOnTwoPoints P f →
      ∃ Φ : X → X [⋀^Fin q]→L[ℝ] ℝ, ContinuousOn Φ R ∧ ∀ x ∈ R, pos x →
        Φ x = (straightValue P x₀ y₀ G (Bl x)
          (PointFactor.pair p p' q f)).compContinuousLinearMap (fderiv ℝ Bl x) by
    cases j with
    | point => simp [PointFactor.pointPair] at hpp
    | boundary => simp [PointFactor.pointPair] at hpp
    | edge a b =>
      simp only [PointFactor.pointPair, Option.some.injEq, Prod.mk.injEq] at hpp
      obtain ⟨rfl, rfl⟩ := hpp
      exact key n G.eta heta
    | pair a b q f =>
      simp only [PointFactor.pointPair, Option.some.injEq, Prod.mk.injEq] at hpp
      obtain ⟨rfl, rfl⟩ := hpp
      exact key q f hj.2
  intro q f hf
  obtain ⟨F, hF, hFη⟩ := hf.2 z
  refine ⟨nearbyPull F C, fun x hx =>
    continuousWithinAt_nearbyPull ⟨hF, hFη⟩ (hC x hx) hdom (hdom hx), fun x hx ht => ?_⟩
  rw [nearbyPull_eq_of_pos ⟨hF, hFη⟩ ((hC x hx).differentiableAt one_ne_zero) (hdom hx)
    (hscale x hx ht).1 (hscale x hx ht).2]
  have he : nearbyPairMap ∘ C =ᶠ[𝓝 x]
      ⇑((configurationPosition p).prod (configurationPosition p')) ∘ Bl := hmap x hx
  rw [he.fderiv_eq, fderiv_comp x (ContinuousLinearMap.differentiableAt _)
    (hBl.differentiable one_ne_zero x), ContinuousLinearMap.fderiv,
    (hmap x hx).self_of_nhds]
  simp only [straightValue, hp, hp']
  rfl

/-- Near scale zero a family of configurations with heights eventually positive has its points
distinct and in the charts when its limit has this for all pairs which stay apart. -/
theorem eventually_mem_straightInterior {γ : ℝ → ConfigurationVector n k m}
    (hγ : ContinuousAt γ 0) (h0 : γ 0 ∈ straightRegion P x₀ y₀)
    (hsrc : ∀ b, straightBoundary P y₀ (γ 0) b ∈ (extChartAt (𝓡 n) (y₀ b)).source)
    (hheight : ∀ i, ∀ᶠ t in 𝓝[>] 0, 0 < (γ t).1 i 0)
    (hne : ∀ p p', p ≠ p' →
      configurationPoint P.incl (straightBulk P x₀ (γ 0)) (straightBoundary P y₀ (γ 0)) p ≠
          configurationPoint P.incl (straightBulk P x₀ (γ 0)) (straightBoundary P y₀ (γ 0)) p' ∨
        (straightCentre P x₀ y₀ p = straightCentre P x₀ y₀ p' ∧ ∀ᶠ t in 𝓝[>] 0,
          configurationPosition p (γ t) ≠ configurationPosition p' (γ t))) :
    ∀ᶠ t in 𝓝[>] 0, γ t ∈ straightInterior P x₀ y₀ := by
  have hl : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)) := hγ.tendsto.mono_left nhdsWithin_le_nhds
  have hbulk : ∀ i, ∀ᶠ t in 𝓝[>] 0, (γ t).1 i ∈ (extChartAt (𝓡∂ (n + 1)) (x₀ i)).target :=
    fun i => by
    refine (tendsto_nhdsWithin_iff.2 ⟨
      ((continuous_apply i).comp continuous_fst).continuousAt.tendsto.comp hl,
      (hheight i).mono fun t ht => ?_⟩).eventually
        (extChartAt_target_mem_nhdsWithin_of_mem (h0.1 i))
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact ht.le
  have hbdry : ∀ b, Tendsto (fun t => (γ t).2 b) (𝓝[>] 0) (𝓝 ((γ 0).2 b)) := fun b =>
    ((continuous_apply b).comp continuous_snd).continuousAt.tendsto.comp hl
  have hreg : ∀ᶠ t in 𝓝[>] 0, γ t ∈ straightRegion P x₀ y₀ := by
    filter_upwards [eventually_all.2 hbulk, eventually_all.2 fun b =>
      (hbdry b).eventually ((isOpen_boundaryCoordRange P (y₀ b)).eventually_mem (h0.2 b))]
      with t h1 h2 using ⟨h1, h2⟩
  have hsource : ∀ b, ∀ᶠ t in 𝓝[>] 0,
      straightBoundary P y₀ (γ t) b ∈ (extChartAt (𝓡 n) (y₀ b)).source := fun b =>
    ((contMDiffAt_boundaryParam (h0.2 b)).continuousAt.tendsto.comp (hbdry b)).eventually
      ((isOpen_extChartAt_source (y₀ b)).eventually_mem (hsrc b))
  set pt : ℝ → Fin k ⊕ Fin m → P.M := fun t =>
    configurationPoint P.incl (straightBulk P x₀ (γ t)) (straightBoundary P y₀ (γ t))
  have hpt : ∀ p, Tendsto (fun t => pt t p) (𝓝[>] 0) (𝓝 (pt 0 p)) := fun p => by
    simp only [pt]
    rw [straightPoint_eq h0]
    refine Tendsto.congr' (hreg.mono fun t ht => (straightPoint_eq ht p).symm) ?_
    exact ((continuousOn_extChartAt_symm (straightCentre P x₀ y₀ p)).continuousWithinAt
      (configurationPosition_mem_target h0 p)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(configurationPosition p).continuous.continuousAt.tendsto.comp hl,
          hreg.mono fun t ht => configurationPosition_mem_target ht p⟩)
  have hinj : ∀ᶠ t in 𝓝[>] 0, Function.Injective (pt t) := by
    have h : ∀ q : (Fin k ⊕ Fin m) × (Fin k ⊕ Fin m), ∀ᶠ t in 𝓝[>] 0,
        q.1 ≠ q.2 → pt t q.1 ≠ pt t q.2 := fun q => by
      by_cases hq : q.1 = q.2
      · exact Eventually.of_forall fun t h => absurd hq h
      · rcases hne _ _ hq with h | ⟨hc, h⟩
        · exact (((hpt q.1).prodMk_nhds (hpt q.2)).eventually
            ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem h)).mono fun t h _ => h
        · filter_upwards [hreg, h] with t ht h _ he
          simp only [pt] at he
          rw [straightPoint_eq ht, straightPoint_eq ht, hc] at he
          exact h ((extChartAt (𝓡∂ (n + 1)) _).symm.injOn
            (hc ▸ configurationPosition_mem_target ht q.1 :)
            (configurationPosition_mem_target ht q.2) he)
    filter_upwards [eventually_all.2 h] with t ht p p' he
    by_contra hq
    exact ht (p, p') hq he
  filter_upwards [hreg, eventually_all.2 hsource, hinj, eventually_all.2 hheight]
    with t h1 h2 h3 h4
  exact ⟨⟨h1, h2, fun i i' h => Sum.inl_injective (h3 h),
    fun b b' h => Sum.inr_injective (h3 (congrArg P.incl h))⟩, h4⟩

/-- Products of continuously extended factors give the limit of the products. -/
theorem exists_wedgeValue_limit {Z : Type*} [TopologicalSpace Z]
    {Bl : ℝ × X → ConfigurationVector n k m} {R : Set (ℝ × X)} {G : GaugeData n P.M P.N}
    {S : List (PointFactor n k m P.M P.N)} {N : ℕ} {frame : Fin N → ℝ × X} {ι : Z → X}
    (hι : Continuous ι)
    (hext : ∀ j ∈ S, ∃ Φ : ℝ × X → (ℝ × X) [⋀^Fin j.degree]→L[ℝ] ℝ, ContinuousOn Φ R ∧
      ∀ x ∈ R, 0 < x.1 → Φ x = (straightValue P x₀ y₀ G (Bl x) j).compContinuousLinearMap
        (fderiv ℝ Bl x))
    (hev : ∀ z, ((0 : ℝ), ι z) ∈ R → ∀ᶠ t in 𝓝[>] (0 : ℝ), (t, ι z) ∈ R) :
    ∃ g : Z → ℝ, ContinuousOn g {z | ((0 : ℝ), ι z) ∈ R} ∧ ∀ z, ((0 : ℝ), ι z) ∈ R →
      Tendsto (fun t => wedgeValue (S.map fun j => (⟨j.degree,
          straightValue P x₀ y₀ G (Bl (t, ι z)) j⟩ : HomForm (ConfigurationVector n k m)))
        (fderiv ℝ Bl (t, ι z) ∘ frame)) (𝓝[>] 0) (𝓝 (g z)) := by
  classical
  choose! Φ hΦ hΦeq using hext
  set g : ℝ × X → ℝ := fun x =>
    wedgeValue (S.map fun j => (⟨j.degree, Φ j x⟩ : HomForm (ℝ × X))) frame
  have hg : ContinuousOn g R := by
    have h := contDiffOn_wedgeForm (m := 0) (N := N) (s := R) (fun j : PointFactor n k m P.M P.N =>
      j.degree) (fun j => Φ j) S fun j hj => contDiffOn_zero.2 (hΦ j hj)
    exact ((continuous_eval_const frame).comp_continuousOn h.continuousOn).congr fun x _ =>
      (wedgeForm_apply _ frame).symm
  refine ⟨fun z => g (0, ι z), hg.comp (continuous_const.prodMk hι).continuousOn fun z hz => hz,
    fun z hz => ?_⟩
  have ht : Tendsto (fun t => g (t, ι z)) (𝓝[>] 0) (𝓝 (g (0, ι z))) :=
    (hg _ hz).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) _ rfl).mono_left
        nhdsWithin_le_nhds, hev z hz⟩)
  refine ht.congr' ?_
  filter_upwards [hev z hz, self_mem_nhdsWithin] with t htR (htp : 0 < t)
  simp only [g]
  rw [← wedgeValue_map_comp, List.map_map]
  refine congrArg (fun l => wedgeValue l frame) (List.map_congr_left fun j hj => ?_)
  show (⟨j.degree, Φ j (t, ι z)⟩ : HomForm (ℝ × X)) = ⟨j.degree, _⟩
  rw [hΦeq j hj _ htR htp]

section Boundary

variable {k' kOut m' mOut : ℕ} (σ : Fin (k' + 1) ⊕ Fin kOut ≃ Fin k)
  (π : Fin m' ⊕ Fin mOut ≃ Fin m)

/-- The blown-up coordinates at a boundary cluster are smooth. -/
theorem contDiff_boundaryBlowup {r : WithTop ℕ∞} :
    ContDiff ℝ r (boundaryBlowup (n := n) σ π) := by
  have hb : ContDiff ℝ r fun x : ℝ × (ConfigurationVector n kOut (mOut + 1) ×
      ConfigurationVector n k' m') =>
      ((x.2.1, boundarySlice x.2.2) : BoundaryModel n k' kOut m' mOut) :=
    (contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd))
  have hfoot := (boundaryModelFoot (n := n) (k' := k') (kOut := kOut) (m' := m')
    (mOut := mOut)).contDiff.comp hb
  have h1 : ∀ v, ContDiff ℝ r fun x => (boundaryBlowup (n := n) σ π x).1 v := fun v => by
    obtain ⟨i | i, rfl⟩ := σ.surjective v
    · simp only [boundaryBlowup, boundaryModelMap_fst_inl]
      exact ((horizontalLift n).contDiff.comp hfoot).add
        (contDiff_fst.smul ((boundaryModelBulk i).contDiff.comp hb))
    · simp only [boundaryBlowup, boundaryModelMap_fst_inr]
      exact (contDiff_apply ℝ (EuclideanSpace ℝ (Fin (n + 1))) i).comp
        (contDiff_fst.comp (contDiff_fst.comp contDiff_snd))
  have h2 : ∀ b, ContDiff ℝ r fun x => (boundaryBlowup (n := n) σ π x).2 b := fun b => by
    obtain ⟨i | i, rfl⟩ := π.surjective b
    · simp only [boundaryBlowup, boundaryModelMap_snd_inl]
      exact hfoot.add (contDiff_fst.smul ((boundaryModelSide i).contDiff.comp hb))
    · simp only [boundaryBlowup, boundaryModelMap_snd_inr]
      exact (contDiff_apply ℝ (EuclideanSpace ℝ (Fin n)) i.succ).comp
        (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))
  exact (contDiff_pi.2 h1).prodMk (contDiff_pi.2 h2)

/-- The index of a point of the cluster. -/
abbrev boundaryClusterIndex : FacePoint k' m' → Fin k ⊕ Fin m :=
  Sum.map (σ ∘ Sum.inl) (π ∘ Sum.inl)

/-- The index of a point outside the cluster. -/
abbrev boundaryOuterIndex : Fin kOut ⊕ Fin mOut → Fin k ⊕ Fin m :=
  Sum.map (σ ∘ Sum.inr) (π ∘ Sum.inr)

theorem exists_boundaryIndex (p : Fin k ⊕ Fin m) :
    (∃ a, boundaryClusterIndex σ π a = p) ∨ ∃ e, boundaryOuterIndex σ π e = p := by
  rcases p with v | b
  · obtain ⟨i | i, rfl⟩ := σ.surjective v
    · exact Or.inl ⟨Sum.inl i, rfl⟩
    · exact Or.inr ⟨Sum.inl i, rfl⟩
  · obtain ⟨i | i, rfl⟩ := π.surjective b
    · exact Or.inl ⟨Sum.inr i, rfl⟩
    · exact Or.inr ⟨Sum.inr i, rfl⟩

/-- The position of a point of the cluster is that of the collapse. -/
theorem configurationPosition_boundaryBlowup (a : FacePoint k' m')
    (x : ℝ × (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m')) :
    configurationPosition (boundaryClusterIndex σ π a) (boundaryBlowup σ π x) =
      masterPoint a (x.1, (x.2.1.2 0, x.2.2)) := by
  rcases a with i | b
  · simp [configurationPosition_inl, boundaryBlowup, boundaryModelMap_fst_inl,
      boundaryModelBulk_boundarySlice, masterPoint, pointPosition]
  · simp [configurationPosition_inr, boundaryBlowup, boundaryModelMap_snd_inl, boundarySlice,
      masterPoint, pointPosition]

/-- The position of a point outside the cluster is that in the outer configuration. -/
theorem configurationPosition_boundaryBlowup_outer (e : Fin kOut ⊕ Fin mOut)
    (x : ℝ × (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m')) :
    configurationPosition (boundaryOuterIndex σ π e) (boundaryBlowup σ π x) =
      configurationPosition (Sum.map id Fin.succ e) x.2.1 := by
  rcases e with i | b
  · simp [configurationPosition_inl, boundaryBlowup, boundaryModelMap_fst_inr]
  · simp [configurationPosition_inr, boundaryBlowup, boundaryModelMap_snd_inr]

/-- A point of relative positions in the domain is in the closed half space. -/
theorem pointPosition_nonneg {u : ConfigurationVector n k' m'} (hu : u ∈ relativeDomain m')
    (a : FacePoint k' m') : 0 ≤ pointPosition a u 0 := by
  rcases a with v | b
  · obtain rfl | ⟨v, rfl⟩ := v.eq_zero_or_eq_succ
    · simp [pointPosition, boundaryRelative]
    · simpa [pointPosition, boundaryRelative] using (hu.1 v).le
  · simp [pointPosition]

/-- Relative positions in the domain are different. -/
theorem pointPosition_injective {u : ConfigurationVector n k' m'} (hu : u ∈ relativeDomain m') :
    Function.Injective fun a : FacePoint k' m' => pointPosition a u := by
  have hv : ∀ v, 0 < boundaryRelative u v 0 := fun v => by
    obtain rfl | ⟨v, rfl⟩ := v.eq_zero_or_eq_succ
    · simp [boundaryRelative]
    · simpa [boundaryRelative] using hu.1 v
  intro a b h
  rcases a with v | c <;> rcases b with v' | c'
  · exact congrArg Sum.inl (hu.2.1 h)
  · exact ((hv v).ne' (by rw [show boundaryRelative u v = _ from h]; simp [pointPosition])).elim
  · exact ((hv v').ne' (by rw [← show _ = boundaryRelative u v' from h]; simp [pointPosition])).elim
  · refine congrArg Sum.inr (hu.2.2 ?_)
    simpa [pointPosition] using congrArg horizontalPart h

variable {σ π} {p₀ : P.N}

/-- In the locus the cluster is centred at the point of collapse. -/
theorem straightCentre_boundaryClusterIndex (hbase : (x₀, y₀) ∈ boundaryLocus P σ π)
    (hp₀ : P.incl p₀ = x₀ (σ (Sum.inl 0))) (a : FacePoint k' m') :
    straightCentre P x₀ y₀ (boundaryClusterIndex σ π a) = P.incl p₀ := by
  rcases a with i | b
  · exact (hbase.2.1 i).trans hp₀.symm
  · exact (hbase.2.2 b).trans hp₀.symm

/-- **Other pairs stay apart.** On the blown-up region two points which are not both in the
cluster are different. -/
theorem configurationPoint_boundaryBlowup_ne (hbase : (x₀, y₀) ∈ boundaryLocus P σ π)
    (hp₀ : P.incl p₀ = x₀ (σ (Sum.inl 0)))
    {x : ℝ × (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m')}
    (hx : x ∈ boundaryBlowupRegion σ π P x₀ y₀ p₀) {p p' : Fin k ⊕ Fin m} (hne : p ≠ p')
    (hout : ∀ a b, ¬(boundaryClusterIndex σ π a = p ∧ boundaryClusterIndex σ π b = p')) :
    configurationPoint P.incl (straightBulk P x₀ (boundaryBlowup σ π x))
        (straightBoundary P y₀ (boundaryBlowup σ π x)) p ≠
      configurationPoint P.incl (straightBulk P x₀ (boundaryBlowup σ π x))
        (straightBoundary P y₀ (boundaryBlowup σ π x)) p' := by
  rcases hx.1.eq_or_lt with ht | ht
  swap
  · exact (injective_configurationPoint (hx.2.2.2.2 ht)).ne hne
  have hinj := injective_configurationPoint hx.2.2.1
  have hR := hx.2.2.1.1.1
  set pt := configurationPoint P.incl (straightBulk P x₀ (boundaryBlowup σ π x))
    (straightBoundary P y₀ (boundaryBlowup σ π x))
  set pt' := configurationPoint P.incl
    (straightBulk P (outerBulk P x₀ σ) x.2.1)
    (straightBoundary P (outerBoundary π P y₀ p₀) x.2.1)
  have hin : ∀ a, pt (boundaryClusterIndex σ π a) = pt' (Sum.inr 0) := fun a => by
    simp only [pt, pt']
    rw [straightPoint_eq hx.2.2.2.1, straightPoint_eq hR,
      straightCentre_boundaryClusterIndex hbase hp₀, configurationPosition_boundaryBlowup,
      masterPoint, ← ht, zero_smul, add_zero]
    rfl
  have hsucc : ∀ e, pt (boundaryOuterIndex σ π e) = pt' (Sum.map id Fin.succ e) := fun e => by
    simp only [pt, pt']
    rw [straightPoint_eq hx.2.2.2.1, straightPoint_eq hR,
      configurationPosition_boundaryBlowup_outer]
    rcases e with i | b <;> rfl
  rcases exists_boundaryIndex σ π p with ⟨a, rfl⟩ | ⟨e, rfl⟩ <;>
    rcases exists_boundaryIndex σ π p' with ⟨b, rfl⟩ | ⟨e', rfl⟩
  · exact absurd ⟨rfl, rfl⟩ (hout a b)
  · rw [hin, hsucc]
    exact hinj.ne (by rcases e' with i | b <;> simp [(Fin.succ_ne_zero _).symm])
  · rw [hin, hsucc]
    exact hinj.ne (by rcases e with i | c <;> simp [Fin.succ_ne_zero])
  · rw [hsucc, hsucc]
    refine hinj.ne fun h => hne (congrArg _ ?_)
    exact Sum.map_injective.2 ⟨Function.injective_id, Fin.succ_injective _⟩ h

/-- **A regular factor extends to scale zero at a boundary cluster.** -/
theorem exists_boundaryExtension {G : GaugeData n P.M P.N}
    (heta : IsSmoothOnTwoPoints P G.eta) (hbase : (x₀, y₀) ∈ boundaryLocus P σ π)
    (hp₀ : P.incl p₀ = x₀ (σ (Sum.inl 0))) {j : PointFactor n k m P.M P.N} (hj : j.IsRegular) :
    ∃ Φ : ℝ × (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m') →
        (ℝ × (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m'))
          [⋀^Fin j.degree]→L[ℝ] ℝ,
      ContinuousOn Φ (boundaryBlowupRegion σ π P x₀ y₀ p₀) ∧
        ∀ x ∈ boundaryBlowupRegion σ π P x₀ y₀ p₀, 0 < x.1 →
          Φ x = (straightValue P x₀ y₀ G (boundaryBlowup σ π x) j).compContinuousLinearMap
            (fderiv ℝ (boundaryBlowup σ π) x) := by
  set R := boundaryBlowupRegion σ π P x₀ y₀ p₀
  have hBl : ContDiff ℝ 1 (boundaryBlowup (n := n) σ π) := contDiff_boundaryBlowup σ π
  have hmaps : MapsTo (boundaryBlowup σ π) R (straightRegion P x₀ y₀) := fun x hx => hx.2.2.2.1
  by_cases hcl : ∃ a b, j.pointPair = some (boundaryClusterIndex σ π a,
      boundaryClusterIndex σ π b)
  · obtain ⟨a, b, hpp⟩ := hcl
    have hab : a ≠ b := fun h => PointFactor.ne_of_pointPair hj hpp (congrArg _ h)
    set Ξ : ℝ × (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m') →
        ℝ × FaceSpace n k' m' := fun x => (x.1, (x.2.1.2 0, x.2.2))
    have hΞ : ContDiff ℝ 1 Ξ := contDiff_fst.prodMk (((contDiff_apply ℝ
      (EuclideanSpace ℝ (Fin n)) (0 : Fin (mOut + 1))).comp
        (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))).prodMk
          (contDiff_snd.comp contDiff_snd))
    have hmap : ∀ x, nearbyPairMap (masterPair a b (Ξ x)) =
        (configurationPosition (boundaryClusterIndex σ π a) (boundaryBlowup σ π x),
          configurationPosition (boundaryClusterIndex σ π b) (boundaryBlowup σ π x)) := fun x => by
      rw [nearbyPairMap_masterPair, configurationPosition_boundaryBlowup,
        configurationPosition_boundaryBlowup]
    refine exists_edgeExtension (C := masterPair a b ∘ Ξ) heta hBl hj hpp
      (straightCentre_boundaryClusterIndex hbase hp₀ a)
      (straightCentre_boundaryClusterIndex hbase hp₀ b)
      (fun x _ => ((contDiff_masterPair a b).comp hΞ).contDiffAt) (fun x hx => ?_)
      (fun x _ => Eventually.of_forall hmap) fun x _ ht => ⟨ht, one_pos⟩
    have hm : ∀ c, configurationPosition (boundaryClusterIndex σ π c) (boundaryBlowup σ π x) ∈
        (extChartAt (𝓡∂ (n + 1)) (P.incl p₀)).target := fun c => by
      rw [← straightCentre_boundaryClusterIndex hbase hp₀ c]
      exact configurationPosition_mem_target hx.2.2.2.1 _
    refine ⟨hx.1, zero_le_one, sub_ne_zero.2 ((pointPosition_injective hx.2.1).ne hab.symm),
      ?_, ?_, Or.inr one_pos, ?_, ?_⟩
    · simpa [masterPair, Ξ] using pointPosition_nonneg hx.2.1 a
    · simpa [masterPair, Ξ] using pointPosition_nonneg hx.2.1 b
    · rw [Function.comp_apply, hmap]; exact hm a
    · rw [Function.comp_apply, hmap]; exact hm b
  · push Not at hcl
    refine ⟨_, continuousOn_straightValue_comp heta hBl hmaps hj fun p p' h x hx =>
      configurationPoint_boundaryBlowup_ne hbase hp₀ hx ?_ ?_, fun x _ _ => rfl⟩
    · exact PointFactor.ne_of_pointPair hj h
    · rintro a b ⟨rfl, rfl⟩
      exact hcl a b h

/-- A curve in blown-up coordinates with positive scales reaches the region where it tends to a
point of the region at scale zero. -/
theorem eventually_mem_boundaryBlowupRegion_of_tendsto (hbase : (x₀, y₀) ∈ boundaryLocus P σ π)
    (hp₀ : P.incl p₀ = x₀ (σ (Sum.inl 0)))
    {z : ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m'}
    (hz : ((0 : ℝ), z) ∈ boundaryBlowupRegion σ π P x₀ y₀ p₀)
    {x : ℝ → ℝ × (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m')}
    (hx : Tendsto x (𝓝[>] 0) (𝓝 (0, z))) (hscale : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (x t).1)
    (hdom : ∀ᶠ t in 𝓝[>] (0 : ℝ), (x t).2.2 ∈ relativeDomain m')
    (hout : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (x t).2.1 ∈ straightInterior P (outerBulk P x₀ σ) (outerBoundary π P y₀ p₀)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), x t ∈ boundaryBlowupRegion σ π P x₀ y₀ p₀ := by
  let γ : ℝ → ConfigurationVector n k m := fun t =>
    if 0 < t then boundaryBlowup σ π (x t) else boundaryBlowup σ π (0, z)
  have hγ0 : γ 0 = boundaryBlowup σ π (0, z) := if_neg (lt_irrefl _)
  have hγ : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t = boundaryBlowup σ π (x t) :=
    eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => if_pos ht
  have hlim : ContinuousAt γ 0 := by
    refine continuousAt_iff_continuous_left'_right'.2
      ⟨tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t (ht : t < 0) =>
        hγ0.trans (if_neg ht.le.not_gt).symm), ?_⟩
    rw [ContinuousWithinAt, hγ0]
    exact ((((contDiff_boundaryBlowup (r := 1) σ π).continuous.tendsto _).comp hx)).congr'
      (hγ.mono fun t ht => ht.symm)
  have hsrc := hz.2.2.1.1.2.1
  have hy : ∀ b, y₀ (π (Sum.inl b)) = p₀ := fun b =>
    P.isBoundary.2.1.injective ((hbase.2.2 b).trans hp₀.symm)
  have hb : ∀ b, straightBoundary P y₀ (γ 0) b ∈ (extChartAt (𝓡 n) (y₀ b)).source := fun b => by
    rw [hγ0]
    obtain ⟨c | c, rfl⟩ := π.surjective b
    · simpa [straightBoundary, boundaryBlowup, boundaryModelMap_snd_inl, hy c] using hsrc 0
    · simpa [straightBoundary, boundaryBlowup, boundaryModelMap_snd_inr] using hsrc c.succ
  have hh : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (γ t).1 i 0 := fun i => by
    filter_upwards [hγ, hscale, hdom, hout] with t h ht hd ho
    rw [h]
    obtain ⟨v | v, rfl⟩ := σ.surjective i
    · have hv : 0 < boundaryRelative (x t).2.2 v 0 := by
        obtain rfl | ⟨v, rfl⟩ := v.eq_zero_or_eq_succ
        · simp [boundaryRelative]
        · simpa [boundaryRelative] using hd.1 v
      simpa [boundaryBlowup, boundaryModelMap_fst_inl, boundaryModelBulk_boundarySlice]
        using mul_pos ht hv
    · simpa [boundaryBlowup, boundaryModelMap_fst_inr] using ho.2 v
  refine ((eventually_mem_straightInterior hlim (hγ0.symm ▸ hz.2.2.2.1) hb hh
      fun p p' hne => ?_).and
    (hγ.and (hscale.and (hdom.and hout)))).mono fun t ⟨ht, h, hs, hd, ho⟩ =>
      ⟨hs.le, hd, ho, (h ▸ ht).1.1, fun _ => h ▸ ht⟩
  by_cases h : ∃ a b, boundaryClusterIndex σ π a = p ∧ boundaryClusterIndex σ π b = p'
  · obtain ⟨a, b, rfl, rfl⟩ := h
    refine Or.inr ⟨by rw [straightCentre_boundaryClusterIndex hbase hp₀,
      straightCentre_boundaryClusterIndex hbase hp₀], ?_⟩
    filter_upwards [hγ, hscale, hdom] with t h' ht hd he
    rw [h', configurationPosition_boundaryBlowup, configurationPosition_boundaryBlowup] at he
    exact hne (congrArg _ (pointPosition_injective hd
      (smul_right_injective _ ht.ne' (add_left_cancel he))))
  · push Not at h
    rw [hγ0]
    exact Or.inl (configurationPoint_boundaryBlowup_ne hbase hp₀ hz hne
      fun a b hab => h a b hab.1 hab.2)

/-- The blown-up region reaches scale zero. -/
theorem eventually_mem_boundaryBlowupRegion (hbase : (x₀, y₀) ∈ boundaryLocus P σ π)
    (hp₀ : P.incl p₀ = x₀ (σ (Sum.inl 0)))
    {z : ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m'}
    (hz : ((0 : ℝ), z) ∈ boundaryBlowupRegion σ π P x₀ y₀ p₀) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (t, z) ∈ boundaryBlowupRegion σ π P x₀ y₀ p₀ :=
  eventually_mem_boundaryBlowupRegion_of_tendsto hbase hp₀ hz
    ((tendsto_id.mono_right nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
    self_mem_nhdsWithin (Eventually.of_forall fun _ => hz.2.1)
    (Eventually.of_forall fun _ => hz.2.2.1)

/-- **The density of a boundary face is a continuous limit.** -/
theorem exists_boundaryDensity_limit {G : GaugeData n P.M P.N}
    (heta : IsSmoothOnTwoPoints P G.eta) (hbase : (x₀, y₀) ∈ boundaryLocus P σ π)
    (hp₀ : P.incl p₀ = x₀ (σ (Sum.inl 0))) {S : List (PointFactor n k m P.M P.N)}
    (hS : ∀ j ∈ S, j.IsRegular) :
    ContinuousOn (boundaryDensity σ π P x₀ y₀ G S)
        {z | ((0 : ℝ), z) ∈ boundaryBlowupRegion σ π P x₀ y₀ p₀} ∧
      ∀ z, ((0 : ℝ), z) ∈ boundaryBlowupRegion σ π P x₀ y₀ p₀ →
        Tendsto (fun t => wedgeValue (S.map fun j => (⟨j.degree,
            straightValue P x₀ y₀ G (boundaryBlowup σ π (t, z)) j⟩ :
              HomForm (ConfigurationVector n k m)))
          (fderiv ℝ (boundaryBlowup σ π) (t, z) ∘ boundaryDensityFrame)) (𝓝[>] 0)
          (𝓝 (boundaryDensity σ π P x₀ y₀ G S z)) := by
  obtain ⟨g, hg, hlim⟩ := exists_wedgeValue_limit
    (frame := boundaryDensityFrame (n := n) (k' := k') (kOut := kOut) (m' := m') (mOut := mOut))
    (ι := id) continuous_id
    (fun j hj => exists_boundaryExtension (G := G) heta hbase hp₀ (hS j hj))
    fun z hz => eventually_mem_boundaryBlowupRegion hbase hp₀ hz
  have he : ∀ z, ((0 : ℝ), z) ∈ boundaryBlowupRegion σ π P x₀ y₀ p₀ →
      boundaryDensity σ π P x₀ y₀ G S z = g z := fun z hz => (hlim z hz).limUnder_eq
  exact ⟨hg.congr he, fun z hz => (he z hz).symm ▸ hlim z hz⟩

end Boundary

section Interior

variable {j kOut : ℕ} (σ : Fin (j + 2) ⊕ Fin kOut ≃ Fin k)

/-- The blown-up coordinates at an interior cluster are smooth. -/
theorem contDiff_interiorBlowup {r : WithTop ℕ∞} :
    ContDiff ℝ r (interiorBlowup (n := n) (m := m) σ) := by
  have hfoot : ContDiff ℝ r fun x : ℝ × InteriorModel n j kOut m => x.2.1.1 0 :=
    (contDiff_apply ℝ (EuclideanSpace ℝ (Fin (n + 1))) (0 : Fin (kOut + 1))).comp
      (contDiff_fst.comp (contDiff_fst.comp contDiff_snd))
  have h1 : ∀ v, ContDiff ℝ r fun x => (interiorBlowup (n := n) (m := m) σ x).1 v := fun v => by
    obtain ⟨i | i, rfl⟩ := σ.surjective v
    · simp only [interiorBlowup, interiorModelMap_fst_inl]
      exact hfoot.add (contDiff_fst.smul ((interiorModelBulk i).contDiff.comp contDiff_snd))
    · simp only [interiorBlowup, interiorModelMap_fst_inr]
      exact (contDiff_apply ℝ (EuclideanSpace ℝ (Fin (n + 1))) i.succ).comp
        (contDiff_fst.comp (contDiff_fst.comp contDiff_snd))
  exact (contDiff_pi.2 h1).prodMk (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))

/-- The index of a point outside the cluster. -/
abbrev interiorOuterIndex : Fin kOut ⊕ Fin m → Fin k ⊕ Fin m :=
  Sum.map (σ ∘ Sum.inr) id

theorem exists_interiorIndex (p : Fin k ⊕ Fin m) :
    (∃ i, Sum.inl (σ (Sum.inl i)) = p) ∨ ∃ e, interiorOuterIndex σ e = p := by
  rcases p with v | b
  · obtain ⟨i | i, rfl⟩ := σ.surjective v
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨Sum.inl i, rfl⟩
  · exact Or.inr ⟨Sum.inr b, rfl⟩

/-- The position of a point outside the cluster is that in the outer configuration. -/
theorem configurationPosition_interiorBlowup_outer (e : Fin kOut ⊕ Fin m)
    (x : ℝ × InteriorModel n j kOut m) :
    configurationPosition (interiorOuterIndex σ e) (interiorBlowup σ x) =
      configurationPosition (Sum.map Fin.succ id e) x.2.1 := by
  rcases e with i | b
  · simp [configurationPosition_inl, interiorBlowup, interiorModelMap_fst_inr]
  · simp [configurationPosition_inr, interiorBlowup, interiorModelMap_snd]

theorem interiorModelBulk_apply (i : Fin (j + 2)) (z : InteriorModel n j kOut m) :
    interiorModelBulk i z = (Fin.cons 0 z.2 : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1))) i := by
  obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ <;> simp [interiorModelBulk]

variable {σ} {z₀ : P.M}

/-- **Other pairs stay apart.** On the blown-up region two points which are not both in the
cluster are different. -/
theorem configurationPoint_interiorBlowup_ne (hbase : (x₀, y₀) ∈ interiorLocus P σ)
    (hz₀ : z₀ = x₀ (σ (Sum.inl 0))) {x : ℝ × InteriorModel n j kOut m}
    (hx : x ∈ interiorBlowupRegion σ P x₀ y₀ z₀) {p p' : Fin k ⊕ Fin m} (hne : p ≠ p')
    (hout : ∀ a b : Fin (j + 2),
      ¬(Sum.inl (σ (Sum.inl a)) = p ∧ Sum.inl (σ (Sum.inl b)) = p')) :
    configurationPoint P.incl (straightBulk P x₀ (interiorBlowup σ x))
        (straightBoundary P y₀ (interiorBlowup σ x)) p ≠
      configurationPoint P.incl (straightBulk P x₀ (interiorBlowup σ x))
        (straightBoundary P y₀ (interiorBlowup σ x)) p' := by
  rcases hx.1.eq_or_lt with ht | ht
  swap
  · exact (injective_configurationPoint (hx.2.2.2.2 ht)).ne hne
  have hinj := injective_configurationPoint hx.2.2.1
  have hR := hx.2.2.1.1.1
  set pt := configurationPoint P.incl (straightBulk P x₀ (interiorBlowup σ x))
    (straightBoundary P y₀ (interiorBlowup σ x))
  set pt' := configurationPoint P.incl
    (straightBulk P (Fin.cons z₀ (outerBulk P x₀ σ)) x.2.1)
    (straightBoundary P y₀ x.2.1)
  have hin : ∀ a : Fin (j + 2), pt (Sum.inl (σ (Sum.inl a))) = pt' (Sum.inl 0) := fun a => by
    simp only [pt, pt']
    rw [straightPoint_eq hx.2.2.2.1, straightPoint_eq hR,
      show straightCentre P x₀ y₀ (Sum.inl (σ (Sum.inl a))) = z₀ from (hbase a).trans hz₀.symm,
      configurationPosition_inl, interiorBlowup, interiorModelMap_fst_inl, ← ht, zero_smul,
      add_zero]
    rfl
  have hsucc : ∀ e, pt (interiorOuterIndex σ e) = pt' (Sum.map Fin.succ id e) := fun e => by
    simp only [pt, pt']
    rw [straightPoint_eq hx.2.2.2.1, straightPoint_eq hR,
      configurationPosition_interiorBlowup_outer]
    rcases e with i | b <;> rfl
  rcases exists_interiorIndex σ p with ⟨a, rfl⟩ | ⟨e, rfl⟩ <;>
    rcases exists_interiorIndex σ p' with ⟨b, rfl⟩ | ⟨e', rfl⟩
  · exact absurd ⟨rfl, rfl⟩ (hout a b)
  · rw [hin, hsucc]
    exact hinj.ne (by rcases e' with i | b <;> simp [(Fin.succ_ne_zero _).symm])
  · rw [hin, hsucc]
    exact hinj.ne (by rcases e with i | c <;> simp [Fin.succ_ne_zero])
  · rw [hsucc, hsucc]
    refine hinj.ne fun h => hne (congrArg _ ?_)
    exact Sum.map_injective.2 ⟨Fin.succ_injective _, Function.injective_id⟩ h

/-- **A regular factor extends to scale zero at a cluster in the interior.** -/
theorem exists_interiorExtension {G : GaugeData n P.M P.N}
    (heta : IsSmoothOnTwoPoints P G.eta) (hbase : (x₀, y₀) ∈ interiorLocus P σ)
    (hz₀ : z₀ = x₀ (σ (Sum.inl 0))) {f : PointFactor n k m P.M P.N} (hf : f.IsRegular) :
    ∃ Φ : ℝ × InteriorModel n j kOut m →
        (ℝ × InteriorModel n j kOut m) [⋀^Fin f.degree]→L[ℝ] ℝ,
      ContinuousOn Φ (interiorBlowupRegion σ P x₀ y₀ z₀) ∧
        ∀ x ∈ interiorBlowupRegion σ P x₀ y₀ z₀, 0 < x.1 →
          Φ x = (straightValue P x₀ y₀ G (interiorBlowup σ x) f).compContinuousLinearMap
            (fderiv ℝ (interiorBlowup σ) x) := by
  set R := interiorBlowupRegion σ P x₀ y₀ z₀
  have hBl : ContDiff ℝ 1 (interiorBlowup (n := n) (m := m) σ) := contDiff_interiorBlowup σ
  have hmaps : MapsTo (interiorBlowup σ) R (straightRegion P x₀ y₀) := fun x hx => hx.2.2.2.1
  by_cases hcl : ∃ a b : Fin (j + 2),
      f.pointPair = some (Sum.inl (σ (Sum.inl a)), Sum.inl (σ (Sum.inl b)))
  · obtain ⟨a, b, hpp⟩ := hcl
    have hab : a ≠ b := fun h => PointFactor.ne_of_pointPair hf hpp (by rw [h])
    -- the first point, and the lift at its height
    set A : ℝ × InteriorModel n j kOut m → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun x => (interiorBlowup σ x).1 (σ (Sum.inl a))
    have hA : ContDiff ℝ 1 A := (contDiff_apply ℝ (EuclideanSpace ℝ (Fin (n + 1))) _).comp
      (contDiff_fst.comp hBl)
    have hA0 : ContDiff ℝ 1 fun x => A x 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.comp hA
    have hpos : ∀ x ∈ R, 0 < A x 0 := fun x hx => by
      rcases hx.1.eq_or_lt with ht | ht
      · simp only [A, interiorBlowup, interiorModelMap_fst_inl, ← ht, zero_smul, add_zero]
        exact hx.2.2.1.2 0
      · exact (hx.2.2.2.2 ht).2 _
    set C : ℝ × InteriorModel n j kOut m → NearbyPair n := fun x =>
      (horizontalPart (A x), A x 0, EuclideanSpace.single 0 1, x.1 / A x 0,
        interiorModelBulk b x.2 - interiorModelBulk a x.2)
    have hmap : ∀ x, A x 0 ≠ 0 → nearbyPairMap (C x) =
        (A x, (interiorBlowup σ x).1 (σ (Sum.inl b))) := fun x hx => by
      have key : horizontalLift n (horizontalPart (A x)) + A x 0 • EuclideanSpace.single 0 1 =
          A x := by
        ext l; refine Fin.cases ?_ (fun i => ?_) l <;> simp [horizontalPart, Fin.succ_ne_zero]
      rw [nearbyPairMap_eq]
      simp only [C, smul_add, smul_smul, ← add_assoc, key, mul_div_cancel₀ _ hx]
      refine Prod.ext rfl ?_
      simp only [A, interiorBlowup, interiorModelMap_fst_inl]
      module
    refine exists_edgeExtension (C := C) (p := Sum.inl (σ (Sum.inl a)))
      (p' := Sum.inl (σ (Sum.inl b))) heta hBl hf hpp (z := z₀) ((hbase a).trans hz₀.symm)
      ((hbase b).trans hz₀.symm) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
      fun x hx ht => ⟨hpos x hx, div_pos ht (hpos x hx)⟩
    · exact ((horizontalProj n).contDiff.comp hA).contDiffAt.congr_of_eventuallyEq
        (.of_forall fun y => (horizontalProj_eq_horizontalPart _).symm) |>.prodMk
        (hA0.contDiffAt.prodMk (contDiffAt_const.prodMk
          ((contDiffAt_fst.div hA0.contDiffAt (hpos x hx).ne').prodMk
            (((interiorModelBulk b).contDiff.comp contDiff_snd).sub
              ((interiorModelBulk a).contDiff.comp contDiff_snd)).contDiffAt)))
    · have hm : ∀ c : Fin (j + 2), (interiorBlowup σ x).1 (σ (Sum.inl c)) ∈
          (extChartAt (𝓡∂ (n + 1)) z₀).target := fun c => by
        rw [← (hbase c).trans hz₀.symm]
        exact hx.2.2.2.1.1 _
      have hx0 := (hpos x hx).ne'
      refine ⟨(hpos x hx).le, div_nonneg hx.1 (hpos x hx).le, ?_, by simp [C], ?_,
        Or.inl (by simp [C]), ?_, ?_⟩
      · simp only [C, interiorModelBulk_apply]
        exact sub_ne_zero.2 (hx.2.1.ne hab.symm)
      · have h := configurationPosition_nonneg hx.2.2.2.1 (Sum.inl (σ (Sum.inl b)))
        have e := congrArg Prod.snd (hmap x hx0)
        simp only [nearbyPairMap_eq] at e
        rw [configurationPosition_inl, ← e] at h
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, horizontalLift_apply_zero,
          zero_add] at h
        exact nonneg_of_mul_nonneg_right h (hpos x hx)
      · rw [hmap x hx0]; exact hm a
      · rw [hmap x hx0]; exact hm b
    · filter_upwards [hA0.continuous.continuousAt.eventually_ne (hpos x hx).ne'] with y hy
      exact hmap y hy
  · push Not at hcl
    refine ⟨_, continuousOn_straightValue_comp heta hBl hmaps hf fun p p' h x hx =>
      configurationPoint_interiorBlowup_ne hbase hz₀ hx ?_ ?_, fun x _ _ => rfl⟩
    · exact PointFactor.ne_of_pointPair hf h
    · rintro a b ⟨rfl, rfl⟩
      exact hcl a b h

/-- **A product of regular factors extends to scale zero at a cluster in the interior.** -/
theorem exists_extendedForm {G : GaugeData n P.M P.N} (heta : IsSmoothOnTwoPoints P G.eta)
    (hbase : (x₀, y₀) ∈ interiorLocus P σ) (hz₀ : z₀ = x₀ (σ (Sum.inl 0)))
    {S : List (PointFactor n k m P.M P.N)} (hS : ∀ f ∈ S, f.IsRegular) (N : ℕ) :
    ∃ g : ℝ × InteriorModel n j kOut m → (ℝ × InteriorModel n j kOut m) [⋀^Fin N]→L[ℝ] ℝ,
      ContinuousOn g (interiorBlowupRegion σ P x₀ y₀ z₀) ∧
        ∀ z ∈ interiorBlowupRegion σ P x₀ y₀ z₀, 0 < z.1 → ∀ w,
          wedgeValue (S.map fun f =>
              (⟨f.degree, straightValue P x₀ y₀ G (interiorBlowup σ z) f⟩ : HomForm _))
            (fderiv ℝ (interiorBlowup σ) z ∘ w) = g z w := by
  choose! Φ hΦ hΦeq using fun f hf => exists_interiorExtension (G := G) heta hbase hz₀ (hS f hf)
  refine ⟨fun z => wedgeForm N (S.map fun f => ⟨f.degree, Φ f z⟩), (contDiffOn_wedgeForm (m := 0)
    (fun f : PointFactor n k m P.M P.N => f.degree) (fun f => Φ f) S fun f hf =>
      contDiffOn_zero.2 (hΦ f hf)).continuousOn, fun z hz hz1 w => ?_⟩
  rw [wedgeForm_apply, ← wedgeValue_map_comp, List.map_map]
  refine congrArg (fun L => wedgeValue L w) (List.map_congr_left fun f hf => ?_)
  rw [hΦeq f hf z hz hz1]
  rfl

/-- The blown-up region reaches scale zero. -/
theorem eventually_mem_interiorBlowupRegion (hbase : (x₀, y₀) ∈ interiorLocus P σ)
    (hz₀ : z₀ = x₀ (σ (Sum.inl 0))) {z : InteriorModel n j kOut m}
    (hz : ((0 : ℝ), z) ∈ interiorBlowupRegion σ P x₀ y₀ z₀) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (t, z) ∈ interiorBlowupRegion σ P x₀ y₀ z₀ := by
  have hlim : ContinuousAt (fun t : ℝ => interiorBlowup σ (t, z)) 0 :=
    ((contDiff_interiorBlowup (r := 1) σ).continuous.comp
      (continuous_id.prodMk continuous_const)).continuousAt
  have hb : ∀ b, straightBoundary P y₀ (interiorBlowup σ (0, z)) b ∈
      (extChartAt (𝓡 n) (y₀ b)).source := fun b => hz.2.2.1.1.2.1 b
  have hh : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (interiorBlowup σ (t, z)).1 i 0 := fun i => by
    refine (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.comp
      ((continuous_apply i).comp continuous_fst)).continuousAt.tendsto.comp
        (hlim.tendsto.mono_left nhdsWithin_le_nhds)).eventually (eventually_gt_nhds ?_)
    obtain ⟨v | v, rfl⟩ := σ.surjective i
    · simpa [interiorBlowup, interiorModelMap_fst_inl] using hz.2.2.1.2 0
    · simpa [interiorBlowup, interiorModelMap_fst_inr] using hz.2.2.1.2 v.succ
  refine ((eventually_mem_straightInterior hlim hz.2.2.2.1 hb hh fun p p' hne => ?_).and
    self_mem_nhdsWithin).mono fun t ht =>
      ⟨(show (0 : ℝ) < t from ht.2).le, hz.2.1, hz.2.2.1, ht.1.1.1, fun _ => ht.1⟩
  by_cases h : ∃ a b : Fin (j + 2), Sum.inl (σ (Sum.inl a)) = p ∧ Sum.inl (σ (Sum.inl b)) = p'
  · obtain ⟨a, b, rfl, rfl⟩ := h
    refine Or.inr ⟨(hbase a).trans (hbase b).symm, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) he
    simp only [configurationPosition_inl, interiorBlowup, interiorModelMap_fst_inl,
      interiorModelBulk_apply] at he
    exact hne (congrArg (fun c => Sum.inl (σ (Sum.inl c)))
      (hz.2.1 (smul_right_injective _ ht.ne' (add_left_cancel he))))
  · push Not at h
    exact Or.inl (configurationPoint_interiorBlowup_ne hbase hz₀ hz hne
      fun a b hab => h a b hab.1 hab.2)

/-- **The density of an interior face is a continuous limit.** -/
theorem exists_interiorDensity_limit {G : GaugeData n P.M P.N}
    (heta : IsSmoothOnTwoPoints P G.eta) (hbase : (x₀, y₀) ∈ interiorLocus P σ)
    (hz₀ : z₀ = x₀ (σ (Sum.inl 0))) {S : List (PointFactor n k m P.M P.N)}
    (hS : ∀ i ∈ S, i.IsRegular) (ε : ℝ) :
    ContinuousOn (interiorDensity σ P x₀ y₀ G S ε)
        {z | ((0 : ℝ), z.1, interiorSlice ε z.2) ∈ interiorBlowupRegion σ P x₀ y₀ z₀} ∧
      ∀ z : ConfigurationVector n (kOut + 1) m × ConfigurationVector n j 1,
        ((0 : ℝ), z.1, interiorSlice ε z.2) ∈ interiorBlowupRegion σ P x₀ y₀ z₀ →
        Tendsto (fun t => wedgeValue (S.map fun i => (⟨i.degree,
            straightValue P x₀ y₀ G (interiorBlowup σ (t, z.1, interiorSlice ε z.2)) i⟩ :
              HomForm (ConfigurationVector n k m)))
          (fderiv ℝ (interiorBlowup σ) (t, z.1, interiorSlice ε z.2) ∘ interiorDensityFrame))
          (𝓝[>] 0) (𝓝 (interiorDensity σ P x₀ y₀ G S ε z)) := by
  have hι : Continuous fun z : ConfigurationVector n (kOut + 1) m × ConfigurationVector n j 1 =>
      ((z.1, interiorSlice ε z.2) : InteriorModel n j kOut m) := by
    refine continuous_fst.prodMk (continuous_pi fun i => ?_)
    obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
    · simp only [interiorSlice, interiorRelative, Fin.tail, Fin.cons_succ, Fin.cons_zero]
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_)
      refine Fin.cases ?_ (fun l => ?_) l <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> fun_prop
    · simp only [interiorSlice, interiorRelative, Fin.tail, Fin.cons_succ]
      fun_prop
  obtain ⟨g, hg, hlim⟩ := exists_wedgeValue_limit
    (frame := interiorDensityFrame (n := n) (j := j) (kOut := kOut) (m := m)) hι
    (fun i hi => exists_interiorExtension (G := G) heta hbase hz₀ (hS i hi))
    fun z hz => eventually_mem_interiorBlowupRegion hbase hz₀ hz
  have he : ∀ z : ConfigurationVector n (kOut + 1) m × ConfigurationVector n j 1,
      ((0 : ℝ), z.1, interiorSlice ε z.2) ∈ interiorBlowupRegion σ P x₀ y₀ z₀ →
      interiorDensity σ P x₀ y₀ G S ε z = g z := fun z hz => (hlim z hz).limUnder_eq
  exact ⟨hg.congr he, fun z hz => (he z hz).symm ▸ hlim z hz⟩

end Interior

end BVBFV
