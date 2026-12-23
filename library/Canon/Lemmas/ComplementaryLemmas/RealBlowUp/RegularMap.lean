/-
Maps from manifolds to the set that replaces a submanifold by its normal sphere bundle.
-/
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.NormalSphere
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.LocalDiffeomorphImmersion
import Canon.Lemmas.Manifold.SphereBall

/-!
# Regular maps to the points of a real blow-up

The points of the real blow-up of a manifold `X` along a closed submanifold `ι : Y → X` are the
points of `X` off the submanifold and the points of its normal sphere bundle.  A map from a manifold
to this set is regular if it is given by coordinates of `X`, or by polar coordinates of `X` around
the submanifold.  Two regular maps with the same value differ by a smooth map.

## Main definitions

* `Manifold.RealBlowUp.Points`: the points of the blow-up.
* `Manifold.RealBlowUp.IsRegularAt`: regular maps.

## Main results

* `Manifold.RealBlowUp.IsRegularAt.exists_transition`: the transition map of two regular maps.
* `Manifold.RealBlowUp.exists_isRegularAt`: each point is a value of a regular map.
-/

open Set Metric Module Filter Topology ComplementaryLemmas ComplementaryLemmas.RealBlowUp
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.RealBlowUp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*}
  [TopologicalSpace G] {K : ModelWithCorners ℝ F G} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace G Y] {k : ℕ} {ι : Y → X}

/-- Near a point of the submanifold the coordinates of its points are those of the zero section. -/
theorem eventually_eq_zero_of_mem_range (hι : IsEmbedding ι) {Φ : Y × 𝔼 k → X} {y : Y}
    (h : IsNormalAt I K ι Φ y) : ∀ᶠ x in 𝓝 (y, (0 : 𝔼 k)), Φ x ∈ range ι → x.2 = 0 := by
  obtain ⟨e, hy, he⟩ := h.isLocalDiffeomorphAt
  have h0 : Φ (y, 0) = ι y := h.eventually_eq.self_of_nhds
  have h1 : Tendsto (fun z : Y => (z, (0 : 𝔼 k))) (𝓝 y) (𝓝 (y, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have h2 := (h1.eventually_mem (e.open_source.mem_nhds hy)).and h.eventually_eq
  rw [hι.nhds_eq_comap, ← h0] at h2
  obtain ⟨W, hW, hWy⟩ := mem_comap.1 h2
  filter_upwards [e.open_source.mem_nhds hy,
    h.isLocalDiffeomorphAt.contMDiffAt.continuousAt.eventually_mem hW] with x hx hxW ⟨z, hz⟩
  obtain ⟨hz₁, hz₂⟩ := hWy (show z ∈ ι ⁻¹' W from (congrArg (· ∈ W) hz).mpr hxW)
  refine (congrArg Prod.snd (e.injOn hz₁ hx ?_)).symm
  exact (he hz₁).symm.trans ((hz₂.trans hz).trans (he hx))

variable [IsManifold I ∞ X]

variable (I K ι) in
/-- The points of the blow-up: the points of `X` off the submanifold and the points of the normal
sphere bundle. -/
def Points : Type _ :=
  {x : X // x ∉ range ι} ⊕ NormalSphereBundle I K ι

namespace Points

/-- The point of `X` under a point of the blow-up. -/
def down : Points I K ι → X :=
  Sum.elim Subtype.val fun s => ι s.1

/-- A point off the submanifold is determined by its image. -/
theorem eq_of_down_notMem {b b' : Points I K ι} (hb : b.down ∉ range ι) (h : b.down = b'.down) :
    b = b' := by
  rcases b with x | s
  · rcases b' with x' | s'
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (hb ⟨s'.1, h.symm⟩).elim
  · exact (hb ⟨s.1, rfl⟩).elim

end Points

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {B₁ : Type*} [TopologicalSpace B₁] [ChartedSpace H₁ B₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {B₂ : Type*} [TopologicalSpace B₂] [ChartedSpace H₂ B₂]

variable (I₁) in
/-- The map `q` to the points of the blow-up is given near `b` by the polar coordinates `θ` of its
source and the coordinates `Φ` of `X` around the submanifold. -/
structure IsPolarMapAt (q : B₁ → Points I K ι) (Φ : Y × 𝔼 (k + 1) → X)
    (θ : B₁ → Y × EuclideanHalfSpace 1 × 𝕊 k) (b : B₁) : Prop where
  isPolarAt : IsPolarAt I I₁ K ι (fun c => (q c).down) Φ θ b
  eventually_eq_normalRay : ∀ᶠ c in 𝓝 b, halfLineCoord (θ c).2.1 = 0 →
    ∃ h : IsNormalAt I K ι Φ (θ c).1, q c = .inr (normalRay h (θ c).2.2)

variable (I₁ k) in
/-- A map to the points of the blow-up is *regular* at a point if it is given near this point by
coordinates of `X` off the submanifold or by polar coordinates around it. -/
def IsRegularAt (q : B₁ → Points I K ι) (b : B₁) : Prop :=
  (q b).down ∉ range ι ∧ IsLocalDiffeomorphAt I₁ I ∞ (fun c => (q c).down) b ∨
    ∃ (Φ : Y × 𝔼 (k + 1) → X) (θ : B₁ → Y × EuclideanHalfSpace 1 × 𝕊 k), IsPolarMapAt I₁ q Φ θ b

namespace IsPolarMapAt

variable {q : B₁ → Points I K ι} {Φ : Y × 𝔼 (k + 1) → X}
  {θ : B₁ → Y × EuclideanHalfSpace 1 × 𝕊 k} {b : B₁}

/-- The value of the map at the point. -/
theorem eq_normalRay (h : IsPolarMapAt I₁ q Φ θ b) :
    q b = .inr (normalRay h.isPolarAt.isNormalAt (θ b).2.2) :=
  (h.eventually_eq_normalRay.self_of_nhds h.isPolarAt.radius).elim fun _ h => h

theorem down_mem_range (h : IsPolarMapAt I₁ q Φ θ b) : (q b).down ∈ range ι :=
  ⟨(θ b).1, by rw [h.eq_normalRay]; rfl⟩

/-- The points near `b` of positive radius lie off the submanifold. -/
theorem eventually_notMem (hι : IsEmbedding ι) (h : IsPolarMapAt I₁ q Φ θ b) :
    ∀ᶠ c in 𝓝 b, halfLineCoord (θ c).2.1 ≠ 0 → (q c).down ∉ range ι := by
  have h1 : Tendsto (fun c => polar (θ c)) (𝓝 b) (𝓝 ((θ b).1, 0)) := by
    rw [← h.isPolarAt.polar_eq]
    exact ((contMDiff_polar K).continuous.tendsto _).comp
      h.isPolarAt.isLocalDiffeomorphAt.contMDiffAt.continuousAt
  filter_upwards [h1.eventually (eventually_eq_zero_of_mem_range hι h.isPolarAt.isNormalAt),
    h.isPolarAt.eventually_eq] with c hc hc' h0 hr
  exact h0 (polar_snd_eq_zero_iff.1 (hc (hc' ▸ hr)))

/-- Polar coordinates near `b` are so near each point of radius zero near `b`. -/
theorem eventually (h : IsPolarMapAt I₁ q Φ θ b) :
    ∀ᶠ c in 𝓝 b, halfLineCoord (θ c).2.1 = 0 → IsPolarMapAt I₁ q Φ θ c := by
  filter_upwards [h.isPolarAt.eventually, h.eventually_eq_normalRay.eventually_nhds]
    with c hc hc' h0 using ⟨hc h0, hc'⟩

/-- The composite with a local diffeomorphism. -/
theorem comp {g : B₂ → B₁} {z : B₂} (h : IsPolarMapAt I₁ q Φ θ (g z))
    (hg : IsLocalDiffeomorphAt I₂ I₁ ∞ g z) : IsPolarMapAt I₂ (q ∘ g) Φ (θ ∘ g) z :=
  ⟨⟨h.isPolarAt.isNormalAt, hg.comp _ _ h.isPolarAt.isLocalDiffeomorphAt, h.isPolarAt.radius,
    hg.contMDiffAt.continuousAt.eventually h.isPolarAt.eventually_eq⟩,
    hg.contMDiffAt.continuousAt.eventually h.eventually_eq_normalRay⟩

end IsPolarMapAt

namespace IsRegularAt

variable {q : B₁ → Points I K ι} {b : B₁}

/-- The composite with a local diffeomorphism. -/
theorem comp {g : B₂ → B₁} {z : B₂} (h : IsRegularAt k I₁ q (g z))
    (hg : IsLocalDiffeomorphAt I₂ I₁ ∞ g z) : IsRegularAt k I₂ (q ∘ g) z :=
  h.imp (fun h => ⟨h.1, hg.comp _ _ h.2⟩) fun ⟨Φ, θ, h⟩ => ⟨Φ, θ ∘ g, h.comp hg⟩

/-- Maps that agree near a point. -/
theorem congr {q' : B₁ → Points I K ι} (h : IsRegularAt k I₁ q b) (hq : q =ᶠ[𝓝 b] q') :
    IsRegularAt k I₁ q' b := by
  rcases h with ⟨h₁, h₂⟩ | ⟨Φ, θ, h⟩
  · exact .inl ⟨hq.self_of_nhds ▸ h₁, isLocalDiffeomorphAt_congr_of_eventuallyEq h₂
      (hq.mono fun c hc => congrArg Points.down hc)⟩
  · refine .inr ⟨Φ, θ, ⟨h.isPolarAt.isNormalAt, h.isPolarAt.isLocalDiffeomorphAt,
      h.isPolarAt.radius, ?_⟩, ?_⟩
    · filter_upwards [hq, h.isPolarAt.eventually_eq] with c hc hc' using hc ▸ hc'
    · filter_upwards [hq, h.eventually_eq_normalRay] with c hc hc' using hc ▸ hc'

/-- A map that is regular at a point is so at all points near it. -/
theorem eventually (hι : IsClosedEmbedding ι) (h : IsRegularAt k I₁ q b) :
    ∀ᶠ c in 𝓝 b, IsRegularAt k I₁ q c := by
  rcases h with ⟨h₁, h₂⟩ | ⟨Φ, θ, h⟩
  · filter_upwards [h₂.contMDiffAt.continuousAt.eventually_mem
      (hι.isClosed_range.isOpen_compl.mem_nhds h₁), eventually_isLocalDiffeomorphAt h₂]
      with c hc hc' using .inl ⟨hc, hc'⟩
  · have h1 : Tendsto (fun c => polar (θ c)) (𝓝 b) (𝓝 ((θ b).1, 0)) := by
      rw [← h.isPolarAt.polar_eq]
      exact ((contMDiff_polar K).continuous.tendsto _).comp
        h.isPolarAt.isLocalDiffeomorphAt.contMDiffAt.continuousAt
    filter_upwards [h.isPolarAt.eventually, h.eventually_eq_normalRay.eventually_nhds,
      h.eventually_notMem hι.isEmbedding,
      eventually_isLocalDiffeomorphAt h.isPolarAt.isLocalDiffeomorphAt,
      h1.eventually (eventually_isLocalDiffeomorphAt h.isPolarAt.isNormalAt.isLocalDiffeomorphAt),
      h.isPolarAt.eventually_eq.eventually_nhds] with c h₁ h₂ h₃ h₄ h₅ h₆
    by_cases h0 : halfLineCoord (θ c).2.1 = 0
    · exact .inr ⟨Φ, θ, h₁ h0, h₂⟩
    · refine .inl ⟨h₃ h0, isLocalDiffeomorphAt_congr_of_eventuallyEq (f := Φ ∘ polar ∘ θ)
        ((h₄.comp _ _ (isLocalDiffeomorphAt_polar K (mt polar_snd_eq_zero_iff.1 h0))).comp _ _ h₅)
        (h₆.mono fun c hc => hc.symm)⟩

/-- A regular map is injective near the point. -/
theorem exists_injOn (h : IsRegularAt k I₁ q b) : ∃ U ∈ 𝓝 b, InjOn q U := by
  rcases h with ⟨h₁, h₂⟩ | ⟨Φ, θ, h⟩
  · obtain ⟨U, hU, hUq⟩ := h₂.exists_injOn
    exact ⟨U, hU, fun x hx y hy hxy => hUq hx hy (congrArg Points.down hxy)⟩
  · have h1 : Tendsto (fun c => polar (θ c)) (𝓝 b) (𝓝 ((θ b).1, 0)) := by
      rw [← h.isPolarAt.polar_eq]
      exact ((contMDiff_polar K).continuous.tendsto _).comp
        h.isPolarAt.isLocalDiffeomorphAt.contMDiffAt.continuousAt
    obtain ⟨U, hU, hUθ⟩ := h.isPolarAt.isLocalDiffeomorphAt.exists_injOn
    obtain ⟨V, hV, hVΦ⟩ := h.isPolarAt.isNormalAt.isLocalDiffeomorphAt.exists_injOn
    refine ⟨_, inter_mem hU ((h1.eventually_mem hV).and (h.isPolarAt.eventually_eq.and
      h.eventually_eq_normalRay)), fun x ⟨hx₁, hx₂, hx₃, hx₄⟩ y ⟨hy₁, hy₂, hy₃, hy₄⟩ hxy => ?_⟩
    have h2 : polar (θ x) = polar (θ y) :=
      hVΦ hx₂ hy₂ (hx₃.symm.trans ((congrArg Points.down hxy).trans hy₃))
    refine hUθ hx₁ hy₁ ?_
    by_cases h0 : halfLineCoord (θ x).2.1 = 0
    · have h0' : halfLineCoord (θ y).2.1 = 0 := polar_snd_eq_zero_iff.1
        ((congrArg Prod.snd h2).symm.trans (polar_snd_eq_zero_iff.2 h0))
      obtain ⟨hx, hx'⟩ := hx₄ h0
      obtain ⟨hy, hy'⟩ := hy₄ h0'
      obtain ⟨h3, h4⟩ := (normalRay_eq_iff hx hy).1
        (Sum.inr_injective (hx'.symm.trans (hxy.trans hy')))
      have h5 := (Function.Injective.sameRay_map_iff hx.normalDir_injective).1 h4
      exact Prod.ext h3.symm (Prod.ext (halfLine_ext (h0.trans h0'.symm)) (Subtype.ext
        (h5.eq_of_norm_eq ((mem_sphere_zero_iff_norm.1 (θ x).2.2.2).trans
          (mem_sphere_zero_iff_norm.1 (θ y).2.2.2).symm))))
    · exact bijOn_polar.injOn (mt polar_snd_eq_zero_iff.1 h0)
        (show (polar (θ y)).2 ≠ 0 from h2 ▸ mt polar_snd_eq_zero_iff.1 h0) h2

/-- **The transition map of two regular maps.** -/
theorem exists_transition [FiniteDimensional ℝ F] [K.Boundaryless] [IsManifold K ∞ Y]
    (hι : IsClosedEmbedding ι) {q' : B₂ → Points I K ι} {b' : B₂} (h : IsRegularAt k I₁ q b)
    (h' : IsRegularAt k I₂ q' b') (hb : q b = q' b') :
    ∃ f : B₁ → B₂, f b = b' ∧ ContMDiffAt I₁ I₂ ∞ f b ∧ ∀ᶠ c in 𝓝 b, q' (f c) = q c := by
  rcases h with ⟨h₁, h₂⟩ | ⟨Φ, θ, h⟩
  · rcases h' with ⟨h₁', h₂'⟩ | ⟨Φ', θ', h'⟩
    swap
    · exact (h₁ (hb ▸ h'.down_mem_range)).elim
    let τ := h₂'.localInverse
    have hτ : (q b).down ∈ τ.source := hb ▸ h₂'.localInverse_mem_source
    refine ⟨fun c => τ (q c).down, ?_,
      (τ.contMDiffOn.contMDiffAt (τ.open_source.mem_nhds hτ)).comp b h₂.contMDiffAt, ?_⟩
    · exact (congrArg (fun x : Points I K ι => τ x.down) hb).trans
        (h₂'.localInverse_left_inv h₂'.localInverse_mem_target)
    · filter_upwards [h₂.contMDiffAt.continuousAt.eventually_mem (τ.open_source.mem_nhds hτ),
        h₂.contMDiffAt.continuousAt.eventually_mem (hι.isClosed_range.isOpen_compl.mem_nhds h₁)]
        with c hc hc'
      exact (Points.eq_of_down_notMem hc' (h₂'.localInverse_right_inv hc).symm).symm
  · rcases h' with ⟨h₁', h₂'⟩ | ⟨Φ', θ', h'⟩
    · exact (h₁' (hb ▸ h.down_mem_range)).elim
    have h1 := Sum.inr_injective (h.eq_normalRay.symm.trans (hb.trans h'.eq_normalRay))
    obtain ⟨hy, hr⟩ := (normalRay_eq_iff _ _).1 h1
    obtain ⟨f, hfb, hf, hfc⟩ := h.isPolarAt.exists_transition h'.isPolarAt hy hr
    refine ⟨f, hfb, hf, ?_⟩
    have hf' : Tendsto f (𝓝 b) (𝓝 b') := hfb ▸ hf.continuousAt.tendsto
    filter_upwards [hfc, h.eventually_eq_normalRay, hf'.eventually h'.eventually_eq_normalRay,
      h.eventually_notMem hι.isEmbedding] with c hc₁ hc₂ hc₃ hc₄
    by_cases h0 : halfLineCoord (θ c).2.1 = 0
    · obtain ⟨hc₅, hc₆, hc₇⟩ := hc₁.2 h0
      obtain ⟨hn, hq⟩ := hc₂ h0
      obtain ⟨hn', hq'⟩ := hc₃ hc₆
      rw [hq, hq']
      exact congrArg Sum.inr ((normalRay_eq_iff hn hn').2 ⟨hc₅, hc₇⟩).symm
    · exact (Points.eq_of_down_notMem (hc₄ h0) hc₁.1.symm).symm

end IsRegularAt

/-- At each point of a manifold without boundary there is a local diffeomorphism from any model with
corners of the same dimension. -/
theorem exists_isLocalDiffeomorphAt [I.Boundaryless] (I₁ : ModelWithCorners ℝ E₁ H₁)
    (A : E₁ ≃L[ℝ] E) (x : X) :
    ∃ (g : H₁ → X) (z : H₁), g z = x ∧ IsLocalDiffeomorphAt I₁ I ∞ g z := by
  obtain ⟨a, ha⟩ := I₁.nonempty_interior
  let σ := AdditionalLemmas.modelMap I₁ I A (I (chartAt H x x) - A a)
  have hz : I₁ (I₁.symm a) = a := I₁.right_inv (interior_subset ha)
  have hσ : I₁.symm a ∈ σ.source := ⟨hz.symm ▸ ha, by
    rw [I.range_eq_univ, interior_univ]
    trivial⟩
  have hσx : σ (I₁.symm a) = chartAt H x x := by
    show I.symm (A (I₁ (I₁.symm a)) + (I (chartAt H x x) - A a)) = _
    rw [hz, add_sub_cancel, I.left_inv]
  refine ⟨(chartAt H x).symm ∘ σ, I₁.symm a, ?_, (isLocalDiffeomorphAt_of_symm_contMDiffOn σ
    (AdditionalLemmas.contMDiffOn_modelMap A _ ∞) (AdditionalLemmas.contMDiffOn_modelMap_symm A _ ∞) hσ).comp
      _ _ (isLocalDiffeomorphAt_chart_symm (IsManifold.chart_mem_maximalAtlas x) ?_)⟩
  · rw [Function.comp_apply, hσx, (chartAt H x).left_inv (mem_chart_source H x)]
  · rw [hσx]
    exact mem_chart_target H x

/-- **Every point is a value of a regular map.** -/
theorem exists_isRegularAt [I.Boundaryless] [IsManifold K ∞ Y] (hι : IsClosedEmbedding ι)
    (hN : ∀ y, ∃ Φ : Y × 𝔼 (k + 1) → X, IsNormalAt I K ι Φ y) (A : (F × 𝔼 1 × 𝔼 k) ≃L[ℝ] E)
    (b : Points I K ι) :
    ∃ (q : ModelProd G (ModelProd (EuclideanHalfSpace 1) (𝔼 k)) → Points I K ι)
      (z : ModelProd G (ModelProd (EuclideanHalfSpace 1) (𝔼 k))), q z = b ∧
        IsRegularAt k (polarModel K k) q z := by
  rcases b with ⟨x, hx⟩ | ⟨y, r⟩
  · obtain ⟨g, z, rfl, hg⟩ := exists_isLocalDiffeomorphAt (I := I) (polarModel K k) A x
    have h1 : ∀ᶠ c in 𝓝 z, ∃ b : Points I K ι, b.down = g c := by
      filter_upwards [hg.contMDiffAt.continuousAt.eventually_mem
        (hι.isClosed_range.isOpen_compl.mem_nhds hx)] with c hc using ⟨.inl ⟨g c, hc⟩, rfl⟩
    obtain ⟨q, hq⟩ := h1.choice
    have hqz := hq.self_of_nhds
    exact ⟨q, z, Points.eq_of_down_notMem (hqz ▸ hx) hqz, .inl ⟨hqz ▸ hx,
      isLocalDiffeomorphAt_congr_of_eventuallyEq hg (hq.mono fun c hc => hc.symm)⟩⟩
  · obtain ⟨Φ, h⟩ := hN y
    obtain ⟨u, rfl⟩ := (bijective_rayOfNeZero h.normalEquiv).2 r
    let c₀ : Y × EuclideanHalfSpace 1 × 𝕊 k := (y, 0, u)
    have hp : Tendsto polar (𝓝 c₀) (𝓝 (y, (0 : 𝔼 (k + 1)))) := by
      rw [show (y, (0 : 𝔼 (k + 1))) = polar c₀ from Prod.ext rfl (polar_snd_eq_zero_iff.2 rfl).symm]
      exact (contMDiff_polar K).continuous.tendsto _
    have h1 : ∀ᶠ c in 𝓝 c₀, ∃ b : Points I K ι, b.down = Φ (polar c) ∧ (halfLineCoord c.2.1 = 0 →
        ∃ h : IsNormalAt I K ι Φ c.1, b = .inr (normalRay h c.2.2)) := by
      filter_upwards [hp.eventually (eventually_eq_zero_of_mem_range hι.isEmbedding h),
        continuous_fst.continuousAt.eventually h.eventually] with c hc hc'
      by_cases h0 : halfLineCoord c.2.1 = 0
      · refine ⟨.inr (normalRay hc' c.2.2), ?_, fun _ => ⟨hc', rfl⟩⟩
        rw [show polar c = (c.1, 0) from Prod.ext rfl (polar_snd_eq_zero_iff.2 h0),
          hc'.eventually_eq.self_of_nhds]
        rfl
      · exact ⟨.inl ⟨Φ (polar c), fun hr => h0 (polar_snd_eq_zero_iff.1 (hc hr))⟩, rfl,
          fun h => (h0 h).elim⟩
    obtain ⟨P, hP⟩ := h1.choice
    have h2 : IsPolarMapAt (polarModel K k) P Φ id c₀ :=
      ⟨⟨h, (Diffeomorph.refl _ _ _).isLocalDiffeomorph _, rfl, hP.mono fun c hc => hc.1⟩,
        hP.mono fun c hc => hc.2⟩
    let e := chartAt (ModelProd G (ModelProd (EuclideanHalfSpace 1) (𝔼 k))) c₀
    have he : e.symm (e c₀) = c₀ := e.left_inv (mem_chart_source _ c₀)
    refine ⟨P ∘ e.symm, e c₀, ?_, IsRegularAt.comp (.inr ⟨Φ, id, he.symm ▸ h2⟩)
      (isLocalDiffeomorphAt_chart_symm (IsManifold.chart_mem_maximalAtlas c₀)
        (mem_chart_target _ c₀))⟩
    exact (congrArg P he).trans h2.eq_normalRay

end Manifold.RealBlowUp

end
