/-
The real blow-up of a manifold along a closed submanifold exists.
-/
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.Immersion
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.RegularMap
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.SphereBundle
import Canon.Lemmas.Manifold.Parametrizations

/-!
# The existence of real blow-ups

The real blow-up of a manifold `X` along a closed submanifold exists: the points of `X` off the
submanifold and the points of its normal sphere bundle form a manifold with boundary, on which
coordinates of `X` and polar coordinates of `X` around the submanifold are coordinates.

## Main results

* `Manifold.RealBlowUp.nonempty_of_isSmoothEmbedding`: the existence of the blow-up.
-/

open Set Metric Module Filter Topology ComplementaryLemmas ComplementaryLemmas.RealBlowUp
open scoped Manifold ContDiff

noncomputable section

universe uE uX uY

namespace Manifold.RealBlowUp

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type uX} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {G : Type*} [TopologicalSpace G] {K : ModelWithCorners ℝ F G}
  [K.Boundaryless] {Y : Type uY} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold K ∞ Y] {k : ℕ}
  {ι : Y → X} (hι : IsClosedEmbedding ι)
  (hN : ∀ y, ∃ Φ : Y × 𝔼 (k + 1) → X, IsNormalAt I K ι Φ y) (A : (F × 𝔼 1 × 𝔼 k) ≃L[ℝ] E)

/-- The regular maps are parametrizations of the points of the blow-up. -/
def parametrizations : Parametrizations (polarModel K k) (Points I K ι) where
  maps := {p | InjOn p.2 p.1 ∧ ∀ z ∈ p.1, IsRegularAt k (polarModel K k) p.2 z}
  injOn _ hp := hp.1
  exists_eq b := by
    obtain ⟨q, z, rfl, hq⟩ := exists_isRegularAt hι hN A b
    obtain ⟨U, hU, hqU⟩ := hq.exists_injOn
    obtain ⟨V, hV, hVo, hz⟩ := mem_nhds_iff.1 (inter_mem hU (hq.eventually hι))
    exact ⟨(⟨V, hVo⟩, q), ⟨hqU.mono fun x hx => (hV hx).1, fun x hx => (hV hx).2⟩, z, hz, rfl⟩
  exists_transition p hp p' hp' x hx y hy h := (hp.2 x hx).exists_transition hι (hp'.2 y hy) h

/-- The identity of the blow-up is regular. -/
theorem isRegularAt_id (b : (parametrizations hι hN A).Space) :
    IsRegularAt k (polarModel K k) (id : (parametrizations hι hN A).Space → Points I K ι) b := by
  obtain ⟨p, hp, x, hx, rfl⟩ := (parametrizations hι hN A).exists_eq b
  have hd := (parametrizations hι hN A).isLocalDiffeomorphAt hp hx
  refine IsRegularAt.congr (q := p.2 ∘ hd.localInverse)
    (IsRegularAt.comp ?_ hd.localInverse_isLocalDiffeomorphAt) hd.localInverse_eventuallyEq_right
  rw [hd.localInverse_left_inv hd.localInverse_mem_target]
  exact hp.2 x hx

section Structure

/-- The points over the submanifold are the points of its normal sphere bundle. -/
def Points.overEquiv : {b : Points I K ι // b.down ∈ range ι} ≃ NormalSphereBundle I K ι where
  toFun
    | ⟨.inl x, h⟩ => (x.2 h).elim
    | ⟨.inr s, _⟩ => s
  invFun s := ⟨.inr s, s.1, rfl⟩
  left_inv
    | ⟨.inl x, h⟩ => (x.2 h).elim
    | ⟨.inr _, _⟩ => rfl
  right_inv _ := rfl

variable {B : Type*} [TopologicalSpace B]
  [ChartedSpace (ModelProd G (ModelProd (EuclideanHalfSpace 1) (𝔼 k))) B]
  [IsManifold (polarModel K k) ∞ B] (q : B ≃ Points I K ι)

omit [I.Boundaryless] [FiniteDimensional ℝ F] [K.Boundaryless] [IsManifold K ∞ Y]
  [IsManifold (polarModel K k) ∞ B] in
/-- Over the submanifold a regular map is given by polar coordinates. -/
theorem exists_isPolarMapAt (hq : ∀ b, IsRegularAt k (polarModel K k) q b) {b : B}
    (hb : (q b).down ∈ range ι) : ∃ (Φ : Y × 𝔼 (k + 1) → X)
      (θ : B → Y × EuclideanHalfSpace 1 × 𝕊 k), IsPolarMapAt (polarModel K k) q Φ θ b :=
  (hq b).resolve_left fun h => h.1 hb

omit [I.Boundaryless] [FiniteDimensional ℝ F] [K.Boundaryless]
  [IsManifold (polarModel K k) ∞ B] in
/-- The points over the submanifold depend continuously on the points of the sphere bundle. -/
theorem continuous_symm_inr (hq : ∀ b, IsRegularAt k (polarModel K k) q b) :
    Continuous fun s => q.symm (.inr s) := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  have hs : q (q.symm (.inr s)) = .inr s := q.apply_symm_apply _
  obtain ⟨Φ, θ, h⟩ := exists_isPolarMapAt q hq (b := q.symm (.inr s)) (by
    rw [hs]
    exact ⟨s.1, rfl⟩)
  have hs' := Sum.inr_injective (hs.symm.trans h.eq_normalRay)
  have hd := h.isPolarAt.isLocalDiffeomorphAt
  let τ := hd.localInverse
  let p₀ : {z // IsNormalAt I K ι Φ z} × 𝕊 k :=
    (⟨(θ (q.symm (.inr s))).1, h.isPolarAt.isNormalAt⟩, (θ (q.symm (.inr s))).2.2)
  let f (p : {z // IsNormalAt I K ι Φ z} × 𝕊 k) : Y × EuclideanHalfSpace 1 × 𝕊 k := (p.1, 0, p.2)
  have hf : Continuous f := by fun_prop
  have hf₀ : f p₀ = θ (q.symm (.inr s)) :=
    Prod.ext rfl (Prod.ext (halfLine_ext h.isPolarAt.radius.symm) rfl)
  have hτ : f p₀ ∈ τ.source := hf₀ ▸ hd.localInverse_mem_source
  have hg : ContinuousAt (fun p => τ (f p)) p₀ :=
    (τ.contMDiffOn.contMDiffAt (τ.open_source.mem_nhds hτ)).continuousAt.comp hf.continuousAt
  have hg₀ : τ (f p₀) = q.symm (.inr s) :=
    hf₀ ▸ hd.localInverse_left_inv hd.localInverse_mem_target
  have h1 : ContinuousAt ((fun s => q.symm (.inr s)) ∘
      fun p : {z // IsNormalAt I K ι Φ z} × 𝕊 k => normalRay p.1.2 p.2) p₀ := by
    refine hg.congr ?_
    filter_upwards [hf.continuousAt.eventually_mem (τ.open_source.mem_nhds hτ),
      (hg₀ ▸ hg.tendsto).eventually h.eventually_eq_normalRay] with p hp hp'
    have h3 : θ (τ (f p)) = f p := hd.localInverse_right_inv hp
    rw [h3] at hp'
    obtain ⟨hn, hp'⟩ := hp' rfl
    exact q.eq_symm_apply.2 hp'
  exact (congrArg (ContinuousAt _) hs').mpr ((isOpenEmbedding_normalRay Φ).continuousAt_iff.1 h1)

omit [I.Boundaryless] [FiniteDimensional ℝ F] [K.Boundaryless]
  [IsManifold (polarModel K k) ∞ B] in
/-- The points of the sphere bundle depend continuously on the points over the submanifold. -/
theorem continuous_overEquiv (hι : IsEmbedding ι) (hq : ∀ b, IsRegularAt k (polarModel K k) q b) :
    Continuous fun b : {b // (q b).down ∈ range ι} => Points.overEquiv ⟨q b, b.2⟩ := by
  refine continuous_iff_continuousAt.2 fun b => ?_
  obtain ⟨Φ, θ, h⟩ := exists_isPolarMapAt q hq b.2
  let i (p : {z // IsNormalAt I K ι Φ z} × 𝕊 k) : Y × 𝕊 k := (p.1, p.2)
  have hi : IsOpenEmbedding i := (isOpen_isNormalAt Φ).isOpenEmbedding_subtypeVal.prodMap .id
  let j (p : {z // IsNormalAt I K ι Φ z} × 𝕊 k) : NormalSphereBundle I K ι := normalRay p.1.2 p.2
  let p₀ : {z // IsNormalAt I K ι Φ z} × 𝕊 k := (⟨_, h.isPolarAt.isNormalAt⟩, (θ b).2.2)
  let R : Y × 𝕊 k → NormalSphereBundle I K ι := Function.extend i j fun _ => j p₀
  have hR : ContinuousAt R (i p₀) := by
    refine hi.continuousAt_iff.1 ?_
    rw [Function.extend_comp hi.injective]
    exact (isOpenEmbedding_normalRay Φ).continuous.continuousAt
  have hv : ContinuousAt (Subtype.val : {b // (q b).down ∈ range ι} → B) b :=
    continuous_subtype_val.continuousAt
  have hθ := h.isPolarAt.isLocalDiffeomorphAt.contMDiffAt.continuousAt.comp hv
  refine (hR.comp (f := fun c : {b // (q b).down ∈ range ι} => ((θ c).1, (θ c).2.2))
    (hθ.fst.prodMk hθ.snd.snd)).congr ?_
  filter_upwards [hv.eventually h.eventually_eq_normalRay, hv.eventually (h.eventually_notMem hι)]
    with c hc hc'
  obtain ⟨hn, hqc⟩ := hc (by_contra fun h0 => hc' h0 c.2)
  have hc₀ : (⟨q c, c.2⟩ : {b : Points I K ι // b.down ∈ range ι}) =
      Points.overEquiv.symm (normalRay hn (θ c).2.2) := Subtype.ext hqc
  exact (hi.injective.extend_apply j (fun _ => j p₀) (⟨_, hn⟩, (θ c).2.2)).trans
    (Points.overEquiv.eq_symm_apply.1 hc₀).symm

omit [FiniteDimensional ℝ F] in
/-- The range of the model of polar coordinates. -/
theorem mem_range_polarModel {x : F × 𝔼 1 × 𝔼 k} : x ∈ range (polarModel K k) ↔ 0 ≤ x.2.1 0 := by
  rw [ModelWithCorners.range_prod, ModelWithCorners.range_prod, K.range_eq_univ,
    (𝓡 k).range_eq_univ, range_modelWithCornersEuclideanHalfSpace]
  simp

omit [FiniteDimensional ℝ F] [IsManifold (polarModel K k) ∞ B] in
/-- A tangent vector or its opposite points into the manifold. -/
theorem inward_or_inward_neg (b : B) (v : F × 𝔼 1 × 𝔼 k) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt (polarModel K k) b b + t • v ∈ range (polarModel K k)) ∨
      ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt (polarModel K k) b b + t • -v ∈ range (polarModel K k) := by
  have h0 : 0 ≤ (extChartAt (polarModel K k) b b).2.1 0 :=
    mem_range_polarModel.1 (extChartAt_target_subset_range b (mem_extChartAt_target b))
  rcases le_total 0 (v.2.1 0) with h | h
  · refine .inl ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mem_range_polarModel.2 (add_nonneg h0 (mul_nonneg (le_of_lt ht) h))
  · refine .inr ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mem_range_polarModel.2 (add_nonneg h0 (mul_nonneg (le_of_lt ht) (neg_nonneg.2 h)))

omit [I.Boundaryless] [FiniteDimensional ℝ F] [IsManifold K ∞ Y]
  [IsManifold (polarModel K k) ∞ B] in
/-- The values of the derivative on the vectors that point into the manifold determine the ray. -/
theorem sameRay_of_isPolarMapAt {Φ : Y × 𝔼 (k + 1) → X} {θ : B → Y × EuclideanHalfSpace 1 × 𝕊 k}
    {b : B} (h : IsPolarMapAt (polarModel K k) q Φ θ b) {s : NormalSphereBundle I K ι}
    (hs : q b = .inr s) :
    let m := ((quotientNormalBundle K I ι).1 s.1).mkQ
    let inward := fun v : F × 𝔼 1 × 𝔼 k => ∀ᶠ t in 𝓝[>] (0 : ℝ),
      extChartAt (polarModel K k) b b + t • v ∈ range (polarModel K k)
    (∀ v, inward v → SameRay ℝ
        (m (mfderiv (polarModel K k) I (fun c => (q c).down) b v : E)) s.2.someVector) ∧
      ∃ v, inward v ∧ m (mfderiv (polarModel K k) I (fun c => (q c).down) b v : E) ≠ 0 := by
  obtain rfl := Sum.inr_injective (hs.symm.trans h.eq_normalRay)
  intro m inward
  have hr : SameRay ℝ (normalDir I K ι Φ (θ b).1 (θ b).2.2)
      (normalRay h.isPolarAt.isNormalAt (θ b).2.2).2.someVector :=
    (ray_eq_iff _ _).1 (Module.Ray.someVector_ray _).symm
  refine ⟨fun v hv => ?_, ?_⟩
  · obtain ⟨t, ht, w, hw⟩ := h.isPolarAt.exists_deriv_eq hv
    have h1 := mkQ_eq_smul (S := tangentImage I K ι (θ b).1) hw ⟨w, rfl⟩
    exact (congrArg (SameRay ℝ · _) h1).mpr (hr.nonneg_smul_left ht)
  · obtain ⟨v, hv⟩ := (h.isPolarAt.isLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
      (by simp)).surjective ((0, EuclideanSpace.single 0 1, 0) : F × 𝔼 1 × 𝔼 k)
    have hv' : (deriv (polarModel K k) (polarModel K k) θ b v).2.1 0 = 1 :=
      (congrArg (fun x : F × 𝔼 1 × 𝔼 k => x.2.1 0) hv).trans (by simp)
    have h1 := mkQ_eq_smul (S := tangentImage I K ι (θ b).1) (h.isPolarAt.deriv_eq v) ⟨_, rfl⟩
    rw [hv', one_smul] at h1
    have h2 : m (deriv I (polarModel K k) (fun c => (q c).down) b v) ≠ 0 := fun h0 =>
      ne_zero_of_mem_unit_sphere (θ b).2.2
        ((map_eq_zero_iff _ h.isPolarAt.isNormalAt.normalDir_injective).1 (h1.symm.trans h0))
    rcases inward_or_inward_neg (K := K) b v with hi | hi
    · exact ⟨v, hi, h2⟩
    · refine ⟨-v, hi, fun h0 => h2 ?_⟩
      have h3 : m (deriv I (polarModel K k) (fun c => (q c).down) b (-v)) =
        -m (deriv I (polarModel K k) (fun c => (q c).down) b v) :=
          (congrArg m (map_neg _ _)).trans (map_neg m _)
      exact neg_eq_zero.1 (h3.symm.trans h0)

omit [I.Boundaryless] [FiniteDimensional ℝ F] [K.Boundaryless] [IsManifold K ∞ Y] in
/-- A point over the submanifold lies over the point of its ray. -/
theorem Points.down_eq (b : {b : Points I K ι // b.down ∈ range ι}) :
    b.1.down = ι (Points.overEquiv b).1 := by
  obtain ⟨x | s, hb⟩ := b
  · exact (x.2 hb).elim
  · rfl

omit [I.Boundaryless] [FiniteDimensional ℝ F] [K.Boundaryless] [IsManifold K ∞ Y] in
/-- A point over the submanifold is a point of the normal sphere bundle. -/
theorem Points.eq_inr (b : {b : Points I K ι // b.down ∈ range ι}) :
    b.1 = .inr (Points.overEquiv b) := by
  obtain ⟨x | s, hb⟩ := b
  · exact (x.2 hb).elim
  · rfl

/-- **A manifold of points is a real blow-up**, if it is given by regular maps. -/
def ofRegular (hι : IsSmoothEmbedding K I ∞ ι) (hq : ∀ b, IsRegularAt k (polarModel K k) q b) :
    RealBlowUp I (polarModel K k) K ι where
  carrier := B
  blowDown b := (q b).down
  contMDiff_blowDown b := by
    rcases hq b with h | ⟨Φ, θ, h⟩
    · exact h.2.contMDiffAt
    · have h1 : ContMDiffAt (normalModel K (k + 1)) I ∞ Φ (polar (θ b)) :=
        h.isPolarAt.polar_eq ▸ h.isPolarAt.isNormalAt.isLocalDiffeomorphAt.contMDiffAt
      exact (h1.comp b ((contMDiff_polar K).contMDiffAt.comp b
        h.isPolarAt.isLocalDiffeomorphAt.contMDiffAt)).congr_of_eventuallyEq
          h.isPolarAt.eventually_eq
  bijOn_blowDown := by
    refine ⟨fun _ h => h, fun b hb b' _ h => q.injective (Points.eq_of_down_notMem hb h),
      fun x hx => ?_⟩
    have h1 : (q (q.symm (.inl ⟨x, hx⟩))).down = x := congrArg Points.down (q.apply_symm_apply _)
    exact ⟨_, (congrArg (· ∈ (range ι)ᶜ) h1).mpr hx, h1⟩
  isLocalDiffeomorphAt b hb := ((hq b).resolve_right fun ⟨_, _, h⟩ => hb h.down_mem_range).2
  isSmoothEmbedding := hι
  boundary_eq := boundary_eq_preimage (fun b hb => by
      obtain ⟨Φ, θ, h⟩ := exists_isPolarMapAt q hq hb
      exact (h.isPolarAt.isLocalDiffeomorphAt.isBoundaryPoint_iff (by simp)).2
        (isBoundaryPoint_of_halfLineCoord_eq_zero K h.isPolarAt.radius))
    fun b hb => ((hq b).resolve_right fun ⟨_, _, h⟩ => hb h.down_mem_range).2
  sphereEquiv :=
    { toEquiv := (q.subtypeEquiv fun _ => Iff.rfl).trans Points.overEquiv
      continuous_toFun := continuous_overEquiv q hι.isEmbedding hq
      continuous_invFun := (continuous_symm_inr q hq).subtype_mk _ }
  blowDown_eq b := Points.down_eq ⟨q b, b.2⟩
  mfderiv_inward b := by
    obtain ⟨Φ, θ, h⟩ := exists_isPolarMapAt q hq b.2
    exact sameRay_of_isPolarMapAt q h (Points.eq_inr ⟨q b, b.2⟩)
  exists_polarCoordinates b := by
    obtain ⟨Φ, θ, h⟩ := exists_isPolarMapAt q hq b.2
    have h1 : (θ b).1 = (Points.overEquiv ⟨q b, b.2⟩).1 := congrArg Sigma.fst
      (Sum.inr_injective ((Points.eq_inr ⟨q b, b.2⟩).symm.trans h.eq_normalRay)).symm
    exact ⟨k, Φ, θ, h1 ▸ h.isPolarAt.isNormalAt.isLocalDiffeomorphAt,
      h1 ▸ h.isPolarAt.isNormalAt.eventually_eq, h.isPolarAt.isLocalDiffeomorphAt, h1,
      halfLine_ext h.isPolarAt.radius, h.isPolarAt.eventually_eq⟩

end Structure

/-- **The real blow-up exists**, if there are coordinates around the submanifold. -/
theorem nonempty_of_isNormalAt (hι : IsSmoothEmbedding K I ∞ ι) (hc : IsClosed (range ι))
    (hN : ∀ y, ∃ Φ : Y × 𝔼 (k + 1) → X, IsNormalAt I K ι Φ y) (A : (F × 𝔼 1 × 𝔼 k) ≃L[ℝ] E) :
    Nonempty (RealBlowUp.{max uE uX uY} I (polarModel K k) K ι) :=
  ⟨ofRegular (B := (parametrizations ⟨hι.isEmbedding, hc⟩ hN A).Space) (Equiv.refl _) hι
    (isRegularAt_id ⟨hι.isEmbedding, hc⟩ hN A)⟩

/-- **The real blow-up of a manifold along a closed submanifold exists.** -/
theorem nonempty_of_isSmoothEmbedding [FiniteDimensional ℝ E] (hι : IsSmoothEmbedding K I ∞ ι)
    (hc : IsClosed (range ι)) (hk : finrank ℝ E = finrank ℝ F + (k + 1)) :
    Nonempty (RealBlowUp.{max uE uX uY} I (polarModel K k) K ι) :=
  nonempty_of_isNormalAt hι hc (fun y => exists_isNormalAt (hι.isImmersion.isImmersionAt y) hk)
    (.ofFinrankEq (by simp [hk, add_comm]))

end Manifold.RealBlowUp

end
