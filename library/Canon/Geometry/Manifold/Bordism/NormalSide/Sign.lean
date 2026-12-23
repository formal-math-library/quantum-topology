import Canon.Geometry.Manifold.Bordism.NormalSide.Cobordism
import Canon.Geometry.Manifold.Bordism.NormalSide.Frame

noncomputable section

namespace NormalSide

open Set Topology Filter Module
open scoped Manifold ContDiff

section Logic

/-- A step of propositional logic used for orientations: from `(P ↔ Q) ↔ R`, `Q` holds iff `R`
and `P` agree. -/
theorem iff_iff_of_iff_iff {P Q R : Prop} (h : (P ↔ Q) ↔ R) : Q ↔ (R ↔ P) := by
  tauto

end Logic

section Linear

variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] {n : ℕ}

/-- Let `c` be a basis of `V` that begins with the image of a basis `e` of `U` under `T`, inside
the kernel of a nonzero form `l`, and is positive for `o` iff `e` is positive for `σ`. Another
such pair `(c', e')` is positive for `o` iff `e'` is positive for `σ` exactly when `l` takes
values of one sign on the two last vectors. -/
theorem orientation_iff_mul_pos (l : V →ₗ[ℝ] ℝ) (hl : l ≠ 0) (T : U →ₗ[ℝ] V)
    (hT : ∀ u, l (T u) = 0) (o : Orientation ℝ V (Fin (n + 1))) (σ : Orientation ℝ U (Fin n))
    (e e' : Basis (Fin n) ℝ U) (c c' : Basis (Fin (n + 1)) ℝ V)
    (hc : ∀ i, c i.castSucc = T (e i)) (hc' : ∀ i, c' i.castSucc = T (e' i))
    (ho : c.orientation = o ↔ e.orientation = σ) :
    (c'.orientation = o ↔ e'.orientation = σ) ↔
      0 < l (c (Fin.last n)) * l (c' (Fin.last n)) :=
  ⟨mul_pos_of_orientation l hl T hT o σ e e' c c' hc hc' ho, fun h =>
    orientation_iff_of_mul_pos l T hT o σ e' e c' c hc' hc (by rwa [mul_comm]) ho⟩

end Linear

section Half

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

variable {n : ℕ} {M Y : Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) M]
  [IsManifold (𝓑 n) ∞ M] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
  [IsManifold (𝓡 n) ∞ Y]

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y] in
/-- At a boundary point, a change of charts keeps the closed half-space of tangent vectors: a
vector of nonnegative last coordinate goes to one of nonnegative last coordinate. -/
theorem lastCoord_tangentCoordChange_nonneg {x x' z : M} (hz : z ∈ (𝓑 n).boundary M)
    (hx : z ∈ (extChartAt (𝓑 n) x).source) (hx' : z ∈ (extChartAt (𝓑 n) x').source)
    {u : ModelE n} (hu : 0 ≤ lastCoord n u) :
    0 ≤ lastCoord n (tangentCoordChange (𝓑 n) x x' z u) := by
  set p := extChartAt (𝓑 n) x z
  have hD := hasFDerivWithinAt_tangentCoordChange (I := 𝓑 n) ⟨hx, hx'⟩
  have hf := (lastCoord n).hasFDerivAt.comp_hasFDerivWithinAt p hD
  have h0 : lastCoord n ((extChartAt (𝓑 n) x' ∘ (extChartAt (𝓑 n) x).symm) p) = 0 := by
    rw [Function.comp_apply, (extChartAt (𝓑 n) x).left_inv hx]
    exact (mem_boundary_iff_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x')
      (by simpa using hx')).1 hz
  have hmin : IsLocalMinOn
      (fun q => lastCoord n ((extChartAt (𝓑 n) x' ∘ (extChartAt (𝓑 n) x).symm) q))
      (range (𝓑 n)) p := by
    refine Filter.Eventually.of_forall fun q => ?_
    have hr : (extChartAt (𝓑 n) x' ∘ (extChartAt (𝓑 n) x).symm) q ∈ range (𝓑 n) := by
      rw [Function.comp_apply, extChartAt_coe]
      exact mem_range_self _
    show lastCoord n ((extChartAt (𝓑 n) x' ∘ (extChartAt (𝓑 n) x).symm) p) ≤ _
    rw [h0]
    exact (mem_range_iff _).1 hr
  have hconv : Convex ℝ (range (𝓑 n)) := by
    have : range (𝓑 n) = {v : ModelE n | 0 ≤ lastCoord n v} := Set.ext fun v => mem_range_iff v
    rw [this]
    exact convex_halfSpace_ge (lastCoord n).toLinearMap.isLinear 0
  have hp : p ∈ range (𝓑 n) :=
    extChartAt_target_subset_range x ((extChartAt (𝓑 n) x).map_source hx)
  have hpu : p + u ∈ range (𝓑 n) := by
    rw [mem_range_iff, map_add]
    exact add_nonneg ((mem_range_iff p).1 hp) hu
  have hcone := mem_posTangentConeAt_of_segment_subset (hconv.segment_subset hp hpu)
  have := hmin.hasFDerivWithinAt_nonneg hf hcone
  simpa using this

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y] in
/-- At a boundary point `x` in the chart at `x₀`, a vector of negative last coordinate in the
chart at `x₀`, carried into the chart at `x`, has negative last coordinate. -/
theorem lastCoord_tangentCoordChange_neg {x₀ x : M} (hx : x ∈ (𝓑 n).boundary M)
    (hx₀ : x ∈ (extChartAt (𝓑 n) x₀).source) {v : ModelE n} (hv : lastCoord n v < 0) :
    lastCoord n (tangentCoordChange (𝓑 n) x₀ x x v) < 0 := by
  by_contra h
  have hback : tangentCoordChange (𝓑 n) x x₀ x (tangentCoordChange (𝓑 n) x₀ x x v) = v :=
    (tangentCoordChange_comp (I := 𝓑 n) ⟨⟨hx₀, mem_extChartAt_source x⟩, hx₀⟩).trans
      (tangentCoordChange_self hx₀)
  have := lastCoord_tangentCoordChange_nonneg hx (mem_extChartAt_source x) hx₀ (not_lt.1 h)
  rw [hback] at this
  linarith

/-- The pointwise test. Let `y` land on the boundary inside the chart at `ι y₀`, and let `eb`
and `bb` be bases of the frames `e` of `σ` at `y` and `v` of `o` at `ι y`, with the signs `sσ`
and `so` against the orientations. Then the determinant `frameDet` of `(dι e, ν)` against `v`
does not vanish at `y`, and some positive normal at `y` points outward iff the sign of that
determinant, compared with `so`, agrees with `sσ`. -/
theorem normalOut_iff_frameDet (o : TangentOrientation (𝓑 n) M (n + 1))
    (σ : TangentOrientation (𝓡 n) Y n) {ι : Y → M}
    (hι : Manifold.IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι) (b₀ : Basis (Fin (n + 1)) ℝ (ModelE n))
    {y₀ y : Y} {ν : ModelE n} (hν : lastCoord n ν < 0) (e : Fin n → Y → TangentBundle (𝓡 n) Y)
    (v : Fin (n + 1) → M → TangentBundle (𝓑 n) M) {so sσ : Bool}
    (eb : Basis (Fin n) ℝ (TangentSpace (𝓡 n) y)) (heb' : ∀ i, eb i = (e i y).2)
    (heo : eb.orientation = σ.toFun y ↔ sσ)
    (bb : Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) (ι y))) (hbb : ∀ j, bb j = (v j (ι y)).2)
    (hbo : bb.orientation = o.toFun (ι y) ↔ so)
    (hyc : ι y ∈ (extChartAt (𝓑 n) (ι y₀)).source) (hby : ι y ∈ (𝓑 n).boundary M)
    (hney : b₀.det (frameAlong ι y₀ v y) ≠ 0) :
    frameDet b₀ ι y₀ e (fun _ => ν) v y ≠ 0 ∧ (NormalOut o.toFun σ.toFun ι y ↔
      ((0 < frameDet b₀ ι y₀ e (fun _ => ν) v y ↔ so) ↔ sσ)) := by
  set D := frameDet b₀ ι y₀ e (fun _ => ν) v with hD
  have := Module.Finite.of_basis bb
  have hV : Fintype.card (Fin (n + 1)) = finrank ℝ (TangentSpace (𝓑 n) (ι y)) := by
    show Fintype.card (Fin (n + 1)) = finrank ℝ (ModelE n)
    simp [Module.finrank_prod]
  set u : TangentSpace (𝓑 n) (ι y) := tangentCoordChange (𝓑 n) (ι y₀) (ι y) (ι y) ν
  have hu : lastCoord n u < 0 := lastCoord_tangentCoordChange_neg hby hyc hν
  have hu' : tangentCoordChange (𝓑 n) (ι y) (ι y₀) (ι y) u = ν :=
    (tangentCoordChange_comp (I := 𝓑 n) ⟨⟨hyc, mem_extChartAt_source (ι y)⟩, hyc⟩).trans
      (tangentCoordChange_self hyc)
  set T : TangentSpace (𝓡 n) y →ₗ[ℝ] TangentSpace (𝓑 n) (ι y) :=
    (mfderiv (𝓡 n) (𝓑 n) ι y).toLinearMap
  have hb0 := lastCoord_eq_zero_of_mem_boundary hby
  have hT : ∀ z, lastCoord n (T z) = 0 := fun z => lastCoord_mfderiv ι y hb0 z
  set l : TangentSpace (𝓑 n) (ι y) →ₗ[ℝ] ℝ := (lastCoord n : ModelE n →ₗ[ℝ] ℝ)
  have hl : l ≠ 0 := by
    intro h
    exact lastCoord_ne_zero n (ContinuousLinearMap.ext fun v => LinearMap.congr_fun h v)
  have hli : LinearIndependent ℝ (T ∘ eb) :=
    eb.linearIndependent.map' T (LinearMap.ker_eq_bot.2 (mfderivInjective ι hι y))
  have hspan : Submodule.span ℝ (range (T ∘ eb)) ≤ LinearMap.ker l := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.2 (hT (eb i))
  have hnot : u ∉ Submodule.span ℝ (range (T ∘ eb)) := fun h =>
    (ne_of_lt hu) (LinearMap.mem_ker.1 (hspan h))
  let c' : Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) (ι y)) :=
    basisOfLinearIndependentOfCardEqFinrank (linearIndependent_finSnoc.2 ⟨hli, hnot⟩) hV
  have hc' : ∀ i, c' i.castSucc = T (eb i) := fun i => by simp [c', Fin.snoc_castSucc]
  have hcl : c' (Fin.last n) = u := by simp [c', Fin.snoc_last]
  have hDy : D y = bb.det c' := by
    refine frameDet_eq b₀ ι y₀ e (fun _ => ν) v bb c' hbb (fun i => ?_) ?_ hney
    · rw [hc' i, heb' i]
      rfl
    · rw [hcl]
      exact hu'
  refine ⟨hDy ▸ (bb.isUnit_det c').ne_zero, ?_⟩
  have hco : c'.orientation = o.toFun (ι y) ↔ ((0 < D y) ↔ so) := by
    have h1 := bb.orientation_eq_iff_det_pos c'
    rw [orientation_eq_iff_iff hV _ _ (o.toFun (ι y)), hbo, ← hDy] at h1
    exact iff_iff_of_iff_iff h1
  obtain ⟨w, hw⟩ := positiveNormalExists o.toFun σ.toFun ι hι y
  obtain ⟨e'', c, hc, hcw, ho⟩ := id hw
  have hiff := orientation_iff_mul_pos l hl T hT (o.toFun (ι y)) (σ.toFun y) e'' eb c c' hc
    hc' ho
  rw [hcw, hcl, hco, heo] at hiff
  rw [hiff]
  constructor
  · rintro ⟨w', hw', hout'⟩
    have := pointsOutward_iff.1 (outAtPoint o.toFun σ.toFun ι y w' w hw' hw hout')
    exact mul_pos_of_neg_of_neg this.2 hu
  · intro h
    have : lastCoord n w < 0 := by
      by_contra hw0
      have : l w * l u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hw0) hu.le
      linarith
    exact ⟨w, hw, pointsOutward_iff.2 ⟨hb0, this⟩⟩

/-- Header, sixth: along a smooth embedding, with continuous orientations, whether a positive
normal points outward is locally constant on the points that land on the boundary. -/
theorem outLocallyConstant : OutLocallyConstant n M Y := by
  intro o σ ι hι y₀ hb₀
  let ν : ModelE n := (0, EuclideanSpace.single 0 (-1))
  have hν : lastCoord n ν < 0 := by simp [ν, lastCoord_apply]
  let b₀ : Basis (Fin (n + 1)) ℝ (ModelE n) :=
    (((EuclideanSpace.basisFun (Fin n) ℝ).toBasis).prod
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis).reindex finSumFinEquiv
  obtain ⟨U, hU, v, so, hvb, U', hU', e, sσ, heb, hcont, hne⟩ :=
    exists_frames_continuousAt_frameDet o σ hι.contMDiff y₀ b₀ (continuousAt_const (y := ν))
  set D := frameDet b₀ ι y₀ e (fun _ => ν) v with hD
  have key : ∀ y, y ∈ U' → ι y ∈ U → ι y ∈ (extChartAt (𝓑 n) (ι y₀)).source →
      ι y ∈ (𝓑 n).boundary M → b₀.det (frameAlong ι y₀ v y) ≠ 0 →
      D y ≠ 0 ∧ (NormalOut o.toFun σ.toFun ι y ↔ ((0 < D y ↔ so) ↔ sσ)) := by
    intro y hy hyU hyc hby hney
    obtain ⟨eb, heb', heo⟩ := heb y hy
    obtain ⟨bb, hbb, hbo⟩ := hvb (ι y) hyU
    exact normalOut_iff_frameDet o σ hι b₀ hν e v eb (fun i => (heb' i).2) heo bb
      (fun j => (hbb j).2) hbo hyc hby hney
  have h₀ := key y₀ (mem_of_mem_nhds hU') (mem_of_mem_nhds hU) (mem_extChartAt_source (ι y₀))
    hb₀ hne.self_of_nhds
  have hsign : ∀ᶠ y in 𝓝 y₀, (0 < D y ↔ 0 < D y₀) := by
    rcases lt_or_gt_of_ne h₀.1 with hlt | hgt
    · filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with y hy
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    · filter_upwards [hcont.eventually (lt_mem_nhds hgt)] with y hy
      exact ⟨fun _ => hgt, fun _ => hy⟩
  have hιU : ∀ᶠ y in 𝓝 y₀, ι y ∈ U :=
    hι.contMDiff.continuous.continuousAt.preimage_mem_nhds hU
  have hιc : ∀ᶠ y in 𝓝 y₀, ι y ∈ (extChartAt (𝓑 n) (ι y₀)).source :=
    hι.contMDiff.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (ι y₀))
  filter_upwards [hU', hιU, hιc, hne, hsign] with y hy hyU hyc hney hs hby
  rw [(key y hy hyU hyc hby hney).2, h₀.2, hs]

end Half

end NormalSide
