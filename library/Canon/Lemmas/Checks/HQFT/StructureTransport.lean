/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.OrientationPreserving
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Structures of X-manifolds carried by diffeomorphisms

A diffeomorphism from an X-manifold onto a closed manifold carries over exactly one orientation,
one set of base points and one map to `X` for which it is an X-homeomorphism.  So an
X-homeomorphism keeps all of these data, and nothing else.

* `HQFT.ManifoldOrientation.existsUnique_isPreserving`: a diffeomorphism preserves the orientation
  of the source and exactly one orientation of the target.
* `HQFT.XManifold.existsUnique_xHomeomorph`: the same for the structure of an X-manifold.
-/

open Set Filter
open scoped Manifold ContDiff Topology

universe u v

noncomputable section

namespace HQFT

namespace ManifoldOrientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]

/-- The determinant of the differential in the preferred charts. -/
private def chartDet (I : ModelWithCorners ℝ E H) (f : M → N) (m : M) : ℝ :=
  LinearMap.det (show E →L[ℝ] E from mfderiv I I f m).toLinearMap

private theorem det_tangentCoordChange_self (q : M) :
    LinearMap.det (tangentCoordChange I q q q : E →ₗ[ℝ] E) = 1 := by
  have h : (tangentCoordChange I q q q : E →ₗ[ℝ] E) = LinearMap.id := LinearMap.ext fun v =>
    tangentCoordChange_self (mem_extChartAt_source q)
  rw [h, LinearMap.det_id]

omit [IsManifold I 1 M] [IsManifold I 1 N] in
private theorem chartDet_ne_zero {k : WithTop ℕ∞} (hk : k ≠ 0) (e : M ≃ₘ^k⟮I, I⟯ N) (m : M) :
    chartDet I e m ≠ 0 := by
  intro h0
  have hc : e.symm ∘ e = id := funext e.symm_apply_apply
  have h2 := mfderiv_comp m (e.symm.mdifferentiable hk (e m)) (e.mdifferentiable hk m)
  rw [hc, mfderiv_id] at h2
  have h3 : LinearMap.det (show E →L[ℝ] E from mfderiv I I e.symm (e m)).toLinearMap *
      chartDet I e m = 1 := by
    rw [chartDet, ← LinearMap.det_comp]
    have h4 : (show E →L[ℝ] E from mfderiv I I e.symm (e m)).toLinearMap ∘ₗ
        (show E →L[ℝ] E from mfderiv I I e m).toLinearMap = LinearMap.id :=
      congrArg ContinuousLinearMap.toLinearMap h2.symm
    rw [h4, LinearMap.det_id]
  rw [h0, mul_zero] at h3
  exact zero_ne_one h3

/-- Near a point, the determinants of the differential of a map and of the coordinate changes
fit together. -/
private theorem eventually_chartDet {f : M → N} {x : M} (hf : ContMDiffAt I I 1 f x)
    (hx : chartDet I f x ≠ 0) : ∀ᶠ y in 𝓝 x,
      0 < chartDet I f x * (LinearMap.det (tangentCoordChange I (f y) (f x) (f y) : E →ₗ[ℝ] E) *
        (chartDet I f y * LinearMap.det (tangentCoordChange I x y y : E →ₗ[ℝ] E))) := by
  have hc : ContinuousAt (inTangentCoordinates I I id f (mfderiv I I f) x) x :=
    (hf.mfderiv_const (m := 0) (by simp)).continuousAt
  have he : ∀ᶠ y in 𝓝 x, inTangentCoordinates I I id f (mfderiv I I f) x y =
      (tangentCoordChange I (f y) (f x) (f y)).comp ((show E →L[ℝ] E from mfderiv I I f y).comp
        (tangentCoordChange I x y y)) := by
    filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x),
      hf.continuousAt.preimage_mem_nhds
        ((chartAt H (f x)).open_source.mem_nhds (mem_chart_source H (f x)))] with y hy hy'
    exact inTangentCoordinates_eq id f (mfderiv I I f) hy hy'
  have hd : ∀ᶠ y in 𝓝 x, ContinuousLinearMap.det
      (inTangentCoordinates I I id f (mfderiv I I f) x y) =
      LinearMap.det (tangentCoordChange I (f y) (f x) (f y) : E →ₗ[ℝ] E) *
        (chartDet I f y * LinearMap.det (tangentCoordChange I x y y : E →ₗ[ℝ] E)) := by
    filter_upwards [he] with y hy
    rw [hy]
    change LinearMap.det ((tangentCoordChange I (f y) (f x) (f y) : E →ₗ[ℝ] E) ∘ₗ
      ((show E →L[ℝ] E from mfderiv I I f y).toLinearMap ∘ₗ
        (tangentCoordChange I x y y : E →ₗ[ℝ] E))) = _
    rw [LinearMap.det_comp, LinearMap.det_comp]
    rfl
  have h0 : ContinuousLinearMap.det (inTangentCoordinates I I id f (mfderiv I I f) x x) =
      chartDet I f x := by
    rw [hd.self_of_nhds, det_tangentCoordChange_self, det_tangentCoordChange_self, one_mul, mul_one]
  have hc' : ContinuousAt (fun y => chartDet I f x * ContinuousLinearMap.det
      (inTangentCoordinates I I id f (mfderiv I I f) x y)) x :=
    continuousAt_const.mul (ContinuousLinearMap.continuous_det.continuousAt.comp hc)
  have hp : 0 < chartDet I f x * ContinuousLinearMap.det
      (inTangentCoordinates I I id f (mfderiv I I f) x x) := by
    rw [h0]
    exact mul_self_pos.2 hx
  filter_upwards [hc'.eventually (lt_mem_nhds hp), hd] with y hy hy'
  rwa [← hy']

/-- The sign of a nonzero number. -/
private def signUnit (d : ℝ) : ℤˣ := if 0 < d then 1 else -1

private theorem coe_pos_iff (s : ℤˣ) {d : ℝ} (hd : d ≠ 0) :
    0 < ((s : ℤ) : ℝ) * d ↔ s = signUnit d := by
  rcases lt_or_gt_of_ne hd with h | h <;> rcases Int.units_eq_one_or s with rfl | rfl <;>
    simp [signUnit, h, not_lt.2 h.le]

private theorem det_tangentCoordChange_mul {x y : N} (hy : y ∈ (chartAt H x).source) :
    LinearMap.det (tangentCoordChange I y x y : E →ₗ[ℝ] E) *
      LinearMap.det (tangentCoordChange I x y y : E →ₗ[ℝ] E) = 1 := by
  rw [← LinearMap.det_comp]
  have h : (tangentCoordChange I y x y : E →ₗ[ℝ] E) ∘ₗ (tangentCoordChange I x y y : E →ₗ[ℝ] E) =
      LinearMap.id := LinearMap.ext fun v => by
    have hx : y ∈ (extChartAt I x).source := by rwa [extChartAt_source]
    exact (tangentCoordChange_comp ⟨⟨hx, mem_extChartAt_source y⟩, hx⟩).trans
      (tangentCoordChange_self hx)
  rw [h, LinearMap.det_id]

private theorem pos_of_products {p q a b D₀ D tm tn t : ℝ} (h₁ : 0 < p * q * tm) (h₂ : 0 < a * D₀)
    (h₃ : 0 < b * D) (h₄ : 0 < D₀ * (tn * (D * tm))) (h₅ : tn * t = 1) :
    0 < p * a * (q * b) * t := by
  have h₆ : 0 < p * a * (q * b) * t * (D₀ * D * tm * tn) ^ 2 := by
    have h := mul_pos (mul_pos (mul_pos h₁ h₂) h₃) h₄
    calc 0 < p * q * tm * (a * D₀) * (b * D) * (D₀ * (tn * (D * tm))) := h
      _ = p * q * tm * (a * D₀) * (b * D) * (D₀ * (tn * (D * tm))) * (tn * t) := by
        rw [h₅, mul_one]
      _ = _ := by ring
  exact pos_of_mul_pos_left h₆ (sq_nonneg _)

/-- **Transport of orientations.**  A diffeomorphism preserves the orientation of its source and
exactly one orientation of its target. -/
theorem existsUnique_isPreserving {k : WithTop ℕ∞} (hk : 1 ≤ k) (o : ManifoldOrientation I M)
    (e : M ≃ₘ^k⟮I, I⟯ N) : ∃! o' : ManifoldOrientation I N, o.IsPreserving o' e := by
  have hk0 : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  have hd := chartDet_ne_zero (I := I) hk0 e
  refine ⟨⟨fun y => o.sign (e.symm y) * signUnit (chartDet I e (e.symm y)), fun y₀ => ?_⟩,
    fun m => ?_, fun o' ho' => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y₀
    have hn : map e (𝓝 x) = 𝓝 (e x) := e.toHomeomorph.map_nhds_eq x
    change ∀ᶠ y in 𝓝 (e x), _
    rw [← hn, eventually_map]
    filter_upwards [eventually_chartDet (e.contMDiff.contMDiffAt.of_le hk) (hd x),
      o.eventually_coherent x, e.continuous.continuousAt.eventually
        ((chartAt H (e x)).open_source.mem_nhds (mem_chart_source H (e x)))] with z hz hz' hz''
    have h := pos_of_products (by simpa using hz') ((coe_pos_iff _ (hd x)).2 rfl)
      ((coe_pos_iff _ (hd z)).2 rfl) hz (det_tangentCoordChange_mul hz'')
    simpa using h
  · change 0 < _ * chartDet I e m
    rw [coe_pos_iff _ (hd m)]
    simp [← mul_assoc]
  · have h : ∀ m, o.sign m * o'.sign (e m) = signUnit (chartDet I e m) := fun m =>
      (coe_pos_iff _ (hd m)).1 (ho' m)
    obtain ⟨s, hs⟩ := o'
    congr 1
    funext y
    obtain ⟨m, rfl⟩ := e.surjective y
    simp [← h m, ← mul_assoc]

end ManifoldOrientation

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

/-- **Transport of structure.**  Let `e` be a diffeomorphism from an X-manifold onto a closed
manifold `N`.  There are exactly one orientation of `N`, one set of base points and one map to `X`
that make `N` an X-manifold and `e` an X-homeomorphism. -/
theorem XManifold.existsUnique_xHomeomorph (M : XManifold.{u} X x n) {N : Type u}
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] (e : M.M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) :
    ∃! p : ManifoldOrientation (𝓡 n) N × Set N × C(N, X),
      ∃ (h : ∀ y : N, ∃! b, b ∈ p.2.1 ∧ b ∈ connectedComponent y) (h' : ∀ b ∈ p.2.1, p.2.2 b = x)
        (f : M.XHomeomorph ⟨⟨N, p.1, p.2.1, h⟩, p.2.2, h'⟩), f.toDiffeomorph = e := by
  obtain ⟨o, ho, hu⟩ := M.orientation.existsUnique_isPreserving (by simp) e
  refine ⟨(o, e '' M.basepoints, M.charMap.comp ⟨e.symm, e.symm.continuous⟩), ⟨fun y => ?_, ?_,
    ⟨e, ho, rfl, fun m => congrArg M.charMap (e.symm_apply_apply m)⟩, rfl⟩, ?_⟩
  · have h : ∀ p, p ∈ connectedComponent (e.symm y) ↔ e p ∈ connectedComponent y := fun p =>
      ⟨fun hp => by simpa using e.continuous.mapsTo_connectedComponent (e.symm y) hp, fun hp => by
        simpa using e.symm.continuous.mapsTo_connectedComponent y hp⟩
    obtain ⟨p, ⟨hp, hpy⟩, hu⟩ := M.existsUnique_basepoint (e.symm y)
    refine ⟨e p, ⟨mem_image_of_mem e hp, (h p).1 hpy⟩, ?_⟩
    rintro _ ⟨⟨q, hq, rfl⟩, hqy⟩
    rw [hu q ⟨hq, (h q).2 hqy⟩]
  · rintro _ ⟨b, hb, rfl⟩
    exact (congrArg M.charMap (e.symm_apply_apply b)).trans (M.charMap_basepoint b hb)
  · rintro ⟨o', B, g⟩ ⟨h, h', f, rfl⟩
    refine Prod.ext (hu o' f.isPreserving) (Prod.ext f.image_basepoints.symm ?_)
    ext y
    obtain ⟨m, rfl⟩ := f.toDiffeomorph.surjective y
    exact (f.charMap_comp m).trans (congrArg M.charMap (f.toDiffeomorph.symm_apply_apply m)).symm

end HQFT
