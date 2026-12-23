/-
The tangent lines of a holomorphic curve.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Transition
import Canon.Lemmas.BareCurves.Linear.BoundaryMap
import Canon.Lemmas.BareCurves.Linear.FieldsWithoutZeros
import Canon.Lemmas.Manifold.Orientation.BoundaryCurve
import Canon.Lemmas.Manifold.VectorFieldThrough
import Canon.Lemmas.FurtherProofs.SkeinCount.BorderedOrientation

/-!
# The tangent lines of a holomorphic curve

A compact Riemann surface has a smooth vector field that is a direction of the boundary at the
boundary.  A holomorphic curve with boundary on a threefold carries these directions to tangent
vectors of the threefold.  When the tangent spaces along the curve are embedded in a trivial complex
bundle, there is a smooth field of projections to the tangent lines of the curve.

## Main results

* `BareCurves.exists_boundaryField`: the vector field.
* `BareCurves.IsBorderedCurve.exists_threefoldDeriv_eq`: the directions in the threefold.
* `BareCurves.exists_tangentProjection`: the projections.
-/

open Filter Function Module Set SkeinCount Topology
open scoped ContDiff Manifold

noncomputable section

namespace BareCurves

section Boundary

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- Changes of charts keep the direction of the boundary. -/
theorem exists_tangentCoordChange_single {p q : S}
    (hq : q ∈ (chartAt (EuclideanHalfSpace 2) p).source) (hb : q ∈ (𝓡∂ 2).boundary S) : ∃ r > 0,
      tangentCoordChange (𝓡∂ 2) p q q (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 r := by
  have h0 := Manifold.BoundaryChartChange.tangentCoordChange_apply_zero_eq_zero (n := 2) hq
    (mem_chart_source _ q) hb (v := EuclideanSpace.single 1 1) (by simp)
  have h1 := Manifold.BoundaryChartChange.tangentCoordChange_single_zero_pos (n := 2) hq
    (mem_chart_source _ q) hb
  have h2 := det_tangentCoordChange_pos hq (mem_chart_source _ q)
  rw [Manifold.det_plane_eq_mul_of_apply_single_one_zero _ h0] at h2
  refine ⟨_, (pos_iff_pos_of_mul_pos h2).1 h1, ?_⟩
  ext k
  fin_cases k
  · simpa using h0
  · simp

/-- **A vector field along the boundary.** -/
theorem exists_boundaryField [CompactSpace S] : ∃ v : S → EuclideanSpace ℝ (Fin 2),
    ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ (fun p => (⟨p, v p⟩ : TangentBundle (𝓡∂ 2) S)) ∧
      ∀ p ∈ (𝓡∂ 2).boundary S, ∃ r > 0, v p = EuclideanSpace.single 1 r := by
  let t : ∀ p : S, Set (TangentSpace (𝓡∂ 2) p) := fun p => {v : EuclideanSpace ℝ (Fin 2) |
    p ∈ (𝓡∂ 2).boundary S → ∃ r > 0, v = EuclideanSpace.single 1 r}
  have hadd : ∀ a b r s : ℝ, a • (EuclideanSpace.single 1 r : EuclideanSpace ℝ (Fin 2)) +
      b • EuclideanSpace.single 1 s = EuclideanSpace.single 1 (a * r + b * s) := fun a b r s => by
    ext k
    fin_cases k <;> simp
  have ht : ∀ p, Convex ℝ (t p) := fun p v hv w hw a b ha hb hab hp => by
    obtain ⟨r, hr, rfl⟩ := hv hp
    obtain ⟨s, hs, rfl⟩ := hw hp
    refine ⟨a * r + b * s, ?_, ?_⟩
    · rcases ha.eq_or_lt with rfl | ha'
      · rw [zero_add] at hab
        simpa [hab] using hs
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hr) (mul_nonneg hb hs.le)
    · exact hadd a b r s
  obtain ⟨v, hv⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡∂ 2) (n := ⊤)
    (F_fiber := EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2) (M := S)) t ht fun p₀ => by
      refine ⟨_, (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2))
        p₀).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' p₀),
        fun q => tangentCoordChange (𝓡∂ 2) p₀ q q (EuclideanSpace.single 1 1), ?_,
        fun q hq hb => exists_tangentCoordChange_single hq hb⟩
      refine (Bundle.Trivialization.contMDiffOn_section_baseSet_iff _).2 ?_
      refine (contMDiffOn_const (c := (EuclideanSpace.single 1 1 :
        EuclideanSpace ℝ (Fin 2)))).congr fun q hq => ?_
      have hq' : q ∈ (extChartAt (𝓡∂ 2) p₀).source := by
        rw [extChartAt_source]
        exact hq
      exact (tangentCoordChange_comp ⟨⟨hq', mem_extChartAt_source _⟩, hq'⟩).trans
        (tangentCoordChange_self hq')
  exact ⟨v, v.contMDiff, hv⟩

end Boundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}

/-- **The direction of the boundary** is tangent to the threefold. -/
theorem IsBorderedCurve.exists_threefoldDeriv_eq (hu : IsBorderedCurve J i u) {p : S}
    (hp : p ∈ (𝓡∂ 2).boundary S) {m : M} (hm : i m = u p) :
    ∃ v, threefoldDeriv (E := E) i m v = curveDeriv u p (EuclideanSpace.single 1 1) := by
  obtain ⟨b, -, hb⟩ := hu.exists_boundaryMap
  obtain rfl : b ⟨p, hp⟩ = m :=
    hu.isSmoothEmbedding.isEmbedding.injective ((hb ⟨p, hp⟩).1.trans hm.symm)
  refine ⟨_, ((hb ⟨p, hp⟩).2 (EuclideanSpace.single 0 1)).trans (congrArg _ ?_)⟩
  ext k
  fin_cases k <;> simp [Manifold.BoundaryStatement.insertZero]

/-- The differential of a curve carries smooth vector fields to smooth fields along the curve. -/
theorem isSmoothAlong_curveDeriv (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    {v : S → EuclideanSpace ℝ (Fin 2)} (hv : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      fun p => (⟨p, v p⟩ : TangentBundle (𝓡∂ 2) S)) :
    IsSmoothAlong u fun p => curveDeriv (E := E) u p (v p) :=
  (hu.contMDiff_tangentMap (by simp)).comp hv

/-- Vectors of the plane are complex multiples of a vector. -/
theorem exists_eq_smul_add_smul_turn {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) : ∃ s t : ℝ, v = s • x + t • turn x := by
  have h : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := fun h => hx (by
    have h0 : x 0 ^ 2 = 0 := by linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 ^ 2 = 0 := by linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    ext k
    fin_cases k
    exacts [(pow_eq_zero_iff two_ne_zero).1 h0, (pow_eq_zero_iff two_ne_zero).1 h1])
  refine ⟨(v 0 * x 0 + v 1 * x 1) / (x 0 ^ 2 + x 1 ^ 2),
    (v 0 * x 1 - v 1 * x 0) / (x 0 ^ 2 + x 1 ^ 2), ?_⟩
  ext k
  fin_cases k
  · simp [turn]
    field_simp
    ring
  · simp [turn]
    field_simp
    ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **Projections to the tangent lines** of a curve in a trivial bundle. -/
theorem exists_tangentProjection [T2Space S] [SigmaCompactSpace S] (hu : IsBorderedCurve J i u)
    {a : S → E →L[ℝ] V}
    (ha : ∀ w, IsSmoothAlong u w → ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ fun p => a p (w p))
    (haJ : ∀ p e, a p (structureAt J (u p) e) = Complex.I • a p e) (hai : ∀ p, Injective (a p)) :
    ∃ T : S → V →L[ℂ] V, ContMDiff (𝓡∂ 2) 𝓘(ℝ, V →L[ℂ] V) ∞ T ∧
      ∀ p, (∀ z, ∃ v, T p z = a p (curveDeriv (E := E) u p v)) ∧
        ∀ v, T p (a p (curveDeriv (E := E) u p v)) = a p (curveDeriv (E := E) u p v) := by
  have hd : ∀ p x, ∀ c : ℂ, a p (curveDeriv (E := E) u p (c.re • x + c.im • turn x)) =
      c • a p (curveDeriv (E := E) u p x) := fun p x c => by
    conv_rhs => rw [← Complex.re_add_im c, add_smul, mul_smul, ← haJ, ← hu.isHolomorphic]
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    rfl
  let t : S → Set (V →L[ℂ] V) := fun p => {T | (∀ z, ∃ v, T z = a p (curveDeriv (E := E) u p v)) ∧
    ∀ v, T (a p (curveDeriv (E := E) u p v)) = a p (curveDeriv (E := E) u p v)}
  have ht : ∀ p, Convex ℝ (t p) := by
    rintro p T ⟨h1, h2⟩ T' ⟨h3, h4⟩ r s hr hs hrs
    refine ⟨fun z => ?_, fun v => ?_⟩
    · obtain ⟨v, hv⟩ := h1 z
      obtain ⟨w, hw⟩ := h3 z
      refine ⟨r • v + s • w, ?_⟩
      show r • T z + s • T' z = _
      rw [hv, hw, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    · show r • T _ + s • T' _ = _
      rw [h2, h4, ← add_smul, hrs, one_smul]
  obtain ⟨T, hT⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓡∂ 2) (n := ⊤) ht fun p₀ => by
    obtain ⟨x, hx, hx₀⟩ := Manifold.exists_contMDiff_vectorField_apply_eq (I := 𝓡∂ 2) p₀
      (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))
    let s : S → V := fun p => a p (curveDeriv (E := E) u p (x p))
    have hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ s := ha _ (isSmoothAlong_curveDeriv hu.contMDiff hx)
    have hs₀ : s p₀ ≠ 0 := fun h => by
      have h1 : x p₀ = (0 : EuclideanSpace ℝ (Fin 2)) := hu.injective p₀ (hai p₀
        (h.trans (by rw [map_zero, map_zero])))
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) (hx₀.symm.trans h1)
    obtain ⟨θ, hθ⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hs₀
    have hc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p => θ (s p) :=
      (θ.restrictScalars ℝ).contDiff.contMDiff.comp hs
    refine ⟨{p | θ (s p) ≠ 0}, (isOpen_ne_fun hc.continuous continuous_const).mem_nhds hθ,
      fun p => (θ (s p))⁻¹ • ContinuousLinearMap.smulRightL ℂ V V θ (s p),
      contMDiffOn_complex_smul (fun p hp => ?_) ?_, fun p hp => ⟨fun z => ?_, fun v => ?_⟩⟩
    · exact ((contDiffAt_inv ℝ hp).contMDiffAt.comp p (hc p)).contMDiffWithinAt
    · exact (((ContinuousLinearMap.smulRightL ℂ V V θ).restrictScalars ℝ).contDiff.contMDiff.comp
        hs).contMDiffOn
    · exact ⟨_, ((smul_smul _ _ _).trans (hd p (x p) ((θ (s p))⁻¹ * θ z)).symm)⟩
    · have hx0 : x p ≠ (0 : EuclideanSpace ℝ (Fin 2)) := fun h => hp (by
        show θ (a p (curveDeriv (E := E) u p (x p))) = 0
        rw [h, map_zero, map_zero, map_zero])
      obtain ⟨r, q, rfl⟩ := exists_eq_smul_add_smul_turn hx0 v
      have h1 := hd p (x p) ⟨r, q⟩
      rw [h1]
      show (θ (s p))⁻¹ • θ ((⟨r, q⟩ : ℂ) • s p) • s p = (⟨r, q⟩ : ℂ) • s p
      rw [map_smul, smul_eq_mul, smul_smul, mul_left_comm, inv_mul_cancel₀ hp, mul_one]
  exact ⟨T, T.contMDiff, hT⟩

end BareCurves
