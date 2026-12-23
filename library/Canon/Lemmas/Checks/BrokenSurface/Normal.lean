/-
The normal of a projected surface completes positive frames of the surface.
-/
import Canon.Lemmas.SurfaceKnot.Contact
import Canon.Lemmas.SurfaceKnot.Parametrisation

/-!
# The normal of a broken surface diagram

The normal of the projection of a surface-knot is computed in one chart.  Here it is characterised
without charts: where the projection is an immersion, its positive multiples are the vectors
orthogonal to the projected surface that complete the image of a positive frame of the surface to
a positive frame of three-space.  It vanishes at the branch points and nowhere else.

## Main results

* `Checks.BrokenSurface.exists_eq_smul_normal_iff`: the characterisation, for any positive frame.
* `Checks.BrokenSurface.normal_ne_zero_iff`: the normal exists away from the branch points.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Module SurfaceKnot

noncomputable section

namespace Checks.BrokenSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M] (K : SurfaceKnot M)

/-- The differential of the projection read in the chart at a point is its differential as a map
of manifolds. -/
theorem mfderiv_shadow (a : M) :
    (mfderiv (𝓡 2) (𝓡 3) K.shadow a : E2 →L[ℝ] E3) = K.shadowDeriv a := by
  have h : MDifferentiableAt (𝓡 2) (𝓡 3) K.shadow a :=
    ((projection.contMDiff (n := ∞)).comp K.contMDiff a).mdifferentiableAt (by simp)
  simp [mfderiv, h, writtenInExtChartAt, Function.comp_def, shadowDeriv, localShadow]
  rfl

/-- The determinant of two vectors of the plane. -/
theorem det_basisFun_two (b : Fin 2 → E2) :
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det b = b 0 0 * b 1 1 - b 0 1 * b 1 0 := by
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply]
  ring

/-- The determinant of three vectors of space is the triple product. -/
theorem det_basisFun_three (b : Fin 3 → E3) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det b = ⟪cross₃ (b 0) (b 1), b 2⟫ := by
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, PiLp.inner_apply, Fin.sum_univ_three, cross₃_apply_zero,
    cross₃_apply_one, cross₃_apply_two]
  ring

/-- A vector orthogonal to two vectors is a multiple of their cross product. -/
theorem inner_cross₃_smul {u v n : E3} (hu : ⟪u, n⟫ = 0) (hv : ⟪v, n⟫ = 0) :
    ⟪cross₃ u v, cross₃ u v⟫ • n = ⟪cross₃ u v, n⟫ • cross₃ u v := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, cross₃_apply_zero, cross₃_apply_one,
    cross₃_apply_two, RCLike.inner_apply, conj_trivial] at *
  have key : ∀ i : Fin 3, 0 =
      (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * u i * (n 0 * u 0 + n 1 * u 1 + n 2 * u 2) -
      (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * (v i * (n 0 * u 0 + n 1 * u 1 + n 2 * u 2) +
        u i * (n 0 * v 0 + n 1 * v 1 + n 2 * v 2)) +
      (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * v i * (n 0 * v 0 + n 1 * v 1 + n 2 * v 2) := fun i => by
    rw [hu, hv]; ring
  ext i
  have := key i
  fin_cases i <;> simp [cross₃_apply_zero, cross₃_apply_one, cross₃_apply_two] at this ⊢ <;>
    linear_combination -this

open Classical in
/-- The determinant of a frame of the plane, times the sign of its orientation, is positive. -/
theorem sign_mul_pos (b : Basis (Fin 2) ℝ E2) :
    0 < (if b.orientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
      then (1 : ℝ) else -1) * (b 0 0 * b 1 1 - b 0 1 * b 1 0) := by
  rw [← det_basisFun_two b]
  set s : Basis (Fin 2) ℝ E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have key : b.orientation = s.orientation ↔ 0 < s.det b := by
    rw [eq_comm]; exact s.orientation_eq_iff_det_pos b
  split_ifs with h
  · rw [one_mul]; exact key.1 h
  · have := (s.isUnit_det b).ne_zero.lt_or_gt.resolve_right fun h' => h (key.2 h')
    linarith

/-- The normal is not zero exactly where the projection is an immersion: in general position it
exists at all points other than the branch points. -/
theorem normal_ne_zero_iff (a : M) : K.normal a ≠ 0 ↔ Function.Injective (K.shadowDeriv a) := by
  have h : K.chartSign a ≠ 0 := by unfold chartSign; split_ifs <;> norm_num
  rw [normal_eq_chartSign_smul, smul_ne_zero_iff, and_iff_right h, injective_iff_cross₃_ne_zero]

/-- **The normal completes positive frames.**  At a point of the surface where the projection is
an immersion let `b` be a positive frame of the surface.  A vector `n` of three-space is a
positive multiple of the normal exactly when it is orthogonal to the projected surface and the
images of the two vectors of `b`, followed by `n`, are a positive frame of three-space. -/
theorem exists_eq_smul_normal_iff {a : M} (ha : Function.Injective (K.shadowDeriv a))
    (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) a))
    (hb : b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡 2) a)
      (finCongr finrank_euclideanSpace_fin) (K.orientation.toFun a)) (n : E3) :
    (∃ r : ℝ, 0 < r ∧ n = r • K.normal a) ↔ (∀ v, ⟪K.shadowDeriv a v, n⟫ = 0) ∧
      ∃ c : Basis (Fin 3) ℝ E3, ⇑c = ![K.shadowDeriv a (b 0), K.shadowDeriv a (b 1), n] ∧
        c.orientation = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := by
  have hN := (normal_ne_zero_iff K a).2 ha
  obtain ⟨v, hv⟩ : ∃ v : E2, v = b 0 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : E2, w = b 1 := ⟨_, rfl⟩
  -- the images of the frame have the cross product of a positive multiple of the normal
  obtain ⟨d, hd, hcross⟩ : ∃ d : ℝ, 0 < d ∧
      cross₃ (K.shadowDeriv a v) (K.shadowDeriv a w) = d • K.normal a := by
    have hpos : 0 < K.chartSign a * (v 0 * w 1 - v 1 * w 0) := by
      subst hv hw
      rw [chartSign, ← hb]
      exact sign_mul_pos b
    refine ⟨_, hpos, ?_⟩
    have hs : K.chartSign a * K.chartSign a = 1 := by unfold chartSign; split_ifs <;> norm_num
    rw [E2.eq_sum_single v, E2.eq_sum_single w, map_add, map_add, map_smul, map_smul, map_smul,
      map_smul, cross₃_combination, normal_eq_chartSign_smul, smul_smul]
    congr 1
    simp
    linear_combination -(v 0 * w 1 - v 1 * w 0) * hs
  rw [← hv, ← hw]
  set D := K.shadowDeriv a
  set N := K.normal a
  set s : Basis (Fin 3) ℝ E3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hdet : s.det ![D v, D w, n] = d * ⟪N, n⟫ := by
    rw [det_basisFun_three]
    simp [hcross, real_inner_smul_left]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hpos : 0 < s.det ![D v, D w, r • N] := by
      rw [hdet, real_inner_smul_right]
      have := real_inner_self_pos.2 hN
      positivity
    obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det s).2 (isUnit_iff_ne_zero.2 hpos.ne')
    refine ⟨fun z => by rw [real_inner_smul_right, inner_shadowDeriv_normal, mul_zero],
      Basis.mk hli hsp.ge, Basis.coe_mk _ _, ?_⟩
    rw [eq_comm, s.orientation_eq_iff_det_pos, Basis.coe_mk]
    exact hpos
  · rintro ⟨hperp, c, hc, hor⟩
    rw [eq_comm, s.orientation_eq_iff_det_pos, hc, hdet] at hor
    have key := inner_cross₃_smul (hperp v) (hperp w)
    have hcc : 0 < ⟪cross₃ (D v) (D w), cross₃ (D v) (D w)⟫ := by
      rw [hcross]
      exact real_inner_self_pos.2 (smul_ne_zero hd.ne' hN)
    refine ⟨⟪cross₃ (D v) (D w), cross₃ (D v) (D w)⟫⁻¹ * (⟪cross₃ (D v) (D w), n⟫ * d), ?_, ?_⟩
    · have : 0 < ⟪cross₃ (D v) (D w), n⟫ := by rwa [hcross, real_inner_smul_left]
      positivity
    · rw [mul_smul, mul_smul, ← hcross, ← key, inv_smul_smul₀ hcc.ne']

end Checks.BrokenSurface
