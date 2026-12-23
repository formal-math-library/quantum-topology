/-
Two points of the great circle `y = 0` of the sphere, and the winding of the positive loops
around them.
-/
import Canon.Lemmas.CGP.SphereLoop

/-!
# Pairs of points of a great circle of the sphere

Two distinct points `a`, `b` of the great circle `y = 0` of the sphere `S²` of space span a line
of the plane `y = 0`, which meets the sphere at `a` and `b` only.  The affine function
`pairMap a b`, whose real part is the coordinate `y` and whose imaginary part is the signed
distance to this line in the plane, vanishes on the sphere exactly at `a` and `b`; its direction
is a map from the sphere minus the two points to the circle.  A loop that runs once, in the
positive sense, along the boundary of a disc around `b` winds once counterclockwise in this
direction; around `a` it winds once clockwise; around any other point, not at all.  For the poles
`(-1, 0, 0)` and `(1, 0, 0)` this is the longitude of `Canon.Lemmas.CGP.PolarLoop`.

## Main definitions and results

* `CGP.pairMap a b`: the affine function; `CGP.pairMap_eq_zero_iff`: its zeros on the sphere.
* `CGP.pairLongitude P ha hb hab haP hbP`: its direction, on the complement of a set `P`
  containing `a` and `b`.
* `CGP.IsPositiveLoopAround.winding_pairLongitude_right`, `…_left`, `…_of_ne`: the winding
  number of a positive loop around a point.
* `CGP.pairClass P ha hb hab haP hbP T hT t`: the class of the complement of `P`, relative to
  `T`, with the value `t` on the positive loops around `b` and `-t` around `a`.
* `CGP.anchoredClass P p h1 hp hP T hT t`: for points `p 0, …, p (n - 1)` of the great circle,
  the sum of the classes of the pairs `(p 0, p k)` with the values `t k`, `k ≠ 0`; its values
  `CGP.IsPositiveLoopAround.evalLoop_anchoredClass_of_ne_zero` and
  `CGP.IsPositiveLoopAround.evalLoop_anchoredClass_zero` on positive loops.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB

noncomputable section

namespace CGP

/-- The affine function of space attached to two points `a`, `b` of the plane `y = 0`: the
point `x = (x₀, x₁, x₂)` goes to the complex number with real part `x₁` and imaginary part
`((b₀ - a₀) (x₂ - a₂) - (b₂ - a₂) (x₀ - a₀)) / ‖b - a‖`, the signed distance from the line
through `a` and `b` of the projection of `x` to the plane.  It vanishes exactly on this line. -/
def pairMap (a b x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨x 1, ((b 0 - a 0) * (x 2 - a 2) - (b 2 - a 2) * (x 0 - a 0)) / ‖b - a‖⟩

/-- The linear part of the function of two points `a`, `b`: the vector `x` goes to the complex
number with real part `x₁` and imaginary part `((b₀ - a₀) x₂ - (b₂ - a₂) x₀) / ‖b - a‖`. -/
def pairLin (a b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (1 : Fin 3)).smulRight (1 : ℂ) +
    ((b 0 - a 0) / ‖b - a‖) • (EuclideanSpace.proj (2 : Fin 3)).smulRight Complex.I -
      ((b 2 - a 2) / ‖b - a‖) • (EuclideanSpace.proj (0 : Fin 3)).smulRight Complex.I

/-- The linear part of the function of two points, in coordinates. -/
theorem pairLin_apply (a b x : EuclideanSpace ℝ (Fin 3)) :
    pairLin a b x = ⟨x 1, ((b 0 - a 0) * x 2 - (b 2 - a 2) * x 0) / ‖b - a‖⟩ := by
  apply Complex.ext
  · simp [pairLin]
  · simp [pairLin]
    ring

/-- The function of two points is its linear part up to a constant. -/
theorem pairMap_eq_pairLin_add (a b x : EuclideanSpace ℝ (Fin 3)) :
    pairMap a b x = pairLin a b x + pairMap a b 0 := by
  rw [pairLin_apply, pairMap, pairMap]
  apply Complex.ext
  · simp
  · simp only [Complex.add_im, PiLp.zero_apply]
    ring

/-- The function of two points is continuous. -/
theorem continuous_pairMap (a b : EuclideanSpace ℝ (Fin 3)) : Continuous (pairMap a b) := by
  have h : pairMap a b = fun x => pairLin a b x + pairMap a b 0 :=
    funext (pairMap_eq_pairLin_add a b)
  rw [h]
  exact (pairLin a b).continuous.add continuous_const

/-- The derivative of the function of two points is its linear part. -/
theorem hasFDerivAt_pairMap (a b x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (pairMap a b) (pairLin a b) x := by
  have h : pairMap a b = fun x => pairLin a b x + pairMap a b 0 :=
    funext (pairMap_eq_pairLin_add a b)
  rw [h]
  exact (pairLin a b).hasFDerivAt.add_const _

/-- For the poles `(-1, 0, 0)` and `(1, 0, 0)` the function is the part `x₁ + i x₂` across the
first axis. -/
theorem pairMap_leftPole_rightPole (x : EuclideanSpace ℝ (Fin 3)) :
    pairMap leftPole.1 rightPole.1 x = transverse x := by
  have hn : ‖rightPole.1 - leftPole.1‖ = 2 := by
    have h : rightPole.1 - leftPole.1 = EuclideanSpace.single (0 : Fin 3) (2 : ℝ) := by
      ext i
      fin_cases i
      · simp [rightPole, leftPole]
        norm_num
      · simp [rightPole, leftPole]
      · simp [rightPole, leftPole]
    rw [h, PiLp.norm_single]
    norm_num
  rw [transverse_apply, pairMap, hn]
  apply Complex.ext
  · simp
  · simp [rightPole, leftPole]
    ring

/-- Two points of the unit circle and a third point of it on the line through them: the third
point is one of the two. -/
private theorem eq_or_eq_of_collinear {a0 a2 b0 b2 x0 x2 : ℝ} (ha : a0 ^ 2 + a2 ^ 2 = 1)
    (hb : b0 ^ 2 + b2 ^ 2 = 1) (hx : x0 ^ 2 + x2 ^ 2 = 1) (hne : ¬(a0 = b0 ∧ a2 = b2))
    (h : (b0 - a0) * (x2 - a2) = (b2 - a2) * (x0 - a0)) :
    (x0 = a0 ∧ x2 = a2) ∨ (x0 = b0 ∧ x2 = b2) := by
  set D : ℝ := (b0 - a0) ^ 2 + (b2 - a2) ^ 2 with hD
  set m : ℝ := (b0 - a0) * (x0 - a0) + (b2 - a2) * (x2 - a2) with hm
  have hD0 : D ≠ 0 := by
    intro h0
    have h1 : b0 - a0 = 0 := by nlinarith [sq_nonneg (b0 - a0), sq_nonneg (b2 - a2)]
    have h2 : b2 - a2 = 0 := by nlinarith [sq_nonneg (b0 - a0), sq_nonneg (b2 - a2)]
    exact hne ⟨by linarith, by linarith⟩
  have h1 : D * (x0 - a0) = (b0 - a0) * m := by linear_combination (-(b2 - a2)) * h
  have h2 : D * (x2 - a2) = (b2 - a2) * m := by linear_combination (b0 - a0) * h
  have h3 : 2 * (a0 * (b0 - a0) + a2 * (b2 - a2)) + D = 0 := by linear_combination hb - ha
  have h4 : 2 * (a0 * (x0 - a0) + a2 * (x2 - a2)) + ((x0 - a0) ^ 2 + (x2 - a2) ^ 2) = 0 := by
    linear_combination hx - ha
  have e1 : D * (a0 * (x0 - a0) + a2 * (x2 - a2)) =
      m * (a0 * (b0 - a0) + a2 * (b2 - a2)) := by
    linear_combination a0 * h1 + a2 * h2
  have e2 : D ^ 2 * ((x0 - a0) ^ 2 + (x2 - a2) ^ 2) = D * m ^ 2 := by
    linear_combination (D * (x0 - a0) + (b0 - a0) * m) * h1 +
      (D * (x2 - a2) + (b2 - a2) * m) * h2
  have h5 : D * (m * (m - D)) = 0 := by
    linear_combination D ^ 2 * h4 - 2 * D * e1 - e2 - D * m * h3
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left hD0) with h6 | h6
  · left
    rw [h6, mul_zero] at h1 h2
    exact ⟨by linarith [(mul_eq_zero.1 h1).resolve_left hD0],
      by linarith [(mul_eq_zero.1 h2).resolve_left hD0]⟩
  · right
    have h7 : m = D := by linarith
    rw [h7] at h1 h2
    have h8 : x0 - a0 = b0 - a0 := mul_left_cancel₀ hD0 (by linarith)
    have h9 : x2 - a2 = b2 - a2 := mul_left_cancel₀ hD0 (by linarith)
    exact ⟨by linarith, by linarith⟩

/-- The squares of the coordinates of a point of the sphere add up to `1`. -/
theorem sphere_sq_sum (z : (ClosedOrientedManifold.sphere 2).carrier) :
    z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq z.1
  rw [mem_sphere_zero_iff_norm.1 z.2, Fin.sum_univ_three] at h
  linarith

/-- On the sphere the function of two distinct points `a`, `b` of the great circle `y = 0`
vanishes at `a` and at `b` only. -/
theorem pairMap_eq_zero_iff {a b : (ClosedOrientedManifold.sphere 2).carrier}
    (ha : a.1 1 = 0) (hb : b.1 1 = 0) (hab : a ≠ b)
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    pairMap a.1 b.1 x.1 = 0 ↔ x = a ∨ x = b := by
  have hn : ‖b.1 - a.1‖ ≠ 0 := fun h =>
    hab (Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 h))).symm
  constructor
  · intro h
    have h1 : x.1 1 = 0 := congrArg Complex.re h
    have h2 : (b.1 0 - a.1 0) * (x.1 2 - a.1 2) = (b.1 2 - a.1 2) * (x.1 0 - a.1 0) := by
      have h3 : ((b.1 0 - a.1 0) * (x.1 2 - a.1 2) - (b.1 2 - a.1 2) * (x.1 0 - a.1 0)) /
          ‖b.1 - a.1‖ = 0 := congrArg Complex.im h
      rcases div_eq_zero_iff.1 h3 with h4 | h4
      · linarith
      · exact absurd h4 hn
    have hane : ¬(a.1 0 = b.1 0 ∧ a.1 2 = b.1 2) := fun hh => hab (Subtype.ext (by
      ext i
      fin_cases i
      · exact hh.1
      · exact ha.trans hb.symm
      · exact hh.2))
    have hA := sphere_sq_sum a
    have hB := sphere_sq_sum b
    have hX := sphere_sq_sum x
    rw [ha] at hA
    rw [hb] at hB
    rw [h1] at hX
    rcases eq_or_eq_of_collinear (by linarith) (by linarith) (by linarith) hane h2 with
      ⟨h5, h6⟩ | ⟨h5, h6⟩
    · left
      apply Subtype.ext
      ext i
      fin_cases i
      · exact h5
      · exact h1.trans ha.symm
      · exact h6
    · right
      apply Subtype.ext
      ext i
      fin_cases i
      · exact h5
      · exact h1.trans hb.symm
      · exact h6
  · rintro (rfl | rfl)
    · apply Complex.ext <;> simp [pairMap, ha]
    · apply Complex.ext
      · simp [pairMap, hb]
      · simp only [pairMap, Complex.zero_im]
        rw [div_eq_zero_iff]
        left
        ring

variable {P : Set (ClosedOrientedManifold.sphere 2).carrier}
  {a b : (ClosedOrientedManifold.sphere 2).carrier}

/-- The direction of the function of two distinct points `a`, `b` of the great circle `y = 0`,
on the complement of a set `P` that contains them: a map to the unit circle. -/
def pairLongitude (P : Set (ClosedOrientedManifold.sphere 2).carrier) (ha : a.1 1 = 0)
    (hb : b.1 1 = 0) (hab : a ≠ b) (haP : a ∈ P) (hbP : b ∈ P) : C(↥Pᶜ, Circle) :=
  Circle.unitVectorMap (fun x : ↥Pᶜ => pairMap a.1 b.1 x.1.1)
    ((continuous_pairMap a.1 b.1).comp (continuous_subtype_val.comp continuous_subtype_val))
    (fun x h => x.2 (by
      rcases (pairMap_eq_zero_iff ha hb hab x.1).1 h with h | h
      · rw [h]; exact haP
      · rw [h]; exact hbP))

/-- For the poles `(-1, 0, 0)` and `(1, 0, 0)` the direction is the longitude. -/
theorem pairLongitude_leftPole_rightPole (hR : rightPole ∈ P) (hL : leftPole ∈ P) :
    pairLongitude P leftPole_one rightPole_one rightPole_ne_leftPole.symm hL hR =
      longitude P hR hL := by
  refine ContinuousMap.ext fun x => ?_
  simp only [pairLongitude, longitude, Circle.unitVectorMap_apply]
  exact Circle.unitVector_congr (pairMap_leftPole_rightPole x.1.1) _ _


section Disc

variable {e : EuclideanSpace ℝ (Fin 2) → (ClosedOrientedManifold.sphere 2).carrier}

/-- The determinant of three vectors of space, in coordinates. -/
theorem det_cons_eq (q u v : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (Fin.cons q ![u, v]) =
      q 0 * (u 1 * v 2 - u 2 * v 1) - q 1 * (u 0 * v 2 - u 2 * v 0) +
        q 2 * (u 0 * v 1 - u 1 * v 0) := by
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply]
  ring

/-- The inner product of two vectors of space, in coordinates. -/
theorem inner_eq_sum_three (x y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp
  ring

/-- The derivative of a smooth map of the plane into the sphere, read in space, takes values
orthogonal to the position vector. -/
theorem inner_fderiv_sphere (hes : ContDiff ℝ ∞ fun y => (e y).1)
    (x z : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (e x).1 (fderiv ℝ (fun y => (e y).1) x z) = 0 := by
  have hD : HasFDerivAt (fun y => (e y).1) (fderiv ℝ (fun y => (e y).1) x) x :=
    (hes.differentiable (by norm_num) x).hasFDerivAt
  have h1 := hD.norm_sq
  have h2 : (fun y => ‖(e y).1‖ ^ 2) = fun _ => (1 : ℝ) := funext fun y => by
    rw [mem_sphere_zero_iff_norm.1 (e y).2]
    norm_num
  rw [h2] at h1
  have h3 := h1.unique (hasFDerivAt_const (1 : ℝ) x)
  have h4 := congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => A z) h3
  simpa using h4

/-- For two vectors `u`, `v` orthogonal to a unit vector `q`, the determinant of a vector `d` of
the plane `y = 0` followed by `u` and `v` is the determinant of `q`, `u`, `v` times the inner
product of `d` and `q`. -/
private theorem det_eq_inner_mul_det {d0 d2 q0 q1 q2 u0 u1 u2 v0 v1 v2 : ℝ}
    (hq : q0 ^ 2 + q1 ^ 2 + q2 ^ 2 = 1) (hu : q0 * u0 + q1 * u1 + q2 * u2 = 0)
    (hv : q0 * v0 + q1 * v1 + q2 * v2 = 0) :
    u1 * (d0 * v2 - d2 * v0) - (d0 * u2 - d2 * u0) * v1 =
      (d0 * q0 + d2 * q2) *
        (q0 * (u1 * v2 - u2 * v1) - q1 * (u0 * v2 - u2 * v0) + q2 * (u0 * v1 - u1 * v0)) := by
  linear_combination (-(d0 * (u1 * v2 - u2 * v1) + d2 * (u0 * v1 - u1 * v0))) * hq +
    (d0 * (q1 * v2 - q2 * v1) + d2 * (q0 * v1 - q1 * v0)) * hu +
    (d0 * (u1 * q2 - u2 * q1) + d2 * (u0 * q1 - u1 * q0)) * hv

/-- A disc of the sphere around one of two distinct points `a`, `b` of the great circle `y = 0`,
which meets a set `P` containing them only at its centre `q`, read through the function of `a`
and `b`: a continuous map `h` of the complex line which vanishes in the closed unit disc only at
the origin and is differentiable at the origin, with a derivative whose determinant is that of
the position vector of the centre followed by the partial derivatives of the disc, times
`⟨b - a, q⟩ / ‖b - a‖`. -/
theorem exists_pair_disc {a b : (ClosedOrientedManifold.sphere 2).carrier}
    {P : Set (ClosedOrientedManifold.sphere 2).carrier} (ha : a.1 1 = 0) (hb : b.1 1 = 0)
    (hab : a ≠ b) (haP : a ∈ P) (hbP : b ∈ P) (he : Topology.IsOpenEmbedding e)
    (hes : ContMDiff (𝓡 2) (𝓡 2) ∞ e) {q : (ClosedOrientedManifold.sphere 2).carrier}
    (hq : q = a ∨ q = b) (he0 : e 0 = q) (heP : e '' Metric.closedBall 0 1 ∩ P = {q}) :
    ∃ (h : ℂ → ℂ) (A : ℂ →L[ℝ] ℂ), Continuous h ∧ h 0 = 0 ∧
      (∀ w, w ≠ 0 → ‖w‖ ≤ 1 → h w ≠ 0) ∧ HasFDerivAt h A 0 ∧
      (∀ w, h w = pairMap a.1 b.1 (e (toPlane w)).1) ∧
      (A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re =
        inner ℝ (b.1 - a.1) q.1 / ‖b.1 - a.1‖ *
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
            (Fin.cons (e 0).1 fun j : Fin 2 =>
              fderiv ℝ (fun y => (e y).1) 0 (EuclideanSpace.single j (1 : ℝ))) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hsm : ContDiff ℝ ∞ (fun y => (e y).1) :=
    contMDiff_iff_contDiff.1
      ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (2 + 1))) (n := 2)).comp hes)
  have hD : HasFDerivAt (fun y => (e y).1) (fderiv ℝ (fun y => (e y).1) 0) (toPlane 0) := by
    rw [map_zero]
    exact (hsm.differentiable (by norm_num) 0).hasFDerivAt
  refine ⟨fun w => pairMap a.1 b.1 (e (toPlane w)).1,
    (pairLin a.1 b.1).comp ((fderiv ℝ (fun y => (e y).1) 0).comp
      (toPlane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))),
    (continuous_pairMap a.1 b.1).comp (hsm.continuous.comp toPlane.continuous), ?_, ?_, ?_,
    fun w => rfl, ?_⟩
  · change pairMap a.1 b.1 (e (toPlane 0)).1 = 0
    rw [map_zero, he0, pairMap_eq_zero_iff ha hb hab]
    exact hq
  · intro w hw hw1 h0
    have hmem : e (toPlane w) ∈ e '' Metric.closedBall 0 1 ∩ P := by
      refine ⟨⟨toPlane w, ?_, rfl⟩, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_toPlane]
        exact hw1
      · rcases (pairMap_eq_zero_iff ha hb hab _).1 h0 with h | h
        · rw [h]; exact haP
        · rw [h]; exact hbP
    rw [heP] at hmem
    have h1 : toPlane w = 0 := he.injective ((Set.mem_singleton_iff.1 hmem).trans he0.symm)
    exact hw (toPlane.injective (h1.trans (map_zero toPlane).symm))
  · exact (hasFDerivAt_pairMap a.1 b.1 _).comp 0 (hD.comp 0 toPlane.hasFDerivAt)
  · have h1 : (fun j : Fin 2 => fderiv ℝ (fun y => (e y).1) 0 (EuclideanSpace.single j (1 : ℝ))) =
        ![fderiv ℝ (fun y => (e y).1) 0 (toPlane 1), fderiv ℝ (fun y => (e y).1) 0
          (toPlane Complex.I)] := by
      funext j
      fin_cases j
      · change _ = fderiv ℝ (fun y => (e y).1) 0 (toPlane 1)
        rw [toPlane_one]
        rfl
      · change _ = fderiv ℝ (fun y => (e y).1) 0 (toPlane Complex.I)
        rw [toPlane_I]
        rfl
    have hu := inner_fderiv_sphere hsm 0 (toPlane 1)
    have hv := inner_fderiv_sphere hsm 0 (toPlane Complex.I)
    rw [he0, inner_eq_sum_three] at hu hv
    have hq1 := sphere_sq_sum q
    have hd : inner ℝ (b.1 - a.1) q.1 =
        (b.1 0 - a.1 0) * q.1 0 + (b.1 2 - a.1 2) * q.1 2 := by
      rw [inner_eq_sum_three]
      simp only [PiLp.sub_apply, ha, hb]
      ring
    rw [h1, he0, det_cons_eq, hd]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, pairLin_apply]
    have key := det_eq_inner_mul_det (d0 := b.1 0 - a.1 0) (d2 := b.1 2 - a.1 2) hq1 hu hv
    have hn : ‖b.1 - a.1‖ ≠ 0 := fun h =>
      hab (Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 h))).symm
    field_simp
    linear_combination key

/-- The value of the function of `a` and `b` at the point of a loop on the boundary of a disc is
a positive multiple of its direction. -/
theorem exists_pos_mul_pairLongitude {a b : (ClosedOrientedManifold.sphere 2).carrier}
    {P : Set (ClosedOrientedManifold.sphere 2).carrier} (ha : a.1 1 = 0) (hb : b.1 1 = 0)
    (hab : a ≠ b) (haP : a ∈ P) (hbP : b ∈ P) {y : ↥Pᶜ} (γ : Path y y)
    (hγ : ∀ t : unitInterval, (γ t : (ClosedOrientedManifold.sphere 2).carrier) =
      e !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)])
    {h : ℂ → ℂ} (hh : ∀ w, h w = pairMap a.1 b.1 (e (toPlane w)).1) (s : unitInterval) :
    ∃ c : ℝ, 0 < c ∧ h (Complex.exp (2 * Real.pi * s * Complex.I)) =
      c * ((γ.map (pairLongitude P ha hb hab haP hbP).continuous) s : ℂ) := by
  rw [hh, toPlane_exp, ← hγ s]
  have hne : pairMap a.1 b.1 (γ s).1.1 ≠ 0 := fun h0 => (γ s).2 (by
    rcases (pairMap_eq_zero_iff ha hb hab _).1 h0 with h | h
    · rw [h]; exact haP
    · rw [h]; exact hbP)
  exact ⟨‖pairMap a.1 b.1 (γ s).1.1‖, norm_pos_iff.2 hne, Circle.norm_mul_unitVector _ hne⟩

/-- The inner product of two distinct unit vectors is less than `1`. -/
theorem inner_lt_one_of_ne {a b : (ClosedOrientedManifold.sphere 2).carrier} (hab : a ≠ b) :
    inner ℝ a.1 b.1 < 1 := by
  have h1 : 0 < ‖a.1 - b.1‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h => hab (Subtype.ext h))) 2
  rw [@norm_sub_sq_real, mem_sphere_zero_iff_norm.1 a.2, mem_sphere_zero_iff_norm.1 b.2] at h1
  linarith

end Disc

/-- **Around the second point a positive loop winds once counterclockwise.** -/
theorem IsPositiveLoopAround.winding_pairLongitude_right (ha : a.1 1 = 0) (hb : b.1 1 = 0)
    (hab : a ≠ b) (haP : a ∈ P) (hbP : b ∈ P) {y : ↥Pᶜ} {γ : Path y y}
    (h : IsPositiveLoopAround (ClosedOrientedManifold.sphere 2) P b γ) :
    Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (γ.map (pairLongitude P ha hb hab haP hbP).continuous))) =
        Multiplicative.ofAdd 1 := by
  obtain ⟨e, he, hes, heo, he0, heP, heγ⟩ := h
  obtain ⟨h, A, hc, h0, hne, hA, hh, hdet⟩ :=
    exists_pair_disc ha hb hab haP hbP he hes (Or.inr rfl) he0 heP
  have hpos := (Manifold.preservesAt_euclidean_sphereOrientation_iff 2
    (hes.mdifferentiableAt (by norm_num))).1 (heo 0)
  have hn : 0 < ‖b.1 - a.1‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h => hab (Subtype.ext h).symm)
  have hin : 0 < inner ℝ (b.1 - a.1) b.1 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 b.2]
    linarith [inner_lt_one_of_ne hab]
  exact Circle.winding_of_hasFDerivAt_pos hc h0 hne hA
    (hdet ▸ mul_pos (div_pos hin hn) hpos) _
    (exists_pos_mul_pairLongitude ha hb hab haP hbP γ heγ hh)

/-- **Around the first point a positive loop winds once clockwise.** -/
theorem IsPositiveLoopAround.winding_pairLongitude_left (ha : a.1 1 = 0) (hb : b.1 1 = 0)
    (hab : a ≠ b) (haP : a ∈ P) (hbP : b ∈ P) {y : ↥Pᶜ} {γ : Path y y}
    (h : IsPositiveLoopAround (ClosedOrientedManifold.sphere 2) P a γ) :
    Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (γ.map (pairLongitude P ha hb hab haP hbP).continuous))) =
        Multiplicative.ofAdd (-1) := by
  obtain ⟨e, he, hes, heo, he0, heP, heγ⟩ := h
  obtain ⟨h, A, hc, h0, hne, hA, hh, hdet⟩ :=
    exists_pair_disc ha hb hab haP hbP he hes (Or.inl rfl) he0 heP
  have hpos := (Manifold.preservesAt_euclidean_sphereOrientation_iff 2
    (hes.mdifferentiableAt (by norm_num))).1 (heo 0)
  have hn : 0 < ‖b.1 - a.1‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h => hab (Subtype.ext h).symm)
  have hin : inner ℝ (b.1 - a.1) a.1 < 0 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 a.2,
      real_inner_comm]
    linarith [inner_lt_one_of_ne hab]
  exact Circle.winding_of_hasFDerivAt_neg hc h0 hne hA
    (hdet ▸ mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hin hn) hpos) _
    (exists_pos_mul_pairLongitude ha hb hab haP hbP γ heγ hh)

/-- **Around a third point a positive loop does not wind.** -/
theorem IsPositiveLoopAround.winding_pairLongitude_of_ne (ha : a.1 1 = 0) (hb : b.1 1 = 0)
    (hab : a ≠ b) (haP : a ∈ P) (hbP : b ∈ P)
    {x : (ClosedOrientedManifold.sphere 2).carrier} (hxa : x ≠ a) (hxb : x ≠ b)
    {y : ↥Pᶜ} {γ : Path y y}
    (h : IsPositiveLoopAround (ClosedOrientedManifold.sphere 2) P x γ) :
    Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (γ.map (pairLongitude P ha hb hab haP hbP).continuous))) =
        Multiplicative.ofAdd 0 := by
  obtain ⟨e, he, -, -, -, heP, heγ⟩ := h
  have hne : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      pairMap a.1 b.1 (e w).1 ≠ 0 := by
    intro w hw h0
    have hpole := (pairMap_eq_zero_iff ha hb hab _).1 h0
    have hmem : e w ∈ e '' Metric.closedBall 0 1 ∩ P := by
      refine ⟨⟨w, hw, rfl⟩, ?_⟩
      rcases hpole with h | h
      · rw [h]; exact haP
      · rw [h]; exact hbP
    rw [heP] at hmem
    rcases hpole with h | h
    · exact hxa ((Set.mem_singleton_iff.1 hmem).symm.trans h)
    · exact hxb ((Set.mem_singleton_iff.1 hmem).symm.trans h)
  let u : unitInterval × unitInterval → EuclideanSpace ℝ (Fin 2) := fun p =>
    (p.1 : ℝ) • !₂[Real.cos (2 * Real.pi * p.2), Real.sin (2 * Real.pi * p.2)]
  have hu : Continuous u := by
    refine (continuous_subtype_val.comp continuous_fst).smul
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i
    · exact Real.continuous_cos.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
    · exact Real.continuous_sin.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
  have hu1 : ∀ p, u p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro p
    have hn : ‖(!₂[Real.cos (2 * Real.pi * p.2), Real.sin (2 * Real.pi * p.2)] :
        EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.cos_sq_add_sin_sq]
    rw [mem_closedBall_zero_iff, norm_smul, hn, mul_one, Real.norm_eq_abs,
      abs_of_nonneg p.1.2.1]
    exact p.1.2.2
  let K : C(unitInterval × unitInterval, Circle) :=
    Circle.unitVectorMap (fun p => pairMap a.1 b.1 (e (u p)).1)
      ((continuous_pairMap a.1 b.1).comp
        (continuous_subtype_val.comp (he.continuous.comp hu)))
      (fun p => hne _ (hu1 p))
  have hKu : ∀ p p', u p = u p' → K p = K p' := fun p p' h =>
    Circle.unitVector_congr (by rw [h]) (hne _ (hu1 p)) (hne _ (hu1 p'))
  have hK : ∀ r, K (r, 0) = K (r, 1) := fun r => hKu _ _ (by simp [u])
  have key := Circle.fundamentalGroupEquiv_eq_of_freeHomotopy K hK (Path.refl (K (0, 0)))
    (γ.map (pairLongitude P ha hb hab haP hbP).continuous)
    (fun s => hKu (0, 0) (0, s) (by simp [u]))
    (fun s => by
      have h1 : u (1, s) = !₂[Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)] := by
        simp [u]
      have h2 : pairMap a.1 b.1 (γ s).1.1 = pairMap a.1 b.1 (e (u (1, s))).1 := by
        rw [h1, ← heγ s]
      exact Circle.unitVector_congr h2 (h2 ▸ hne _ (hu1 (1, s))) (hne _ (hu1 (1, s))))
  rw [← key]
  exact map_one _

section Class

universe v

variable {A : Type v} [AddCommGroup A]

/-- The class, relative to a subset `T` with at most one point, of the complement of a set `P`
of points of the sphere containing two distinct points `a`, `b` of the great circle `y = 0`,
which takes the value `t` on the loops that wind once counterclockwise in the direction of the
function of `a` and `b`: the pull-back along this direction of the class of the circle of value
`t`. -/
def pairClass (P : Set (ClosedOrientedManifold.sphere 2).carrier) (ha : a.1 1 = 0)
    (hb : b.1 1 = 0) (hab : a ≠ b) (haP : a ∈ P) (hbP : b ∈ P) (T : Set ↥Pᶜ)
    (hT : T.Subsingleton) (t : A) : relativeCohomology ℤ ↥Pᶜ A T 1 :=
  windingClass ℤ (pairLongitude P ha hb hab haP hbP) T hT t

variable (ha : a.1 1 = 0) (hb : b.1 1 = 0) (hab : a ≠ b) (haP : a ∈ P) (hbP : b ∈ P)
  (T : Set ↥Pᶜ) (hT : T.Subsingleton) (t : A)

/-- The class of the pair takes the value `t` on the positive loops around the second point. -/
theorem IsPositiveLoopAround.evalLoop_pairClass_right {y : ↥Pᶜ} {γ : Path y y}
    (h : IsPositiveLoopAround (ClosedOrientedManifold.sphere 2) P b γ) :
    relativeCohomology.evalLoop ℤ A T γ (pairClass P ha hb hab haP hbP T hT t) = t := by
  rw [pairClass, evalLoop_windingClass, h.winding_pairLongitude_right ha hb hab haP hbP]
  exact one_zsmul t

/-- The class of the pair takes the value `-t` on the positive loops around the first point. -/
theorem IsPositiveLoopAround.evalLoop_pairClass_left {y : ↥Pᶜ} {γ : Path y y}
    (h : IsPositiveLoopAround (ClosedOrientedManifold.sphere 2) P a γ) :
    relativeCohomology.evalLoop ℤ A T γ (pairClass P ha hb hab haP hbP T hT t) = -t := by
  rw [pairClass, evalLoop_windingClass, h.winding_pairLongitude_left ha hb hab haP hbP]
  exact neg_one_zsmul t

/-- The class of the pair vanishes on the positive loops around a third point. -/
theorem IsPositiveLoopAround.evalLoop_pairClass_of_ne
    {x : (ClosedOrientedManifold.sphere 2).carrier} (hxa : x ≠ a) (hxb : x ≠ b)
    {y : ↥Pᶜ} {γ : Path y y}
    (h : IsPositiveLoopAround (ClosedOrientedManifold.sphere 2) P x γ) :
    relativeCohomology.evalLoop ℤ A T γ (pairClass P ha hb hab haP hbP T hT t) = 0 := by
  rw [pairClass, evalLoop_windingClass,
    h.winding_pairLongitude_of_ne ha hb hab haP hbP hxa hxb]
  exact zero_zsmul t

/-- The class of the pair with the value `0` is zero. -/
theorem pairClass_zero : pairClass P ha hb hab haP hbP T hT (0 : A) = 0 := by
  have h0 : circleCochain A (0 : A) = 0 := by
    funext e
    simp [circleCochain, SingularCochain.homCochain, SingularCochain.conjValue, windingHom]
  rw [pairClass, windingClass, Submodule.Quotient.mk_eq_zero]
  simp only [h0, map_zero]
  exact Submodule.zero_mem _

/-- For the poles `(-1, 0, 0)` and `(1, 0, 0)` the class of the pair is the polar class. -/
theorem pairClass_leftPole_rightPole (hR : rightPole ∈ P) (hL : leftPole ∈ P) :
    pairClass P leftPole_one rightPole_one rightPole_ne_leftPole.symm hL hR T hT t =
      polarClass P hR hL T hT t := by
  rw [pairClass, polarClass, pairLongitude_leftPole_rightPole hR hL]

/-- The class, relative to a subset `T` with at most one point, of the complement of a set `P`
of points of the sphere containing distinct points `p 0, …, p (n - 1)` of the great circle
`y = 0`, given by values `t k`: the sum over `k ≠ 0` of the classes of the pairs `(p 0, p k)`
with the values `t k`.  It takes the value `t k` on the positive loops around `p k`, `k ≠ 0`, and
minus the sum of these values on the positive loops around `p 0`; the value `t 0` is not
used. -/
def anchoredClass (P : Set (ClosedOrientedManifold.sphere 2).carrier) {n : ℕ}
    (p : Fin n → (ClosedOrientedManifold.sphere 2).carrier) (h1 : ∀ k, (p k).1 1 = 0)
    (hp : Function.Injective p) (hP : ∀ k, p k ∈ P) (T : Set ↥Pᶜ) (hT : T.Subsingleton)
    (t : Fin n → A) : relativeCohomology ℤ ↥Pᶜ A T 1 :=
  ∑ k : Fin n, if h : (k : ℕ) = 0 then 0 else
    pairClass P (h1 ⟨0, k.pos⟩) (h1 k) (fun e => h (congrArg Fin.val (hp e)).symm)
      (hP ⟨0, k.pos⟩) (hP k) T hT (t k)

variable {n : ℕ} (p : Fin n → (ClosedOrientedManifold.sphere 2).carrier)
  (h1 : ∀ k, (p k).1 1 = 0) (hp : Function.Injective p) (hP : ∀ k, p k ∈ P) (t' : Fin n → A)

/-- The anchored class takes the value `t k` on the positive loops around `p k`, `k ≠ 0`. -/
theorem IsPositiveLoopAround.evalLoop_anchoredClass_of_ne_zero (k : Fin n) (hk : (k : ℕ) ≠ 0)
    {y : ↥Pᶜ} {γ : Path y y}
    (h : IsPositiveLoopAround (ClosedOrientedManifold.sphere 2) P (p k) γ) :
    relativeCohomology.evalLoop ℤ A T γ (anchoredClass P p h1 hp hP T hT t') = t' k := by
  rw [anchoredClass, map_sum, Finset.sum_eq_single k]
  · rw [dif_neg hk]
    exact h.evalLoop_pairClass_right _ _ _ _ _ T hT (t' k)
  · intro j _ hjk
    by_cases hj : (j : ℕ) = 0
    · rw [dif_pos hj, map_zero]
    · rw [dif_neg hj]
      exact h.evalLoop_pairClass_of_ne _ _ _ _ _ T hT (t' j)
        (fun e => hk (congrArg Fin.val (hp e))) (fun e => hjk (hp e).symm)
  · intro hk'
    exact absurd (Finset.mem_univ k) hk'

/-- The anchored class takes, on the positive loops around `p 0`, minus the sum of the values
`t k`, `k ≠ 0`. -/
theorem IsPositiveLoopAround.evalLoop_anchoredClass_zero (k : Fin n) (hk : (k : ℕ) = 0)
    {y : ↥Pᶜ} {γ : Path y y}
    (h : IsPositiveLoopAround (ClosedOrientedManifold.sphere 2) P (p k) γ) :
    relativeCohomology.evalLoop ℤ A T γ (anchoredClass P p h1 hp hP T hT t') =
      -∑ j : Fin n, if (j : ℕ) = 0 then 0 else t' j := by
  rw [anchoredClass, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : (j : ℕ) = 0
  · rw [dif_pos hj, if_pos hj, map_zero, neg_zero]
  · rw [dif_neg hj, if_neg hj]
    obtain rfl : k = ⟨0, j.pos⟩ := Fin.ext hk
    exact h.evalLoop_pairClass_left _ _ _ _ _ T hT (t' j)

end Class

end CGP
