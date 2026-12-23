/-
Tests for the standard decorated spheres `S²_U`.
-/
import Canon.CGP.StandardSphere
import Canon.CGP.TypicalSphere
import Canon.Lemmas.CGP.MarkedSphere
import Canon.Lemmas.CGP.PlaneChart
import Canon.Lemmas.CGP.TwoPointSphere
import Canon.Lemmas.QuantumGroup.TypicalDegree

/-!
# Tests for `CGP.DecoratedSurface.IsStandardSphere`

* The chart: the points given by complex numbers are unit vectors; at every scale the number `1`
  is the point `(-1, 0, 0)`, and at the scale `s` the number `1 + 2 / s` is the point
  `(1, 0, 0)`; at the scale `1` the numbers `2`, `3` and `2 + i` are the points `(0, 0, 1)`,
  `(1, 0, 0)` and `(0, 1, 0)`; the real numbers are points of the great circle `y = 0`; the
  stereographic projection from `(0, 0, -1)` of the point given by `z` is `s (z - 1) - 1`, so
  that distinct numbers are distinct points, and the points given by complex numbers are all
  the points but `(0, 0, -1)`, the point `∞`; the chart is smooth and preserves orientation, and
  does not reverse it; the image of the positive imaginary direction at a real number is a
  positive multiple of the vector `(0, 1, 0)`.
* The places: the scale is `2` for two terms, `1` for three, `2 / (n - 1)` for `n ≥ 2`; the
  first point is `(-1, 0, 0)`, the last of `n ≥ 2` is `(1, 0, 0)`, the middle one of three is
  `(0, 0, 1)`, and all lie on the half `z ≥ 0` of the great circle `y = 0`; the framing
  `(0, 1, 0)` is a positive multiple of the image of the positive imaginary direction, and it
  is the only tangent vector at its point with the image `(0, 1, 0)` in space.
* The class: on every positive loop around `p_k` it takes the value `-ε_k d_k`, so the sphere
  `S²_U` is compatible with its colours at every meridian.
* Examples: `S²_U` exists for all homogeneous `U_k` whose degrees add up, with the signs, to
  zero, for instance for `((V_α, +), (V_β, +), (V_{α+β+r-1}, -))`; the sphere with a positive
  point at `(-1, 0, 0)` and a negative point at `(1, 0, 0)`, both coloured by a module `V` and
  framed by `(0, 1, 0)`, is the sphere `S²_{((V, +), (V, -))}`; the sphere `Ŝ_0` is the sphere
  `S²_{((V_0, +), (V_0, -))}` and, for `k ≠ 0`, the sphere `Ŝ_k` is the sphere
  `S²_{((V_0, +), (σ^k, +), (V_0, -))}`, as the source defines them; the sphere without marked
  points is the sphere `S²_∅`.
* Non-examples: the empty surface; the two-point sphere for the signs `(+, +)` and for the signs
  `(-, +)`; the two-point sphere with the framings `(0, -1, 0)`; the two-point sphere with the
  base point `(0, 0, 1)`; the sphere `Ŝ_k` with `k ≠ 0` for the sequence `((V_0, +), (V_0, -))`
  of `Ŝ_0`; no sphere at all for one point coloured by a module `V_α` of non-zero degree.
* Properties: the surface is the sphere with the zero Lagrangian subspace and the base point
  `(0, 0, -1)`; there are as many marked points as terms of `U`, at distinct positions, all
  framed by `(0, 1, 0)`, the first of them at `(-1, 0, 0)`; the sequence `U` is determined by
  the sphere, and the sphere by the sequence when each module has one degree only, as the
  modules `V_α` have; the sphere `S²_{((V_α, +), (V_α, -))}` is a sphere `S_α`.
-/

namespace CGP.StandardSphereSanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 CGP.DecoratedSurface

/-! ### The chart -/

theorem single_zero_eq (c : ℝ) :
    (EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 3)) = !₂[c, 0, 0] := by
  ext i
  fin_cases i <;> simp

theorem single_one_eq (c : ℝ) :
    (EuclideanSpace.single 1 c : EuclideanSpace ℝ (Fin 3)) = !₂[0, c, 0] := by
  ext i
  fin_cases i <;> simp

theorem single_two_eq (c : ℝ) :
    (EuclideanSpace.single 2 c : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, c] := by
  ext i
  fin_cases i <;> simp

/-- The points given by the complex numbers are points of the unit sphere of space. -/
theorem norm_planeVector (s : ℝ) (z : ℂ) : ‖IsStandardSphere.planeVector s z‖ = 1 := by
  rw [IsStandardSphere.planeVector_eq, norm_stereoVector]

/-- Value. At every scale the complex number `1` is the point `(-1, 0, 0)` of the sphere. -/
theorem planeVector_one (s : ℝ) : IsStandardSphere.planeVector s 1 = !₂[-1, 0, 0] := by
  rw [IsStandardSphere.planeVector_eq, ← single_zero_eq, ← stereoVector_neg_one_zero]
  simp

/-- Value. At the scale `s ≠ 0` the complex number `1 + 2 / s` is the point `(1, 0, 0)` of the
sphere: it is the number `2` at the scale `2` and the number `3` at the scale `1`. -/
theorem planeVector_one_add_two_div {s : ℝ} (hs : s ≠ 0) :
    IsStandardSphere.planeVector s (1 + 2 / s) = !₂[1, 0, 0] := by
  have h : ((1 : ℂ) + 2 / (s : ℂ)) = ((1 + 2 / s : ℝ) : ℂ) := by push_cast; rfl
  rw [h, IsStandardSphere.planeVector_eq, ← single_zero_eq, ← stereoVector_one_zero,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero]
  congr 1
  field_simp
  ring

/-- Value. At the scale `1` the complex number `2` is the point `(0, 0, 1)` of the sphere. -/
theorem planeVector_one_two : IsStandardSphere.planeVector 1 2 = !₂[0, 0, 1] := by
  rw [IsStandardSphere.planeVector_eq, ← single_two_eq, ← stereoVector_zero_zero]
  norm_num

/-- Value. At the scale `1` the complex number `2 + i` is the point `(0, 1, 0)` of the sphere:
the upper half plane is the half `y > 0` of the sphere. -/
theorem planeVector_one_two_add_I :
    IsStandardSphere.planeVector 1 (2 + Complex.I) = !₂[0, 1, 0] := by
  rw [IsStandardSphere.planeVector_eq, ← single_one_eq, ← stereoVector_zero_one]
  norm_num

/-- Value. The real number `x` is the point `(2a, 0, 1 - a²) / (1 + a²)` of the great circle
`y = 0`, where `a = s (x - 1) - 1`. -/
theorem planeVector_ofReal (s x : ℝ) :
    IsStandardSphere.planeVector s x =
      !₂[2 * (s * (x - 1) - 1) / (1 + (s * (x - 1) - 1) ^ 2), 0,
        (1 - (s * (x - 1) - 1) ^ 2) / (1 + (s * (x - 1) - 1) ^ 2)] := by
  rw [IsStandardSphere.planeVector_eq]
  ext i
  fin_cases i
  · simp [stereoVector_apply_zero]
  · simp [stereoVector_apply_one]
  · simp [stereoVector_apply_two]

/-- The chart is the inverse of a stereographic projection: the projection from the point
`(0, 0, -1)` of the point of the sphere given by the complex number `z` at the scale `s` is the
complex number `s (z - 1) - 1`. -/
theorem planeVector_stereographic (s : ℝ) (z : ℂ) :
    IsStandardSphere.planeVector s z 0 / (1 + IsStandardSphere.planeVector s z 2) =
        ((s : ℂ) * (z - 1) - 1).re ∧
      IsStandardSphere.planeVector s z 1 / (1 + IsStandardSphere.planeVector s z 2) =
        ((s : ℂ) * (z - 1) - 1).im := by
  rw [IsStandardSphere.planeVector_eq, stereoVector_apply_zero_div, stereoVector_apply_one_div]
  constructor <;> simp

/-- At a scale `s ≠ 0`, distinct complex numbers are distinct points of the sphere. -/
theorem planeVector_injective {s : ℝ} (hs : s ≠ 0) :
    Function.Injective (IsStandardSphere.planeVector s) := by
  intro z z' h
  rw [IsStandardSphere.planeVector_eq, IsStandardSphere.planeVector_eq, stereoVector_inj] at h
  have h1 : s * (z.re - 1) = s * (z'.re - 1) := by linarith [h.1]
  exact Complex.ext (by linarith [mul_left_cancel₀ hs h1]) (mul_left_cancel₀ hs h.2)

/-- The sphere is the plane of the complex numbers with the one point `∞ = (0, 0, -1)` added:
at a scale `s ≠ 0`, the points given by the complex numbers are all the points of the unit
sphere but this one. -/
theorem range_planeVector {s : ℝ} (hs : s ≠ 0) :
    Set.range (IsStandardSphere.planeVector s) =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {!₂[0, 0, -1]} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨mem_sphere_zero_iff_norm.2 (norm_planeVector s z), ?_⟩
    rw [IsStandardSphere.planeVector_eq, Set.mem_singleton_iff, ← single_two_eq]
    exact stereoVector_ne_bottom _ _
  · rintro ⟨hx, hne⟩
    rw [Set.mem_singleton_iff, ← single_two_eq] at hne
    obtain ⟨a, b, hab⟩ := exists_stereoVector_eq (mem_sphere_zero_iff_norm.1 hx) hne
    refine ⟨⟨(a + 1) / s + 1, b / s⟩, ?_⟩
    rw [IsStandardSphere.planeVector_eq, ← hab]
    congr 1
    · field_simp
      ring
    · field_simp

/-- The identification of the plane with the sphere less a point is smooth. -/
theorem contMDiff_planeVector (s : ℝ) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ fun w : EuclideanSpace ℝ (Fin 2) =>
      (⟨IsStandardSphere.planeVector s ⟨w 0, w 1⟩,
        mem_sphere_zero_iff_norm.2 (norm_planeVector s _)⟩ :
        (ClosedOrientedManifold.sphere 2).carrier) := by
  have h : (fun w : EuclideanSpace ℝ (Fin 2) =>
      (⟨IsStandardSphere.planeVector s ⟨w 0, w 1⟩,
        mem_sphere_zero_iff_norm.2 (norm_planeVector s _)⟩ :
        (ClosedOrientedManifold.sphere 2).carrier)) = planeChart s :=
    funext fun w => Subtype.ext (IsStandardSphere.planeVector_eq s ⟨w 0, w 1⟩)
  rw [h]
  exact contMDiff_planeChart s

/-- At a scale `s ≠ 0`, the identification of the plane with the sphere less a point preserves
orientation, for the standard orientation of the plane, in which the imaginary axis follows the
real axis, and the orientation of the sphere `S²`: the position vector of the point given by
`u + i v`, followed by the partial derivatives in `u` and in `v`, has positive determinant. -/
theorem preserves_planeVector {s : ℝ} (hs : s ≠ 0) :
    (Manifold.Orientation.euclidean 2).Preserves (ClosedOrientedManifold.sphere 2).orientation
      fun w : EuclideanSpace ℝ (Fin 2) =>
        (⟨IsStandardSphere.planeVector s ⟨w 0, w 1⟩,
          mem_sphere_zero_iff_norm.2 (norm_planeVector s _)⟩ :
          (ClosedOrientedManifold.sphere 2).carrier) := by
  have h : (fun w : EuclideanSpace ℝ (Fin 2) =>
      (⟨IsStandardSphere.planeVector s ⟨w 0, w 1⟩,
        mem_sphere_zero_iff_norm.2 (norm_planeVector s _)⟩ :
        (ClosedOrientedManifold.sphere 2).carrier)) = planeChart s :=
    funext fun w => Subtype.ext (IsStandardSphere.planeVector_eq s ⟨w 0, w 1⟩)
  rw [h]
  exact preserves_planeChart hs

/-- The identification of the plane with the sphere less a point does not reverse orientation:
the sphere `S² = ℂ ∪ {∞}` is not the mirror image of the Riemann sphere. -/
theorem not_reverses_planeVector {s : ℝ} (hs : s ≠ 0) :
    ¬ (Manifold.Orientation.euclidean 2).Reverses (ClosedOrientedManifold.sphere 2).orientation
      fun w : EuclideanSpace ℝ (Fin 2) =>
        (⟨IsStandardSphere.planeVector s ⟨w 0, w 1⟩,
          mem_sphere_zero_iff_norm.2 (norm_planeVector s _)⟩ :
          (ClosedOrientedManifold.sphere 2).carrier) :=
  fun h => (preserves_planeVector hs 0).not_neg (h 0)

/-- Value. At a real number `x`, the image of the positive imaginary direction is a multiple of
the vector `(0, 1, 0)`, positive for a scale `s > 0`: the velocity at `t = 0` of the curve
`t ↦ x + t i`, read on the sphere, is `2s / (1 + (s (x - 1) - 1)²)` times this vector. -/
theorem deriv_planeVector_imaginary (s x : ℝ) :
    deriv (fun t : ℝ => IsStandardSphere.planeVector s (x + t * Complex.I)) 0 =
      !₂[0, 2 * s / (1 + (s * (x - 1) - 1) ^ 2), 0] := by
  have he : (fun t : ℝ => IsStandardSphere.planeVector s (x + t * Complex.I)) =
      fun t : ℝ => stereoVector (s * (x - 1) - 1) (s * t) := by
    funext t
    rw [IsStandardSphere.planeVector_eq]
    simp
  rw [he, deriv_stereoVector_imaginary, ← single_one_eq]
  ext i
  fin_cases i <;> simp


/-! ### The places of the points -/

/-- Value. For a sequence of two terms the scale is `2`. -/
theorem scale_two : IsStandardSphere.scale 2 = 2 := by
  norm_num [IsStandardSphere.scale]

/-- Value. For a sequence of three terms the scale is `1`. -/
theorem scale_three : IsStandardSphere.scale 3 = 1 := by
  norm_num [IsStandardSphere.scale]

/-- Value. For a sequence of `n ≥ 2` terms the scale is `2 / (n - 1)`. -/
theorem scale_eq {n : ℕ} (hn : 2 ≤ n) : IsStandardSphere.scale n = 2 / ((n : ℝ) - 1) := by
  have h : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [IsStandardSphere.scale, max_eq_left h]

/-- The place of the point `p_{k+1}` has the stereographic coordinates `(s k - 1, 0)`, where
`s` is the scale. -/
theorem point_eq (n k : ℕ) :
    (IsStandardSphere.point n k).1 = stereoVector (IsStandardSphere.scale n * k - 1) 0 :=
  (IsStandardSphere.planeVector_eq _ _).trans (by simp)

/-- Value. The first point is at `(-1, 0, 0)`, whatever the number of terms. -/
theorem point_zero (n : ℕ) : IsStandardSphere.point n 0 = leftPole := by
  apply Subtype.ext
  rw [point_eq]
  change _ = EuclideanSpace.single 0 (-1 : ℝ)
  rw [← stereoVector_neg_one_zero]
  simp

/-- Value. The last point of a sequence of `n ≥ 2` terms is at `(1, 0, 0)`. -/
theorem point_last {n : ℕ} (hn : 2 ≤ n) : IsStandardSphere.point n (n - 1) = rightPole := by
  apply Subtype.ext
  rw [point_eq, scale_eq hn]
  change _ = EuclideanSpace.single 0 (1 : ℝ)
  rw [← stereoVector_one_zero]
  have h : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  have h1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    intro h0
    linarith
  rw [h, div_mul_cancel₀ _ h1]
  norm_num

/-- Value. The middle point of a sequence of three terms is at `(0, 0, 1)`. -/
theorem point_three_one : IsStandardSphere.point 3 1 = topPole := by
  apply Subtype.ext
  rw [point_eq, scale_three]
  change _ = EuclideanSpace.single 2 (1 : ℝ)
  rw [← stereoVector_zero_zero]
  norm_num

/-- The points of a sequence of `n` terms lie on the half `z ≥ 0` of the great circle `y = 0`,
which they divide from `(-1, 0, 0)` to `(1, 0, 0)`. -/
theorem point_apply_two_nonneg {n k : ℕ} (hk : k < n) :
    (IsStandardSphere.point n k).1 1 = 0 ∧ 0 ≤ (IsStandardSphere.point n k).1 2 := by
  refine ⟨IsStandardSphere.point_apply_one n k, ?_⟩
  rw [point_eq, stereoVector_apply_two]
  have hs := IsStandardSphere.scale_pos n
  have h1 : IsStandardSphere.scale n * k ≤ 2 := by
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have hk0 : k = 0 := by omega
      subst hk0
      simp
    · rw [scale_eq hn]
      have h2 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have h3 : (k : ℝ) ≤ (n : ℝ) - 1 := by
        have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
        linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      linarith
  have h2 : 0 ≤ IsStandardSphere.scale n * k := by positivity
  have h3 : (IsStandardSphere.scale n * k - 1) ^ 2 ≤ 1 := by nlinarith
  apply div_nonneg <;> nlinarith [sq_nonneg (IsStandardSphere.scale n * (k : ℝ) - 1)]

/-- Value. The marked points of the standard sphere are framed by the vector `(0, 1, 0)` of
space. -/
theorem spaceVector_vec_mark {r : ℕ} (U : List (WeightModuleB r × Bool))
    (d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1) (k : Fin U.length) :
    spaceVector (IsStandardSphere.mark U d hd k).pt (IsStandardSphere.mark U d hd k).vec =
      !₂[0, 1, 0] := by
  rw [← single_one_eq]
  exact spaceVector_sphereTangent (IsStandardSphere.point U.length k) (EuclideanSpace.single 1 1)
    (inner_single_one (IsStandardSphere.point_apply_one _ _))

/-- The framing is determined by its image in space: a tangent vector of the sphere at a marked
point of the standard sphere whose image in space is the vector `(0, 1, 0)` is the framing of
that marked point. -/
theorem eq_vec_mark_of_spaceVector_eq {r : ℕ} (U : List (WeightModuleB r × Bool))
    (d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1) (k : Fin U.length)
    (v : TangentSpace (𝓡 2) (IsStandardSphere.mark U d hd k).pt)
    (hv : spaceVector (IsStandardSphere.mark U d hd k).pt v = !₂[0, 1, 0]) :
    v = (IsStandardSphere.mark U d hd k).vec :=
  spaceVector_injective _ (hv.trans (spaceVector_vec_mark U d hd k).symm)

/-- The framing of the point `p_{k+1}` is directed along the positive imaginary axis: the vector
`(0, 1, 0)` is a positive multiple of the velocity at `t = 0` of the curve `t ↦ k + 1 + t i`,
read on the sphere at the scale of the sequence. -/
theorem exists_pos_smul_deriv_eq_vec_mark {r : ℕ} (U : List (WeightModuleB r × Bool))
    (d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1) (k : Fin U.length) :
    ∃ c : ℝ, 0 < c ∧
      spaceVector (IsStandardSphere.mark U d hd k).pt (IsStandardSphere.mark U d hd k).vec =
        c • deriv (fun t : ℝ => IsStandardSphere.planeVector (IsStandardSphere.scale U.length)
          ((k : ℕ) + 1 + t * Complex.I)) 0 := by
  have hs := IsStandardSphere.scale_pos U.length
  have hc : (fun t : ℝ => IsStandardSphere.planeVector (IsStandardSphere.scale U.length)
      ((k : ℕ) + 1 + t * Complex.I)) = fun t : ℝ => IsStandardSphere.planeVector
        (IsStandardSphere.scale U.length) ((((k : ℕ) : ℝ) + 1 : ℝ) + t * Complex.I) := by
    funext t
    push_cast
    rfl
  refine ⟨(1 + (IsStandardSphere.scale U.length * (k : ℕ) - 1) ^ 2) /
    (2 * IsStandardSphere.scale U.length), by positivity, ?_⟩
  rw [hc, deriv_planeVector_imaginary, spaceVector_vec_mark, add_sub_cancel_right]
  have h : (1 + (IsStandardSphere.scale U.length * (k : ℕ) - 1) ^ 2) /
      (2 * IsStandardSphere.scale U.length) * (2 * IsStandardSphere.scale U.length /
        (1 + (IsStandardSphere.scale U.length * (k : ℕ) - 1) ^ 2)) = 1 := by
    field_simp
  ext i
  fin_cases i
  · simp
  · simpa using h.symm
  · simp

/-! ### The class -/

/-- **The class of `S²_U` is compatible with the colours at every meridian**: on every loop that
runs once, in the positive sense, along the boundary of a disc around `p_k` containing no other
marked point, it takes the value `-ε_k d_k`: minus the degree of `U_k` at a positive point, the
degree at a negative point. -/
theorem evalLoop_cohomologyClass_standardSphere {r : ℕ} (U : List (WeightModuleB r × Bool))
    (d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1)
    (h0 : ∑ k : Fin U.length, (if U[k].2 then d k else -d k) = 0) (k : Fin U.length)
    {y : ↥(MarkedPoint.pt '' (standardSphere U d hd h0).marks)ᶜ} {γ : Path y y}
    (h : IsPositiveLoopAround (ClosedOrientedManifold.sphere 2)
      (MarkedPoint.pt '' (standardSphere U d hd h0).marks)
      (IsStandardSphere.mark U d hd k).pt γ) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
      (standardSphere U d hd h0).cohomologyClass = if U[k].2 then -d k else d k :=
  IsStandardSphere.evalLoop_sphereClass U d hd h0 k h

/-- The values of the class on the meridians of the points add up to zero, as they must on a
sphere: this is the condition that `F(U)` has degree `0̄`. -/
theorem sum_period_eq_zero {r : ℕ} {U : List (WeightModuleB r × Bool)}
    {d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h0 : ∑ k : Fin U.length, (if U[k].2 then d k else -d k) = 0) :
    ∑ k : Fin U.length, (if U[k].2 then -d k else d k) = 0 := by
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← h0]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

/-! ### Examples -/

/-- **The sphere `S²_U` exists** for every sequence `U` of modules homogeneous of degrees `d k`
such that the degree `∑ ε_k d_k` of `F(U)` is zero. -/
theorem isStandardSphere_standardSphere {r : ℕ} (U : List (WeightModuleB r × Bool))
    (d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1)
    (h0 : ∑ k : Fin U.length, (if U[k].2 then d k else -d k) = 0) :
    IsStandardSphere U (standardSphere U d hd h0) :=
  ⟨d, hd, h0, rfl⟩

/-- The sphere `S²_U` exists exactly when the modules of `U` are homogeneous, of degrees which
add up, with the signs, to zero: this is the source's hypothesis that `F(U)` has degree `0̄`. -/
theorem exists_isStandardSphere_iff {r : ℕ} (U : List (WeightModuleB r × Bool)) :
    (∃ S : DecoratedSurface r, IsStandardSphere U S) ↔
      ∃ d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
        (∀ k, WeightModuleB.hasDegree r (d k) U[k].1) ∧
          ∑ k : Fin U.length, (if U[k].2 then d k else -d k) = 0 :=
  ⟨fun ⟨_, d, hd, h0, _⟩ => ⟨d, hd, h0⟩,
    fun ⟨d, hd, h0⟩ => ⟨_, isStandardSphere_standardSphere U d hd h0⟩⟩

/-- Example. For all complex numbers `α` and `β` there is a standard sphere with three points
coloured by the modules `V_α`, `V_β` and `V_{α+β+r-1}` with the signs `+`, `+` and `-`: the
degrees `α + r - 1` and `β + r - 1` of the first two add up to the degree of the third. -/
theorem exists_isStandardSphere_typical (r : ℕ) [NeZero r] (α β : ℂ) :
    ∃ S : DecoratedSurface r, IsStandardSphere
      [(typicalModule r α, true), (typicalModule r β, true),
        (typicalModule r (α + β + r - 1), false)] S := by
  refine ⟨_, isStandardSphere_standardSphere _
    ![((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      ((β + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      ((α + β + r - 1 + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))] (fun k => ?_) ?_⟩
  · change Fin 3 at k
    fin_cases k <;> exact (hasDegree_typicalModule_iff r _ _).2 rfl
  · change ∑ k : Fin 3, _ = _
    rw [Fin.sum_univ_three]
    change ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) + ((β + r - 1 : ℂ) : ℂ ⧸ _) +
      -((α + β + r - 1 + r - 1 : ℂ) : ℂ ⧸ _) = 0
    rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_neg, ← QuotientAddGroup.mk_add]
    have h : α + ↑r - 1 + (β + ↑r - 1) + -(α + β + ↑r - 1 + ↑r - 1) = 0 := by ring
    rw [h]
    rfl

/-- The standard sphere is the decorated sphere with the base point `(0, 0, -1)` given by its
marked points and its class. -/
theorem standardSphere_eq_markedSphere {r : ℕ} (U : List (WeightModuleB r × Bool))
    (d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1)
    (h0 : ∑ k : Fin U.length, (if U[k].2 then d k else -d k) = 0) :
    standardSphere U d hd h0 = markedSphere (Set.range (IsStandardSphere.mark U d hd))
      (standardSphere U d hd h0).finite_marks (standardSphere U d hd h0).injOn_pt
      ((standardSphere U d hd h0).base_notMem (0 : Fin 1))
      (IsStandardSphere.sphereClass U d hd) (standardSphere U d hd h0).exists_loop :=
  rfl

/-- The sphere with two marked points of one colour is the decorated sphere with the base point
`(0, 0, -1)` given by its marked points and its class, the polar class. -/
theorem twoPointSphere_eq_markedSphere {r : ℕ} (V : WeightModuleB r)
    (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (hV : WeightModuleB.hasDegree r d V) :
    twoPointSphere V d hV = markedSphere (twoPointMarks V d hV)
      (twoPointSphere V d hV).finite_marks (twoPointSphere V d hV).injOn_pt
      ((twoPointSphere V d hV).base_notMem (0 : Fin 1))
      (polarClass _ (rightPole_mem_twoPointMarks V d hV) (leftPole_mem_twoPointMarks V d hV) _
        (subsingleton_preimage_range_const bottomPole) d)
      (twoPointSphere V d hV).exists_loop :=
  rfl

/-- The sphere `Ŝ_k` is the decorated sphere with the base point `(0, 0, -1)` given by its
marked points and its class, the polar class. -/
theorem sphere_eq_markedSphere (r : ℕ) [NeZero r] (k : ℤ) :
    sphere r k = markedSphere (sphereMarks r k) (sphere r k).finite_marks (sphere r k).injOn_pt
      ((sphere r k).base_notMem (0 : Fin 1))
      (polarClass _ (rightPole_mem_sphereMarks r k) (leftPole_mem_sphereMarks r k) _
        (subsingleton_preimage_range_const bottomPole) (sphereRightMark r).degree)
      (sphere r k).exists_loop :=
  rfl

/-- Value. The marked points of the standard sphere of a sequence of two terms: the point
`(-1, 0, 0)` with the colour and the sign of the first term and the point `(1, 0, 0)` with those
of the second, framed by the vector `(0, 1, 0)`. -/
theorem range_mark_pair {r : ℕ} (V V' : WeightModuleB r) (ε ε' : Bool)
    (d : Fin [(V, ε), (V', ε')].length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hd : ∀ k, WeightModuleB.hasDegree r (d k) [(V, ε), (V', ε')][k].1) :
    Set.range (IsStandardSphere.mark [(V, ε), (V', ε')] d hd) =
      {sphereMark r leftPole leftPole_one ε V (d ⟨0, by simp⟩) (hd ⟨0, by simp⟩),
        sphereMark r rightPole rightPole_one ε' V' (d ⟨1, by simp⟩) (hd ⟨1, by simp⟩)} := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    change Fin 2 at k
    fin_cases k
    · exact Or.inl (sphereMark_congr (point_zero 2) _ _ _ _ _ _)
    · exact Or.inr (sphereMark_congr (point_last le_rfl) _ _ _ _ _ _)
  · rintro (rfl | rfl)
    · exact ⟨⟨0, by simp⟩, sphereMark_congr (point_zero 2) _ _ _ _ _ _⟩
    · exact ⟨⟨1, by simp⟩, sphereMark_congr (point_last le_rfl) _ _ _ _ _ _⟩

/-- Value. The marked points of the standard sphere of a sequence of three terms: the points
`(-1, 0, 0)`, `(0, 0, 1)` and `(1, 0, 0)` with the colours and the signs of the three terms, in
this order, framed by the vector `(0, 1, 0)`. -/
theorem range_mark_triple {r : ℕ} (V₁ V₂ V₃ : WeightModuleB r) (ε₁ ε₂ ε₃ : Bool)
    (d : Fin [(V₁, ε₁), (V₂, ε₂), (V₃, ε₃)].length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hd : ∀ k, WeightModuleB.hasDegree r (d k) [(V₁, ε₁), (V₂, ε₂), (V₃, ε₃)][k].1) :
    Set.range (IsStandardSphere.mark [(V₁, ε₁), (V₂, ε₂), (V₃, ε₃)] d hd) =
      {sphereMark r leftPole leftPole_one ε₁ V₁ (d ⟨0, by simp⟩) (hd ⟨0, by simp⟩),
        sphereMark r topPole topPole_one ε₂ V₂ (d ⟨1, by simp⟩) (hd ⟨1, by simp⟩),
        sphereMark r rightPole rightPole_one ε₃ V₃ (d ⟨2, by simp⟩) (hd ⟨2, by simp⟩)} := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    change Fin 3 at k
    fin_cases k
    · exact Or.inl (sphereMark_congr (point_zero 3) _ _ _ _ _ _)
    · exact Or.inr (Or.inl (sphereMark_congr point_three_one _ _ _ _ _ _))
    · exact Or.inr (Or.inr (sphereMark_congr (point_last (n := 3) (by norm_num)) _ _ _ _ _ _))
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨0, by simp⟩, sphereMark_congr (point_zero 3) _ _ _ _ _ _⟩
    · exact ⟨⟨1, by simp⟩, sphereMark_congr point_three_one _ _ _ _ _ _⟩
    · exact ⟨⟨2, by simp⟩, sphereMark_congr (point_last (n := 3) (by norm_num)) _ _ _ _ _ _⟩

/-- The places of the points of a sequence of two terms are the two poles. -/
theorem point_two_eq : (fun k : Fin 2 => IsStandardSphere.point 2 k) = ![leftPole, rightPole] := by
  funext k
  fin_cases k
  · exact point_zero 2
  · exact point_last le_rfl

/-- The places of the points of a sequence of three terms. -/
theorem point_three_eq :
    (fun k : Fin 3 => IsStandardSphere.point 3 k) = ![leftPole, topPole, rightPole] := by
  funext k
  fin_cases k
  · exact point_zero 3
  · exact point_three_one
  · exact point_last (by norm_num)

/-- Example. The sphere with the positive point `(-1, 0, 0)` and the negative point `(1, 0, 0)`,
both coloured by the module `V`, homogeneous of degree `d`, and framed by the vector `(0, 1, 0)`,
with the base point `(0, 0, -1)` and the class of value `d` on the positive loops around the
negative point, is the standard sphere `S²_{((V, +), (V, -))}`: at the scale `2` the two points
are the complex numbers `1` and `2`, and the class of the sphere is the polar class. -/
theorem isStandardSphere_twoPointSphere {r : ℕ} (V : WeightModuleB r)
    (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (hV : WeightModuleB.hasDegree r d V) :
    IsStandardSphere [(V, true), (V, false)] (twoPointSphere V d hV) := by
  have hd : ∀ k : Fin [(V, true), (V, false)].length,
      WeightModuleB.hasDegree r d [(V, true), (V, false)][k].1 := by
    intro k
    change Fin 2 at k
    fin_cases k <;> exact hV
  have h0 : ∑ k : Fin [(V, true), (V, false)].length,
      (if [(V, true), (V, false)][k].2 then d else -d) = 0 := by
    change ∑ k : Fin 2, _ = _
    rw [Fin.sum_univ_two]
    exact add_neg_cancel d
  refine ⟨fun _ => d, hd, h0, ?_⟩
  have hM := range_mark_pair V V true false (fun _ => d) hd
  exact (twoPointSphere_eq_markedSphere V d hV).trans ((markedSphere_congr hM.symm
    (heq_polarClass_anchoredClass_two _ _ (congrArg (Set.image MarkedPoint.pt) hM.symm) _ _ _
      point_two_eq _ _ _ _ d rfl)).trans (standardSphere_eq_markedSphere _ _ hd h0).symm)

/-- Example. The sphere `Ŝ_0`, whose two marked points are coloured by `V_0` with the signs `+`
and `-`, is the standard sphere `S²_{((V_0, +), (V_0, -))}`, as the source defines it. -/
theorem isStandardSphere_sphere_zero (r : ℕ) [NeZero r] :
    IsStandardSphere [(typicalModule r 0, true), (typicalModule r 0, false)] (sphere r 0) := by
  have hd : ∀ k : Fin [(typicalModule r 0, true), (typicalModule r 0, false)].length,
      WeightModuleB.hasDegree r (sphereRightMark r).degree
        [(typicalModule r 0, true), (typicalModule r 0, false)][k].1 := by
    intro k
    change Fin 2 at k
    fin_cases k <;> exact (sphereRightMark r).hasDegree
  have h0 : ∑ k : Fin [(typicalModule r 0, true), (typicalModule r 0, false)].length,
      (if [(typicalModule r 0, true), (typicalModule r 0, false)][k].2 then
        (sphereRightMark r).degree else -(sphereRightMark r).degree) = 0 := by
    change ∑ k : Fin 2, _ = _
    rw [Fin.sum_univ_two]
    exact add_neg_cancel _
  refine ⟨fun _ => (sphereRightMark r).degree, hd, h0, ?_⟩
  have hM : sphereMarks r 0 = Set.range (IsStandardSphere.mark
      [(typicalModule r 0, true), (typicalModule r 0, false)]
      (fun _ => (sphereRightMark r).degree) hd) :=
    (marks_sphere_zero (r := r)).trans (range_mark_pair _ _ true false _ hd).symm
  exact (sphere_eq_markedSphere r 0).trans ((markedSphere_congr hM
    (heq_polarClass_anchoredClass_two _ _ (congrArg (Set.image MarkedPoint.pt) hM) _ _ _
      point_two_eq _ _ _ _ _ rfl)).trans (standardSphere_eq_markedSphere _ _ hd h0).symm)

/-- The marked points of the sphere `Ŝ_k`, for `k ≠ 0`, in the order of the real axis. -/
theorem marks_sphere_of_ne (r : ℕ) [NeZero r] {k : ℤ} (hk : k ≠ 0) :
    (sphere r k).marks = Set.range ![sphereLeftMark r, sphereTopMark r k, sphereRightMark r] := by
  ext x
  constructor
  · rintro ((rfl | rfl) | ⟨-, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact sphereLeftMark_mem_marks_sphere k
    · exact sphereTopMark_mem_marks_sphere hk
    · exact sphereRightMark_mem_marks_sphere k

/-- Example. For `k ≠ 0` the sphere `Ŝ_k`, whose three marked points `(-1, 0, 0)`, `(0, 0, 1)`
and `(1, 0, 0)` are coloured by `V_0`, `σ^k` and `V_0` with the signs `+`, `+` and `-`, is the
standard sphere `S²_{((V_0, +), (σ^k, +), (V_0, -))}`, as the source defines it: at the scale
`1` the three points are the complex numbers `1`, `2` and `3`, and, the degree of `σ^k` being
zero, the class of the sphere is the polar class. -/
theorem isStandardSphere_sphere_of_ne (r : ℕ) [NeZero r] {k : ℤ} (hk : k ≠ 0) :
    IsStandardSphere
      [(typicalModule r 0, true), (sigmaModule r k, true), (typicalModule r 0, false)]
      (sphere r k) := by
  have hd : ∀ j : Fin [(typicalModule r 0, true), (sigmaModule r k, true),
      (typicalModule r 0, false)].length,
      WeightModuleB.hasDegree r
        (![(sphereLeftMark r).degree, (sphereTopMark r k).degree, (sphereRightMark r).degree] j)
        [(typicalModule r 0, true), (sigmaModule r k, true), (typicalModule r 0, false)][j].1 := by
    intro j
    change Fin 3 at j
    fin_cases j
    · exact (sphereLeftMark r).hasDegree
    · exact (sphereTopMark r k).hasDegree
    · exact (sphereRightMark r).hasDegree
  have h0 : ∑ j : Fin [(typicalModule r 0, true), (sigmaModule r k, true),
      (typicalModule r 0, false)].length,
      (if [(typicalModule r 0, true), (sigmaModule r k, true), (typicalModule r 0, false)][j].2
        then ![(sphereLeftMark r).degree, (sphereTopMark r k).degree,
          (sphereRightMark r).degree] j
        else -![(sphereLeftMark r).degree, (sphereTopMark r k).degree,
          (sphereRightMark r).degree] j) = 0 := by
    change ∑ j : Fin 3, _ = _
    rw [Fin.sum_univ_three]
    change (sphereLeftMark r).degree + (sphereTopMark r k).degree +
      -(sphereRightMark r).degree = 0
    rw [sphereTopMark_degree, add_zero]
    exact add_neg_cancel _
  refine ⟨_, hd, h0, ?_⟩
  have hM : sphereMarks r k = Set.range (IsStandardSphere.mark
      [(typicalModule r 0, true), (sigmaModule r k, true), (typicalModule r 0, false)] _ hd) := by
    rw [range_mark_triple]
    ext x
    constructor
    · rintro ((rfl | rfl) | ⟨-, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨hk, rfl⟩
      · exact Or.inl (Or.inr rfl)
  have ht1 : (if [(typicalModule r 0, true), (sigmaModule r k, true),
      (typicalModule r 0, false)][(1 : Fin 3)].2
      then -![(sphereLeftMark r).degree, (sphereTopMark r k).degree,
        (sphereRightMark r).degree] (1 : Fin 3)
      else ![(sphereLeftMark r).degree, (sphereTopMark r k).degree,
        (sphereRightMark r).degree] (1 : Fin 3)) = 0 := by
    change -(sphereTopMark r k).degree = 0
    rw [sphereTopMark_degree, neg_zero]
  exact (sphere_eq_markedSphere r k).trans ((markedSphere_congr hM
    (heq_polarClass_anchoredClass_three _ _ (congrArg (Set.image MarkedPoint.pt) hM) _ _ _
      point_three_eq _ _ _ _ ht1 _ rfl)).trans (standardSphere_eq_markedSphere _ _ hd h0).symm)

/-- The sphere without marked points: the sphere `S²` with the base point `(0, 0, -1)`, the zero
class and the zero Lagrangian subspace. -/
noncomputable def bareSphere (r : ℕ) : DecoratedSurface r where
  toExtendedSurface := extendedSphere
  numComponentsB := 1
  base := fun _ => bottomPole
  existsUnique_base := fun x =>
    ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ x]; trivial,
      fun j _ => Subsingleton.elim _ _⟩
  marks := ∅
  finite_marks := Set.finite_empty
  injOn_pt := Set.injOn_empty _
  base_notMem := by simp
  cohomologyClass := 0
  exists_loop := fun p hp => (Set.notMem_empty p hp).elim

/-- Example. The sphere without marked points, with the zero class, is the standard sphere
`S²_∅` of the empty sequence. -/
theorem isStandardSphere_nil_bareSphere (r : ℕ) : IsStandardSphere [] (bareSphere r) := by
  have hd : ∀ j : Fin ([] : List (WeightModuleB r × Bool)).length,
      WeightModuleB.hasDegree r ((fun j => j.elim0 :
        Fin ([] : List (WeightModuleB r × Bool)).length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) j)
        ([] : List (WeightModuleB r × Bool))[j].1 := fun j => j.elim0
  have h0 : ∑ j : Fin ([] : List (WeightModuleB r × Bool)).length,
      (if ([] : List (WeightModuleB r × Bool))[j].2
        then (fun j => j.elim0 : Fin ([] : List (WeightModuleB r × Bool)).length →
          ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) j
        else -(fun j => j.elim0 : Fin ([] : List (WeightModuleB r × Bool)).length →
          ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) j) = 0 :=
    @Finset.sum_of_isEmpty _ _ _ _ (inferInstanceAs (IsEmpty (Fin 0))) _
  refine ⟨_, hd, h0, ?_⟩
  have hM : (∅ : Set (MarkedPoint r (ClosedOrientedManifold.sphere 2))) =
      Set.range (IsStandardSphere.mark [] _ hd) :=
    (@Set.range_eq_empty _ _ (inferInstanceAs (IsEmpty (Fin 0))) _).symm
  have hb : bareSphere r = markedSphere ∅ (bareSphere r).finite_marks (bareSphere r).injOn_pt
      ((bareSphere r).base_notMem (0 : Fin 1)) 0 (bareSphere r).exists_loop := rfl
  exact hb.trans ((markedSphere_congr hM
    (heq_zero_anchoredClass (congrArg (Set.image MarkedPoint.pt) hM) _ _ rfl _ _ _ _ _)).trans
      (standardSphere_eq_markedSphere _ _ hd h0).symm)

/-! ### Properties -/

/-- The surface of a standard sphere is the sphere `S²` with the zero Lagrangian subspace. -/
theorem toExtendedSurface_eq_of_isStandardSphere {r : ℕ} {U : List (WeightModuleB r × Bool)}
    {S : DecoratedSurface r} (h : IsStandardSphere U S) :
    S.toExtendedSurface = extendedSphere := by
  obtain ⟨d, hd, h0, rfl⟩ := h
  rfl

/-- A standard sphere has one base point, the point `∞ = (0, 0, -1)` of the sphere. -/
theorem base_of_isStandardSphere {r : ℕ} {U : List (WeightModuleB r × Bool)}
    {S : DecoratedSurface r} (h : IsStandardSphere U S) :
    S.numComponentsB = 1 ∧
      (⟨S.toExtendedSurface, Set.range S.base⟩ : Σ E : ExtendedSurface, Set E.surface.carrier) =
        ⟨extendedSphere, {bottomPole}⟩ := by
  obtain ⟨d, hd, h0, rfl⟩ := h
  exact ⟨rfl, congrArg (Sigma.mk (β := fun E : ExtendedSurface => Set E.surface.carrier)
    extendedSphere) (Set.range_const (ι := Fin 1))⟩

/-- The marked points of a standard sphere `S²_U` are the points `p_k` of the sequence `U`, for
degrees of its modules. -/
theorem marks_of_isStandardSphere {r : ℕ} {U : List (WeightModuleB r × Bool)}
    {S : DecoratedSurface r} (h : IsStandardSphere U S) :
    ∃ (d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1),
      (⟨S.toExtendedSurface, S.marks⟩ : Σ E : ExtendedSurface, Set (MarkedPoint r E.surface)) =
        ⟨extendedSphere, Set.range (IsStandardSphere.mark U d hd)⟩ := by
  obtain ⟨d, hd, h0, rfl⟩ := h
  exact ⟨d, hd, rfl⟩

/-- The marked points of a standard sphere `S²_U` on the sphere: they are the points `p_k`, at
the places of the complex numbers `k`, which are distinct, framed by the vector `(0, 1, 0)`, and
coloured by the terms of `U` with their signs. -/
theorem exists_marks_of_isStandardSphere {r : ℕ} {U : List (WeightModuleB r × Bool)}
    {S : DecoratedSurface r} (h : IsStandardSphere U S) :
    ∃ (e : S.surface = ClosedOrientedManifold.sphere 2)
      (p : Fin U.length → MarkedPoint r S.surface), S.marks = Set.range p ∧
      Function.Injective p ∧
      (∀ k : Fin U.length, (e ▸ p k : MarkedPoint r (ClosedOrientedManifold.sphere 2)).pt =
        IsStandardSphere.point U.length k) ∧
      (∀ k : Fin U.length,
        spaceVector (e ▸ p k : MarkedPoint r (ClosedOrientedManifold.sphere 2)).pt
          (e ▸ p k : MarkedPoint r (ClosedOrientedManifold.sphere 2)).vec = !₂[0, 1, 0]) ∧
      ∀ k : Fin U.length, (p k).colour = U[k].1 ∧ (p k).positive = U[k].2 := by
  obtain ⟨d, hd, h0, rfl⟩ := h
  refine ⟨rfl, IsStandardSphere.mark U d hd, rfl, fun i j hij => ?_, fun k => rfl,
    fun k => spaceVector_vec_mark U d hd k, fun k => ⟨rfl, rfl⟩⟩
  exact Fin.ext (IsStandardSphere.point_injective _ (congrArg MarkedPoint.pt hij))

/-- A standard sphere `S²_U` has as many marked points as the sequence `U` has terms. -/
theorem ncard_marks_of_isStandardSphere {r : ℕ} {U : List (WeightModuleB r × Bool)}
    {S : DecoratedSurface r} (h : IsStandardSphere U S) : S.marks.ncard = U.length := by
  obtain ⟨-, p, hm, hp, -⟩ := exists_marks_of_isStandardSphere h
  rw [hm, Set.ncard_range_of_injective hp, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The first point of a standard sphere `S²_U`, coloured by the first term of `U`, is the
point `(-1, 0, 0)` of the sphere. -/
theorem exists_mark_of_isStandardSphere_cons {r : ℕ} {V : WeightModuleB r} {ε : Bool}
    {U : List (WeightModuleB r × Bool)} {S : DecoratedSurface r}
    (h : IsStandardSphere ((V, ε) :: U) S) :
    ∃ (e : S.surface = ClosedOrientedManifold.sphere 2) (p : MarkedPoint r S.surface),
      p ∈ S.marks ∧ (e ▸ p : MarkedPoint r (ClosedOrientedManifold.sphere 2)).pt.1 =
        !₂[-1, 0, 0] ∧ p.colour = V ∧ p.positive = ε := by
  obtain ⟨e, p, hm, -, hpt, -, hp⟩ := exists_marks_of_isStandardSphere h
  refine ⟨e, p ⟨0, by simp⟩, by rw [hm]; exact ⟨_, rfl⟩, ?_, (hp ⟨0, by simp⟩).1,
    (hp ⟨0, by simp⟩).2⟩
  rw [hpt ⟨0, by simp⟩]
  change (IsStandardSphere.point _ 0).1 = _
  rw [point_zero, ← single_zero_eq]
  rfl

/-- **The class of a standard sphere is compatible with the colours at every meridian**: on
every loop that runs once, in the positive sense, along the boundary of a disc around a marked
point containing no other marked point, it takes the value minus the degree of the point if the
point is positive, and the degree if it is negative.  A decorated surface asks this of one
loop. -/
theorem evalLoop_cohomologyClass_of_isStandardSphere {r : ℕ}
    {U : List (WeightModuleB r × Bool)} {S : DecoratedSurface r} (h : IsStandardSphere U S)
    {p : MarkedPoint r S.surface} (hp : p ∈ S.marks)
    {y : ↥(MarkedPoint.pt '' S.marks)ᶜ} {γ : Path y y}
    (hγ : IsPositiveLoopAround S.surface (MarkedPoint.pt '' S.marks) p.pt γ) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ S.cohomologyClass =
      if p.positive then -p.degree else p.degree := by
  obtain ⟨d, hd, h0, rfl⟩ := h
  obtain ⟨k, rfl⟩ := hp
  exact IsStandardSphere.evalLoop_sphereClass U d hd h0 k hγ

/-- The sequence is determined by the sphere: a decorated surface is the standard sphere of at
most one sequence. -/
theorem eq_of_isStandardSphere {r : ℕ} {U U' : List (WeightModuleB r × Bool)}
    {S : DecoratedSurface r} (h : IsStandardSphere U S) (h' : IsStandardSphere U' S) :
    U = U' := by
  have hlen : U.length = U'.length := by
    rw [← ncard_marks_of_isStandardSphere h, ← ncard_marks_of_isStandardSphere h']
  obtain ⟨d, hd, h0, rfl⟩ := h
  obtain ⟨d', hd', hm⟩ := marks_of_isStandardSphere h'
  have hr0 := sigma_mk_injective hm
  have hr : Set.range (IsStandardSphere.mark U d hd) =
      Set.range (IsStandardSphere.mark U' d' hd') := hr0
  refine List.ext_getElem hlen fun i h1 h2 => ?_
  have hi : IsStandardSphere.mark U d hd ⟨i, h1⟩ ∈
      Set.range (IsStandardSphere.mark U' d' hd') := by
    rw [← hr]
    exact ⟨_, rfl⟩
  obtain ⟨j, hj⟩ := hi
  have hpt : IsStandardSphere.point U'.length j = IsStandardSphere.point U'.length i :=
    (congrArg MarkedPoint.pt hj).trans (congrArg (fun n => IsStandardSphere.point n i) hlen)
  have hj' : j = ⟨i, h2⟩ := Fin.ext (IsStandardSphere.point_injective _ hpt)
  subst hj'
  exact Prod.ext (congrArg MarkedPoint.colour hj).symm (congrArg MarkedPoint.positive hj).symm

/-- The sphere is determined by the sequence, when each of its modules is homogeneous of one
degree only: two standard spheres of such a sequence are equal. -/
theorem eq_of_isStandardSphere_of_forall_hasDegree {r : ℕ} {U : List (WeightModuleB r × Bool)}
    (hU : ∀ (k : Fin U.length) (a b : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      WeightModuleB.hasDegree r a U[k].1 → WeightModuleB.hasDegree r b U[k].1 → a = b)
    {S S' : DecoratedSurface r} (h : IsStandardSphere U S) (h' : IsStandardSphere U S') :
    S = S' := by
  obtain ⟨d, hd, h0, rfl⟩ := h
  obtain ⟨d', hd', h0', rfl⟩ := h'
  obtain rfl : d = d' := funext fun k => hU k _ _ (hd k) (hd' k)
  rfl

/-- For every complex number `α` there is exactly one standard sphere
`S²_{((V_α, +), (V_α, -))}`. -/
theorem existsUnique_isStandardSphere_typical (r : ℕ) [NeZero r] (α : ℂ) :
    ∃! S : DecoratedSurface r,
      IsStandardSphere [(typicalModule r α, true), (typicalModule r α, false)] S := by
  refine ⟨_, isStandardSphere_twoPointSphere (typicalModule r α) _
    ((hasDegree_typicalModule_iff r α _).2 rfl), fun S hS =>
    eq_of_isStandardSphere_of_forall_hasDegree (fun k a b ha hb => ?_) hS
      (isStandardSphere_twoPointSphere (typicalModule r α) _
        ((hasDegree_typicalModule_iff r α _).2 rfl))⟩
  change Fin 2 at k
  fin_cases k
  · exact ((hasDegree_typicalModule_iff r α a).1 ha).trans
      ((hasDegree_typicalModule_iff r α b).1 hb).symm
  · exact ((hasDegree_typicalModule_iff r α a).1 ha).trans
      ((hasDegree_typicalModule_iff r α b).1 hb).symm

/-- Link with the spheres `S_α`: the standard sphere `S²_{((V_α, +), (V_α, -))}` is a sphere
`S_α`. -/
theorem isTypicalSphere_of_isStandardSphere {r : ℕ} (α : ℂ) {S : DecoratedSurface r}
    (h : IsStandardSphere [(typicalModule r α, true), (typicalModule r α, false)] S) :
    IsTypicalSphere α S := by
  obtain ⟨d, hd, h0, rfl⟩ := h
  exact ⟨rfl, _, _, range_mark_pair _ _ _ _ d hd, rfl, rfl, rfl, rfl⟩

/-! ### Non-examples -/

/-- Non-example. The empty decorated surface is not a standard sphere. -/
theorem not_isStandardSphere_empty (r : ℕ) (U : List (WeightModuleB r × Bool)) :
    ¬ IsStandardSphere U (DecoratedSurface.empty r) := by
  intro h
  have h1 := toExtendedSurface_eq_of_isStandardSphere h
  have h2 : (DecoratedSurface.empty r).surface.carrier =
      (ClosedOrientedManifold.sphere 2).carrier :=
    congrArg (fun E : ExtendedSurface => E.surface.carrier) h1
  exact isEmptyElim (cast h2.symm rightPole)

/-- Non-example. The sphere with a positive point and a negative point coloured by `V` is not
the standard sphere `S²_{((V, +), (V, +))}`, whose two points are positive. -/
theorem not_isStandardSphere_twoPointSphere_true_true {r : ℕ} (V : WeightModuleB r)
    (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (hV : WeightModuleB.hasDegree r d V) :
    ¬ IsStandardSphere [(V, true), (V, true)] (twoPointSphere V d hV) := by
  intro h
  obtain ⟨d', hd', hm⟩ := marks_of_isStandardSphere h
  have hm0 := sigma_mk_injective hm
  have hm' : twoPointMarks V d hV = _ := hm0
  have hR : sphereMark r rightPole rightPole_one false V d hV ∈ twoPointMarks V d hV :=
    Or.inr rfl
  rw [hm', range_mark_pair] at hR
  rcases hR with hR | hR
  · exact Bool.false_ne_true (congrArg MarkedPoint.positive hR)
  · exact Bool.false_ne_true (congrArg MarkedPoint.positive hR)

/-- Non-example. The sphere with the positive point `(-1, 0, 0)` and the negative point
`(1, 0, 0)` coloured by `V` is not the standard sphere `S²_{((V, -), (V, +))}`: its point at the
complex number `1` is positive. -/
theorem not_isStandardSphere_twoPointSphere_false_true {r : ℕ} (V : WeightModuleB r)
    (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (hV : WeightModuleB.hasDegree r d V) :
    ¬ IsStandardSphere [(V, false), (V, true)] (twoPointSphere V d hV) := by
  intro h
  obtain ⟨d', hd', hm⟩ := marks_of_isStandardSphere h
  have hm0 := sigma_mk_injective hm
  have hm' : twoPointMarks V d hV = _ := hm0
  have hL : sphereMark r leftPole leftPole_one true V d hV ∈ twoPointMarks V d hV :=
    Or.inl rfl
  rw [hm', range_mark_pair] at hL
  rcases hL with hL | hL
  · exact Bool.false_ne_true (congrArg MarkedPoint.positive hL).symm
  · exact rightPole_ne_leftPole (congrArg MarkedPoint.pt hL).symm

/-- The vector `(0, -1, 0)` of space is orthogonal to the points of the plane `y = 0`. -/
theorem inner_single_neg_one {x : EuclideanSpace ℝ (Fin 3)} (hx : x 1 = 0) :
    inner ℝ x (EuclideanSpace.single (1 : Fin 3) (-1 : ℝ)) = 0 := by
  simp [EuclideanSpace.inner_single_right, hx]

/-- The marked point of the sphere at the point `x` of the great circle `y = 0`, framed by the
tangent vector whose image in space is `(0, -1, 0)`. -/
noncomputable def downMark (r : ℕ) (x : (ClosedOrientedManifold.sphere 2).carrier)
    (hx : x.1 1 = 0) (ε : Bool) (V : WeightModuleB r) (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hV : WeightModuleB.hasDegree r d V) : MarkedPoint r (ClosedOrientedManifold.sphere 2) where
  pt := x
  positive := ε
  vec := sphereTangent x (EuclideanSpace.single 1 (-1)) (inner_single_neg_one hx)
  vec_ne_zero := sphereTangent_ne_zero x (inner_single_neg_one hx) (by simp)
  colour := V
  degree := d
  hasDegree := hV

/-- Two marked points of the sphere of the same colour, framed by the vector `(0, -1, 0)`: a
positive point at `(-1, 0, 0)` and a negative point at `(1, 0, 0)`. -/
noncomputable def downMarks {r : ℕ} (V : WeightModuleB r)
    (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (hV : WeightModuleB.hasDegree r d V) :
    Set (MarkedPoint r (ClosedOrientedManifold.sphere 2)) :=
  {downMark r leftPole leftPole_one true V d hV, downMark r rightPole rightPole_one false V d hV}

theorem rightPole_mem_downMarks {r : ℕ} (V : WeightModuleB r)
    (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (hV : WeightModuleB.hasDegree r d V) :
    rightPole ∈ MarkedPoint.pt '' downMarks V d hV :=
  ⟨_, Or.inr rfl, rfl⟩

theorem leftPole_mem_downMarks {r : ℕ} (V : WeightModuleB r)
    (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (hV : WeightModuleB.hasDegree r d V) :
    leftPole ∈ MarkedPoint.pt '' downMarks V d hV :=
  ⟨_, Or.inl rfl, rfl⟩

/-- The sphere with the positive point `(-1, 0, 0)` and the negative point `(1, 0, 0)`, both
coloured by the module `V` and framed by the vector `(0, -1, 0)`: the two-point sphere with the
opposite framings. -/
noncomputable def downFramedSphere {r : ℕ} (V : WeightModuleB r)
    (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (hV : WeightModuleB.hasDegree r d V) :
    DecoratedSurface r :=
  markedSphere (downMarks V d hV) ((Set.finite_singleton _).insert _)
    (by
      rintro x (rfl | rfl) y (rfl | rfl) h
      · rfl
      · exact absurd h.symm rightPole_ne_leftPole
      · exact absurd h rightPole_ne_leftPole
      · rfl)
    (by
      rintro ⟨x, (rfl | rfl), h⟩
      · exact bottomPole_ne_leftPole h.symm
      · exact bottomPole_ne_rightPole h.symm)
    (polarClass _ (rightPole_mem_downMarks V d hV) (leftPole_mem_downMarks V d hV) _
      (subsingleton_preimage_range_const bottomPole) d)
    (by
      rintro p (rfl | rfl)
      · exact exists_loop_polarClass_left _ _ _ _ d (((Set.finite_singleton _).insert _).image _)
      · exact exists_loop_polarClass_right _ _ _ _ d
          (((Set.finite_singleton _).insert _).image _))

/-- Non-example. The two-point sphere with the framings `(0, -1, 0)`, directed along the negative
imaginary axis, is not the standard sphere `S²_{((V, +), (V, -))}`. -/
theorem not_isStandardSphere_downFramedSphere {r : ℕ} (V : WeightModuleB r)
    (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (hV : WeightModuleB.hasDegree r d V) :
    ¬ IsStandardSphere [(V, true), (V, false)] (downFramedSphere V d hV) := by
  intro h
  obtain ⟨d', hd', hm⟩ := marks_of_isStandardSphere h
  have hm0 := sigma_mk_injective hm
  have hm' : downMarks V d hV = _ := hm0
  have hL : downMark r leftPole leftPole_one true V d hV ∈ downMarks V d hV := Or.inl rfl
  rw [hm'] at hL
  obtain ⟨k, hk⟩ := hL
  have h1 := congrArg (fun m : MarkedPoint r (ClosedOrientedManifold.sphere 2) =>
    spaceVector m.pt m.vec 1) hk
  change spaceVector _ _ 1 = spaceVector leftPole (sphereTangent leftPole
    (EuclideanSpace.single 1 (-1)) (inner_single_neg_one leftPole_one)) 1 at h1
  rw [spaceVector_vec_mark, spaceVector_sphereTangent] at h1
  norm_num at h1

/-- Non-example. The two-point sphere with the base point `(0, 0, 1)` is not a standard sphere:
the base point of a standard sphere is the point `∞ = (0, 0, -1)`. -/
theorem not_isStandardSphere_topBasedSphere {r : ℕ} (U : List (WeightModuleB r × Bool))
    (V : WeightModuleB r) (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hV : WeightModuleB.hasDegree r d V) : ¬ IsStandardSphere U (topBasedSphere V d hV) := by
  intro h
  have hb0 := sigma_mk_injective (base_of_isStandardSphere h).2
  have hb : Set.range (fun _ : Fin 1 => topPole) = {bottomPole} := hb0
  have h1 : topPole ∈ Set.range (fun _ : Fin 1 => topPole) := ⟨0, rfl⟩
  rw [hb] at h1
  exact bottomPole_ne_topPole h1.symm

/-- Non-example. For `k ≠ 0` the sphere `Ŝ_k`, which has three marked points, is not the
standard sphere `S²_{((V_0, +), (V_0, -))}` of the sphere `Ŝ_0`. -/
theorem not_isStandardSphere_sphere_of_ne (r : ℕ) [NeZero r] {k : ℤ} (hk : k ≠ 0) :
    ¬ IsStandardSphere [(typicalModule r 0, true), (typicalModule r 0, false)] (sphere r k) := by
  intro h
  have hinj : Function.Injective ![sphereLeftMark r, sphereTopMark r k, sphereRightMark r] := by
    intro i j hij
    have hpt := congrArg MarkedPoint.pt hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hpt.symm topPole_ne_leftPole
    · exact absurd hpt.symm rightPole_ne_leftPole
    · exact absurd hpt topPole_ne_leftPole
    · rfl
    · exact absurd hpt topPole_ne_rightPole
    · exact absurd hpt rightPole_ne_leftPole
    · exact absurd hpt.symm topPole_ne_rightPole
    · rfl
  have h1 : (Set.range ![sphereLeftMark r, sphereTopMark r k, sphereRightMark r]).ncard = 2 :=
    (congrArg Set.ncard (marks_sphere_of_ne r hk)).symm.trans (ncard_marks_of_isStandardSphere h)
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  omega

/-- Non-example. There is no standard sphere with one point coloured by a module `V_α` whose
degree `α + r - 1` is not an even integer: the degree of `F(U)` must be `0̄`. -/
theorem not_exists_isStandardSphere_single (r : ℕ) [NeZero r] (α : ℂ) (ε : Bool)
    (hα : ∀ m : ℤ, α + r - 1 ≠ 2 * m) :
    ¬ ∃ S : DecoratedSurface r, IsStandardSphere [(typicalModule r α, ε)] S := by
  rw [exists_isStandardSphere_iff]
  rintro ⟨d, hd, h0⟩
  have h1 : d ⟨0, by simp⟩ = ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :=
    (hasDegree_typicalModule_iff r α _).1 (hd ⟨0, by simp⟩)
  change ∑ k : Fin 1, _ = _ at h0
  rw [Fin.sum_univ_one] at h0
  have h2 : d ⟨0, by simp⟩ = 0 := by
    cases ε
    · exact neg_eq_zero.1 h0
    · exact h0
  rw [h1, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h2
  obtain ⟨m, hm⟩ := h2
  exact hα m (by rw [← hm]; simp [mul_comm])

end CGP.StandardSphereSanity
