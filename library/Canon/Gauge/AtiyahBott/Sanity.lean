/-
Tests for the Atiyah–Bott symplectic form.
-/
import Canon.Gauge.AtiyahBott
import Canon.Lemmas.Gauge.AtiyahBott
import Canon.Manifold.DifferentialForm.Sanity
import Canon.Manifold.Integral.Sanity

/-!
# Tests for `Gauge.atiyahBottForm`

* The setting: the structure group is the sphere of quaternions of norm one; the forms of the
  connections take their values in the quaternions with zero real part; on these the pairing is
  the inner product for which `i`, `j`, `k` are orthonormal.
* The formula: `ω (a, b)` is the integral, divided by `2 π ^ 2`, of any two-form with the values
  `(a u, b v) - (a v, b u)`.
* Algebra: `ω` is antisymmetric, so `ω (a, a) = 0`; it is homogeneous in each argument, and
  additive in each argument over a compact manifold; it changes sign with the orientation.
* Outside the source's setting: `ω` is zero on a manifold whose dimension is not two.
* Values on a closed connected oriented surface, the flat torus `ℝ² / ℤ²`: for connections
  with constant coefficients, `ω (X dx + Y dy, X' dx + Y' dy) = ((X, Y') - (Y, X')) / (2 π ^ 2)`;
  so `ω (X dx, Y dy) = (X, Y) / (2 π ^ 2)`, `ω (i dx, i dy) = 1 / (2 π ^ 2)` and
  `ω (i dy, i dx) = -1 / (2 π ^ 2)`.
* `ω` is nondegenerate on the torus: for a connection `a` which is not zero,
  `ω (a, a ∘ J) > 0` for the rotation `J` by a quarter of a turn.
-/

namespace Gauge

open scoped Manifold ContDiff Quaternion Real
open Module

section Setting

/-- The structure group is the sphere of quaternions of norm one. -/
theorem coe_unitary_quaternion : (unitary ℍ[ℝ] : Set ℍ[ℝ]) = Metric.sphere 0 1 := by
  ext q
  rw [SetLike.mem_coe, mem_unitary_quaternion_iff, mem_sphere_zero_iff_norm]

/-- The Lie algebra of the structure group is the space of quaternions `x i + y j + z k`. -/
theorem lieAlgebra_unitary_quaternion :
    lieAlgebra (unitary ℍ[ℝ]) = {X : ℍ[ℝ] | X.re = 0} :=
  Set.ext mem_lieAlgebra_unitary_quaternion_iff

/-- On the quaternions with zero real part the pairing is the inner product for which `i`, `j`,
`k` are orthonormal: `(x i + y j + z k, x' i + y' j + z' k) = x x' + y y' + z z'`. -/
theorem inner_quaternion_of_re_eq_zero {X Y : ℍ[ℝ]} (hX : X.re = 0) :
    inner ℝ X Y = X.imI * Y.imI + X.imJ * Y.imJ + X.imK * Y.imK := by
  rw [inner_quaternion_eq, hX, zero_mul, zero_add]

end Setting

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] in
/-- The forms of the connections take their values in the quaternions with zero real part. -/
theorem Connection.re_apply_eq_zero (a : Connection I M (unitary ℍ[ℝ])) (x : M)
    (v : Fin 1 → TangentSpace I x) : (a.toFun x v).re = 0 :=
  (mem_lieAlgebra_unitary_quaternion_iff _).1 (a.mem_lieAlgebra' x v)

/-- **The formula.**  The Atiyah–Bott form of `a` and `b` is the integral, divided by
`2 π ^ 2`, of any two-form `α` whose value on tangent vectors `u`, `v` is
`(a u, b v) - (a v, b u)`. -/
theorem atiyahBottForm_eq_integral (o : Manifold.Orientation I M)
    (a b : Connection I M (unitary ℍ[ℝ])) (α : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (hα : ∀ (x : M) (u v : TangentSpace I x), α x ![u, v] =
      inner ℝ (a.toFun x ![u]) (b.toFun x ![v]) - inner ℝ (a.toFun x ![v]) (b.toFun x ![u])) :
    atiyahBottForm o a b = Manifold.integral I o α / (2 * π ^ 2) := by
  have h : Manifold.wedgeOne I (innerSL ℝ) a.toFun b.toFun = α := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hv : v = ![v 0, v 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hv, hα]
    exact Manifold.wedgeOne_apply_one (innerSL ℝ) a.toFun b.toFun x (v 0) (v 1)
  rw [atiyahBottForm, h]
  ring

/-- The Atiyah–Bott form is antisymmetric. -/
theorem atiyahBottForm_swap (o : Manifold.Orientation I M)
    (a b : Connection I M (unitary ℍ[ℝ])) :
    atiyahBottForm o b a = -atiyahBottForm o a b := by
  rw [atiyahBottForm, atiyahBottForm, wedgeOne_innerSL_swap a.toFun b.toFun,
    Manifold.integral_smul]
  simp

/-- The Atiyah–Bott form vanishes on the pairs `(a, a)`. -/
theorem atiyahBottForm_self (o : Manifold.Orientation I M)
    (a : Connection I M (unitary ℍ[ℝ])) : atiyahBottForm o a a = 0 := by
  have h := atiyahBottForm_swap o a a
  linarith

/-- The Atiyah–Bott form is homogeneous in its second argument. -/
theorem atiyahBottForm_smul_right (o : Manifold.Orientation I M) (c : ℝ)
    (a b : Connection I M (unitary ℍ[ℝ])) :
    atiyahBottForm o a (Connection.smul c b) = c * atiyahBottForm o a b := by
  have h : Manifold.wedgeOne I (innerSL ℝ) a.toFun (Connection.smul c b).toFun =
      fun x => c • Manifold.wedgeOne I (innerSL ℝ) a.toFun b.toFun x :=
    Manifold.wedgeOne_smul_right (innerSL ℝ) a.toFun c b.toFun
  rw [atiyahBottForm, atiyahBottForm, h, Manifold.integral_smul, smul_eq_mul]
  ring

/-- The Atiyah–Bott form is homogeneous in its first argument. -/
theorem atiyahBottForm_smul_left (o : Manifold.Orientation I M) (c : ℝ)
    (a b : Connection I M (unitary ℍ[ℝ])) :
    atiyahBottForm o (Connection.smul c a) b = c * atiyahBottForm o a b := by
  rw [← neg_neg (atiyahBottForm o (Connection.smul c a) b), ← atiyahBottForm_swap,
    atiyahBottForm_smul_right, atiyahBottForm_swap]
  ring

/-- Over a compact manifold the Atiyah–Bott form is additive in its second argument. -/
theorem atiyahBottForm_add_right [CompactSpace M] (o : Manifold.Orientation I M)
    (a b b' : Connection I M (unitary ℍ[ℝ])) :
    atiyahBottForm o a (b.addQuaternion b') = atiyahBottForm o a b + atiyahBottForm o a b' := by
  have h : Manifold.wedgeOne I (innerSL ℝ) a.toFun (b.addQuaternion b').toFun =
      fun x => Manifold.wedgeOne I (innerSL ℝ) a.toFun b.toFun x +
        Manifold.wedgeOne I (innerSL ℝ) a.toFun b'.toFun x :=
    Manifold.wedgeOne_add_right (innerSL ℝ) a.toFun b.toFun b'.toFun
  rw [atiyahBottForm, atiyahBottForm, atiyahBottForm, h,
    Manifold.integral_add_of_isSmoothForm I o
      (Manifold.DifferentialFormSanity.isSmoothForm_wedgeOne (innerSL ℝ) a.smooth' b.smooth')
      (Manifold.DifferentialFormSanity.isSmoothForm_wedgeOne (innerSL ℝ) a.smooth' b'.smooth')]
  ring

/-- Over a compact manifold the Atiyah–Bott form is additive in its first argument. -/
theorem atiyahBottForm_add_left [CompactSpace M] (o : Manifold.Orientation I M)
    (a a' b : Connection I M (unitary ℍ[ℝ])) :
    atiyahBottForm o (a.addQuaternion a') b = atiyahBottForm o a b + atiyahBottForm o a' b := by
  rw [← neg_neg (atiyahBottForm o (a.addQuaternion a') b), ← atiyahBottForm_swap,
    atiyahBottForm_add_right, atiyahBottForm_swap o a b, atiyahBottForm_swap o a' b]
  ring

/-- Reversing the orientation of the surface changes the sign of the Atiyah–Bott form. -/
theorem atiyahBottForm_neg_orientation (o : Manifold.Orientation I M)
    (a b : Connection I M (unitary ℍ[ℝ])) :
    atiyahBottForm (-o) a b = -atiyahBottForm o a b := by
  rw [atiyahBottForm, atiyahBottForm, Manifold.integral_neg_orientation]
  ring

/-- Outside the source's setting: on a manifold whose dimension is not two the Atiyah–Bott
form is zero. -/
theorem atiyahBottForm_of_finrank_ne_two (o : Manifold.Orientation I M)
    (a b : Connection I M (unitary ℍ[ℝ])) (h : finrank ℝ E ≠ 2) : atiyahBottForm o a b = 0 := by
  rw [atiyahBottForm, Manifold.integral_of_degree_ne I o _ (fun h2 => h h2.symm), mul_zero]

end General

section Torus

open Manifold

/-- The flat torus `ℝ² / ℤ²` is a closed connected surface: it is compact and connected, and it
has no boundary. -/
theorem flatTorus_two_closed_connected :
    CompactSpace (FlatTorus 2) ∧ ConnectedSpace (FlatTorus 2) ∧
      BoundarylessManifold (𝓡 2) (FlatTorus 2) :=
  ⟨inferInstance, inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2))), inferInstance⟩

/-- **The flat torus.**  On the flat torus `ℝ² / ℤ²`, a closed connected oriented surface, the
Atiyah–Bott form of the connections `X dx + Y dy` and `X' dx + Y' dy` with constant coefficients
is `((X, Y') - (Y, X')) / (2 π ^ 2)`. -/
theorem atiyahBottForm_flatTorusQuaternion {X Y X' Y' : ℍ[ℝ]} (hX : X.re = 0) (hY : Y.re = 0)
    (hX' : X'.re = 0) (hY' : Y'.re = 0) :
    atiyahBottForm (FlatTorus.orientation 2) (Connection.flatTorusQuaternion X Y hX hY)
        (Connection.flatTorusQuaternion X' Y' hX' hY') =
      (inner ℝ X Y' - inner ℝ Y X') / (2 * π ^ 2) := by
  rw [atiyahBottForm, integral_wedgeOne_flatTorusQuaternion (innerSL ℝ) hX hY hX' hY',
    innerSL_apply_apply, innerSL_apply_apply]
  ring

/-- On the flat torus, `ω (X dx, Y dy) = (X, Y) / (2 π ^ 2)`. -/
theorem atiyahBottForm_flatTorus_dx_dy {X Y : ℍ[ℝ]} (hX : X.re = 0) (hY : Y.re = 0) :
    atiyahBottForm (FlatTorus.orientation 2) (Connection.flatTorusQuaternion X 0 hX rfl)
        (Connection.flatTorusQuaternion 0 Y rfl hY) = inner ℝ X Y / (2 * π ^ 2) :=
  (atiyahBottForm_flatTorusQuaternion _ _ _ _).trans (by rw [inner_zero_left, sub_zero])

/-- On the flat torus, `ω (i dx, i dy) = 1 / (2 π ^ 2)`, for the quaternion `i`, the image of
the complex number `i`. -/
theorem atiyahBottForm_flatTorus_I_dx_I_dy :
    atiyahBottForm (FlatTorus.orientation 2)
        (Connection.flatTorusQuaternion Complex.I 0 re_quaternion_I rfl)
        (Connection.flatTorusQuaternion 0 Complex.I rfl re_quaternion_I) = 1 / (2 * π ^ 2) :=
  (atiyahBottForm_flatTorus_dx_dy _ _).trans (by rw [inner_quaternion_I_self])

/-- On the flat torus, `ω (i dy, i dx) = -1 / (2 π ^ 2)`: the form is not symmetric. -/
theorem atiyahBottForm_flatTorus_I_dy_I_dx :
    atiyahBottForm (FlatTorus.orientation 2)
        (Connection.flatTorusQuaternion 0 Complex.I rfl re_quaternion_I)
        (Connection.flatTorusQuaternion Complex.I 0 re_quaternion_I rfl) = -1 / (2 * π ^ 2) :=
  (atiyahBottForm_swap _ _ _).trans (by
    rw [atiyahBottForm_flatTorus_I_dx_I_dy]
    ring)

/-- On the flat torus, `ω (i dx, i dx) = 0`, although the connection `i dx` is not zero. -/
theorem atiyahBottForm_flatTorus_I_dx_I_dx :
    atiyahBottForm (FlatTorus.orientation 2)
        (Connection.flatTorusQuaternion Complex.I 0 re_quaternion_I rfl)
        (Connection.flatTorusQuaternion Complex.I 0 re_quaternion_I rfl) = 0 :=
  atiyahBottForm_self _ _

/-- **Nondegeneracy on the torus.**  For a connection `a` on the flat torus whose form is not
zero, the Atiyah–Bott form of `a` and of its rotation `v ↦ a (J v)` is positive. -/
theorem atiyahBottForm_flatTorusRotate_pos
    {a : Connection (𝓡 2) (FlatTorus 2) (unitary ℍ[ℝ])} (ha : a.toFun ≠ 0) :
    0 < atiyahBottForm (FlatTorus.orientation 2) a a.flatTorusRotate :=
  mul_pos (by positivity) (integral_wedgeOne_inner_flatTorusRotate_pos ha)

/-- The Atiyah–Bott form on the flat torus is nondegenerate: a connection `a` with
`ω (a, b) = 0` for every connection `b` is zero. -/
theorem eq_zero_of_atiyahBottForm_flatTorus_eq_zero
    {a : Connection (𝓡 2) (FlatTorus 2) (unitary ℍ[ℝ])}
    (h : ∀ b : Connection (𝓡 2) (FlatTorus 2) (unitary ℍ[ℝ]),
      atiyahBottForm (FlatTorus.orientation 2) a b = 0) : a.toFun = 0 := by
  by_contra ha
  exact (atiyahBottForm_flatTorusRotate_pos ha).ne' (h _)

end Torus

end Gauge
