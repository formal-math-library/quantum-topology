/-
The charts of the unit sphere of space by the complex plane preserve orientation.
-/
import Canon.Lemmas.CGP.PlaneVector
import Canon.Lemmas.Manifold.Orientation.Sphere
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The charts of the sphere by the complex plane

For a real scale `s ≠ 0`, the map which sends the point `(u, v)` of the plane to the point
`(2a, 2b, 1 - a² - b²) / (1 + a² + b²)` of the unit sphere of space, where
`(a, b) = (s (u - 1) - 1, s v)`, is a smooth map of the plane into the sphere which preserves
orientation, for the standard orientations of the plane and of the sphere: the position vector
of the image point followed by the two partial derivatives has the determinant
`4 s² / (1 + a² + b²)²`.

## Main definitions and results

* `CGP.planeChart s`: the chart of the unit sphere at the scale `s`.
* `CGP.contMDiff_planeChart`: the chart is smooth.
* `CGP.preserves_planeChart`: the chart preserves orientation, for `s ≠ 0`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace CGP

/-- The velocity of a line of the plane, read on the sphere: for the line
`t ↦ (p + q t, p' + q' t)` of stereographic coordinates, the velocity at `t = 0` is the sum of
`(2q, 2q', -2(p q + p' q')) / (1 + p² + p'²)` and of a multiple of the position vector. -/
theorem exists_hasDerivAt_stereoVector (p q p' q' : ℝ) :
    ∃ c : ℝ, HasDerivAt (fun t : ℝ => stereoVector (p + q * t) (p' + q' * t))
      ((1 + (p ^ 2 + p' ^ 2))⁻¹ •
          ((2 * q) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
            (2 * q') • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
            (-(2 * (p * q + p' * q'))) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) +
        c • ((2 * p) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (2 * p') • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          (1 - (p ^ 2 + p' ^ 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) 0 := by
  have hlin : ∀ a b : ℝ, HasDerivAt (fun t : ℝ => a + b * t) b 0 := fun a b => by
    have h : HasDerivAt (fun t : ℝ => b * t) (b * 1) 0 :=
      HasDerivAt.const_mul b (hasDerivAt_id (0 : ℝ))
    have h' := (hasDerivAt_const_add_iff a).2 h
    simpa using h'
  have hsq : ∀ a b : ℝ, HasDerivAt (fun t : ℝ => (a + b * t) ^ 2) (2 * (a * b)) 0 := fun a b => by
    have h : HasDerivAt (fun t : ℝ => (a + b * t) ^ 2)
        (((2 : ℕ) : ℝ) * (a + b * 0) ^ (2 - 1) * b) 0 := HasDerivAt.pow (hlin a b) 2
    have he : ((2 : ℕ) : ℝ) * (a + b * 0) ^ (2 - 1) * b = 2 * (a * b) := by
      norm_num
      ring
    rwa [he] at h
  have hs : HasDerivAt (fun t : ℝ => (p + q * t) ^ 2 + (p' + q' * t) ^ 2)
      (2 * (p * q) + 2 * (p' * q')) 0 := HasDerivAt.add (hsq p q) (hsq p' q')
  have hφ : DifferentiableAt ℝ
      (fun t : ℝ => (1 + ((p + q * t) ^ 2 + (p' + q' * t) ^ 2))⁻¹) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + ((p + q * t) ^ 2 + (p' + q' * t) ^ 2))
        (2 * (p * q) + 2 * (p' * q')) 0 := (hasDerivAt_const_add_iff (1 : ℝ)).2 hs
    have h0 : (1 : ℝ) + ((p + q * 0) ^ 2 + (p' + q' * 0) ^ 2) ≠ 0 := by positivity
    exact (HasDerivAt.inv h1 h0).differentiableAt
  refine ⟨deriv (fun t : ℝ => (1 + ((p + q * t) ^ 2 + (p' + q' * t) ^ 2))⁻¹) 0, ?_⟩
  have hg : HasDerivAt (fun t : ℝ =>
      (2 * (p + q * t)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (2 * (p' + q' * t)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (1 - ((p + q * t) ^ 2 + (p' + q' * t) ^ 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      ((2 * q) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (2 * q') • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (-(2 * (p * q) + 2 * (p' * q'))) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 :=
    HasDerivAt.add (HasDerivAt.add
      (HasDerivAt.smul_const (HasDerivAt.const_mul 2 (hlin p q)) _)
      (HasDerivAt.smul_const (HasDerivAt.const_mul 2 (hlin p' q')) _))
      (HasDerivAt.smul_const (HasDerivAt.const_sub 1 hs) _)
  have h : HasDerivAt (fun t : ℝ => stereoVector (p + q * t) (p' + q' * t)) _ 0 :=
    HasDerivAt.smul hφ.hasDerivAt hg
  have he : (-(2 * (p * q + p' * q')) : ℝ) = -(2 * (p * q) + 2 * (p' * q')) := by ring
  convert h using 1
  rw [he]
  simp

/-- The chart of the sphere by the plane at the scale `s`, read in space: the point of
stereographic coordinates `(s (u - 1) - 1, s v)`, for a point `(u, v)` of the plane. -/
def planeMap (s : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  stereoVector (s * (w 0 - 1) - 1) (s * w 1)

/-- The map `planeMap s` takes a point `(u, v)` of the plane to the point `stereoVector (s (u - 1) -
1) (s v)` of space. -/
theorem planeMap_eq (s : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    planeMap s w = stereoVector (s * (w 0 - 1) - 1) (s * w 1) :=
  rfl

/-- The chart is a smooth map of the plane into space. -/
theorem contDiff_planeMap (s : ℝ) : ContDiff ℝ ∞ (planeMap s) := by
  unfold planeMap stereoVector
  have h0 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => w 0 := contDiff_piLp_apply 2
  have h1 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => w 1 := contDiff_piLp_apply 2
  have ha : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => s * (w 0 - 1) - 1 :=
    (contDiff_const.mul (h0.sub contDiff_const)).sub contDiff_const
  have hb : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => s * w 1 := contDiff_const.mul h1
  have hD : ∀ w : EuclideanSpace ℝ (Fin 2),
      (1 : ℝ) + ((s * (w 0 - 1) - 1) ^ 2 + (s * w 1) ^ 2) ≠ 0 := fun w => by positivity
  have hs : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) =>
      (s * (w 0 - 1) - 1) ^ 2 + (s * w 1) ^ 2 := (ha.pow 2).add (hb.pow 2)
  exact ((contDiff_const.add hs).inv hD).smul
    ((((contDiff_const.mul ha).smul contDiff_const).add
      ((contDiff_const.mul hb).smul contDiff_const)).add
      ((contDiff_const.sub hs).smul contDiff_const))

/-- The two partial derivatives of the chart at a point `(u, v)` of stereographic coordinates
`(a, b) = (s (u - 1) - 1, s v)`: they are `(2s, 0, -2sa) / (1 + a² + b²)` and
`(0, 2s, -2sb) / (1 + a² + b²)` up to multiples of the position vector. -/
theorem exists_fderiv_planeMap (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ c₀ c₁ : ℝ,
      fderiv ℝ (planeMap s) x (EuclideanSpace.single 0 1) =
        (1 + ((s * (x 0 - 1) - 1) ^ 2 + (s * x 1) ^ 2))⁻¹ •
            ((2 * s) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
              ((2 : ℝ) * 0) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
              (-(2 * ((s * (x 0 - 1) - 1) * s + s * x 1 * 0))) •
                EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) +
          c₀ • ((2 * (s * (x 0 - 1) - 1)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
            (2 * (s * x 1)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
            (1 - ((s * (x 0 - 1) - 1) ^ 2 + (s * x 1) ^ 2)) •
              EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∧
      fderiv ℝ (planeMap s) x (EuclideanSpace.single 1 1) =
        (1 + ((s * (x 0 - 1) - 1) ^ 2 + (s * x 1) ^ 2))⁻¹ •
            (((2 : ℝ) * 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
              (2 * s) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
              (-(2 * ((s * (x 0 - 1) - 1) * 0 + s * x 1 * s))) •
                EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) +
          c₁ • ((2 * (s * (x 0 - 1) - 1)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
            (2 * (s * x 1)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
            (1 - ((s * (x 0 - 1) - 1) ^ 2 + (s * x 1) ^ 2)) •
              EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  have hd : DifferentiableAt ℝ (planeMap s) x :=
    ((contDiff_planeMap s).differentiable (by simp)).differentiableAt
  obtain ⟨c₀, h0⟩ := exists_hasDerivAt_stereoVector (s * (x 0 - 1) - 1) s (s * x 1) 0
  obtain ⟨c₁, h1⟩ := exists_hasDerivAt_stereoVector (s * (x 0 - 1) - 1) 0 (s * x 1) s
  refine ⟨c₀, c₁, ?_, ?_⟩
  · rw [← hd.lineDeriv_eq_fderiv]
    have he : (fun t : ℝ => planeMap s (x + t • EuclideanSpace.single 0 1)) =
        fun t : ℝ => stereoVector (s * (x 0 - 1) - 1 + s * t) (s * x 1 + 0 * t) := by
      funext t
      rw [planeMap_eq]
      congr 1
      · simp; ring
      · simp
    refine HasLineDerivAt.lineDeriv ?_
    unfold HasLineDerivAt
    rw [he]
    exact h0
  · rw [← hd.lineDeriv_eq_fderiv]
    have he : (fun t : ℝ => planeMap s (x + t • EuclideanSpace.single 1 1)) =
        fun t : ℝ => stereoVector (s * (x 0 - 1) - 1 + 0 * t) (s * x 1 + s * t) := by
      funext t
      rw [planeMap_eq]
      congr 1
      · simp
      · simp; ring
    refine HasLineDerivAt.lineDeriv ?_
    unfold HasLineDerivAt
    rw [he]
    exact h1

/-- The determinant of the position vector of the point of stereographic coordinates `(a, b)`
followed by the vectors `(2s, 0, -2sa) / (1 + a² + b²)` and `(0, 2s, -2sb) / (1 + a² + b²)`,
each changed by a multiple of the position vector, is `4 s² / (1 + a² + b²)²`. -/
theorem det_stereoVector_frame (s a b c₀ c₁ : ℝ) (v : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (h0 : v 0 = stereoVector a b)
    (h1 : v 1 = (1 + (a ^ 2 + b ^ 2))⁻¹ •
        ((2 * s) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          ((2 : ℝ) * 0) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          (-(2 * (a * s + b * 0))) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) +
      c₀ • ((2 * a) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (2 * b) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (1 - (a ^ 2 + b ^ 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
    (h2 : v 2 = (1 + (a ^ 2 + b ^ 2))⁻¹ •
        (((2 : ℝ) * 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (2 * s) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          (-(2 * (a * 0 + b * s))) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) +
      c₁ • ((2 * a) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (2 * b) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (1 - (a ^ 2 + b ^ 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det v =
      4 * s ^ 2 * ((1 + (a ^ 2 + b ^ 2))⁻¹) ^ 2 := by
  have hD : (1 : ℝ) + (a ^ 2 + b ^ 2) ≠ 0 := by positivity
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, h0, h1, h2]
  simp [stereoVector]
  field_simp
  ring

/-- The chart of the sphere by the plane at the scale `s`: the point of the sphere of
stereographic coordinates `(s (u - 1) - 1, s v)`, for a point `(u, v)` of the plane. -/
def planeChart (s : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨planeMap s w, mem_sphere_zero_iff_norm.2 (norm_stereoVector _ _)⟩

/-- The real vector space `ℝ³` has dimension `2 + 1`, recorded as a fact for the manifold structure
of the sphere. -/
private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The chart of the sphere by the plane is smooth. -/
theorem contMDiff_planeChart (s : ℝ) : ContMDiff (𝓡 2) (𝓡 2) ∞ (planeChart s) :=
  ContMDiff.codRestrict_sphere (n := 2) (contDiff_planeMap s).contMDiff fun _ =>
    mem_sphere_zero_iff_norm.2 (norm_stereoVector _ _)

/-- For a scale `s ≠ 0`, the chart of the sphere by the plane preserves orientation, for the
standard orientation of the plane and the standard orientation of the sphere as the boundary of
the unit ball. -/
theorem preserves_planeChart {s : ℝ} (hs : s ≠ 0) :
    (Manifold.Orientation.euclidean 2).Preserves (Manifold.sphereOrientation 2)
      (planeChart s) := by
  intro x
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 2
    ((contMDiff_planeChart s).mdifferentiableAt (by simp))]
  obtain ⟨c₀, c₁, h0, h1⟩ := exists_fderiv_planeMap s x
  rw [det_stereoVector_frame s (s * (x 0 - 1) - 1) (s * x 1) c₀ c₁ _ (planeMap_eq s x) h0 h1]
  positivity

end CGP
