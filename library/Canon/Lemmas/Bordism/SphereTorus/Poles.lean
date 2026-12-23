/-
Stereographic coordinates of the sphere at the two poles.
-/
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Canon.Lemmas.Bordism.SphereTorus.Defs
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Manifold.Orientation.Euclidean

/-!
# Coordinates of the sphere at the two poles

The inverse stereographic coordinates `BordismB.SphereTorus.northChart` and
`BordismB.SphereTorus.southChart` are smooth maps of the plane into the sphere which send the
origin to the poles and preserve orientation.  In polar coordinates of the plane they are
spherical coordinates: the point at distance `r` from the origin in the direction `θ` goes to the
point of colatitude `2 arctan (r / 2)`, measured from the pole, and longitude `±θ`.
-/

open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace BordismB.SphereTorus

open MarkedSurface

/-- The vector `(4 a, 4 b, e (4 - a² - b²)) / (a² + b² + 4)` depends smoothly on a point of the
plane when `a` is its first coordinate and `b` a smooth function of it. -/
theorem contDiff_stereoVec {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ ∞ g) (e : ℝ) :
    ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) =>
      (!₂[4 * w 0 / (w 0 ^ 2 + g w ^ 2 + 4), 4 * g w / (w 0 ^ 2 + g w ^ 2 + 4),
        e * (4 - w 0 ^ 2 - g w ^ 2) / (w 0 ^ 2 + g w ^ 2 + 4)] : EuclideanSpace ℝ (Fin 3)) := by
  have h0 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => w 0 :=
    contDiff_euclidean.1 contDiff_id 0
  have hD : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => w 0 ^ 2 + g w ^ 2 + 4 :=
    ((h0.pow 2).add (hg.pow 2)).add contDiff_const
  have hD0 : ∀ w : EuclideanSpace ℝ (Fin 2), w 0 ^ 2 + g w ^ 2 + 4 ≠ 0 := fun w => by
    positivity
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_const.mul h0).div hD hD0
  · exact (contDiff_const.mul hg).div hD hD0
  · exact (contDiff_const.mul ((contDiff_const.sub (h0.pow 2)).sub (hg.pow 2))).div hD hD0

/-- The coordinates at the north pole, read in `ℝ³`, are smooth. -/
theorem contDiff_coe_northChart :
    ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => (northChart w : EuclideanSpace ℝ (Fin 3)) :=
  contDiff_stereoVec (contDiff_euclidean.1 contDiff_id 1) 1

/-- The coordinates at the south pole, read in `ℝ³`, are smooth. -/
theorem contDiff_coe_southChart :
    ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => (southChart w : EuclideanSpace ℝ (Fin 3)) :=
  contDiff_stereoVec (contDiff_euclidean.1 contDiff_id 1).neg (-1)

/-- The coordinates at the north pole are smooth. -/
theorem contMDiff_northChart : ContMDiff (𝓡 2) (𝓡 2) ∞ northChart := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiff.codRestrict_sphere (contMDiff_iff_contDiff.2 contDiff_coe_northChart)
    (fun w => (northChart w).2)

/-- The coordinates at the south pole are smooth. -/
theorem contMDiff_southChart : ContMDiff (𝓡 2) (𝓡 2) ∞ southChart := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiff.codRestrict_sphere (contMDiff_iff_contDiff.2 contDiff_coe_southChart)
    (fun w => (southChart w).2)

/-- The coordinates at the north pole send the origin to the north pole. -/
theorem northChart_zero : northChart 0 = north := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [northChart, north]

/-- The coordinates at the south pole send the origin to the south pole. -/
theorem southChart_zero : southChart 0 = south := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [southChart, south]

/-- The double-angle formula for the sine in terms of the tangent of the half angle:
`sin (2 arctan (r / 2)) = 4 r / (r² + 4)`. -/
theorem sin_two_mul_arctan_half (r : ℝ) :
    Real.sin (2 * Real.arctan (r / 2)) = 4 * r / (r ^ 2 + 4) := by
  have h : (0 : ℝ) < 1 + (r / 2) ^ 2 := by positivity
  have hs : Real.sqrt (1 + (r / 2) ^ 2) ^ 2 = 1 + (r / 2) ^ 2 := Real.sq_sqrt h.le
  have hs0 : Real.sqrt (1 + (r / 2) ^ 2) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have h1 : 2 * (r / 2 / Real.sqrt (1 + (r / 2) ^ 2)) * (1 / Real.sqrt (1 + (r / 2) ^ 2)) =
      r / Real.sqrt (1 + (r / 2) ^ 2) ^ 2 := by
    field_simp
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, h1, hs]
  field_simp
  ring

/-- The double-angle formula for the cosine in terms of the tangent of the half angle:
`cos (2 arctan (r / 2)) = (4 - r²) / (r² + 4)`. -/
theorem cos_two_mul_arctan_half (r : ℝ) :
    Real.cos (2 * Real.arctan (r / 2)) = (4 - r ^ 2) / (r ^ 2 + 4) := by
  rw [Real.cos_two_mul, Real.cos_sq_arctan]
  field_simp
  ring

/-- In polar coordinates, the coordinates at the north pole are spherical coordinates. -/
theorem northChart_polar (r θ : ℝ) :
    northChart (polar r θ) =
      sphPt !₂[2 / Real.pi * Real.arctan (r / 2), θ / (2 * Real.pi)] := by
  have hπ : Real.pi * (2 / Real.pi * Real.arctan (r / 2)) = 2 * Real.arctan (r / 2) := by
    field_simp
  have hθ : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by
    field_simp
  have hD : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 + 4 = r ^ 2 + 4 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hN : 4 - (r * Real.cos θ) ^ 2 - (r * Real.sin θ) ^ 2 = 4 - r ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  apply Subtype.ext
  ext i
  fin_cases i
  · simp [northChart, sphPt, polar, hπ, hθ, hD, sin_two_mul_arctan_half]
    ring
  · simp [northChart, sphPt, polar, hπ, hθ, hD, sin_two_mul_arctan_half]
    ring
  · simp [northChart, sphPt, polar, hπ, hθ, hD, hN, cos_two_mul_arctan_half]

/-- In polar coordinates, the coordinates at the south pole are spherical coordinates, with the
colatitude measured from the south pole and the longitude reversed. -/
theorem southChart_polar (r θ : ℝ) :
    southChart (polar r (-θ)) =
      sphPt !₂[1 - 2 / Real.pi * Real.arctan (r / 2), θ / (2 * Real.pi)] := by
  have hπ : Real.pi * (1 - 2 / Real.pi * Real.arctan (r / 2)) =
      Real.pi - 2 * Real.arctan (r / 2) := by
    field_simp
  have hθ : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by
    field_simp
  have hD : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 + 4 = r ^ 2 + 4 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hN : 4 - (r * Real.cos θ) ^ 2 - (r * Real.sin θ) ^ 2 = 4 - r ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  apply Subtype.ext
  ext i
  fin_cases i
  · simp [southChart, sphPt, polar, hπ, hθ, hD, sin_two_mul_arctan_half]
    ring
  · simp [southChart, sphPt, polar, hπ, hθ, hD, sin_two_mul_arctan_half]
    ring
  · simp [southChart, sphPt, polar, hπ, hθ, hD, hN, cos_two_mul_arctan_half]
    ring

/-- The derivative at `0` of the curve `t ↦ (4 t / (t² + 4)) u + (e (4 - t²) / (t² + 4)) v` is the
vector `u`. -/
theorem hasDerivAt_stereoLine (e : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t : ℝ => (4 * t / (t ^ 2 + 4)) • u + (e * (4 - t ^ 2) / (t ^ 2 + 4)) • v)
      u 0 := by
  have hb : HasDerivAt (fun t : ℝ => t ^ 2 + 4) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).add_const (4 : ℝ)
  have h1 : HasDerivAt (fun t : ℝ => 4 * t / (t ^ 2 + 4)) 1 0 := by
    have ha : HasDerivAt (fun t : ℝ => 4 * t) 4 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (4 : ℝ)
    have h := ha.fun_div hb (by norm_num)
    have h' : (4 * ((0 : ℝ) ^ 2 + 4) - 4 * 0 * 0) / ((0 : ℝ) ^ 2 + 4) ^ 2 = 1 := by norm_num
    rw [h'] at h
    exact h
  have h2 : HasDerivAt (fun t : ℝ => e * (4 - t ^ 2) / (t ^ 2 + 4)) 0 0 := by
    have ha : HasDerivAt (fun t : ℝ => e * (4 - t ^ 2)) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_sub (4 : ℝ)).const_mul e
    have h := ha.fun_div hb (by norm_num)
    have h' : (0 * ((0 : ℝ) ^ 2 + 4) - e * (4 - 0 ^ 2) * 0) / ((0 : ℝ) ^ 2 + 4) ^ 2 = 0 := by
      norm_num
    rw [h'] at h
    exact h
  have h3 := (h1.smul_const u).add (h2.smul_const v)
  rw [one_smul, zero_smul, add_zero] at h3
  exact h3

/-- The coordinates at the north pole along the `j`-th coordinate axis of the plane. -/
theorem coe_northChart_smul_single (j : Fin 2) (t : ℝ) :
    (northChart (t • EuclideanSpace.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin 3)) =
      (4 * t / (t ^ 2 + 4)) • EuclideanSpace.single j.castSucc (1 : ℝ) +
        (1 * (4 - t ^ 2) / (t ^ 2 + 4)) • EuclideanSpace.single 2 (1 : ℝ) := by
  ext i
  fin_cases j <;> fin_cases i <;> simp [northChart]

/-- The coordinates at the south pole along the `j`-th coordinate axis of the plane. -/
theorem coe_southChart_smul_single (j : Fin 2) (t : ℝ) :
    (southChart (t • EuclideanSpace.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin 3)) =
      (4 * t / (t ^ 2 + 4)) • ((-1 : ℝ) ^ (j : ℕ) • EuclideanSpace.single j.castSucc (1 : ℝ)) +
        (-1 * (4 - t ^ 2) / (t ^ 2 + 4)) • EuclideanSpace.single 2 (1 : ℝ) := by
  ext i
  fin_cases j <;> fin_cases i <;> simp [southChart, neg_div]

/-- The partial derivatives at the origin of the coordinates at the north pole, read in `ℝ³`: the
`j`-th one is the `j`-th basis vector. -/
theorem fderiv_coe_northChart_zero_single (j : Fin 2) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) => (northChart w : EuclideanSpace ℝ (Fin 3))) 0
      (EuclideanSpace.single j (1 : ℝ)) = EuclideanSpace.single j.castSucc (1 : ℝ) := by
  have hg : DifferentiableAt ℝ
      (fun w : EuclideanSpace ℝ (Fin 2) => (northChart w : EuclideanSpace ℝ (Fin 3))) 0 :=
    contDiff_coe_northChart.differentiable (by simp) 0
  have h1 := hg.hasFDerivAt.hasLineDerivAt (EuclideanSpace.single j (1 : ℝ))
  have h2 : HasDerivAt (fun t : ℝ =>
      (northChart (t • EuclideanSpace.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin 3)))
      (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) => (northChart w : EuclideanSpace ℝ (Fin 3))) 0
        (EuclideanSpace.single j (1 : ℝ))) 0 := by
    simpa [HasLineDerivAt] using h1
  refine h2.unique ?_
  rw [funext (coe_northChart_smul_single j)]
  exact hasDerivAt_stereoLine 1 _ _

/-- The partial derivatives at the origin of the coordinates at the south pole, read in `ℝ³`: the
first one is the first basis vector and the second one is minus the second basis vector. -/
theorem fderiv_coe_southChart_zero_single (j : Fin 2) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) => (southChart w : EuclideanSpace ℝ (Fin 3))) 0
      (EuclideanSpace.single j (1 : ℝ)) =
        (-1 : ℝ) ^ (j : ℕ) • EuclideanSpace.single j.castSucc (1 : ℝ) := by
  have hg : DifferentiableAt ℝ
      (fun w : EuclideanSpace ℝ (Fin 2) => (southChart w : EuclideanSpace ℝ (Fin 3))) 0 :=
    contDiff_coe_southChart.differentiable (by simp) 0
  have h1 := hg.hasFDerivAt.hasLineDerivAt (EuclideanSpace.single j (1 : ℝ))
  have h2 : HasDerivAt (fun t : ℝ =>
      (southChart (t • EuclideanSpace.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin 3)))
      (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) => (southChart w : EuclideanSpace ℝ (Fin 3))) 0
        (EuclideanSpace.single j (1 : ℝ))) 0 := by
    simpa [HasLineDerivAt] using h1
  refine h2.unique ?_
  rw [funext (coe_southChart_smul_single j)]
  exact hasDerivAt_stereoLine (-1) _ _

/-- The coordinates at the north pole preserve orientation at the origin, from the standard
orientation of the plane to the standard orientation of the sphere. -/
theorem preservesAt_northChart_zero :
    (Orientation.euclidean 2).PreservesAt (sphereOrientation 2) northChart 0 := by
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 2
    (contMDiff_northChart.mdifferentiableAt (by simp))]
  have hfam : (Fin.cons (northChart 0 : EuclideanSpace ℝ (Fin 3)) fun j : Fin 2 =>
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) => (northChart y : EuclideanSpace ℝ (Fin 3))) 0
        (EuclideanSpace.single j (1 : ℝ)) : Fin 3 → EuclideanSpace ℝ (Fin 3)) =
      ![!₂[0, 0, 1], !₂[1, 0, 0], !₂[0, 1, 0]] := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [Fin.cons_zero, northChart_zero]
      ext i
      fin_cases i <;> simp [north]
    · rw [Fin.cons_succ, fderiv_coe_northChart_zero_single]
      ext i
      fin_cases j <;> fin_cases i <;> simp
  rw [hfam, Module.Basis.det_apply]
  have hM : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      ![(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)), !₂[1, 0, 0], !₂[0, 1, 0]] =
        !![0, 1, 0; 0, 0, 1; 1, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Module.Basis.toMatrix_apply]
  rw [hM, Matrix.det_fin_three]
  simp

/-- The coordinates at the south pole preserve orientation at the origin, from the standard
orientation of the plane to the standard orientation of the sphere. -/
theorem preservesAt_southChart_zero :
    (Orientation.euclidean 2).PreservesAt (sphereOrientation 2) southChart 0 := by
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 2
    (contMDiff_southChart.mdifferentiableAt (by simp))]
  have hfam : (Fin.cons (southChart 0 : EuclideanSpace ℝ (Fin 3)) fun j : Fin 2 =>
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) => (southChart y : EuclideanSpace ℝ (Fin 3))) 0
        (EuclideanSpace.single j (1 : ℝ)) : Fin 3 → EuclideanSpace ℝ (Fin 3)) =
      ![!₂[0, 0, -1], !₂[1, 0, 0], !₂[0, -1, 0]] := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [Fin.cons_zero, southChart_zero]
      ext i
      fin_cases i <;> simp [south]
    · rw [Fin.cons_succ, fderiv_coe_southChart_zero_single]
      ext i
      fin_cases j <;> fin_cases i <;> simp
  rw [hfam, Module.Basis.det_apply]
  have hM : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      ![(!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)), !₂[1, 0, 0], !₂[0, -1, 0]] =
        !![0, 1, 0; 0, 0, -1; -1, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Module.Basis.toMatrix_apply]
  rw [hM, Matrix.det_fin_three]
  simp

end BordismB.SphereTorus
