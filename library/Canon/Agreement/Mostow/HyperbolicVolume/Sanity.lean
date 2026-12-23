import Canon.Agreement.Mostow.HyperbolicVolume
import Canon.Geometry.Hyperbolic.RegularSimplex
import Canon.Lemmas.Hyperbolic.HalfSpaceModelIsometry
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow

/-!
# Tests for the coordinates of hyperbolic volume

* The point `(1, 2, 3)` of the half-space model becomes `(1 + 2i, 3)`, and `(0, 0, 1)` becomes
  `(0, 1)`.
* In every dimension the height and the distance are kept; `(1, 2, 3, 4)` stays `(1, 2, 3, 4)`.
* The vector and the height are kept in the type `UpperHalfSpace n`: `(1, 2, 3)` stays `(1, 2, 3)`,
  and in dimension 3 the distance is the library's distance of `UpperHalfSpace`.
* The distance of the half-space model is the library's distance of `Hyperbolic.UpperHalfSpace`,
  whose points are those of the codomain.
* The complex coordinates invert the library's isometry from `Hyperbolic.UpperHalfSpace` onto the
  half-space model.
-/

noncomputable section

namespace RefAgreement.Mostow.HyperbolicVolumeTests

/-- The point with coordinates `(1, 2, 3)`. -/
def sample : HalfSpace 3 :=
  (⟨!₂[1, 2, 3], show (0 : ℝ) < 3 by norm_num⟩ : Hyperbolic.HalfSpaceModel 2)

/-- It becomes `(1 + 2i, 3)`. -/
theorem complexCoordinates_sample :
    (halfSpaceComplexCoordinates sample).1.1 = 1 + 2 * Complex.I ∧
      (halfSpaceComplexCoordinates sample).1.2 = 3 := by
  refine ⟨Complex.ext ?_ ?_, rfl⟩
  · change (1 : ℝ) = _; simp
  · change (2 : ℝ) = _; simp

/-- The vector is kept, so the height is the last coordinate. -/
theorem coordinates_val (n : ℕ) (x : Hyperbolic.HalfSpaceModel n) :
    ((halfSpaceCoordinates n x).coe) = x.1 :=
  rfl

/-- The point `(1, 2, 3)` stays `(1, 2, 3)` in the type `UpperHalfSpace 2`. -/
theorem coordinates_sample :
    (halfSpaceCoordinates 2 sample).coe 0 = 1 ∧ (halfSpaceCoordinates 2 sample).coe 1 = 2 ∧
      (halfSpaceCoordinates 2 sample).coe 2 = 3 :=
  ⟨rfl, rfl, rfl⟩

/-- In dimension three the coordinates keep the distance of the type `UpperHalfSpace`. -/
theorem coordinates_dist (x y : HalfSpace 3) :
    UpperHalfSpace.hyperbolicDist (halfSpaceCoordinates 2 x) (halfSpaceCoordinates 2 y) =
      dist x y :=
  rfl

/-- The point with coordinates `(1, 2, 3, 4)`. -/
def sampleFour : HalfSpace 4 :=
  (⟨!₂[1, 2, 3, 4], show (0 : ℝ) < 4 by norm_num⟩ : Hyperbolic.HalfSpaceModel 3)

/-- In dimension four every coordinate is kept: `(1, 2, 3, 4)` stays `(1, 2, 3, 4)`. -/
theorem coordinates_sampleFour :
    (halfSpaceCoordinates 3 sampleFour).coe 0 = 1 ∧
      (halfSpaceCoordinates 3 sampleFour).coe 1 = 2 ∧
      (halfSpaceCoordinates 3 sampleFour).coe 2 = 3 ∧
        (halfSpaceCoordinates 3 sampleFour).coe 3 = 4 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- In every dimension they keep the height. -/
theorem coordinates_height (n : ℕ) (x : Hyperbolic.HalfSpaceModel n) :
    (halfSpaceCoordinates n x).coe (Fin.last n) = x.height :=
  rfl

/-- In every dimension the hyperbolic cosine of the distance is the one of the coordinates. -/
theorem coordinates_cosh_dist (n : ℕ) (x y : Hyperbolic.HalfSpaceModel n) :
    Real.cosh (dist x y) = 1 +
      ‖(halfSpaceCoordinates n x).coe - (halfSpaceCoordinates n y).coe‖ ^ 2 /
      (2 * (halfSpaceCoordinates n x).coe (Fin.last n) *
        (halfSpaceCoordinates n y).coe (Fin.last n)) :=
  Hyperbolic.HalfSpaceModel.cosh_dist x y

/-- The point with coordinates `(0, 0, 1)`. -/
def sampleAxis : HalfSpace 3 :=
  (⟨!₂[0, 0, 1], show (0 : ℝ) < 1 by norm_num⟩ : Hyperbolic.HalfSpaceModel 2)

/-- The point `(0, 0, 1)` becomes `(0, 1)`. -/
theorem complexCoordinates_sampleAxis :
    (halfSpaceComplexCoordinates sampleAxis).1.1 = 0 ∧
      (halfSpaceComplexCoordinates sampleAxis).1.2 = 1 :=
  ⟨Complex.ext rfl rfl, rfl⟩

/-- The coordinates keep the distance. -/
theorem complexCoordinates_dist (x y : HalfSpace 3) :
    Hyperbolic.UpperHalfSpace.hyperbolicDist (halfSpaceComplexCoordinates x)
      (halfSpaceComplexCoordinates y) = dist x y := by
  let a : Hyperbolic.HalfSpaceModel 2 := x
  let b : Hyperbolic.HalfSpaceModel 2 := y
  have h : Complex.normSq
      ((halfSpaceComplexCoordinates x).1.1 - (halfSpaceComplexCoordinates y).1.1) +
      ((halfSpaceComplexCoordinates x).1.2 - (halfSpaceComplexCoordinates y).1.2) ^ 2 =
        ‖a.1 - b.1‖ ^ 2 := by
    change Complex.normSq ((⟨a.1 0, a.1 1⟩ : ℂ) - ⟨b.1 0, b.1 1⟩) + (a.1 2 - b.1 2) ^ 2 = _
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Complex.normSq_apply]
    ring
  change 2 * Real.arsinh (√(Complex.normSq ((halfSpaceComplexCoordinates x).1.1 -
    (halfSpaceComplexCoordinates y).1.1) + ((halfSpaceComplexCoordinates x).1.2 -
      (halfSpaceComplexCoordinates y).1.2) ^ 2) /
        (2 * √((halfSpaceComplexCoordinates x).1.2 * (halfSpaceComplexCoordinates y).1.2))) = _
  rw [h, Real.sqrt_sq (norm_nonneg _)]
  rfl

/-- The complex coordinates are the inverse of the library's isometry from the upper half-space
of `ℂ × ℝ` onto the half-space model. -/
theorem complexCoordinates_eq_symm (x : HalfSpace 3) :
    (halfSpaceComplexCoordinates x : Hyperbolic.UpperHalfSpace) =
        Hyperbolic.upperHalfSpaceIsometryEquiv.symm x ∧
      Hyperbolic.upperHalfSpaceIsometryEquiv (halfSpaceComplexCoordinates x) = x :=
  ⟨rfl, Hyperbolic.upperHalfSpaceIsometryEquiv.apply_symm_apply x⟩

/-- Their inverse sends `(z, t)` to the vector `(re z, im z, t)`. -/
theorem complexCoordinates_symm_val (p : {p : ℂ × ℝ // 0 < p.2}) :
    Subtype.val (halfSpaceComplexCoordinates.symm p) = !₂[p.1.1.re, p.1.1.im, p.1.2] :=
  rfl

end RefAgreement.Mostow.HyperbolicVolumeTests

end
