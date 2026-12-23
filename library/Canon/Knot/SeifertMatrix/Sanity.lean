/-
Tests for Seifert matrices of links in Euclidean 3-space.
-/
import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Knot.SeifertMatrixDisc
import Canon.Lemmas.Knot.SeifertMatrixAnnulus
import Canon.Lemmas.Knot.SeifertMatrixBand
import Canon.Lemmas.Knot.SeifertMatrixHandle
import Canon.Lemmas.Knot.HandcuffGenus
import Canon.Lemmas.Knot.SeifertForm
import Canon.Lemmas.Knot.SeifertMatrixIsotopy
import Canon.Lemmas.Knot.SeifertMatrixPushOff
import Canon.Lemmas.Knot.SeifertMatrixSymmetry
import Canon.Lemmas.Knot.SeifertUnimodular
import Canon.Lemmas.Knot.SeifertJump
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Alexander.SeifertFormula
import Canon.Lemmas.Alexander.ConwayNormalized
import Canon.Lemmas.Alexander.TorusKnot
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Lemmas.Knot.SeifertDiscParam
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.LaurentPolynomial.SeifertDeterminant
import Canon.Lemmas.LaurentPolynomial.SeifertTrefoil
import Canon.Lemmas.Knot.SeifertNormal
import Canon.Lemmas.Knot.SeifertMatrixExistence
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.TrefoilFibration
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.TypeCompact

/-!
# Tests for Seifert matrices

The tests use the standard unknot `Knot.unknot`, the circle `t ↦ (cos t, sin t, 0)`, and the flat
disc `Knot.planeDisc` that it bounds.

* The examples are given in coordinates: the unknot `(cos t, sin t, 0)`, the flat disc and the
  flat annulus in the plane `z = 0`, the band with one full twist around the unit circle with
  its two edges and its normal field along the core, and the torus with one hole with its
  equation, its longitude, its meridian and its normal field.
* The disc with the upward unit normal field is an oriented Seifert surface of the unknot; with
  the downward field, with a tangent field or with a field of length two it is not.
* The only matrices of the Seifert form of the disc are the empty ones, so the empty matrix is a
  Seifert matrix of the unknot.
* For a knot an oriented Seifert surface is a Seifert surface in the sense of
  `Knot.IsSeifertSurface`.
* The flat annulus `Knot.planeAnnulus` with the upward field is an oriented Seifert surface of the
  link `Knot.annulusLink` of its two boundary circles, the outer one counterclockwise and the
  inner one clockwise.  Its first homology has rank one, and a closed curve of the plane does not
  link its vertical translates, so the matrices of its Seifert form are exactly the `1 × 1` zero
  matrix.
* The band `Knot.twistedBand` with one full twist around the plane unit circle, with its normal
  field `Knot.bandNormal`, is an oriented Seifert surface of the Hopf link `Knot.bandLink` of its
  two boundary circles.  Every closed curve that goes once around the band has linking number
  `-1` with its push-off, so the matrices of the Seifert form of the band are exactly the `1 × 1`
  matrix with entry `-1`, which is therefore a Seifert matrix of this Hopf link.
* On every oriented Seifert surface the small push-offs along the normal field leave the
  surface, so the linking number of a closed curve of the surface with the push-off of another
  one does not depend on the size of the push-off once it is small: smooth closed curves whose
  classes form a basis of the first homology always have a Seifert matrix.
* For a link with at least one component the positive unit normal field of an oriented Seifert
  surface is determined at the points of the surface, and the matrices of the Seifert form see
  the field only there: being a Seifert matrix involves no choice of normal field.
* On an oriented Seifert surface the linking number of a closed curve with the push-off of
  another one depends only on the classes of the two curves in the first homology and is
  bilinear in them.  So any two matrices of the Seifert form of the surface are congruent by an
  invertible integer matrix, `S' = Pᵀ S P`, and have the same `det (S - Sᵀ)` and the same
  `det (t^{1/2} S - t^{-1/2} Sᵀ)`.
* Isotopic links have the same Seifert matrices: an ambient isotopy carries a Seifert surface,
  its normal field and the curves of a basis to a Seifert surface with the same linking numbers.
  So every link isotopic to the unknot has the empty Seifert matrix.
* The torus with one hole `Knot.handleSurface`, with the unit normal field `Knot.handleNormal`
  that points into the solid torus, is an oriented Seifert surface of genus one of the unknot.
  In the basis of its longitude and its meridian the matrix of its Seifert form has rows `0, 0`
  and `-1, 0`: a Seifert matrix of size two of the unknot, which is not symmetric.  Every matrix
  of the Seifert form of this surface has size two, has `det (S - Sᵀ) = 1` and
  `det (t^{1/2} S - t^{-1/2} Sᵀ) = 1`.
* The matrix of linking numbers of given curves with their push-offs is determined by the curves
  and follows their order.  For the longitude and the meridian of the torus with one hole, in
  this order, it has rows `0, 0` and `-1, 0`, not the transposed rows `0, -1` and `0, 0`, which
  belong to the opposite order: the first index is that of the curve that stays, the second that
  of the curve that is pushed off.
* Reversing the direction of every component of a link transposes its Seifert matrices, and the
  reflection `(x, y, z) ↦ (x, y, -z)` turns a Seifert matrix `S` into `-Sᵀ`.  So the reversed
  unknot has the Seifert matrix with rows `0, -1` and `0, 0`, and the mirror image of the Hopf
  link of the band has the Seifert matrix `(1)`; the determinant
  `det (t^{1/2} S - t^{-1/2} Sᵀ)` is kept by reversal and, up to the sign `(-1)^r`, by the
  reflection.
* Seifert matrices of knots are unimodular: on an oriented Seifert surface of genus `g` of a
  knot every matrix `S` of the Seifert form has size `2 g` and `det (S - Sᵀ) = 1`, the
  determinant of the intersection form.  So a Seifert matrix of a knot has even size and, when
  not empty, is not symmetric; no matrix of size one is a Seifert matrix of a knot, while `(-1)`
  is one of the Hopf link; and `t^{-g} det (t S - Sᵀ)` is unchanged by `t ↦ t⁻¹` with value `1`
  at `t = 1`.
* The Seifert form minus its transpose is the intersection form: on an oriented Seifert
  surface, for two of the curves that do not meet `S i j = S j i`, and for two that cross once
  `S i j - S j i` is the sign of the crossing, `1` if the velocity of the curve `j`, the
  velocity of the curve `i` and the positive normal form a positive frame of `ℝ³`, else `-1`.
  The longitude and the meridian of the torus with one hole cross once, with sign `1` for the
  meridian over the longitude, in agreement with the computed matrix.
* The determinant `det (t^{1/2} S - t^{-1/2} Sᵀ)` of a Seifert matrix of a knot is the
  Conway-normalised Alexander polynomial of the knot, so it is the same for all Seifert matrices
  of isotopic knots, whatever the surfaces and the sizes; it is `1` for every Seifert matrix of
  a knot isotopic to the unknot, so the matrix with rows `-1, 1` and `0, -1`, whose determinant
  is `t - 1 + t⁻¹`, is not a Seifert matrix of the unknot.
* Every Seifert matrix of the left trefoil knot `Knot.leftTrefoil` and of the right trefoil
  knot has `det (t^{1/2} S - t^{-1/2} Sᵀ) = t - 1 + t⁻¹`.  So a Seifert matrix of the trefoil
  has size at least two: the trefoil bounds no disc; and no matrix is a Seifert matrix of both
  the unknot and the trefoil.
* Every knot of `ℝ³` has a Seifert matrix, and every Seifert surface of genus `g` of a knot, in
  the sense of `Knot.IsSeifertSurface`, carries one of size `2 g`.  The size of a Seifert matrix
  of a knot is at least twice the genus `Knot.genus` of the knot, and size twice the genus
  occurs: a knot has the empty Seifert matrix exactly when its genus is zero, and the trefoil
  has a Seifert matrix of size two.
* The determinant `det (t^{1/2} S - t^{-1/2} Sᵀ)` is `1` on the flat disc and
  `t^{-1/2} - t^{1/2}` on the band with one full twist.  On an oriented Seifert surface with one
  matrix `S` of size `2 g` with `det (S - Sᵀ) = 1`, this determinant is, for every matrix of
  that size, a Laurent polynomial in `t` that is unchanged by `t ↦ t⁻¹` and has the value `1`
  at `t = 1`.
-/

namespace Knot

open scoped Manifold ContDiff Topology

/-! ### Push-offs -/

/-- Pushing off by `0` does nothing. -/
theorem pushOff_zero (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (c : ℝ → EuclideanSpace ℝ (Fin 3)) : IsSeifertMatrix.pushOff ν 0 c = c := by
  funext t
  simp [IsSeifertMatrix.pushOff]

/-- The push-off moves each point `c t` by `ε` times the vector of the field at that point. -/
theorem pushOff_sub (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (c : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    IsSeifertMatrix.pushOff ν ε c t - c t = ε • ν (c t) := by
  simp [IsSeifertMatrix.pushOff]

/-- Pushing the origin off by `1` along the upward unit field gives the point at height `1`. -/
theorem pushOff_upward_height :
    IsSeifertMatrix.pushOff (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1
      (fun _ => 0) 0 2 = 1 := by
  simp [IsSeifertMatrix.pushOff]

/-- The push-off of the standard unknot curve along the upward unit field by `ε` is the same
circle at height `ε`. -/
theorem pushOff_unknot_upward (ε t : ℝ) (i : Fin 1) :
    IsSeifertMatrix.pushOff (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ε (unknot i) t =
      !₂[Real.cos t, Real.sin t, ε] := by
  ext j
  fin_cases j <;> simp [IsSeifertMatrix.pushOff, unknot_apply, unknotCurve]

/-! ### The examples in coordinates -/

/-- The standard unknot is the unit circle `t ↦ (cos t, sin t, 0)` of the plane `z = 0`, run
counterclockwise when seen from above; `unknotCurve` is the same curve. -/
theorem unknot_zero_eq (t : ℝ) :
    unknot 0 t = !₂[Real.cos t, Real.sin t, 0] ∧ unknotCurve t = !₂[Real.cos t, Real.sin t, 0] :=
  ⟨rfl, rfl⟩

/-- The flat disc is the unit disc of the plane `z = 0`. -/
theorem planeDisc_eq_setOf :
    planeDisc = {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} := rfl

/-- The flat annulus is the part of the plane `z = 0` between the circles of radii `1/2` and
`2` around the origin. -/
theorem planeAnnulus_eq_setOf :
    planeAnnulus = {x : EuclideanSpace ℝ (Fin 3) |
      x 2 = 0 ∧ 1 / 4 ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 4} := rfl

/-- The outer circle of the flat annulus runs counterclockwise when seen from above. -/
theorem annulusLink_zero_eq (t : ℝ) :
    annulusLink 0 t = !₂[2 * Real.cos t, 2 * Real.sin t, 0] :=
  annulusCurve_zero t

/-- The inner circle of the flat annulus runs clockwise when seen from above. -/
theorem annulusLink_one_eq (t : ℝ) :
    annulusLink 1 t = !₂[Real.cos t / 2, -(Real.sin t / 2), 0] :=
  annulusCurve_one t

/-- The band with one full twist: the points at signed distance `s`, `|s| ≤ 1/2`, from the
point `(c, σ, 0)` of the unit circle in the direction `(-σ c, -σ σ, c)`, which turns once around
the circle. -/
theorem mem_twistedBand_iff_exists (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ twistedBand ↔ ∃ c σ s : ℝ, c ^ 2 + σ ^ 2 = 1 ∧ |s| ≤ 1 / 2 ∧
      p = !₂[(1 - s * σ) * c, (1 - s * σ) * σ, s * c] := Iff.rfl

/-- The first edge of the band with one full twist. -/
theorem bandLink_zero_eq (t : ℝ) :
    bandLink 0 t = !₂[(1 + Real.sin t / 2) * Real.cos t, -((1 + Real.sin t / 2) * Real.sin t),
      Real.cos t / 2] :=
  bandCurve_zero t

/-- The second edge of the band with one full twist. -/
theorem bandLink_one_eq (t : ℝ) :
    bandLink 1 t = !₂[(1 + Real.sin t / 2) * Real.cos t, (1 + Real.sin t / 2) * Real.sin t,
      -(Real.cos t / 2)] :=
  bandCurve_one t

/-- Along the core circle of the band with one full twist the normal field is
`(cos t cos t, cos t sin t, sin t)`: it turns once around the circle. -/
theorem bandNormal_core_eq (t : ℝ) :
    bandNormal !₂[Real.cos t, Real.sin t, 0] =
      !₂[Real.cos t * Real.cos t, Real.cos t * Real.sin t, Real.sin t] :=
  bandNormal_unknotCurve t

/-- The push-off of the core circle of the band with one full twist along the normal field of
the band. -/
theorem pushOff_bandNormal_core_eq (ε t : ℝ) :
    IsSeifertMatrix.pushOff bandNormal ε unknotCurve t =
      !₂[(1 + ε * Real.cos t) * Real.cos t, (1 + ε * Real.cos t) * Real.sin t,
        ε * Real.sin t] := by
  show unknotCurve t + ε • bandNormal (unknotCurve t) = _
  rw [bandNormal_unknotCurve]
  ext j
  fin_cases j <;> simp [unknotCurve] <;> ring

/-- The torus with one hole: the part `z ≤ 0` of the torus
`y² (7 + x²) = (9 - s) (s - 1)`, `s = 8 (1 + z)² + x²`, which meets the plane `z = 0` in the
unit circle. -/
theorem mem_handleSurface_iff_eq (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ handleSurface ↔
      q 1 ^ 2 * (7 + q 0 ^ 2) -
        (9 - (8 * (1 + q 2) ^ 2 + q 0 ^ 2)) * (8 * (1 + q 2) ^ 2 + q 0 ^ 2 - 1) = 0 ∧
      q 2 ≤ 0 := Iff.rfl

/-- The longitude of the torus with one hole: an ellipse in the plane `y = 0`. -/
theorem handleLongitude_eq (t : ℝ) :
    handleLongitude t = !₂[-Real.sin t, 0, -Real.cos t / √8 - 1] := rfl

/-- The meridian of the torus with one hole: a closed curve in the plane `x = 0`. -/
theorem handleMeridian_eq (t : ℝ) :
    handleMeridian t =
      !₂[0, -4 * Real.sin t / √7, -3 * √(5 / 9 - 4 / 9 * Real.cos t) / √8 - 1] := rfl

/-- The normal field of the torus with one hole is a negative multiple of the gradient of the
equation of the torus: it points into the solid torus, where the equation is negative. -/
theorem handleNormal_eq_smul_gradient (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ c : ℝ, c < 0 ∧ handleNormal p =
      c • !₂[2 * p 0 * (p 1 ^ 2 + 2 * (8 * (1 + p 2) ^ 2 + p 0 ^ 2) - 10),
        2 * p 1 * (7 + p 0 ^ 2), 32 * (8 * (1 + p 2) ^ 2 + p 0 ^ 2 - 5) * (1 + p 2)] :=
  ⟨-1 / √(handleRadicand p),
    div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.2 (handleRadicand_pos p)), rfl⟩

/-- At the point `(0, 0, -1/√8 - 1)` where the longitude and the meridian of the torus with one
hole cross, the normal vector points down. -/
theorem handleNormal_crossing_eq :
    handleNormal !₂[0, 0, -1 / √8 - 1] = !₂[0, 0, -1] := by
  have h8 : (0 : ℝ) < √8 := Real.sqrt_pos.2 (by norm_num)
  have e0 : (!₂[0, 0, -1 / √8 - 1] : EuclideanSpace ℝ (Fin 3)) = handleLongitude 0 := by
    rw [handleLongitude_eq, Real.sin_zero, Real.cos_zero, neg_zero]
  have hmem : handleLongitude 0 ∈ handleSurface := by
    rw [← handleBasisLoop_zero_exp]
    exact (handleBasisLoop 0 (Circle.exp 0)).2
  have hunit := norm_handleNormal hmem.1
  have hR : 0 < √(handleRadicand (handleLongitude 0)) :=
    Real.sqrt_pos.2 (handleRadicand_pos _)
  set k : ℝ := -1 / √(handleRadicand (handleLongitude 0)) * (128 / √8) with hk
  have hkneg : k < 0 := by
    have h1 : 0 < 1 / √(handleRadicand (handleLongitude 0)) * (128 / √8) := by positivity
    have h2 : k = -(1 / √(handleRadicand (handleLongitude 0)) * (128 / √8)) := by
      rw [hk]
      ring
    linarith
  have hN : handleNormal (handleLongitude 0) = !₂[0, 0, k] := by
    rw [handleNormal, handleGrad_handleLongitude, Real.sin_zero, Real.cos_zero]
    ext j
    fin_cases j <;> simp [Surface.point₃, hk]
  rw [e0, hN]
  rw [hN, EuclideanSpace.norm_eq] at hunit
  have hk1 : |k| = 1 := by
    simpa [Fin.sum_univ_three, Real.sqrt_sq_eq_abs] using hunit
  have hk2 : k = -1 := by
    rw [abs_of_neg hkneg] at hk1
    linarith
  rw [hk2]

/-! ### Oriented Seifert surfaces -/

/-- The flat disc with the upward unit normal field is an oriented Seifert surface of the
standard unknot: the circle runs counterclockwise seen from above. -/
theorem isOrientedSeifertSurface_unknot_planeDisc :
    IsSeifertMatrix.IsOrientedSurface unknot planeDisc
      (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  refine ⟨⟨0, planeDisc_isOfType⟩, ?_, ?_, contDiff_const, fun p _ => by simp, ?_⟩
  · intro p hp
    rw [carrier_unknot] at hp
    exact isSurfaceAt_planeDisc hp
  · intro p hp
    rw [carrier_unknot] at hp ⊢
    exact isSurfaceWithEdgeAt_planeDisc hp
  · intro γ w hγ hw
    obtain ⟨h1, h2⟩ := planeDisc_velocity hγ hw 1
    refine ⟨h1, fun i t h0 => ?_⟩
    obtain ⟨d, hd, hdet⟩ := h2 i t h0
    rw [hdet, one_mul]
    exact hd

/-- The flat disc with the downward unit normal field is not an oriented Seifert surface of the
standard unknot: the downward field is the positive normal for the clockwise circle. -/
theorem not_isOrientedSeifertSurface_unknot_planeDisc_downward :
    ¬ IsSeifertMatrix.IsOrientedSurface unknot planeDisc
      (fun _ => EuclideanSpace.single (2 : Fin 3) (-1 : ℝ)) := by
  rintro ⟨-, -, -, -, -, h⟩
  have h1 := (h radialCurve _ radialCurve_mem_planeDisc hasDerivWithinAt_radialCurve).2 0 0
    (radialCurve_zero 0)
  rw [det_single_two_deriv_unknot] at h1
  simp at h1
  linarith

/-- A unit vector field tangent to the flat disc is not a normal field of it. -/
theorem not_isOrientedSeifertSurface_unknot_planeDisc_tangent :
    ¬ IsSeifertMatrix.IsOrientedSurface unknot planeDisc
      (fun _ => EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
  rintro ⟨-, -, -, -, -, h⟩
  have h1 := (h radialCurve _ radialCurve_mem_planeDisc hasDerivWithinAt_radialCurve).1
  simp at h1

/-- A normal field of length two is not a unit normal field. -/
theorem not_isOrientedSeifertSurface_unknot_planeDisc_long :
    ¬ IsSeifertMatrix.IsOrientedSurface unknot planeDisc
      (fun _ => EuclideanSpace.single (2 : Fin 3) (2 : ℝ)) := by
  rintro ⟨-, -, -, -, h, -⟩
  have h1 := h 0 zero_mem_planeDisc
  simp at h1

/-- The empty set is not an oriented Seifert surface of the standard unknot. -/
theorem not_isOrientedSeifertSurface_unknot_empty
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    ¬ IsSeifertMatrix.IsOrientedSurface unknot ∅ ν := by
  rintro ⟨-, -, h, -⟩
  have hp : unknot 0 0 ∈ unknot.carrier := Set.mem_iUnion.2 ⟨0, Set.mem_range_self 0⟩
  exact (mem_of_isSurfaceWithEdgeAt (h _ hp) hp).elim

/-- For a knot, an oriented Seifert surface is a Seifert surface, and the orientation is the
extra datum: a smooth unit normal field for which the knot runs in the positive direction. -/
theorem isOrientedSeifertSurface_iff_isSeifertSurface
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (F : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsSeifertMatrix.IsOrientedSurface K F ν ↔ IsSeifertSurface K F ∧ ContDiff ℝ ∞ ν ∧
      (∀ p ∈ F, ‖ν p‖ = 1) ∧
      ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
        (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 →
          inner ℝ (ν (γ 0)) w = 0 ∧
            ∀ i t, γ 0 = K i t →
              0 ≤ (Matrix.of ![w.ofLp, (ν (γ 0)).ofLp, (deriv (K i) t).ofLp]).det :=
  ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- An oriented Seifert surface contains its link. -/
theorem IsSeifertMatrix.IsOrientedSurface.carrier_subset {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) : L.carrier ⊆ F :=
  fun p hp => mem_of_isSurfaceWithEdgeAt (h.2.2.1 p hp) hp

/-! ### The Seifert form of the flat disc -/

/-- A matrix of the Seifert form of the flat disc is an empty matrix, and every empty matrix is
one: the first homology of the disc is trivial. -/
theorem isSeifertMatrixOn_planeDisc_iff (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) : IsSeifertMatrix.OnSurface planeDisc ν S ↔ r = 0 := by
  constructor
  · rintro ⟨x₀, -, b, -⟩
    have h1 := subsingleton_abelianization_planeDisc x₀
    have h2 : Subsingleton (Additive (Abelianization (FundamentalGroup planeDisc x₀))) :=
      Additive.toMul.injective.subsingleton
    exact eq_zero_of_basis_of_subsingleton b
  · rintro rfl
    have h1 := subsingleton_abelianization_planeDisc ⟨0, zero_mem_planeDisc⟩
    have h2 : Subsingleton (Additive (Abelianization
        (FundamentalGroup planeDisc ⟨0, zero_mem_planeDisc⟩))) :=
      Additive.toMul.injective.subsingleton
    exact ⟨⟨0, zero_mem_planeDisc⟩, fun i => i.elim0, Module.Basis.empty _, fun i => i.elim0,
      fun i => i.elim0, Filter.Eventually.of_forall fun _ i => i.elim0⟩

/-- The `1 × 1` zero matrix is not a matrix of the Seifert form of the flat disc. -/
theorem not_isSeifertMatrixOn_planeDisc_zero
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    ¬ IsSeifertMatrix.OnSurface planeDisc ν (0 : Matrix (Fin 1) (Fin 1) ℤ) := fun h =>
  one_ne_zero ((isSeifertMatrixOn_planeDisc_iff ν _).1 h)

/-- The size of a matrix of the Seifert form of a surface is the rank of its abelianised
fundamental group. -/
theorem IsSeifertMatrix.OnSurface.exists_finrank_eq {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (h : IsSeifertMatrix.OnSurface F ν S) :
    ∃ x₀ : F, Module.finrank ℤ (Additive (Abelianization (FundamentalGroup F x₀))) = r := by
  obtain ⟨x₀, -, b, -⟩ := h
  exact ⟨x₀, by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]⟩

/-! ### Seifert matrices -/

/-- The empty matrix is a Seifert matrix of the standard unknot, through the flat disc. -/
theorem isSeifertMatrix_unknot (S : Matrix (Fin 0) (Fin 0) ℤ) : IsSeifertMatrix unknot S :=
  ⟨planeDisc, fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ),
    isOrientedSeifertSurface_unknot_planeDisc, (isSeifertMatrixOn_planeDisc_iff _ S).2 rfl⟩

/-- A Seifert matrix of a link is a matrix of the Seifert form of a surface that contains the
link, and its size is the rank of the abelianised fundamental group of that surface. -/
theorem IsSeifertMatrix.exists_surface {n r : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {S : Matrix (Fin r) (Fin r) ℤ} (h : IsSeifertMatrix L S) :
    ∃ (F : Set (EuclideanSpace ℝ (Fin 3))) (x₀ : F), L.carrier ⊆ F ∧
      Module.finrank ℤ (Additive (Abelianization (FundamentalGroup F x₀))) = r := by
  obtain ⟨F, ν, hF, hS⟩ := h
  obtain ⟨x₀, hx⟩ := hS.exists_finrank_eq
  exact ⟨F, x₀, hF.carrier_subset, hx⟩

/-! ### The flat annulus -/

/-- The flat annulus with the upward unit normal field is an oriented Seifert surface of the link
of its two boundary circles, the outer circle counterclockwise and the inner circle clockwise. -/
theorem isOrientedSeifertSurface_annulusLink_planeAnnulus :
    IsSeifertMatrix.IsOrientedSurface annulusLink planeAnnulus
      (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  refine ⟨⟨0, Surface.isOfType_cylinder.of_homeomorph annulusHomeomorph.symm⟩,
    fun p hp => isSurfaceAt_planeAnnulus hp, fun p hp => isSurfaceWithEdgeAt_planeAnnulus hp,
    contDiff_const, fun p _ => by simp, ?_⟩
  intro γ w hγ hw
  obtain ⟨h1, h2⟩ := planeAnnulus_velocity hγ hw 1
  refine ⟨h1, fun i t h0 => ?_⟩
  obtain ⟨d, hd, hdet⟩ := h2 i t h0
  rw [hdet, one_mul]
  exact hd

/-- The flat annulus with the downward unit normal field is not an oriented Seifert surface of the
link of its boundary circles as directed above. -/
theorem not_isOrientedSeifertSurface_annulusLink_planeAnnulus_downward :
    ¬ IsSeifertMatrix.IsOrientedSurface annulusLink planeAnnulus
      (fun _ => EuclideanSpace.single (2 : Fin 3) (-1 : ℝ)) := by
  rintro ⟨-, -, -, -, -, h⟩
  have h1 := (h inwardCurve _ inwardCurve_mem_planeAnnulus hasDerivWithinAt_inwardCurve).2 0 0
    inwardCurve_zero
  rw [det_inwardCurve] at h1
  norm_num at h1

/-- The matrices of the Seifert form of the flat annulus, pushed off upwards, are exactly the
`1 × 1` zero matrix: the first homology of the annulus has rank one, and a closed curve of the
plane `z = 0` has linking number `0` with its vertical translates. -/
theorem isSeifertMatrixOn_planeAnnulus_iff {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) :
    IsSeifertMatrix.OnSurface planeAnnulus (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) S ↔
      r = 1 ∧ ∀ i j, S i j = 0 := by
  constructor
  · rintro ⟨x₀, a, b, ha, -, hS⟩
    refine ⟨eq_one_of_basis_planeAnnulus b, fun i j => ?_⟩
    obtain rfl : r = 1 := eq_one_of_basis_planeAnnulus b
    obtain ⟨ε, hε, hpos⟩ := (hS.and self_mem_nhdsWithin).exists
    have hpos' : (0 : ℝ) < ε := hpos
    rw [Subsingleton.elim j i, hε i i]
    exact curveLinkingNumber_add_vertical ((ha i).of_le (by exact_mod_cast le_top))
      (fun t => (a i (Circle.exp t)).2.1) hpos'.ne'
  · rintro ⟨rfl, hS⟩
    refine ⟨annulusCore 1, fun _ => annulusCore, annulusBasis _, fun _ => ?_,
      fun i => exists_representsLoop_annulusCore _ i, ?_⟩
    · rw [show (fun t : ℝ => (annulusCore (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) =
        unknotCurve from funext annulusCore_exp]
      exact contDiff_unknotCurve
    · filter_upwards [self_mem_nhdsWithin] with ε hε i j
      have hpos : (0 : ℝ) < ε := hε
      rw [hS i j]
      exact (curveLinkingNumber_add_vertical
        (c := fun t : ℝ => (annulusCore (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (by
          rw [show (fun t : ℝ => (annulusCore (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) =
            unknotCurve from funext annulusCore_exp]
          exact contDiff_unknotCurve.of_le (by exact_mod_cast le_top))
        (fun t => (annulusCore (Circle.exp t)).2.1) hpos.ne').symm

/-- The `1 × 1` matrix with entry `1` is not a matrix of the Seifert form of the flat annulus. -/
theorem not_isSeifertMatrixOn_planeAnnulus_one :
    ¬ IsSeifertMatrix.OnSurface planeAnnulus (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℤ) := fun h => by
  have h1 := ((isSeifertMatrixOn_planeAnnulus_iff _).1 h).2 0 0
  simp at h1

/-- The `2 × 2` zero matrix is not a matrix of the Seifert form of the flat annulus. -/
theorem not_isSeifertMatrixOn_planeAnnulus_zero_two :
    ¬ IsSeifertMatrix.OnSurface planeAnnulus (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (0 : Matrix (Fin 2) (Fin 2) ℤ) := fun h => by
  have h1 := ((isSeifertMatrixOn_planeAnnulus_iff _).1 h).1
  norm_num at h1

/-- The `1 × 1` zero matrix is a Seifert matrix of the link of two concentric circles of the
plane that run in opposite directions, through the flat annulus between them. -/
theorem isSeifertMatrix_annulusLink :
    IsSeifertMatrix annulusLink (0 : Matrix (Fin 1) (Fin 1) ℤ) :=
  ⟨planeAnnulus, fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ),
    isOrientedSeifertSurface_annulusLink_planeAnnulus,
    (isSeifertMatrixOn_planeAnnulus_iff _).2 ⟨rfl, fun _ _ => rfl⟩⟩

/-! ### The band with one full twist -/

/-- The band with one full twist around the plane unit circle,
`{((1 - s sin t) cos t, (1 - s sin t) sin t, s cos t) : |s| ≤ 1/2}`, with the normal field
`bandNormal`, is an oriented Seifert surface of the link of its two boundary circles run in
opposite senses, a Hopf link. -/
theorem isOrientedSeifertSurface_bandLink_twistedBand :
    IsSeifertMatrix.IsOrientedSurface bandLink twistedBand bandNormal := by
  refine ⟨⟨0, Surface.isOfType_cylinder.of_homeomorph bandHomeomorph.symm⟩,
    fun p hp => ?_, fun p hp => ?_, contDiff_bandNormal, fun p hp => norm_bandNormal hp,
    fun γ w hγ hw => twistedBand_velocity hγ hw⟩
  · rw [carrier_bandLink] at hp
    exact isSurfaceAt_twistedBand hp.1 fun he => hp.2 ⟨hp.1, he⟩
  · rw [carrier_bandLink] at hp ⊢
    exact isSurfaceWithEdgeAt_twistedBand hp.1 hp.2

/-- The core circle of the twisted band has linking number `-1` with its push-off along the
normal field of the band, by every amount `ε` with `0 < ε ≤ 1`: the push-off winds once around
the core. -/
theorem curveLinkingNumber_unknotCurve_pushOff_bandNormal {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    curveLinkingNumber unknotCurve (IsSeifertMatrix.pushOff bandNormal ε unknotCurve) = -1 :=
  curveLinkingNumber_unknotCurve_bandNormal h0 h1

/-- A smooth closed curve of the twisted band that goes once around the band, in either direction,
has linking number `-1` with its push-off along the normal field by every amount `ε` with
`0 < ε < 1/2`. -/
theorem curveLinkingNumber_pushOff_bandNormal_of_degree {a : C(Circle, twistedBand)}
    (ha : ContDiff ℝ ∞ fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hdeg : Circle.degree ((ContinuousMap.fst.comp
        (bandHomeomorph : C(twistedBand, Circle × unitInterval))).comp a) = 1 ∨
      Circle.degree ((ContinuousMap.fst.comp
        (bandHomeomorph : C(twistedBand, Circle × unitInterval))).comp a) = -1)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    curveLinkingNumber (fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
      (IsSeifertMatrix.pushOff bandNormal ε
        fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) = -1 :=
  curveLinkingNumber_pushOff_bandNormal ha hdeg h0 h1

/-- The matrices of the Seifert form of the twisted band are exactly the `1 × 1` matrix with
entry `-1`: the first homology of the band has rank one, and every closed curve of the band whose
class generates it has linking number `-1` with its push-off. -/
theorem isSeifertMatrixOn_twistedBand_iff {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) :
    IsSeifertMatrix.OnSurface twistedBand bandNormal S ↔ r = 1 ∧ ∀ i j, S i j = -1 := by
  have e : (fun t : ℝ => (bandCore (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) = unknotCurve :=
    funext bandCore_exp
  constructor
  · rintro ⟨x₀, a, b, ha, hb, hS⟩
    obtain rfl : r = 1 := eq_one_of_basis_twistedBand b
    refine ⟨rfl, fun i j => ?_⟩
    obtain ⟨ε, hε, hpos, hlt⟩ :=
      (hS.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
    obtain ⟨g, hg, hbg⟩ := hb 0
    have := simplyConnectedSpace_unitInterval
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hε 0 0]
    exact curveLinkingNumber_pushOff_bandNormal_of_degree (ha 0)
      (FundamentalGroup.degree_eq_one_or_neg_one_of_basis bandHomeomorph b hg hbg) hpos hlt
  · rintro ⟨rfl, hS⟩
    refine ⟨bandCore 1, fun _ => bandCore, bandBasis _, fun _ => ?_,
      fun i => exists_representsLoop_bandCore _ i, ?_⟩
    · rw [e]
      exact contDiff_unknotCurve
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε i j
      rw [e, curveLinkingNumber_unknotCurve_pushOff_bandNormal hε.1 hε.2, hS i j]

/-- The `1 × 1` matrix with entry `-1` is a matrix of the Seifert form of the twisted band: its
first homology is generated by the class of the core circle, which has linking number `-1` with
its push-off. -/
theorem isSeifertMatrixOn_twistedBand :
    IsSeifertMatrix.OnSurface twistedBand bandNormal !![-1] :=
  (isSeifertMatrixOn_twistedBand_iff _).2 ⟨rfl, fun i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rfl⟩

/-- The `1 × 1` matrix with entry `1` is not a matrix of the Seifert form of the twisted band: the
sign of the Seifert form is determined. -/
theorem not_isSeifertMatrixOn_twistedBand_one :
    ¬ IsSeifertMatrix.OnSurface twistedBand bandNormal !![1] := fun h => by
  have h1 := ((isSeifertMatrixOn_twistedBand_iff _).1 h).2 0 0
  norm_num at h1

/-- The `1 × 1` zero matrix is not a matrix of the Seifert form of the twisted band. -/
theorem not_isSeifertMatrixOn_twistedBand_zero :
    ¬ IsSeifertMatrix.OnSurface twistedBand bandNormal (0 : Matrix (Fin 1) (Fin 1) ℤ) := fun h => by
  have h1 := ((isSeifertMatrixOn_twistedBand_iff _).1 h).2 0 0
  norm_num at h1

/-- The `1 × 1` matrix with entry `-1` is a Seifert matrix of the Hopf link `bandLink`, through
the band with one full twist. -/
theorem isSeifertMatrix_bandLink :
    IsSeifertMatrix bandLink !![-1] :=
  ⟨twistedBand, bandNormal, isOrientedSeifertSurface_bandLink_twistedBand,
    isSeifertMatrixOn_twistedBand⟩

/-! ### The size of the push-off -/

/-- A small push-off of an oriented Seifert surface along its positive normal field does not meet
the surface: for every small enough `ε > 0`, a curve pushed off by `ε` is outside the surface at
every time at which the curve itself is in it. -/
theorem IsSeifertMatrix.IsOrientedSurface.eventually_pushOff_notMem {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (c : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ), c t ∈ F →
      IsSeifertMatrix.pushOff ν ε c t ∉ F := by
  obtain ⟨⟨g, hg⟩, hint, hedge, hν, hunit, hperp⟩ := h
  have hc : CompactSpace F := hg.compactSpace
  filter_upwards [eventually_forall_add_smul_notMem (isCompact_iff_compactSpace.2 hc) hint hedge
    hν.continuous.continuousOn hunit fun γ w hγ hw => (hperp γ w hγ hw).1] with ε hε c t hct
  exact hε (c t) hct

/-- The entries of a matrix of the Seifert form do not depend on the size of the push-off: for
two smooth closed curves `a`, `b` of an oriented Seifert surface, the linking number of `a` with
the push-off of `b` by `ε` along the positive normal field is the same for all small enough
`ε > 0`. -/
theorem IsSeifertMatrix.IsOrientedSurface.exists_eventually_curveLinkingNumber_eq {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) {a b : ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hpa : Function.Periodic a (2 * Real.pi))
    (hpb : Function.Periodic b (2 * Real.pi)) (haF : ∀ t, a t ∈ F) (hbF : ∀ t, b t ∈ F) :
    ∃ m : ℤ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      curveLinkingNumber a (IsSeifertMatrix.pushOff ν ε b) = m := by
  have hoff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ F, p + ε • ν p ∉ F := by
    filter_upwards [h.eventually_pushOff_notMem] with ε hε p hp
    exact hε (fun _ => p) 0 hp
  exact exists_eventually_curveLinkingNumber_add_smul_eq h.2.2.2.1 hoff ha hb hpa hpb haF hbF

/-- No rounding occurs in the linking numbers of the definition: for two smooth closed curves
`a`, `b` of an oriented Seifert surface and every small enough `ε > 0`, the integral of Gauss of
`a` and the push-off of `b` is exactly `4π` times their linking number. -/
theorem IsSeifertMatrix.IsOrientedSurface.eventually_linkingIntegral_pushOff_eq {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) {a b : ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hpa : Function.Periodic a (2 * Real.pi))
    (hpb : Function.Periodic b (2 * Real.pi)) (haF : ∀ t, a t ∈ F) (hbF : ∀ t, b t ∈ F) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), linkingIntegral a (IsSeifertMatrix.pushOff ν ε b) =
      4 * Real.pi * curveLinkingNumber a (IsSeifertMatrix.pushOff ν ε b) := by
  filter_upwards [h.eventually_pushOff_notMem] with ε hε
  have hsm : ContDiff ℝ 1 (IsSeifertMatrix.pushOff ν ε b) :=
    (hb.add ((h.2.2.2.1.comp hb).const_smul ε)).of_le (by simp)
  have hper : Function.Periodic (IsSeifertMatrix.pushOff ν ε b) (2 * Real.pi) := fun t => by
    simp only [IsSeifertMatrix.pushOff, hpb t]
  obtain ⟨m, hm⟩ := exists_int_linkingIntegral (ha.of_le (by simp)) hsm hpa hper
    fun s t hst => hε b t (hbF t) (hst ▸ haF s)
  rw [Link.curveLinkingNumber_eq_of_linkingIntegral_eq hm, hm]

/-- Smooth closed curves of an oriented Seifert surface of a link whose classes form a basis of
the first homology of the surface always have a Seifert matrix: the matrix of their linking
numbers with their push-offs, which do not depend on the size of the push-off once it is
small. -/
theorem IsSeifertMatrix.IsOrientedSurface.exists_isSeifertMatrix {n r : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) {x₀ : F} (a : Fin r → C(Circle, F))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hrep : ∀ i, ∃ g : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop g (a i) ∧
      b i = Additive.ofMul (Abelianization.of g)) :
    ∃ S : Matrix (Fin r) (Fin r) ℤ, IsSeifertMatrix L S ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
        S i j = curveLinkingNumber (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
          (IsSeifertMatrix.pushOff ν ε
            fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) := by
  have hper : ∀ i, Function.Periodic
      (fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) (2 * Real.pi) :=
    fun i t => by simp only [Circle.periodic_exp t]
  choose m hm using fun i j => h.exists_eventually_curveLinkingNumber_eq (hsm i) (hsm j)
    (hper i) (hper j) (fun t => (a i (Circle.exp t)).2) (fun t => (a j (Circle.exp t)).2)
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
      Matrix.of m i j = curveLinkingNumber
        (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (IsSeifertMatrix.pushOff ν ε
          fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      (hm i j).mono fun ε hε => hε.symm
  exact ⟨Matrix.of m, ⟨F, ν, h, x₀, a, b, hsm, hrep, hall⟩, hall⟩

/-! ### The normal field is no choice -/

/-- For a link with at least one component, the positive unit normal field of an oriented Seifert
surface is determined on the surface: two vector fields that make the same set an oriented
Seifert surface of the same link agree at its points. -/
theorem IsSeifertMatrix.IsOrientedSurface.normal_eq {n : ℕ} (hn : n ≠ 0)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν ν₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) (h₂ : IsSeifertMatrix.IsOrientedSurface L F ν₂)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F) : ν p = ν₂ p := by
  obtain ⟨⟨g, hg⟩, hint, hedge, hν, h1, ho⟩ := h
  obtain ⟨-, -, -, hν₂, h1₂, ho₂⟩ := h₂
  have hconn : ConnectedSpace F := hg.connectedSpace
  exact normal_eq_of_orientedSurface hn (isPreconnected_iff_preconnectedSpace.2 inferInstance)
    hint hedge hν.continuous.continuousOn hν₂.continuous.continuousOn h1 h1₂ ho ho₂ hp

/-- The matrices of the Seifert form of a surface depend on the vector field along which curves
are pushed off only through its values on the surface. -/
theorem IsSeifertMatrix.onSurface_congr_normal {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν ν₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : ∀ p ∈ F, ν p = ν₂ p)
    {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) :
    IsSeifertMatrix.OnSurface F ν S ↔ IsSeifertMatrix.OnSurface F ν₂ S := by
  have key : ∀ μ₁ μ₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      (∀ p ∈ F, μ₁ p = μ₂ p) → IsSeifertMatrix.OnSurface F μ₁ S →
        IsSeifertMatrix.OnSurface F μ₂ S := by
    rintro μ₁ μ₂ h12 ⟨x₀, a, b, ha, hb, hS⟩
    refine ⟨x₀, a, b, ha, hb, hS.mono fun ε hε i j => ?_⟩
    have e : IsSeifertMatrix.pushOff μ₂ ε
        (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) =
        IsSeifertMatrix.pushOff μ₁ ε
          (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) := by
      funext t
      simp only [IsSeifertMatrix.pushOff]
      rw [h12 _ (a j (Circle.exp t)).2]
    rw [e]
    exact hε i j
  exact ⟨key ν ν₂ h, key ν₂ ν fun p hp => (h p hp).symm⟩

/-- For a link with at least one component, being a Seifert matrix does not depend on a choice
of normal field: `S` is a Seifert matrix of `L` exactly when some set `F` is an oriented Seifert
surface of `L` for some vector field, and `S` is a matrix of the Seifert form of `F` pushed off
along every vector field that makes `F` an oriented Seifert surface of `L`. -/
theorem isSeifertMatrix_iff_forall_normal {n : ℕ} (hn : n ≠ 0)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) :
    IsSeifertMatrix L S ↔ ∃ F : Set (EuclideanSpace ℝ (Fin 3)),
      (∃ ν, IsSeifertMatrix.IsOrientedSurface L F ν) ∧
        ∀ ν, IsSeifertMatrix.IsOrientedSurface L F ν → IsSeifertMatrix.OnSurface F ν S := by
  constructor
  · rintro ⟨F, ν, hF, hS⟩
    exact ⟨F, ⟨ν, hF⟩, fun ν₂ hF₂ =>
      (IsSeifertMatrix.onSurface_congr_normal (fun p hp => hF.normal_eq hn hF₂ hp) S).1 hS⟩
  · rintro ⟨F, ⟨ν, hF⟩, hS⟩
    exact ⟨F, ν, hF, hS ν hF⟩

/-! ### The Seifert form is a bilinear form on the first homology -/

/-- The entries of a matrix of the Seifert form depend on the curves only through their classes:
two families of smooth closed curves of an oriented Seifert surface that are represented by the
same elements of the fundamental group have the same linking numbers with their push-offs. -/
theorem IsSeifertMatrix.IsOrientedSurface.eventually_curveLinkingNumber_eq_of_representsLoop
    {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) {x₀ : F} {r : ℕ}
    (g : Fin r → FundamentalGroup F x₀) (a a' : Fin r → C(Circle, F))
    (hrep : ∀ j, FundamentalGroup.RepresentsLoop (g j) (a j))
    (hrep' : ∀ j, FundamentalGroup.RepresentsLoop (g j) (a' j))
    (hsm : ∀ j, ContDiff ℝ ∞ fun t : ℝ => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hsm' : ∀ j, ContDiff ℝ ∞ fun t : ℝ => (a' j (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i k,
      curveLinkingNumber (fun t => (a' i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
          (IsSeifertMatrix.pushOff ν ε
            fun t => (a' k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) =
        curveLinkingNumber (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
          (IsSeifertMatrix.pushOff ν ε
            fun t => (a k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨⟨g₀, hg₀⟩, hint, hedge, hν, hunit, hperp⟩ := h
  have hc : CompactSpace F := hg₀.compactSpace
  filter_upwards [eventually_curveLinkingNumber_eq_sum (isCompact_iff_compactSpace.2 hc) hint
    hedge hν hunit (fun γ w hγ hw => (hperp γ w hγ hw).1) a g hrep hsm a' g hrep' hsm' 1
    (fun i => by simp [Matrix.one_apply, ite_smul])] with ε hε i k
  refine (hε i k).trans ?_
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

/-- **Matrices of the Seifert form of one surface are congruent.**  Two matrices of the Seifert
form of an oriented Seifert surface, in two bases of its first homology, are related by an
invertible integer matrix `P`: `S' = Pᵀ S P`. -/
theorem IsSeifertMatrix.OnSurface.exists_congruent {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) {r r' : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    {S' : Matrix (Fin r') (Fin r') ℤ} (hS : IsSeifertMatrix.OnSurface F ν S)
    (hS' : IsSeifertMatrix.OnSurface F ν S') :
    ∃ (P : Matrix (Fin r) (Fin r') ℤ) (Q : Matrix (Fin r') (Fin r) ℤ),
      P * Q = 1 ∧ Q * P = 1 ∧ S' = P.transpose * S * P := by
  obtain ⟨⟨g₀, hg₀⟩, hint, hedge, hν, hunit, hperp⟩ := h
  have hc : CompactSpace F := hg₀.compactSpace
  have hconn : ConnectedSpace F := hg₀.connectedSpace
  obtain ⟨x₀, a, b, hsm, hrep, hE⟩ := hS
  obtain ⟨x₀', a', b', hsm', hrep', hE'⟩ := hS'
  obtain ⟨P, Q, hPQ, hQP, hev⟩ := exists_matrix_eventually_curveLinkingNumber_eq_sum
    (isCompact_iff_compactSpace.2 hc) hint hedge hν hunit
    (fun γ w hγ hw => (hperp γ w hγ hw).1) a b hsm hrep a' b' hsm' hrep'
  refine ⟨P, Q, hPQ, hQP, ?_⟩
  obtain ⟨ε, h1, h2, h3⟩ := (hev.and (hE.and hE')).exists
  ext i k
  rw [h3 i k]
  refine (h1 i k).trans ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h2 j l]
  rfl

/-- Two matrices of the same size of the Seifert form of an oriented Seifert surface are
congruent by an integer matrix of determinant `1` or `-1`. -/
theorem IsSeifertMatrix.OnSurface.exists_isUnit_det_congruent {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) {r : ℕ} {S S' : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix.OnSurface F ν S) (hS' : IsSeifertMatrix.OnSurface F ν S') :
    ∃ P : Matrix (Fin r) (Fin r) ℤ, IsUnit P.det ∧ S' = P.transpose * S * P := by
  obtain ⟨P, Q, hPQ, -, hSP⟩ := IsSeifertMatrix.OnSurface.exists_congruent h hS hS'
  exact ⟨P, Matrix.isUnit_det_of_right_inverse hPQ, hSP⟩

/-- The determinant of `S - Sᵀ`, the matrix of the intersection form, is the same for all
matrices of one size of the Seifert form of an oriented Seifert surface. -/
theorem IsSeifertMatrix.OnSurface.det_sub_transpose_eq {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) {r : ℕ} {S S' : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix.OnSurface F ν S) (hS' : IsSeifertMatrix.OnSurface F ν S') :
    (S' - S'.transpose).det = (S - S.transpose).det := by
  obtain ⟨P, hP, rfl⟩ := IsSeifertMatrix.OnSurface.exists_isUnit_det_congruent h hS hS'
  have e : P.transpose * S * P - (P.transpose * S * P).transpose =
      P.transpose * (S - S.transpose) * P := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
  have hsq : P.det * P.det = 1 := by
    rcases Int.isUnit_iff.1 hP with h1 | h1 <;> rw [h1] <;> norm_num
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  linear_combination (S - S.transpose).det * hsq

/-- The Laurent polynomial `det (t^{1/2} S - t^{-1/2} Sᵀ)`, written in the variable
`T = t^{1/2}`, is the same for all matrices of one size of the Seifert form of an oriented
Seifert surface: it does not depend on the basis of the first homology. -/
theorem IsSeifertMatrix.OnSurface.det_seifert_eq {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) {r : ℕ} {S S' : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix.OnSurface F ν S) (hS' : IsSeifertMatrix.OnSurface F ν S') :
    ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S'.map LaurentPolynomial.C -
        (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
          S'.transpose.map LaurentPolynomial.C).det =
      ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S.map LaurentPolynomial.C -
        (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
          S.transpose.map LaurentPolynomial.C).det := by
  obtain ⟨P, hP, rfl⟩ := IsSeifertMatrix.OnSurface.exists_isUnit_det_congruent h hS hS'
  have hsq : P.transpose.det ^ 2 = 1 := by
    rw [Matrix.det_transpose]
    rcases Int.isUnit_iff.1 hP with h1 | h1 <;> rw [h1] <;> norm_num
  have key := Matrix.det_seifert_congr P.transpose S
  rw [Matrix.transpose_transpose, hsq, map_one, one_mul] at key
  exact key

/-! ### Isotopy invariance -/

/-- **Seifert matrices are isotopy invariant.**  A Seifert matrix of a link in `ℝ³` is a Seifert
matrix of every link isotopic to it: the ambient isotopy that extends the isotopy carries a
Seifert surface of the first link, with its positive normal field and the curves of a basis of
its first homology, to a Seifert surface of the second with the same linking numbers. -/
theorem IsSeifertMatrix.of_isotopic {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix L S) :
    IsSeifertMatrix L' S := by
  obtain ⟨F, ν, ⟨hF, hint, hedge, hν, h1, ho⟩, hon⟩ := hS
  exact exists_seifertSurface_of_isotopic h hF hint hedge hν h1 ho hon

/-- Isotopic links in `ℝ³` have the same Seifert matrices. -/
theorem isSeifertMatrix_iff_of_isotopic {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) :
    IsSeifertMatrix L S ↔ IsSeifertMatrix L' S :=
  ⟨IsSeifertMatrix.of_isotopic h, IsSeifertMatrix.of_isotopic h.symm⟩

/-- Every knot isotopic to the standard unknot has the empty Seifert matrix. -/
theorem IsSeifertMatrix.of_isotopic_unknot {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Link.IsotopicB unknot K) (S : Matrix (Fin 0) (Fin 0) ℤ) : IsSeifertMatrix K S :=
  (isSeifertMatrix_unknot S).of_isotopic h

/-- Every link isotopic to the Hopf link `bandLink` has the `1 × 1` Seifert matrix with entry
`-1`. -/
theorem IsSeifertMatrix.of_isotopic_bandLink {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    (h : Link.IsotopicB bandLink L) : IsSeifertMatrix L !![-1] :=
  isSeifertMatrix_bandLink.of_isotopic h

/-! ### A Seifert surface of genus one of the unknot -/

/-- The torus with one hole `handleSurface`, with the unit normal field `handleNormal` that
points into the solid torus, is an oriented Seifert surface of the unknot. -/
theorem isOrientedSeifertSurface_unknot_handleSurface :
    IsSeifertMatrix.IsOrientedSurface unknot handleSurface handleNormal :=
  (isOrientedSeifertSurface_iff_isSeifertSurface _ _ _).2
    ⟨Handcuff.isSeifertSurface_unknot_handleSurface, contDiff_handleNormal,
      fun _ hp => norm_handleNormal hp.1, fun _ _ hγ hw => handleSurface_velocity hγ hw⟩

/-- The matrix with rows `0, 0` and `-1, 0` is a matrix of the Seifert form of the torus with
one hole, in the basis of its longitude and its meridian: neither curve links its own push-off,
the longitude does not link the push-off of the meridian, and the meridian links the push-off
of the longitude once, negatively. -/
theorem isSeifertMatrixOn_handleSurface :
    IsSeifertMatrix.OnSurface handleSurface handleNormal !![0, 0; -1, 0] := by
  obtain ⟨x₀, b, hsm, hrep, hev⟩ := exists_seifertForm_handleSurface
  exact ⟨x₀, handleBasisLoop, b, hsm, hrep, hev⟩

/-- The unknot has a Seifert matrix of size two, from its Seifert surface of genus one: the
matrix with rows `0, 0` and `-1, 0`. -/
theorem isSeifertMatrix_unknot_genus_one : IsSeifertMatrix unknot !![0, 0; -1, 0] :=
  ⟨handleSurface, handleNormal, isOrientedSeifertSurface_unknot_handleSurface,
    isSeifertMatrixOn_handleSurface⟩

/-- The Seifert form is not symmetric: on the torus with one hole, for small push-offs, the
meridian has linking number `-1` with the push-off of the longitude, while the longitude has
linking number `0` with the push-off of the meridian. -/
theorem eventually_curveLinkingNumber_pushOff_handleSurface :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      curveLinkingNumber handleMeridian
          (IsSeifertMatrix.pushOff handleNormal ε handleLongitude) = -1 ∧
        curveLinkingNumber handleLongitude
          (IsSeifertMatrix.pushOff handleNormal ε handleMeridian) = 0 := by
  obtain ⟨x₀, b, -, -, hev⟩ := exists_seifertForm_handleSurface
  filter_upwards [hev] with ε hε
  have h10 := hε 1 0
  have h01 := hε 0 1
  simp only [handleBasisLoop_zero_exp, handleBasisLoop_one_exp] at h10 h01
  exact ⟨h10.symm, h01.symm⟩

/-- Every matrix of the Seifert form of the torus with one hole has size two: the first
homology of the surface has rank two. -/
theorem IsSeifertMatrix.OnSurface.size_handleSurface {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix.OnSurface handleSurface handleNormal S) : r = 2 := by
  obtain ⟨P, Q, hPQ, hQP, -⟩ := IsSeifertMatrix.OnSurface.exists_congruent
    isOrientedSeifertSurface_unknot_handleSurface isSeifertMatrixOn_handleSurface hS
  have h2 : 2 = r := by simpa using Matrix.square_of_invertible P Q hPQ hQP
  exact h2.symm

/-- For every matrix `S` of size two of the Seifert form of the torus with one hole, the matrix
`S - Sᵀ` of the intersection form has determinant `1`. -/
theorem IsSeifertMatrix.OnSurface.det_sub_transpose_handleSurface
    {S : Matrix (Fin 2) (Fin 2) ℤ}
    (hS : IsSeifertMatrix.OnSurface handleSurface handleNormal S) :
    (S - S.transpose).det = 1 := by
  rw [IsSeifertMatrix.OnSurface.det_sub_transpose_eq
    isOrientedSeifertSurface_unknot_handleSurface isSeifertMatrixOn_handleSurface hS]
  simp [Matrix.det_fin_two]

/-- No matrix of size two of the Seifert form of the torus with one hole is symmetric; in
particular the zero matrix is not one. -/
theorem IsSeifertMatrix.OnSurface.ne_transpose_handleSurface {S : Matrix (Fin 2) (Fin 2) ℤ}
    (hS : IsSeifertMatrix.OnSurface handleSurface handleNormal S) : S ≠ S.transpose := by
  intro h
  have h1 := hS.det_sub_transpose_handleSurface
  rw [← h, sub_self] at h1
  simp at h1

/-- The zero matrix of size two is not a matrix of the Seifert form of the torus with one
hole. -/
theorem not_isSeifertMatrixOn_handleSurface_zero :
    ¬ IsSeifertMatrix.OnSurface handleSurface handleNormal (0 : Matrix (Fin 2) (Fin 2) ℤ) :=
  fun h => h.ne_transpose_handleSurface (Matrix.transpose_zero).symm

/-- For every matrix `S` of size two of the Seifert form of the torus with one hole, the
Laurent polynomial `det (t^{1/2} S - t^{-1/2} Sᵀ)`, written in the variable `T = t^{1/2}`, is
`1`: the value for the unknot. -/
theorem IsSeifertMatrix.OnSurface.det_seifert_handleSurface {S : Matrix (Fin 2) (Fin 2) ℤ}
    (hS : IsSeifertMatrix.OnSurface handleSurface handleNormal S) :
    ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S.map LaurentPolynomial.C -
        (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
          S.transpose.map LaurentPolynomial.C).det = 1 := by
  rw [IsSeifertMatrix.OnSurface.det_seifert_eq
    isOrientedSeifertSurface_unknot_handleSurface isSeifertMatrixOn_handleSurface hS]
  have h3 : (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) = 1 := by
    rw [← LaurentPolynomial.T_add]
    exact LaurentPolynomial.T_zero
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, map_neg, map_one, map_zero]
  linear_combination h3

/-! ### The determinant of the theorem on the examples -/

/-- For every matrix `S` of the Seifert form of the flat disc,
`det (t^{1/2} S - t^{-1/2} Sᵀ) = 1`: the Alexander polynomial of the unknot. -/
theorem IsSeifertMatrix.OnSurface.det_seifert_planeDisc
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix.OnSurface planeDisc ν S) :
    ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S.map LaurentPolynomial.C -
        (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
          S.transpose.map LaurentPolynomial.C).det = 1 := by
  obtain rfl := (isSeifertMatrixOn_planeDisc_iff ν S).1 hS
  exact Matrix.det_seifert_of_isEmpty S

/-- For every matrix `S` of the Seifert form of the band with one full twist,
`det (t^{1/2} S - t^{-1/2} Sᵀ) = t^{-1/2} - t^{1/2}`, written in the variable `T = t^{1/2}`: the
Alexander polynomial of the Hopf link. -/
theorem IsSeifertMatrix.OnSurface.det_seifert_twistedBand {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix.OnSurface twistedBand bandNormal S) :
    ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S.map LaurentPolynomial.C -
        (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
          S.transpose.map LaurentPolynomial.C).det =
      LaurentPolynomial.T (-1) - LaurentPolynomial.T 1 := by
  obtain ⟨rfl, h⟩ := (isSeifertMatrixOn_twistedBand_iff S).1 hS
  rw [Matrix.det_unique]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.transpose_apply, h,
    smul_eq_mul, map_neg, map_one]
  ring

/-- If one matrix `S` of size `2 g` of the Seifert form of an oriented Seifert surface has
`det (S - Sᵀ) = 1`, then for every matrix `S'` of that size of the Seifert form the Laurent
polynomial `Δ = t^{-g} det (t S' - S'ᵀ)` is unchanged by `t ↦ t⁻¹`, has the value `1` at
`t = 1`, and with all its exponents doubled it is `det (t^{1/2} S' - t^{-1/2} S'ᵀ)`: this
determinant is a Conway-normalised Laurent polynomial in `t`. -/
theorem IsSeifertMatrix.OnSurface.normalized_of_det_sub_transpose {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) {g : ℕ}
    {S S' : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ} (hS : IsSeifertMatrix.OnSurface F ν S)
    (hS' : IsSeifertMatrix.OnSurface F ν S') (h1 : (S - S.transpose).det = 1) :
    LaurentPolynomial.invert (LaurentPolynomial.T (-g) *
          ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S'.map LaurentPolynomial.C -
            S'.transpose.map LaurentPolynomial.C).det) =
        LaurentPolynomial.T (-g) *
          ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S'.map LaurentPolynomial.C -
            S'.transpose.map LaurentPolynomial.C).det ∧
      LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (LaurentPolynomial.T (-g) *
          ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S'.map LaurentPolynomial.C -
            S'.transpose.map LaurentPolynomial.C).det) = 1 ∧
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (LaurentPolynomial.T (-g) *
          ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S'.map LaurentPolynomial.C -
            S'.transpose.map LaurentPolynomial.C).det) =
        ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S'.map LaurentPolynomial.C -
          (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
            S'.transpose.map LaurentPolynomial.C).det :=
  Matrix.seifert_normalized S' g (by simp)
    ((IsSeifertMatrix.OnSurface.det_sub_transpose_eq h hS hS').trans h1)

/-- For every matrix `S` of size two of the Seifert form of the torus with one hole, the
Laurent polynomial `t⁻¹ det (t S - Sᵀ)` is `1`: the Conway-normalised Alexander polynomial of
the unknot, in the variable `t`. -/
theorem IsSeifertMatrix.OnSurface.det_sub_transpose_laurent_handleSurface
    {S : Matrix (Fin 2) (Fin 2) ℤ}
    (hS : IsSeifertMatrix.OnSurface handleSurface handleNormal S) :
    LaurentPolynomial.T (-1) *
        ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S.map LaurentPolynomial.C -
          S.transpose.map LaurentPolynomial.C).det = 1 := by
  have h := (IsSeifertMatrix.OnSurface.normalized_of_det_sub_transpose (g := 1)
    isOrientedSeifertSurface_unknot_handleSurface hS hS hS.det_sub_transpose_handleSurface).2.2
  rw [hS.det_seifert_handleSurface, Nat.cast_one] at h
  have e : AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (1 : LaurentPolynomial ℤ) = 1 := by
    rw [← LaurentPolynomial.mapDomainRingHom_mulLeft_two_apply, map_one]
  apply LaurentPolynomial.mapDomain_two_mul_injective
  rw [e]
  exact h

/-! ### The matrix of linking numbers of given curves -/

/-- The matrix of linking numbers of a family of curves with their push-offs along a field is
determined by the curves and the field. -/
theorem IsSeifertMatrix.OfCurves.eq
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {r : ℕ}
    {c : Fin r → ℝ → EuclideanSpace ℝ (Fin 3)} {S S' : Matrix (Fin r) (Fin r) ℤ}
    (h : IsSeifertMatrix.OfCurves ν c S) (h' : IsSeifertMatrix.OfCurves ν c S') : S = S' := by
  obtain ⟨ε, hε, hε'⟩ := (Filter.Eventually.and h h').exists
  ext i j
  rw [hε i j, hε' i j]

/-- Listing the curves in another order, or with repetitions, rearranges the rows and the
columns of the matrix of their linking numbers in the same way. -/
theorem IsSeifertMatrix.OfCurves.comp
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {r s : ℕ}
    {c : Fin r → ℝ → EuclideanSpace ℝ (Fin 3)} {S : Matrix (Fin r) (Fin r) ℤ}
    (h : IsSeifertMatrix.OfCurves ν c S) (σ : Fin s → Fin r) :
    IsSeifertMatrix.OfCurves ν (c ∘ σ) (S.submatrix σ σ) :=
  Filter.Eventually.mono h fun _ hε i j => hε (σ i) (σ j)

/-- A matrix of the Seifert form of a surface is the matrix of linking numbers of a family of
closed curves of the surface with their push-offs. -/
theorem IsSeifertMatrix.OnSurface.exists_ofCurves {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (h : IsSeifertMatrix.OnSurface F ν S) :
    ∃ c : Fin r → ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ i t, c i t ∈ F) ∧ IsSeifertMatrix.OfCurves ν c S := by
  obtain ⟨x₀, a, b, -, -, hS⟩ := h
  exact ⟨fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)), fun i t => (a i _).2, hS⟩

/-- The plane unit circle has linking number `0` with its push-offs along the upward unit
field. -/
theorem isSeifertMatrixOfCurves_unknotCurve_upward :
    IsSeifertMatrix.OfCurves (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      ![unknotCurve] !![0] := by
  filter_upwards [self_mem_nhdsWithin] with ε hε i j
  have hpos : (0 : ℝ) < ε := hε
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  exact (curveLinkingNumber_add_vertical (contDiff_unknotCurve.of_le (by simp))
    (fun t => by simp [unknotCurve]) hpos.ne').symm

/-- The plane unit circle, the core of the band with one full twist, has linking number `-1`
with its push-offs along the normal field of the band. -/
theorem isSeifertMatrixOfCurves_unknotCurve_bandNormal :
    IsSeifertMatrix.OfCurves bandNormal ![unknotCurve] !![-1] := by
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  exact (curveLinkingNumber_unknotCurve_bandNormal hε.1 hε.2).symm

/-- For the longitude and the meridian of the torus with one hole, in this order, the matrix
of linking numbers with the push-offs along the normal field has rows `0, 0` and `-1, 0`: the
entry `-1` is the linking number of the meridian with the push-off of the longitude. -/
theorem isSeifertMatrixOfCurves_handleSurface :
    IsSeifertMatrix.OfCurves handleNormal ![handleLongitude, handleMeridian]
      !![0, 0; -1, 0] := by
  obtain ⟨x₀, b, -, -, hev⟩ := exists_seifertForm_handleSurface
  have hc : ∀ i : Fin 2, ![handleLongitude, handleMeridian] i =
      fun t : ℝ => (handleBasisLoop i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) := by
    intro i
    funext t
    fin_cases i
    · exact (handleBasisLoop_zero_exp t).symm
    · exact (handleBasisLoop_one_exp t).symm
  filter_upwards [hev] with ε hε i j
  rw [hc i, hc j]
  exact hε i j

/-- The matrix with rows `0, 0` and `-1, 0` is the only matrix of linking numbers of the
longitude and the meridian of the torus with one hole, in this order, with their push-offs.
This value fixes the order of the indices of a Seifert matrix. -/
theorem isSeifertMatrixOfCurves_handleSurface_iff (S : Matrix (Fin 2) (Fin 2) ℤ) :
    IsSeifertMatrix.OfCurves handleNormal ![handleLongitude, handleMeridian] S ↔
      S = !![0, 0; -1, 0] :=
  ⟨fun h => h.eq isSeifertMatrixOfCurves_handleSurface,
    fun h => h ▸ isSeifertMatrixOfCurves_handleSurface⟩

/-- The transposed matrix, with rows `0, -1` and `0, 0`, is not the matrix of linking numbers
of the longitude and the meridian, in this order, with their push-offs: the first index is
that of the curve that stays and the second that of the curve that is pushed off. -/
theorem not_isSeifertMatrixOfCurves_handleSurface_transpose :
    ¬ IsSeifertMatrix.OfCurves handleNormal ![handleLongitude, handleMeridian]
      !![0, -1; 0, 0] := fun h => by
  have h01 := congrFun (congrFun (h.eq isSeifertMatrixOfCurves_handleSurface) 0) 1
  simp at h01

/-- For the meridian and the longitude of the torus with one hole, in this order, the matrix
of linking numbers with the push-offs has rows `0, -1` and `0, 0`. -/
theorem isSeifertMatrixOfCurves_handleSurface_swap :
    IsSeifertMatrix.OfCurves handleNormal ![handleMeridian, handleLongitude]
      !![0, -1; 0, 0] := by
  have h := isSeifertMatrixOfCurves_handleSurface.comp ![1, 0]
  have hc : ![handleLongitude, handleMeridian] ∘ ![(1 : Fin 2), 0] =
      ![handleMeridian, handleLongitude] := by
    funext i
    fin_cases i <;> rfl
  have hS : (!![0, 0; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).submatrix ![(1 : Fin 2), 0] ![1, 0] =
      !![0, -1; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rwa [hc, hS] at h

/-! ### The reverse and the mirror image of a link -/

/-- **Reversal transposes the Seifert matrix.**  The transpose of a Seifert matrix of a link is
a Seifert matrix of the reverse link, the link with every component run backwards: the same
surface with the opposite orientation, whose positive normal field is the negative of the old
one. -/
theorem IsSeifertMatrix.transpose_reverse {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix L S) : IsSeifertMatrix L.reverse S.transpose := by
  obtain ⟨F, ν, ⟨hF, hint, hedge, hν, h1, ho⟩, hon⟩ := hS
  exact ⟨F, fun p => -ν p, exists_seifertSurface_reverse hF hint hedge hν h1 ho hon⟩

/-- The Seifert matrices of the reverse of a link are the transposes of the Seifert matrices of
the link. -/
theorem isSeifertMatrix_reverse_iff {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) :
    IsSeifertMatrix L.reverse S ↔ IsSeifertMatrix L S.transpose := by
  constructor
  · intro h
    have h' := h.transpose_reverse
    rwa [Link.reverse_reverse] at h'
  · intro h
    have h' := h.transpose_reverse
    rwa [Matrix.transpose_transpose] at h'

/-- **The mirror image.**  If `S` is a Seifert matrix of a link, then `-Sᵀ` is a Seifert matrix
of its mirror image under the reflection `(x, y, z) ↦ (x, y, -z)`. -/
theorem IsSeifertMatrix.neg_transpose_mirror {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix L S) : IsSeifertMatrix L.mirror (-S.transpose) := by
  obtain ⟨F, ν, ⟨hF, hint, hedge, hν, h1, ho⟩, hon⟩ := hS
  exact ⟨mirrorMap '' F, fun q => -mirrorMap (ν (mirrorMap q)),
    exists_seifertSurface_mirror hF hint hedge hν h1 ho hon⟩

/-- The reversed unknot has the Seifert matrix with rows `0, -1` and `0, 0`, the transpose of
the matrix of the torus with one hole. -/
theorem isSeifertMatrix_reverse_unknot_genus_one :
    IsSeifertMatrix unknot.reverse !![0, -1; 0, 0] := by
  have h := isSeifertMatrix_unknot_genus_one.transpose_reverse
  have e : (!![0, 0; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).transpose = !![0, -1; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rwa [e] at h

/-- The mirror image of the Hopf link of the band with one full twist has the Seifert matrix
`(1)`, while the link itself has the Seifert matrix `(-1)`. -/
theorem isSeifertMatrix_mirror_bandLink : IsSeifertMatrix bandLink.mirror !![1] := by
  have h := isSeifertMatrix_bandLink.neg_transpose_mirror
  have e : -(!![-1] : Matrix (Fin 1) (Fin 1) ℤ).transpose = !![1] := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  rwa [e] at h

/-- Reversing a link does not change the Laurent polynomial `det (t^{1/2} S - t^{-1/2} Sᵀ)`:
the reverse has a Seifert matrix of the same size with the same determinant. -/
theorem IsSeifertMatrix.exists_reverse_det_seifert_eq {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix L S) :
    ∃ S' : Matrix (Fin r) (Fin r) ℤ, IsSeifertMatrix L.reverse S' ∧
      ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S'.map LaurentPolynomial.C -
          (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
            S'.transpose.map LaurentPolynomial.C).det =
        ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S.map LaurentPolynomial.C -
          (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
            S.transpose.map LaurentPolynomial.C).det :=
  ⟨S.transpose, hS.transpose_reverse, Matrix.det_seifert_transpose S⟩

/-- The mirror image of a link has a Seifert matrix of the same size whose Laurent polynomial
`det (t^{1/2} S - t^{-1/2} Sᵀ)` is that of the link times the sign `(-1)^r`, where `r` is the
size. -/
theorem IsSeifertMatrix.exists_mirror_det_seifert_eq {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix L S) :
    ∃ S' : Matrix (Fin r) (Fin r) ℤ, IsSeifertMatrix L.mirror S' ∧
      ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S'.map LaurentPolynomial.C -
          (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
            S'.transpose.map LaurentPolynomial.C).det =
        (-1) ^ r * ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S.map LaurentPolynomial.C -
          (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
            S.transpose.map LaurentPolynomial.C).det := by
  refine ⟨-S.transpose, hS.neg_transpose_mirror, ?_⟩
  rw [Matrix.det_seifert_neg, Matrix.det_seifert_transpose, Fintype.card_fin]

/-! ### Seifert matrices of knots are unimodular -/

/-- On an oriented Seifert surface of genus `g` of a knot, every matrix `S` of the Seifert form
has size `2 g`, and the matrix `S - Sᵀ` of the intersection form of the surface has
determinant `1`. -/
theorem IsSeifertMatrix.OnSurface.size_and_det_sub_transpose
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) {g : ℕ} (hg : Surface.IsOfType F g 1 0)
    {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix.OnSurface F ν S) :
    r = 2 * g ∧ (S - S.transpose).det = 1 := by
  obtain ⟨-, hint, hedge, hν, hunit, ho⟩ := h
  have hplanar : ∀ p : F, Surface.IsPlanarAt p ↔ (p : EuclideanSpace ℝ (Fin 3)) ∉ L.carrier :=
    fun p => ⟨fun hpl hp => (hedge p hp).not_isPlanarAt hp hpl,
      fun hp => (hint p ⟨p.2, hp⟩).isPlanarAt⟩
  have hC : IsClosed L.carrier :=
    (isCompact_iUnion fun i => L.isCompact_range_component i).isClosed
  obtain ⟨x₀, a, b, hsm, hb, hSev⟩ := hS
  exact det_seifertMatrix_sub_transpose hC (isCompact_iff_compactSpace.mpr hg.compactSpace)
    hint hedge hν hunit (fun γ w h1 h2 => (ho γ w h1 h2).1) hg hplanar a hsm b hb S hSev

/-- **Seifert matrices of knots are unimodular.**  For every Seifert matrix `S` of a knot the
determinant of `S - Sᵀ` is `1`. -/
theorem IsSeifertMatrix.det_sub_transpose {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix L S) : (S - S.transpose).det = 1 := by
  obtain ⟨F, ν, hF, hOn⟩ := hS
  obtain ⟨g, hg⟩ := hF.1
  exact (hOn.size_and_det_sub_transpose hF hg).2

/-- A Seifert matrix of a knot has even size. -/
theorem IsSeifertMatrix.even_size {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix L S) : Even r := by
  obtain ⟨F, ν, hF, hOn⟩ := hS
  obtain ⟨g, hg⟩ := hF.1
  rw [(hOn.size_and_det_sub_transpose hF hg).1]
  exact even_two_mul g

/-- A Seifert matrix of positive size of a knot is not symmetric; in particular the zero matrix
of positive size is not a Seifert matrix of any knot. -/
theorem IsSeifertMatrix.ne_transpose {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix L S) (hr : 0 < r) :
    S ≠ S.transpose := by
  intro h
  have h1 := hS.det_sub_transpose
  rw [← h, sub_self] at h1
  have hne : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [Matrix.det_zero] at h1
  exact zero_ne_one h1

/-- No matrix of size one is a Seifert matrix of a knot, while `(-1)` is a Seifert matrix of the
Hopf link of the band with one full twist. -/
theorem not_isSeifertMatrix_knot_size_one {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (S : Matrix (Fin 1) (Fin 1) ℤ) : ¬ IsSeifertMatrix L S := fun h => by
  have h1 := h.even_size
  revert h1
  decide

/-- For every Seifert matrix `S` of a knot, of size `2 g`, the Laurent polynomial
`t^{-g} det (t S - Sᵀ)` is unchanged by `t ↦ t⁻¹` and has the value `1` at `t = 1`. -/
theorem IsSeifertMatrix.normalized {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {g : ℕ}
    {S : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ} (hS : IsSeifertMatrix L S) :
    LaurentPolynomial.invert (LaurentPolynomial.T (-g) *
          ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S.map LaurentPolynomial.C -
            S.transpose.map LaurentPolynomial.C).det) =
        LaurentPolynomial.T (-g) *
          ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S.map LaurentPolynomial.C -
            S.transpose.map LaurentPolynomial.C).det ∧
      LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (LaurentPolynomial.T (-g) *
          ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S.map LaurentPolynomial.C -
            S.transpose.map LaurentPolynomial.C).det) = 1 := by
  obtain ⟨F, ν, hF, hOn⟩ := hS
  obtain ⟨g', hg'⟩ := hF.1
  have h1 := (hOn.size_and_det_sub_transpose hF hg').2
  have h2 := IsSeifertMatrix.OnSurface.normalized_of_det_sub_transpose hF hOn hOn h1
  exact ⟨h2.1, h2.2.1⟩

/-! ### The determinant is the Alexander polynomial of the knot -/

/-- For a Seifert matrix `S` of a knot of `ℝ³`, the Laurent polynomial
`det (t^{1/2} S - t^{-1/2} Sᵀ)`, in the variable `T = t^{1/2}`, is a Conway-normalised Alexander
polynomial of the image of the knot in the 3-sphere with all its exponents doubled. -/
theorem IsSeifertMatrix.exists_isAlexanderPolynomial
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix L S) :
    ∃ Δ : LaurentPolynomial ℤ, Alexander.IsAlexanderPolynomial ↥L.toSphere.complement Δ ∧
      Alexander.IsConwayNormalized Δ ∧
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ =
        ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S.map LaurentPolynomial.C -
          (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
            S.transpose.map LaurentPolynomial.C).det := by
  obtain ⟨⟨Δ, hΔ, hΔn⟩, hall⟩ := Alexander.conwayNormalized_eq_det_of_isSeifertMatrix
    L.toSphere L (Link.IsotopicB.refl _) S hS
  exact ⟨Δ, hΔ, hΔn, hall Δ hΔ hΔn⟩

/-- **The determinant of a Seifert matrix is an invariant of the knot.**  Seifert matrices of
isotopic knots, from any Seifert surfaces and of any sizes, have the same Laurent polynomial
`det (t^{1/2} S - t^{-1/2} Sᵀ)`. -/
theorem IsSeifertMatrix.det_seifert_eq_of_isotopic
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : L.IsotopicB L') {r r' : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} {S' : Matrix (Fin r') (Fin r') ℤ}
    (hS : IsSeifertMatrix L S) (hS' : IsSeifertMatrix L' S') :
    ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S.map LaurentPolynomial.C -
        (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
          S.transpose.map LaurentPolynomial.C).det =
      ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S'.map LaurentPolynomial.C -
        (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
          S'.transpose.map LaurentPolynomial.C).det := by
  have hS'' : IsSeifertMatrix L S' := hS'.of_isotopic h.symm
  obtain ⟨⟨Δ, hΔ, hΔn⟩, hall⟩ := Alexander.conwayNormalized_eq_det_of_isSeifertMatrix
    L.toSphere L (Link.IsotopicB.refl _) S hS
  have h2 := (Alexander.conwayNormalized_eq_det_of_isSeifertMatrix
    L.toSphere L (Link.IsotopicB.refl _) S' hS'').2 Δ hΔ hΔn
  rw [← hall Δ hΔ hΔn, ← h2]

/-- Every Seifert matrix of a knot isotopic to the unknot, from any Seifert surface, has
`det (t^{1/2} S - t^{-1/2} Sᵀ) = 1`. -/
theorem IsSeifertMatrix.det_seifert_of_isotopic_unknot
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : Link.IsotopicB unknot K) {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix K S) :
    ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S.map LaurentPolynomial.C -
        (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
          S.transpose.map LaurentPolynomial.C).det = 1 := by
  rw [← IsSeifertMatrix.det_seifert_eq_of_isotopic h
    (isSeifertMatrix_unknot (0 : Matrix (Fin 0) (Fin 0) ℤ)) hS]
  exact Matrix.det_isEmpty

/-- The matrix with rows `-1, 1` and `0, -1`, whose determinant
`det (t^{1/2} S - t^{-1/2} Sᵀ)` is `t - 1 + t⁻¹`, is not a Seifert matrix of any knot isotopic
to the unknot, although `det (S - Sᵀ) = 1`. -/
theorem not_isSeifertMatrix_unknot_trefoilMatrix
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : Link.IsotopicB unknot K) :
    ¬ IsSeifertMatrix K !![-1, 1; 0, -1] := fun hS => by
  have h1 := hS.det_seifert_of_isotopic_unknot h
  rw [Matrix.det_seifert_trefoil] at h1
  exact LaurentPolynomial.T_two_sub_one_add_T_neg_two_ne_one h1

/-! ### The Seifert form minus its transpose is the intersection form -/

/-- **The Seifert form is symmetric on disjoint curves.**  On an oriented Seifert surface, if
two of the smooth closed curves `c i` and `c j` of the surface do not meet, then the entries
`S i j` and `S j i` of the matrix of their linking numbers with their push-offs agree: the
intersection number of two disjoint curves is zero. -/
theorem IsSeifertMatrix.OfCurves.apply_eq_apply_of_disjoint
    {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsSeifertMatrix.IsOrientedSurface L F ν) {r : ℕ}
    {c : Fin r → ℝ → EuclideanSpace ℝ (Fin 3)} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix.OfCurves ν c S) {i j : Fin r}
    (hi : ContDiff ℝ ∞ (c i)) (hj : ContDiff ℝ ∞ (c j))
    (hpi : Function.Periodic (c i) (2 * Real.pi)) (hpj : Function.Periodic (c j) (2 * Real.pi))
    (hiF : ∀ t, c i t ∈ F) (hjF : ∀ t, c j t ∈ F) (hdisj : ∀ s t, c i s ≠ c j t) :
    S i j = S j i := by
  obtain ⟨⟨g, hg⟩, hint, hedge, hν, hunit, ho⟩ := hF
  have h := eventually_curveLinkingNumber_pushOff_comm
    (isCompact_iff_compactSpace.mpr hg.compactSpace) hint hedge hν hunit
    (fun γ w h1 h2 => (ho γ w h1 h2).1) hi hj hpi hpj hiF hjF hdisj
  obtain ⟨ε, h1, h2⟩ := (h.and hS).exists
  rw [h2 i j, h2 j i, h1]

/-- **The Seifert form minus its transpose counts a crossing with its sign.**  On an oriented
Seifert surface with positive normal `ν`, let two of the smooth closed curves `c i` and `c j` of
the surface meet in exactly one point `c i s₀ = c j t₀`, each passing through it once in a
period, with linearly independent velocities.  Then `S i j - S j i` is the intersection number
of `c j` with `c i` on the surface: it is `1` if the velocity of `c j`, the velocity of `c i`
and `ν` form a positive frame of `ℝ³` at the crossing, and `-1` otherwise. -/
theorem IsSeifertMatrix.OfCurves.sub_eq_of_crossing
    {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsSeifertMatrix.IsOrientedSurface L F ν) {r : ℕ}
    {c : Fin r → ℝ → EuclideanSpace ℝ (Fin 3)} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix.OfCurves ν c S) {i j : Fin r}
    (hi : ContDiff ℝ ∞ (c i)) (hj : ContDiff ℝ ∞ (c j))
    (hpi : Function.Periodic (c i) (2 * Real.pi)) (hpj : Function.Periodic (c j) (2 * Real.pi))
    (hiF : ∀ t, c i t ∈ F) (hjF : ∀ t, c j t ∈ F) {s₀ t₀ : ℝ} (h0 : c i s₀ = c j t₀)
    (honly : ∀ s t, c i s = c j t →
      (∃ m : ℤ, s = s₀ + m * (2 * Real.pi)) ∧ ∃ k : ℤ, t = t₀ + k * (2 * Real.pi))
    (hli : LinearIndependent ℝ ![deriv (c i) s₀, deriv (c j) t₀]) :
    S i j - S j i =
      if 0 < (Matrix.of ![(deriv (c j) t₀).ofLp, (deriv (c i) s₀).ofLp,
        (ν (c j t₀)).ofLp]).det then 1 else -1 := by
  obtain ⟨⟨g, hg⟩, hint, hedge, hν, hunit, ho⟩ := hF
  have h := eventually_curveLinkingNumber_pushOff_sub_eq
    (isCompact_iff_compactSpace.mpr hg.compactSpace) hint hedge hν hunit
    (fun γ w h1 h2 => (ho γ w h1 h2).1) hi hj hpi hpj hiF hjF h0 honly hli
  obtain ⟨ε, h1, h2⟩ := (h.and hS).exists
  rw [h2 i j, h2 j i, h1]
  have e : (Matrix.of ![(deriv (c j) t₀).ofLp, (deriv (c i) s₀).ofLp,
      (ν (c j t₀)).ofLp]).det = -tripleProduct (deriv (c i) s₀) (deriv (c j) t₀) (ν (c j t₀)) := by
    simp [tripleProduct, Matrix.det_fin_three]
    ring
  rw [e]
  by_cases hlt : tripleProduct (deriv (c i) s₀) (deriv (c j) t₀) (ν (c j t₀)) < 0
  · rw [if_pos hlt, if_pos (neg_pos.2 hlt)]
  · rw [if_neg hlt, if_neg (by linarith [not_lt.1 hlt])]


/-- The longitude and the meridian of the torus with one hole meet only at the parameters that
are multiples of `2π`: they cross in exactly one point. -/
theorem handleLongitude_eq_handleMeridian {s t : ℝ} (h : handleLongitude s = handleMeridian t) :
    (∃ m : ℤ, s = 0 + m * (2 * Real.pi)) ∧ ∃ k : ℤ, t = 0 + k * (2 * Real.pi) := by
  have hx : -Real.sin s = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have hy : (0 : ℝ) = -4 * Real.sin t / √7 :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have hz : -Real.cos s / √8 - 1 = -3 * √(5 / 9 - 4 / 9 * Real.cos t) / √8 - 1 :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  have h7 : (0 : ℝ) < √7 := Real.sqrt_pos.2 (by norm_num)
  have h8 : (0 : ℝ) < √8 := Real.sqrt_pos.2 (by norm_num)
  have hst : Real.sin t = 0 := by
    field_simp at hy
    linarith
  have hc : Real.cos s = 3 * √(5 / 9 - 4 / 9 * Real.cos t) := by
    have e1 : -Real.cos s / √8 = -3 * √(5 / 9 - 4 / 9 * Real.cos t) / √8 := by linarith
    rw [div_left_inj' h8.ne'] at e1
    linarith
  rcases cos_eq_one_or_neg_one_of_sin_zero hst with h1 | h1
  · rw [h1, show (5 / 9 - 4 / 9 * 1 : ℝ) = (1 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)] at hc
    have hcs : Real.cos s = 1 := by linarith
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff s).1 hcs
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff t).1 h1
    exact ⟨⟨m, by linarith⟩, ⟨k, by linarith⟩⟩
  · rw [h1, show (5 / 9 - 4 / 9 * (-1) : ℝ) = 1 by norm_num, Real.sqrt_one] at hc
    linarith [Real.cos_le_one s]

/-- The velocity of the longitude of the torus with one hole at the crossing point. -/
theorem hasDerivAt_handleLongitude_zero :
    HasDerivAt handleLongitude (Surface.point₃ (-1) 0 0) 0 := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · show HasDerivAt (fun s => -Real.sin s) (-1) 0
    have h := (Real.hasDerivAt_sin 0).neg
    rw [Real.cos_zero] at h
    exact h
  · show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0
    exact hasDerivAt_const 0 0
  · show HasDerivAt (fun s => -Real.cos s / √8 - 1) 0 0
    have := ((Real.hasDerivAt_cos 0).neg.div_const √8).sub_const 1
    simpa using this

/-- The velocity of the meridian of the torus with one hole at the crossing point. -/
theorem hasDerivAt_handleMeridian_zero :
    HasDerivAt handleMeridian (Surface.point₃ 0 (-4 / √7) 0) 0 := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0
    exact hasDerivAt_const 0 0
  · show HasDerivAt (fun s => -4 * Real.sin s / √7) (-4 / √7) 0
    have := ((Real.hasDerivAt_sin 0).const_mul (-4)).div_const √7
    simpa using this
  · show HasDerivAt (fun s => -3 * √(5 / 9 - 4 / 9 * Real.cos s) / √8 - 1) 0 0
    have h1 : HasDerivAt (fun s => 5 / 9 - 4 / 9 * Real.cos s) (-(4 / 9 * -Real.sin 0)) 0 :=
      ((Real.hasDerivAt_cos 0).const_mul (4 / 9)).const_sub (5 / 9)
    have h2 := h1.sqrt (by rw [Real.cos_zero]; norm_num)
    have h3 := ((h2.const_mul (-3)).div_const √8).sub_const 1
    simpa using h3

/-- **A crossing on the torus with one hole.**  The longitude and the meridian of the torus with
one hole cross in exactly one point, and there the velocity of the meridian, the velocity of the
longitude and the normal vector form a positive frame of `ℝ³`.  So every matrix `S` of their
linking numbers with their push-offs has `S 0 1 - S 1 0 = 1`, the intersection number of the
meridian with the longitude, in agreement with the computed matrix with rows `0, 0` and
`-1, 0`. -/
theorem IsSeifertMatrix.OfCurves.sub_handleSurface {S : Matrix (Fin 2) (Fin 2) ℤ}
    (hS : IsSeifertMatrix.OfCurves handleNormal ![handleLongitude, handleMeridian] S) :
    S 0 1 - S 1 0 = 1 := by
  have h0 : handleLongitude 0 = handleMeridian 0 := by
    unfold handleLongitude handleMeridian
    rw [Real.sin_zero, Real.cos_zero, show (5 / 9 - 4 / 9 * 1 : ℝ) = (1 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    congr 1 <;> ring
  have hdl : deriv handleLongitude 0 = Surface.point₃ (-1) 0 0 :=
    hasDerivAt_handleLongitude_zero.deriv
  have hdm : deriv handleMeridian 0 = Surface.point₃ 0 (-4 / √7) 0 :=
    hasDerivAt_handleMeridian_zero.deriv
  have h7 : (0 : ℝ) < √7 := Real.sqrt_pos.2 (by norm_num)
  have h8 : (0 : ℝ) < √8 := Real.sqrt_pos.2 (by norm_num)
  have hR : 0 < √(handleRadicand (handleLongitude 0)) := Real.sqrt_pos.2 (handleRadicand_pos _)
  have hli : LinearIndependent ℝ ![deriv handleLongitude 0, deriv handleMeridian 0] := by
    rw [hdl, hdm, LinearIndependent.pair_iff]
    intro a b hab
    have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hab
    have hy := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hab
    simp only [PiLp.add_apply, PiLp.smul_apply, Surface.point₃_zero, Surface.point₃_one,
      smul_eq_mul, PiLp.zero_apply] at hx hy
    refine ⟨by linarith, ?_⟩
    have hb : b * (-4 / √7) = 0 := by linarith
    rcases mul_eq_zero.1 hb with hb | hb
    · exact hb
    · exact absurd hb (div_neg_of_neg_of_pos (by norm_num) h7).ne
  have hmem : ∀ t, handleLongitude t ∈ handleSurface := fun t => by
    rw [← handleBasisLoop_zero_exp]
    exact (handleBasisLoop 0 (Circle.exp t)).2
  have h := IsSeifertMatrix.OfCurves.sub_eq_of_crossing
    isOrientedSeifertSurface_unknot_handleSurface hS (i := 0) (j := 1)
    contDiff_handleLongitude contDiff_handleMeridian periodic_handleLongitude
    periodic_handleMeridian hmem handleMeridian_mem h0
    (fun s t hst => handleLongitude_eq_handleMeridian hst) hli
  rw [h, if_pos]
  show 0 < (Matrix.of ![(deriv handleMeridian 0).ofLp, (deriv handleLongitude 0).ofLp,
    (handleNormal (handleMeridian 0)).ofLp]).det
  rw [hdl, hdm, ← h0, handleNormal, handleGrad_handleLongitude, Real.sin_zero, Real.cos_zero]
  have e : (0 : ℝ) < 4 / √7 * (1 / √(handleRadicand (handleLongitude 0)) * (128 / √8)) := by
    positivity
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one, Surface.point₃,
    smul_eq_mul, WithLp.ofLp_smul, Pi.smul_apply]
  simp only [mul_zero, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons, Matrix.head_cons,
    mul_one, Matrix.head_fin_const, zero_mul, sub_self, mul_neg, neg_mul, sub_neg_eq_add,
    zero_add, add_zero, neg_zero, sub_zero, gt_iff_lt]
  calc (0 : ℝ) < 4 / √7 * (1 / √(handleRadicand (handleLongitude 0)) * (128 / √8)) := e
    _ = _ := by ring

/-! ### Seifert matrices of the trefoil knots -/

/-- **Seifert matrices of the left trefoil.**  Every Seifert matrix `S` of the left trefoil knot,
from any Seifert surface and of any size, has `det (t^{1/2} S - t^{-1/2} Sᵀ) = t - 1 + t⁻¹`, the
Alexander polynomial of the trefoil, written `T² - 1 + T⁻²` in the variable `T = t^{1/2}`. -/
theorem IsSeifertMatrix.det_seifert_leftTrefoil {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix leftTrefoil S) :
    ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S.map LaurentPolynomial.C -
        (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
          S.transpose.map LaurentPolynomial.C).det =
      LaurentPolynomial.T 2 - 1 + LaurentPolynomial.T (-2) := by
  have h : Int.gcd (-3) 2 = 1 := by decide
  obtain ⟨-, hall⟩ := Alexander.conwayNormalized_eq_det_of_isSeifertMatrix
    (torusKnot (-3) 2 h) leftTrefoil (TrefoilTorus.leftTrefoil_toSphere_isotopic_torusKnot h)
    S hS
  obtain ⟨h1, h2⟩ :=
    (Alexander.isAlexanderPolynomial_torusKnot_neg_three_two_and_isConwayNormalized_iff h _).2
      rfl
  rw [← hall _ h1 h2, LaurentPolynomial.mapDomain_two_mul_T_sub_one_add_T_neg]

/-- **Seifert matrices of the right trefoil.**  Every Seifert matrix `S` of the right trefoil
knot also has `det (t^{1/2} S - t^{-1/2} Sᵀ) = t - 1 + t⁻¹`. -/
theorem IsSeifertMatrix.det_seifert_rightTrefoil {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix rightTrefoil S) :
    ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S.map LaurentPolynomial.C -
        (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
          S.transpose.map LaurentPolynomial.C).det =
      LaurentPolynomial.T 2 - 1 + LaurentPolynomial.T (-2) := by
  have h : Int.gcd 3 2 = 1 := by decide
  obtain ⟨-, hall⟩ := Alexander.conwayNormalized_eq_det_of_isSeifertMatrix
    (torusKnot 3 2 h) rightTrefoil (TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot h)
    S hS
  obtain ⟨h1, h2⟩ := (Alexander.isAlexanderPolynomial_and_isConwayNormalized_iff_of_associated
    (Alexander.isAlexanderPolynomial_torusKnot_three_two_complement_iff h)
    Alexander.isConwayNormalized_T_sub_one_add_T_neg Alexander.associated_T_sub_one_add_T_neg
    _).2 rfl
  rw [← hall _ h1 h2, LaurentPolynomial.mapDomain_two_mul_T_sub_one_add_T_neg]

/-- **The trefoil bounds no disc.**  A Seifert matrix of the left trefoil knot is not empty: the
knot has no Seifert surface of genus zero, and its Seifert matrices have size at least two. -/
theorem IsSeifertMatrix.two_le_size_leftTrefoil {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix leftTrefoil S) : 2 ≤ r := by
  have hne : r ≠ 0 := by
    rintro rfl
    have h1 := hS.det_seifert_leftTrefoil
    rw [Matrix.det_isEmpty] at h1
    exact LaurentPolynomial.T_two_sub_one_add_T_neg_two_ne_one h1.symm
  obtain ⟨k, hk⟩ := hS.even_size
  omega

/-- No matrix is a Seifert matrix of both the unknot and the left trefoil knot. -/
theorem IsSeifertMatrix.not_unknot_and_leftTrefoil {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (h0 : IsSeifertMatrix unknot S) (h3 : IsSeifertMatrix leftTrefoil S) : False := by
  have h1 := h3.det_seifert_leftTrefoil
  rw [h0.det_seifert_of_isotopic_unknot (Link.IsotopicB.refl unknot)] at h1
  exact LaurentPolynomial.T_two_sub_one_add_T_neg_two_ne_one h1.symm

/-- The Seifert matrix with rows `0, 0` and `-1, 0` of the unknot, from the torus with one hole,
is not a Seifert matrix of the left trefoil knot. -/
theorem not_isSeifertMatrix_leftTrefoil_handleMatrix :
    ¬ IsSeifertMatrix leftTrefoil !![0, 0; -1, 0] :=
  isSeifertMatrix_unknot_genus_one.not_unknot_and_leftTrefoil

/-! ### Every knot has a Seifert matrix -/

/-- **Every knot of `ℝ³` has a Seifert matrix.** -/
theorem IsSeifertMatrix.exists_of_knot (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (r : ℕ) (S : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix K S := by
  obtain ⟨g, S, hS⟩ := exists_isSeifertMatrix K
  exact ⟨2 * g, S, hS⟩

/-- **Every Seifert surface carries a Seifert matrix.**  On a Seifert surface `F` of genus `g` of
a knot `K` of `ℝ³`, in the sense of `Knot.IsSeifertSurface`, there are a positive unit normal
field and a matrix of size `2 g` of the Seifert form, which is a Seifert matrix of `K`. -/
theorem IsSeifertMatrix.exists_of_isSeifertSurface
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsSeifertSurface K F) {g : ℕ} (hg : Surface.IsOfType F g 1 0) :
    ∃ (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (S : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ),
      IsSeifertMatrix.IsOrientedSurface K F ν ∧ IsSeifertMatrix.OnSurface F ν S ∧
        IsSeifertMatrix K S := by
  obtain ⟨ν, S, h1, h2⟩ := h.exists_isSeifertMatrixOn hg
  exact ⟨ν, S, h1, h2, F, ν, h1, h2⟩

/-- The size of a Seifert matrix of a knot is at least twice the genus of the knot. -/
theorem IsSeifertMatrix.two_mul_genus_le {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix K S) : 2 * genus K ≤ r := by
  obtain ⟨F, ν, hF, hOn⟩ := hS
  obtain ⟨g, hg⟩ := hF.1
  rw [(hOn.size_and_det_sub_transpose hF hg).1]
  exact Nat.mul_le_mul_left 2
    (genus_le ((isOrientedSeifertSurface_iff_isSeifertSurface K F ν).1 hF).1 hg)

/-- **The smallest Seifert matrices of a knot have size twice its genus**: every knot of `ℝ³`
has a Seifert matrix of size twice its genus. -/
theorem IsSeifertMatrix.exists_size_two_mul_genus (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ S : Matrix (Fin (2 * genus K)) (Fin (2 * genus K)) ℤ, IsSeifertMatrix K S := by
  obtain ⟨F, hF⟩ := exists_isSeifertSurface K
  obtain ⟨F', hF', hg'⟩ := exists_isSeifertSurface_genus hF
  obtain ⟨ν, S, -, -, hS⟩ := IsSeifertMatrix.exists_of_isSeifertSurface hF' hg'
  exact ⟨S, hS⟩

/-- A knot of `ℝ³` has the empty Seifert matrix exactly when its genus is zero. -/
theorem isSeifertMatrix_empty_iff_genus_eq_zero (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (S : Matrix (Fin 0) (Fin 0) ℤ) : IsSeifertMatrix K S ↔ genus K = 0 := by
  constructor
  · intro hS
    have h := hS.two_mul_genus_le
    omega
  · intro h0
    obtain ⟨S', hS'⟩ := IsSeifertMatrix.exists_size_two_mul_genus K
    have key : ∀ r, r = 0 → ∀ S' : Matrix (Fin r) (Fin r) ℤ, IsSeifertMatrix K S' →
        IsSeifertMatrix K S := by
      rintro r rfl S' hS'
      rwa [Subsingleton.elim S S']
    exact key _ (by rw [h0]) S' hS'

/-- **The trefoil has a Seifert matrix of size two**, and for each of them
`det (t^{1/2} S - t^{-1/2} Sᵀ) = t - 1 + t⁻¹`; it has none of smaller size. -/
theorem IsSeifertMatrix.exists_leftTrefoil :
    ∃ S : Matrix (Fin 2) (Fin 2) ℤ, IsSeifertMatrix leftTrefoil S ∧
      ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S.map LaurentPolynomial.C -
        (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
          S.transpose.map LaurentPolynomial.C).det =
        LaurentPolynomial.T 2 - 1 + LaurentPolynomial.T (-2) := by
  have hR : genus rightTrefoil = 1 := by
    rw [← genus_toSphere, genus_eq_of_isotopic_sphere
      (TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide)),
      TrefoilFibre.genus_torusKnot_three_two]
  have hL : genus leftTrefoil = 1 := (genus_mirror leftTrefoil).symm.trans hR
  obtain ⟨S', hS'⟩ := IsSeifertMatrix.exists_size_two_mul_genus leftTrefoil
  have key : ∀ r, r = 2 → ∀ S' : Matrix (Fin r) (Fin r) ℤ, IsSeifertMatrix leftTrefoil S' →
      ∃ S : Matrix (Fin 2) (Fin 2) ℤ, IsSeifertMatrix leftTrefoil S := by
    rintro r rfl S' hS'
    exact ⟨S', hS'⟩
  obtain ⟨S, hS⟩ := key _ (by rw [hL]) S' hS'
  exact ⟨S, hS, hS.det_seifert_leftTrefoil⟩

end Knot
