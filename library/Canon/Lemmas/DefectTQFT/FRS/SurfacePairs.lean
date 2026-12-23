/-
Positive pairs of tangent vectors of an oriented surface, in coordinates.
-/
import Canon.DefectTQFT.FRS.WorldSheet
import Canon.Lemmas.DefectTQFT.FRS.OrientedPlane

/-!
# Positive pairs and positive boundary vectors

In the preferred chart being a positive pair is a sign of the signed area, which gives the
elementary properties of positive pairs and of positive boundary vectors.

## Main results

* `DefectTQFT.FRS.exists_isBoundaryPositive`: positive boundary vectors exist.
* `DefectTQFT.FRS.isBoundaryPositive_neg_iff`: a non-zero tangent of the boundary is positive or
  negative.
-/

open Module
open scoped Manifold

noncomputable section

namespace DefectTQFT.FRS

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) 1 X] {o : Manifold.Orientation (𝓡∂ 2) X} {p : X}

omit [IsManifold (𝓡∂ 2) 1 X] in
theorem tangentCoord_zero : tangentCoord (0 : TangentSpace (𝓡∂ 2) p) = 0 := rfl

omit [IsManifold (𝓡∂ 2) 1 X] in
theorem tangentCoord_neg (v : TangentSpace (𝓡∂ 2) p) : tangentCoord (-v) = -tangentCoord v := rfl

/-- In the preferred chart a pair is positive exactly when its area has a given sign. -/
theorem exists_sign_isPositivePair (o : Manifold.Orientation (𝓡∂ 2) X) (p : X) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∀ u v : TangentSpace (𝓡∂ 2) p,
      IsPositivePair o p u v ↔ 0 < σ * area (tangentCoord u) (tangentCoord v) :=
  exists_sign_exists_basis_iff o p

/-- Every non-zero tangent vector is completed by a vector in front to a positive basis, and then
by its negative behind. -/
theorem exists_isPositivePair (o : Manifold.Orientation (𝓡∂ 2) X) (p : X) {v : TangentSpace (𝓡∂ 2) p} (hv : v ≠ 0) :
    ∃ u : TangentSpace (𝓡∂ 2) p, IsPositivePair o p u v ∧ IsPositivePair o p v (-u) := by
  obtain ⟨σ, hσ0, hσ⟩ := exists_sign_isPositivePair o p
  set a := tangentCoord v with ha
  let u : EuclideanSpace ℝ (Fin 2) := σ • !₂[a 1, -a 0]
  have hpos : 0 < a 0 ^ 2 + a 1 ^ 2 := by
    by_contra h
    refine hv (show a = 0 from ?_)
    ext i
    have h0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    have h1 : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    fin_cases i <;> simp [h0, h1]
  have hu : σ * area u a = σ ^ 2 * (a 0 ^ 2 + a 1 ^ 2) := by
    simp [u, area]
    ring
  have h1 : 0 < σ * area u a := by
    rw [hu]
    exact mul_pos (by positivity) hpos
  refine ⟨u, (hσ _ _).2 h1, (hσ _ _).2 ?_⟩
  show 0 < σ * area a (-u)
  have : area a (-u) = area u a := by
    simp [area]
    ring
  rw [this]
  exact h1

/-- Exchanging the two vectors of a positive pair gives a pair that is not positive. -/
theorem IsPositivePair.not_swap {u v : TangentSpace (𝓡∂ 2) p} (h : IsPositivePair o p u v) :
    ¬ IsPositivePair o p v u := by
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair o p
  rw [hσ] at h ⊢
  rw [area_swap (tangentCoord u)]
  nlinarith

/-- The second vector of a positive pair is not zero. -/
theorem IsPositivePair.right_ne_zero {u v : TangentSpace (𝓡∂ 2) p} (h : IsPositivePair o p u v) :
    v ≠ 0 := by
  rintro rfl
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair o p
  have := (hσ u 0).1 h
  simp [area, tangentCoord_zero] at this

/-- In the preferred chart a vector is positive for the boundary exactly when it is on the axis
of the boundary on the side given by the orientation. -/
theorem exists_sign_isBoundaryPositive (o : Manifold.Orientation (𝓡∂ 2) X) (p : X) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∀ v : TangentSpace (𝓡∂ 2) p,
      IsBoundaryPositive o p v ↔ tangentCoord v 0 = 0 ∧ 0 < σ * tangentCoord v 1 := by
  obtain ⟨σ, hσ0, hσ⟩ := exists_sign_isPositivePair o p
  refine ⟨σ, hσ0, fun v => and_congr_right fun hv => ?_⟩
  constructor
  · intro h
    have h1 := (hσ _ _).1 (h (show TangentSpace (𝓡∂ 2) p from EuclideanSpace.single 0 (1 : ℝ))
      (by simp [tangentCoord]))
    have e : area (tangentCoord (show TangentSpace (𝓡∂ 2) p from EuclideanSpace.single 0 (1 : ℝ)))
        (tangentCoord v) = tangentCoord v 1 := by
      simp [area, tangentCoord]
    rwa [e] at h1
  · intro h n hn
    rw [hσ]
    simp only [area, hv, mul_zero, sub_zero]
    nlinarith

/-- Some tangent vector of the boundary is positive. -/
theorem exists_isBoundaryPositive (o : Manifold.Orientation (𝓡∂ 2) X) (p : X) :
    ∃ v : TangentSpace (𝓡∂ 2) p, IsBoundaryPositive o p v := by
  obtain ⟨σ, hσ0, hσ⟩ := exists_sign_isBoundaryPositive o p
  refine ⟨show TangentSpace (𝓡∂ 2) p from EuclideanSpace.single 1 σ, (hσ _).2 ⟨?_, ?_⟩⟩
  · simp [tangentCoord]
  · simpa [tangentCoord] using mul_self_pos.2 hσ0

/-- A non-zero tangent vector of the boundary is positive exactly when its opposite is not. -/
theorem isBoundaryPositive_neg_iff {v : TangentSpace (𝓡∂ 2) p} (h0 : v ≠ 0)
    (hv : tangentCoord v 0 = 0) :
    IsBoundaryPositive o p (-v) ↔ ¬ IsBoundaryPositive o p v := by
  obtain ⟨σ, hσ0, hσ⟩ := exists_sign_isBoundaryPositive o p
  have h1 : tangentCoord v 1 ≠ 0 := fun h => h0 (by
    refine (show tangentCoord v = 0 from PiLp.ext fun i => ?_)
    fin_cases i <;> simp [hv, h])
  have e : ∀ i, tangentCoord (-v) i = -tangentCoord v i := fun i => by
    rw [tangentCoord_neg]; rfl
  rw [hσ, hσ, e, e, hv, neg_zero]
  simp only [true_and, mul_neg, not_lt]
  exact ⟨fun h => by linarith, fun h => lt_of_le_of_ne (by linarith)
    (by simpa using (mul_ne_zero hσ0 h1))⟩

end DefectTQFT.FRS

end
