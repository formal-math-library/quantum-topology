/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneSymmetryCode
import Canon.Lemmas.Knot.AxisPower
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The diagram of a link invariant under a rotation about the vertical axis

The vertical projection of such a link is a plane diagram with the rotation of the plane as
symmetry.

## Main results

* `Diagram.planeRotation`: the rotation of the plane.
* `Diagram.PlaneDiagram.IsProjectionOf.map_planeRotation`,
  `Diagram.PlaneDiagram.IsProjectionOf.isOver_planeRotation`,
  `Diagram.PlaneDiagram.IsProjectionOf.planeRotation_ne`: the symmetry of the diagram.
-/

open scoped Manifold ContDiff

namespace Diagram

/-- The rotation of the plane by the angle `θ`. -/
noncomputable def planeRotation (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Complex.orthonormalBasisOneI.repr.symm.trans
    ((rotation (Circle.exp θ)).trans Complex.orthonormalBasisOneI.repr)).toContinuousLinearEquiv

/-- The vertical projection in the horizontal coordinate. -/
theorem vertProj_eq_repr_horiz (x : EuclideanSpace ℝ (Fin 3)) :
    vertProj x = Complex.orthonormalBasisOneI.repr (Knot.horiz x) := by
  ext i
  fin_cases i <;> simp [vertProj]

/-- The rotation about the vertical axis projects to the rotation of the plane. -/
theorem vertProj_rotZ (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    vertProj (Knot.rotZ θ x) = planeRotation θ (vertProj x) := by
  simp [planeRotation, vertProj_eq_repr_horiz, Knot.horiz_rotZ, rotation_apply]

/-- The rotation of the plane keeps the determinant. -/
theorem planeDet_planeRotation (θ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet (planeRotation θ u) (planeRotation θ v) = planeDet u v := by
  obtain ⟨a, rfl⟩ := Complex.orthonormalBasisOneI.repr.surjective u
  obtain ⟨b, rfl⟩ := Complex.orthonormalBasisOneI.repr.surjective v
  have h := Real.cos_sq_add_sin_sq θ
  simp [planeRotation, planeDet, rotation_apply, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  linear_combination (a.re * b.im - a.im * b.re) * h

/-- The powers of the rotation of the plane in the complex coordinate. -/
theorem planeRotation_iterate_repr (θ : ℝ) (m : ℕ) (z : ℂ) :
    (planeRotation θ)^[m] (Complex.orthonormalBasisOneI.repr z) =
      Complex.orthonormalBasisOneI.repr (Complex.exp (θ * Complex.I) ^ m * z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]
    simp [planeRotation, rotation_apply]

/-- The order of the rotation of the plane. -/
theorem planeRotation_iterate {θ : ℝ} {p : ℕ} (hθ : Complex.exp (θ * Complex.I) ^ p = 1) :
    (⇑(planeRotation θ))^[p] = id := by
  funext x
  obtain ⟨z, rfl⟩ := Complex.orthonormalBasisOneI.repr.surjective x
  rw [planeRotation_iterate_repr, hθ, one_mul]
  rfl

namespace PlaneDiagram.IsProjectionOf

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {D : PlaneDiagram n} {θ : ℝ} {π : Equiv.Perm (Fin n)} {φ : Fin n → ℝ → ℝ}

/-- The rotation carries the diagram of an invariant link to itself. -/
theorem map_planeRotation (hD : D.IsProjectionOf L)
    (hsym : ∀ i t, Knot.rotZ θ (L i t) = L (π i) (φ i t)) (i : Fin n) (t : ℝ) :
    planeRotation θ (D i t) = D (π i) (φ i t) := by
  rw [hD.1, hD.1, ← hsym, vertProj_rotZ]

/-- The rotation keeps the overcrossings of the diagram of an invariant link. -/
theorem isOver_planeRotation (hD : D.IsProjectionOf L)
    (hsym : ∀ i t, Knot.rotZ θ (L i t) = L (π i) (φ i t))
    (hφ : ∀ i, Differentiable ℝ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) (i : Fin n) (t : ℝ) :
    D.IsOver (π i) (φ i t) ↔ D.IsOver i t := by
  have hmono : ∀ i, StrictMono (φ i) := fun i => strictMono_of_deriv_pos (hpos i)
  have hmap := hD.map_planeRotation hsym
  by_cases hc : ∃ j u, D i t = D j u ∧ ¬ SameParam i j t u
  · obtain ⟨j, u, he, hne⟩ := hc
    rw [hD.2 _ _ _ _ he hne,
      hD.2 (π i) (π j) (φ i t) (φ j u) (by rw [← hmap, ← hmap, he])
        (mt (sameParam_apply_iff π hmono hper).1 hne),
      ← hsym, ← hsym, Knot.rotZ_apply_two, Knot.rotZ_apply_two]
  · refine iff_of_false (fun h => hc ?_) fun h => hc (D.isOver_crossing h)
    obtain ⟨j, u, he, hne⟩ := D.isOver_crossing h
    obtain ⟨j, rfl⟩ := π.surjective j
    obtain ⟨u, rfl⟩ := surjective_of_periodic_shift (hφ j).continuous (hper j) u
    exact ⟨j, u, (planeRotation θ).injective (by rw [hmap, hmap, he]),
      mt (sameParam_apply_iff π hmono hper).2 hne⟩

/-- A nontrivial rotation moves every point of the diagram of a link off the axis. -/
theorem planeRotation_ne (hD : D.IsProjectionOf L) (hL : ∀ i t, Knot.horiz (L i t) ≠ 0)
    (hθ1 : Complex.exp (θ * Complex.I) ≠ 1) (i : Fin n) (t : ℝ) :
    planeRotation θ (D i t) ≠ D i t := by
  rw [hD.1, ← vertProj_rotZ, vertProj_eq_repr_horiz, vertProj_eq_repr_horiz, Ne,
    EmbeddingLike.apply_eq_iff_eq, Knot.horiz_rotZ]
  exact fun h => hθ1 (mul_right_cancel₀ (hL i t) (h.trans (one_mul _).symm))

end PlaneDiagram.IsProjectionOf

end Diagram
