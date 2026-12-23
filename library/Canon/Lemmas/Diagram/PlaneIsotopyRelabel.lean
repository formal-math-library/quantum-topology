/-
Isotopies of the plane and the exchange of two circles.
-/
import Canon.Lemmas.Diagram.PlaneCircles
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Diagram.PlaneSymmetry

/-!
# Isotopies of the plane and the exchange of two circles

An isotopy of the plane which carries the `i`-th curve of a diagram onto the `i`-th curve of
another (`Diagram.PlaneDiagram.NumberedIsotopic`) sees the numbering of the curves.  Two pictures
show what the numbering can and cannot do.

## Main results

* `Diagram.PlaneDiagram.not_numberedIsotopic_nestedPlane_reindex_swap`: no isotopy of the plane
  exchanges two concentric circles (`Diagram.Example.nestedPlane`).
* `Diagram.PlaneDiagram.numberedIsotopic_splitCircles_reindex_swap`: two circles lying side by side
  are exchanged by an isotopy of the plane.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Diagram

variable {n : ℕ}

/-! ### Changes of parameter of the circle -/

/-- The shift of the parameter by `π` is a change of parameter of the circle. -/
private theorem isCircleReparam_add_pi : IsCircleReparam fun t => t + Real.pi := by
  refine ⟨contDiff_id.add contDiff_const, fun t => by ring, fun t => ?_⟩
  rw [deriv_add_const, deriv_id'']
  exact one_pos

namespace PlaneDiagram

/-! ### Exchanging two circles -/

/-- **No isotopy of the plane exchanges two concentric circles.**  The diagram of two concentric
circles is not plane isotopic to the same picture with the two labels exchanged: a homeomorphism
of the plane carrying the outer circle onto the inner one maps the disc inside the outer circle
into the unit disc, so it cannot carry the inner circle onto the outer one. -/
theorem not_numberedIsotopic_nestedPlane_reindex_swap :
    ¬ Example.nestedPlane.NumberedIsotopic (Example.nestedPlane.reindex (Equiv.swap 0 1)) := by
  rintro ⟨φ, hφ, ⟨-, -, ψ, -, -, hψ1⟩, -⟩
  have key : ∀ (i : Fin 2) (t : ℝ),
      ψ 1 (nestedCurve i (φ i t)) = nestedCurve (Equiv.swap 0 1 i) t :=
    fun i t => congrFun hψ1 (i, t)
  have h0 : ∀ t, nestedCurve 0 t = roundCurve t := fun t => by
    simp [nestedCurve]
  have h1 : ∀ t, nestedCurve 1 t = (2 : ℝ) • roundCurve t := fun t => by
    simp only [nestedCurve, Fin.val_one, Nat.cast_one]
    norm_num
  let g : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).trans (ψ 1).toHomeomorph
  have hg : ∀ x, g x = ψ 1 ((2 : ℝ) • x) := fun x => rfl
  have hS : ∀ x, ‖g x‖ = 1 ↔ ‖x‖ = 1 := by
    intro x
    constructor
    · intro hx
      obtain ⟨t, ht⟩ := exists_roundCurve_eq hx
      have e : ψ 1 ((2 : ℝ) • x) = ψ 1 (nestedCurve 1 (φ 1 t)) := by
        rw [key 1 t, Equiv.swap_apply_right, h0, ht, hg]
      have e2 := (ψ 1).injective e
      rw [h1] at e2
      rw [smul_right_injective _ (two_ne_zero (α := ℝ)) e2, norm_roundCurve]
    · intro hx
      obtain ⟨s, hs⟩ := exists_roundCurve_eq hx
      obtain ⟨t, ht⟩ := (hφ 1).surjective s
      rw [hg, ← hs, ← h1, ← ht, key 1 t, Equiv.swap_apply_right, h0, norm_roundCurve]
  have hx : ‖(2 : ℝ)⁻¹ • roundCurve (φ 0 0)‖ ≤ 1 := by
    rw [norm_smul, norm_roundCurve]
    norm_num
  have h2 := norm_apply_le_one_of_circle g hS hx
  rw [hg, smul_smul, mul_inv_cancel₀ (two_ne_zero (α := ℝ)), one_smul, ← h0, key 0 0,
    Equiv.swap_apply_left, h1, norm_smul, norm_roundCurve] at h2
  norm_num at h2

/-- A diagram without crossings has no overcrossing. -/
private theorem not_isOver_of_crossings_eq_empty {D : PlaneDiagram n} (hD : D.crossings = ∅)
    (i : Fin n) (t : ℝ) : ¬ D.IsOver i t := by
  intro h
  obtain ⟨j, u, h1, h2⟩ := D.isOver_crossing h
  have hmem : D i t ∈ D.crossings := ⟨i, j, t, u, rfl, h1.symm, h2⟩
  rw [hD] at hmem
  exact hmem

/-- **An isotopy of the plane exchanges two circles lying side by side.**  The diagram of two
disjoint unit circles with centres `(0, 0)` and `(3, 0)` is plane isotopic to the same picture
with the two labels exchanged: the half turn of the plane about the point `(3/2, 0)` exchanges
the circles and keeps their directions. -/
theorem numberedIsotopic_splitCircles_reindex_swap :
    (PlaneExample.splitCircles 2).NumberedIsotopic
      ((PlaneExample.splitCircles 2).reindex (Equiv.swap 0 1)) := by
  have hno := not_isOver_of_crossings_eq_empty (PlaneExample.crossings_splitCircles 2)
  refine ⟨fun _ t => t + Real.pi, fun _ => isCircleReparam_add_pi, ?_,
    fun i t => iff_of_false (hno _ t) (hno i _)⟩
  have s1 := smoothAmbientIsotopic_add_const
    (fun x : Fin 2 × ℝ => PlaneExample.splitCircles 2 x.1 (x.2 + Real.pi))
    (!₂[-(3 / 2), 0] : EuclideanSpace ℝ (Fin 2))
  have s2 := smoothAmbientIsotopic_planeRot
    (fun x : Fin 2 × ℝ => PlaneExample.splitCircles 2 x.1 (x.2 + Real.pi) +
      (!₂[-(3 / 2), 0] : EuclideanSpace ℝ (Fin 2))) Real.pi
  have s3 := smoothAmbientIsotopic_add_const
    (fun x : Fin 2 × ℝ => planeRot Real.pi (PlaneExample.splitCircles 2 x.1 (x.2 + Real.pi) +
      (!₂[-(3 / 2), 0] : EuclideanSpace ℝ (Fin 2))))
    (!₂[3 / 2, 0] : EuclideanSpace ℝ (Fin 2))
  have e : (fun x : Fin 2 × ℝ =>
      ((PlaneExample.splitCircles 2).reindex (Equiv.swap 0 1)) x.1 x.2) =
      fun x : Fin 2 × ℝ => planeRot Real.pi (PlaneExample.splitCircles 2 x.1 (x.2 + Real.pi) +
        (!₂[-(3 / 2), 0] : EuclideanSpace ℝ (Fin 2))) +
        (!₂[3 / 2, 0] : EuclideanSpace ℝ (Fin 2)) := by
    funext x
    obtain ⟨i, t⟩ := x
    show PlaneExample.splitCircles 2 (Equiv.swap 0 1 i) t = _
    rw [planeRot_pi, PlaneExample.splitCircles_apply, PlaneExample.splitCircles_apply,
      Real.cos_add_pi, Real.sin_add_pi]
    fin_cases i
    · ext k
      fin_cases k
      · simp
        ring
      · simp
    · ext k
      fin_cases k
      · simp
        ring
      · simp
  rw [e]
  exact (s1.trans s2).trans s3

end PlaneDiagram

end Diagram
