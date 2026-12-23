/-
A plane diagram seen from the other side of its plane.
-/
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Diagram.StraightenCrossing
import Canon.Lemmas.Knot.LinearIsotopy

/-!
# Turning a plane diagram over

A link in `ℝ³` and its image under the half turn `(x, y, z) ↦ (x, -y, -z)` about the first
coordinate axis are isotopic.  The vertical projection of the turned link is the projection of
the link reflected in the first axis of the plane, and the higher of two points of the link over
a crossing becomes the lower one.  So a plane diagram of a link, reflected and with all its
crossings changed, is again a plane diagram of the link: it is the picture of the link seen from
below.

## Main definitions

* `Diagram.planeFlip`: the reflection `(x, y) ↦ (x, -y)` of the plane.
* `Diagram.PlaneDiagram.turnOver`: a plane diagram seen from the other side of the plane.

## Main results

* `Diagram.PlaneDiagram.IsProjectionOf.turnOver`: the diagram turned over is the projection of
  the link after the half turn about the first axis.
* `Diagram.PlaneDiagram.IsDiagramOf.turnOver`: the diagram turned over is a diagram of the same
  link.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Diagram

/-- The reflection of the plane in its first coordinate axis, `(x, y) ↦ (x, -y)`. -/
def planeFlip : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => !₂[x 0, -x 1]
      map_add' := fun x y => by
        ext i
        fin_cases i
        · simp
        · simp
          ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp
      invFun := fun x => !₂[x 0, -x 1]
      left_inv := fun x => by
        ext i
        fin_cases i <;> simp
      right_inv := fun x => by
        ext i
        fin_cases i <;> simp }

/-- The flip of the plane takes the point `(x₀, x₁)` to `(x₀, -x₁)`. -/
theorem planeFlip_apply (x : EuclideanSpace ℝ (Fin 2)) : planeFlip x = !₂[x 0, -x 1] := rfl

/-- Reflecting two vectors of the plane changes the sign of their determinant. -/
theorem planeDet_planeFlip (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet (planeFlip u) (planeFlip v) = -planeDet u v := by
  simp only [planeDet, planeFlip_apply]
  simp
  ring

/-- The vertical projection of a point after the half turn of space about the first axis is the
reflection of its vertical projection. -/
theorem vertProj_rotX_pi (p : EuclideanSpace ℝ (Fin 3)) :
    vertProj (Knot.rotX Real.pi p) = planeFlip (vertProj p) := by
  ext i
  fin_cases i <;> simp [vertProj, planeFlip_apply, Knot.rotX_apply]

/-- The half turn of space about the first axis reverses the heights. -/
theorem rotX_pi_apply_two (p : EuclideanSpace ℝ (Fin 3)) : Knot.rotX Real.pi p 2 = -p 2 := by
  simp

namespace PlaneDiagram

variable {n : ℕ}

/-- A plane diagram seen from the other side of its plane: the curves are reflected in the first
coordinate axis, with their parameters, and every crossing is changed. -/
def turnOver (D : PlaneDiagram n) : PlaneDiagram n :=
  (D.mapDiffeo planeFlip.toDiffeomorph).mirror

/-- The curves of the diagram turned over are the reflected curves. -/
theorem turnOver_apply (D : PlaneDiagram n) (i : Fin n) (t : ℝ) :
    D.turnOver i t = planeFlip (D i t) := rfl

/-- Two branches meet in the diagram turned over exactly when they meet in the diagram. -/
theorem turnOver_apply_eq_iff (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ} :
    D.turnOver i s = D.turnOver j t ↔ D i s = D j t :=
  planeFlip.injective.eq_iff

/-- The overcrossings of the diagram turned over are the undercrossings of the diagram. -/
theorem turnOver_isOver_iff (D : PlaneDiagram n) (i : Fin n) (s : ℝ) :
    D.turnOver.IsOver i s ↔
      (∃ j t, D i s = D j t ∧ ¬ SameParam i j s t) ∧ ¬ D.IsOver i s :=
  and_congr_left fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_left fun _ => D.turnOver_apply_eq_iff

/-- The tangent vectors of the diagram turned over are the reflected tangent vectors. -/
theorem deriv_turnOver (D : PlaneDiagram n) (i : Fin n) (t : ℝ) :
    deriv (D.turnOver i) t = planeFlip (deriv (D i) t) :=
  (planeFlip.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((D.contDiff i).differentiable (by simp) t).hasDerivAt).deriv

/-- The crossings of the diagram turned over are the reflected crossings. -/
theorem crossings_turnOver (D : PlaneDiagram n) :
    D.turnOver.crossings = planeFlip '' D.crossings := by
  ext p
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    exact ⟨D i s, ⟨i, j, s, t, rfl, D.turnOver_apply_eq_iff.1 (h2.trans h1.symm), hne⟩, h1⟩
  · rintro ⟨q, ⟨i, j, s, t, h1, h2, hne⟩, rfl⟩
    exact ⟨i, j, s, t, congrArg planeFlip h1, congrArg planeFlip h2, hne⟩

/-- A point of the diagram turned over is a crossing exactly when the point of the diagram at
the same parameter is. -/
theorem turnOver_apply_mem_crossings_iff (D : PlaneDiagram n) (i : Fin n) (t : ℝ) :
    D.turnOver i t ∈ D.turnOver.crossings ↔ D i t ∈ D.crossings := by
  rw [crossings_turnOver, turnOver_apply, planeFlip.injective.mem_set_image]

/-- **The diagram of a link seen from below.**  If the plane diagram `D` is the vertical
projection of the link `L`, the diagram turned over is the vertical projection of the image of
`L` under the half turn about the first coordinate axis. -/
theorem IsProjectionOf.turnOver {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) : D.turnOver.IsProjectionOf (L.mapEquiv (Knot.rotX Real.pi)) := by
  refine ⟨fun i t => ?_, fun i j s t hst hne => ?_⟩
  · rw [turnOver_apply, h.1, Knot.Link.mapEquiv_apply, vertProj_rotX_pi]
  · have hst' : D i s = D j t := D.turnOver_apply_eq_iff.1 hst
    have hne' : ¬ SameParam j i t s := fun h' => hne h'.symm
    rw [turnOver_isOver_iff, Knot.Link.mapEquiv_apply, Knot.Link.mapEquiv_apply,
      rotX_pi_apply_two, rotX_pi_apply_two, neg_lt_neg_iff, ← h.2 j i t s hst'.symm hne',
      D.isOver_xor hst' hne, not_not]
    exact and_iff_right ⟨j, t, hst', hne⟩

/-- **A diagram turned over is a diagram of the same link**: the link seen from below is the link
after a half turn of space, which is isotopic to it. -/
theorem IsDiagramOf.turnOver {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsDiagramOf L) : D.turnOver.IsDiagramOf L := by
  obtain ⟨L', h1, h2⟩ := h
  exact ⟨_, h1.trans (L'.isotopic_mapEquiv_rotX Real.pi), h2.turnOver⟩

end PlaneDiagram

end Diagram
