import Canon.Bridge.Proofs.Diagram.Code
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Knot.SmallTwistKnots
import Canon.Other.Proofs.Knot.Families.TwoBridge

/-!
# The knots `5₂` and `6₁` in period one

A diagram of a link of period `2π`, with whatever direction, is a diagram of the unoriented link of
period one (`Diagram.PD.IsDiagramOf.represents_toUnoriented`), and the two codes of the small
double twist diagrams are the same up to a renumbering, which is checked by evaluation. Hence the
knots `5₂` and `6₁` of the 3-sphere are isotopic to the images of knots that are `5₂`,
respectively `6₁`, in period one.
-/

open scoped Manifold
open Real

namespace Diagram.PD

variable {P : PD} {o : P.Orientation} {n : ℕ}

/-- A code that is a diagram of a link, with some direction, represents the unoriented link of
period one. -/
theorem IsDiagramOf.represents_toUnoriented
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : P.IsDiagramOf o L) {D : Canon.UnorientedDiagram} (hD : P.toUnoriented.IsIso D) :
    D.Represents L.toPeriodOne := by
  refine ⟨P.toLinkDiagram o, (P.isIso_toLinkDiagram_toUnoriented o).trans hD, fun _ => false, ?_⟩
  have he : L.toPeriodOne.reverseComponents (fun _ => false) = L.toPeriodOne := by
    refine Canon.Link.mk_congr ?_ ..
    intro i t
    rfl
  rw [he]
  exact isDiagramOf_iff_represents.1 h

end Diagram.PD

namespace Knot

set_option maxRecDepth 10000 in
/-- The codes of the double twist diagram `J(2, -3)` in the two parts of the library agree. -/
theorem isIso_doubleTwistDiagram_two_neg_three :
    (doubleTwistDiagram 2 (-3)).toUnoriented.IsIso (Canon.doubleTwistDiagram 2 (-3)) :=
  ⟨rfl, Equiv.refl (Fin 5), ![true, true, true, true, true], by decide +kernel⟩

set_option maxRecDepth 10000 in
/-- The codes of the double twist diagram `J(-2, 3)` in the two parts of the library agree. -/
theorem isIso_doubleTwistDiagram_neg_two_three :
    (doubleTwistDiagram (-2) 3).toUnoriented.IsIso (Canon.doubleTwistDiagram (-2) 3) :=
  ⟨rfl, Equiv.refl (Fin 5), ![false, false, false, true, true], by decide +kernel⟩

set_option maxRecDepth 10000 in
/-- The codes of the double twist diagram `J(2, -4)` in the two parts of the library agree. -/
theorem isIso_doubleTwistDiagram_two_neg_four :
    (doubleTwistDiagram 2 (-4)).toUnoriented.IsIso (Canon.doubleTwistDiagram 2 (-4)) :=
  ⟨rfl, Equiv.refl (Fin 6), ![true, true, true, true, true, true], by decide +kernel⟩

set_option maxRecDepth 10000 in
/-- The codes of the double twist diagram `J(-2, 4)` in the two parts of the library agree. -/
theorem isIso_doubleTwistDiagram_neg_two_four :
    (doubleTwistDiagram (-2) 4).toUnoriented.IsIso (Canon.doubleTwistDiagram (-2) 4) :=
  ⟨rfl, Equiv.refl (Fin 6), ![false, false, false, false, true, true], by decide +kernel⟩

variable {k l : ℤ} {n : ℕ}

/-- A double twist knot or link of the sphere is the image of one in space that has the double
twist diagram in period one, when the codes of the two diagrams agree. -/
theorem IsDoubleTwist.exists_isotopicB_toSphere
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsDoubleTwist k l K)
    (hD : (doubleTwistDiagram k l).toUnoriented.IsIso (Canon.doubleTwistDiagram k l)) :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      L.toSphere.IsotopicB K ∧ L.toPeriodOne.IsDoubleTwist k l := by
  obtain ⟨o, L, hL, hd⟩ := h
  exact ⟨L, hL.symm, hd.represents_toUnoriented hD⟩

/-- A knot `5₂` of the sphere is the image of a knot in space that is `5₂` in period one. -/
theorem IsFiveTwo.exists_isotopicB_toSphere
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hK : IsFiveTwo K) :
    ∃ K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      K₀.toSphere.IsotopicB K ∧ K₀.toPeriodOneKnot.IsFiveTwo := by
  rcases hK with h | h
  · obtain ⟨L, h₁, h₂⟩ := h.exists_isotopicB_toSphere isIso_doubleTwistDiagram_two_neg_three
    exact ⟨L, h₁, Or.inl h₂⟩
  · obtain ⟨L, h₁, h₂⟩ := h.exists_isotopicB_toSphere isIso_doubleTwistDiagram_neg_two_three
    exact ⟨L, h₁, Or.inr h₂⟩

/-- A knot `6₁` of the sphere is the image of a knot in space that is `6₁` in period one. -/
theorem IsSixOne.exists_isotopicB_toSphere
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hK : IsSixOne K) :
    ∃ K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      K₀.toSphere.IsotopicB K ∧ K₀.toPeriodOneKnot.IsSixOne := by
  rcases hK with h | h
  · obtain ⟨L, h₁, h₂⟩ := h.exists_isotopicB_toSphere isIso_doubleTwistDiagram_two_neg_four
    exact ⟨L, h₁, Or.inl h₂⟩
  · obtain ⟨L, h₁, h₂⟩ := h.exists_isotopicB_toSphere isIso_doubleTwistDiagram_neg_two_four
    exact ⟨L, h₁, Or.inr h₂⟩

end Knot
