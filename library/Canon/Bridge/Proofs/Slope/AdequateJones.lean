import Canon.Bridge.Proofs.Slope.InjectiveSlopes
import Canon.Lemmas.LinkPoly.ColoredJonesInvariance
import Canon.Lemmas.Slope.AdequateSlopes
import Canon.Slope.JonesSlope

/-!
# Jones slopes of knots with adequate diagrams

The sequence `4 j*(n) / n²` of an `A`-adequate diagram converges to `-2 c₋`, the slope of its
all-`A` state surface; likewise for `B`. The degrees do not depend on the diagram, so a non-trivial
knot with an adequate diagram has exactly these two slopes, and they differ.

## Main results

* `Diagram.PD.IsDiagramOfSphere.tendsto_minQDegree`,
  `Diagram.PD.IsDiagramOfSphere.tendsto_maxQDegree`.
* `Diagram.PD.IsDiagramOfSphere.jonesSlopes_of_adequate`.
-/

noncomputable section

open scoped Manifold Topology
open Filter LinkPoly

namespace Diagram.PD.IsDiagramOfSphere

variable {P : PD} {o : P.Orientation}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- For an `A`-adequate diagram of a knot `4 j*(n) / n²` converges to an integer that is a boundary
slope of the knot. -/
theorem tendsto_minQDegree (h : P.IsDiagramOfSphere o K) (hA : P.IsAAdequate) :
    ∃ s : ℤ, Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K s 1 ∧
      Tendsto (fun n : ℕ =>
        4 * ((minQDegree (coloredJonesRatio P o n) : ℚ) : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (s : ℝ)) := by
  refine ⟨_, h.isBoundarySlope_neg_two_mul hA, ?_⟩
  obtain ⟨-, C, hC⟩ :=
    (qDegree_coloredJonesRatio_of_isAdequate P o P.isPlanar _ _ _ _ rfl rfl rfl rfl).1 hA
  have hlim := Slope.tendsto_of_quadratic_growth
    (d := fun n => ((minQDegree (coloredJonesRatio P o n) : ℚ) : ℝ))
    (A := -((Finset.univ.filter fun c : Fin P.numCrossings => P.sign o c = -1).card : ℝ) / 2)
    (C := (C : ℝ)) fun n hn => by
      have hn' := (Rat.cast_le (K := ℝ)).mpr (hC n hn)
      push_cast at hn'
      rw [neg_div, neg_mul, sub_neg_eq_add]
      exact hn'
  convert hlim using 2
  push_cast
  ring

/-- For a `B`-adequate diagram of a knot `4 j(n) / n²` converges to an integer that is a boundary
slope of the knot. -/
theorem tendsto_maxQDegree (h : P.IsDiagramOfSphere o K) (hB : P.IsBAdequate) :
    ∃ s : ℤ, Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K s 1 ∧
      Tendsto (fun n : ℕ =>
        4 * ((maxQDegree (coloredJonesRatio P o n) : ℚ) : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (s : ℝ)) := by
  refine ⟨_, h.isBoundarySlope_two_mul hB, ?_⟩
  obtain ⟨-, C, hC⟩ :=
    (qDegree_coloredJonesRatio_of_isAdequate P o P.isPlanar _ _ _ _ rfl rfl rfl rfl).2.1 hB
  have hlim := Slope.tendsto_of_quadratic_growth
    (d := fun n => ((maxQDegree (coloredJonesRatio P o n) : ℚ) : ℝ))
    (A := ((Finset.univ.filter fun c : Fin P.numCrossings => P.sign o c = 1).card : ℝ) / 2)
    (C := (C : ℝ)) fun n hn => by
      have hn' := (Rat.cast_le (K := ℝ)).mpr (hC n hn)
      push_cast at hn'
      exact hn'
  convert hlim using 2
  push_cast
  ring

/-- Two diagrams of one knot have the same reduced coloured Jones polynomials. -/
theorem coloredJonesRatio_eq {P' : PD} {o' : P'.Orientation} (h : P.IsDiagramOfSphere o K)
    (h' : P'.IsDiagramOfSphere o' K) (n : ℕ) :
    coloredJonesRatio P o n = coloredJonesRatio P' o' n := by
  rw [coloredJonesRatio, coloredJonesRatio,
    coloredJones_eq_of_isDiagramOfSphere (Knot.Link.IsotopicB.refl K) h h']

/-- Every diagram of a non-trivial knot with an adequate diagram gives the same two integral Jones
slopes, both boundary slopes of the knot. -/
theorem jonesSlopes_of_adequate {P₀ : PD} {o₀ : P₀.Orientation} (h : P.IsDiagramOfSphere o K)
    (h₀ : P₀.IsDiagramOfSphere o₀ K) (hadq : P₀.IsAdequate)
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere) :
    ∃ s t : ℤ, s ≠ t ∧ Slope.jonesSlopes P o = {(s : ℝ)} ∧
      Slope.lowerJonesSlopes P o = {(t : ℝ)} ∧
      Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K s 1 ∧
      Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K t 1 := by
  refine ⟨2 * ((Finset.univ.filter fun c : Fin P₀.numCrossings => P₀.sign o₀ c = 1).card : ℤ),
    -2 * ((Finset.univ.filter fun c : Fin P₀.numCrossings => P₀.sign o₀ c = -1).card : ℤ),
    ?_, ?_, ?_, h₀.isBoundarySlope_two_mul hadq.2, h₀.isBoundarySlope_neg_two_mul hadq.1⟩
  · have hc := h₀.numCrossings_pos hK
    rw [← P₀.card_sign_eq_one_add_card_sign_eq_neg_one o₀] at hc
    omega
  · show Slope.clusterSlopes (fun n => ((maxQDegree (coloredJonesRatio P o n) : ℚ) : ℝ)) = _
    simp only [h.coloredJonesRatio_eq h₀]
    rw [Slope.clusterSlopes_maxQDegree_of_isBAdequate P₀ o₀ P₀.isPlanar hadq.2]
    push_cast
    rfl
  · show Slope.clusterSlopes (fun n => ((minQDegree (coloredJonesRatio P o n) : ℚ) : ℝ)) = _
    simp only [h.coloredJonesRatio_eq h₀]
    rw [Slope.clusterSlopes_minQDegree_of_isAAdequate P₀ o₀ P₀.isPlanar hadq.1]
    push_cast
    rfl

end Diagram.PD.IsDiagramOfSphere

end
