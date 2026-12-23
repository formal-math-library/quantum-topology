/-
The provable clauses of the detection of the unknot by the coloured Jones polynomials.
-/
import Canon.JonesUnknot.Colored.Statements
import Canon.JonesUnknot.Proofs.SimpleDiagrams
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.LinkPoly.ColoredJonesAdequate
import Canon.Lemmas.LinkPoly.ColoredJonesInvariance
import Canon.Lemmas.LinkPoly.ColoredJonesRatio
import Canon.Lemmas.LinkPoly.QDegree
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Knot.TrivialLink

/-!
# The coloured Jones polynomials and the unknot: what is proved

The conjecture has four clauses.  The diagrams exist and the coloured Jones polynomials are
invariants, which gives three of them.  The fourth, that trivial coloured Jones polynomials force
the trivial knot, is open; it is proved here for knots with an adequate diagram, where the colour
`2` alone is enough.
-/

open scoped Manifold

namespace ConjectureProofs.JonesUnknot

open Diagram LinkPoly

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {P : PD} {o : P.Orientation}

/-- Both knots have diagrams and the coloured Jones polynomials of a trivial knot are those of
the unknot: the first three clauses of the conjecture. -/
theorem coloredJones_clauses
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K) ∧
      (∃ (P' : PD) (o' : P'.Orientation), P'.IsDiagramOfSphere o' Knot.unknot.toSphere) ∧
      (K.IsotopicB Knot.unknot.toSphere →
        ∀ N : ℕ, 1 ≤ N → ∀ (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K →
          ∀ (P' : PD) (o' : P'.Orientation), P'.IsDiagramOfSphere o' Knot.unknot.toSphere →
              coloredJones P o N = coloredJones P' o' N) :=
  ⟨PD.exists_isDiagramOfSphere_link K, PD.exists_isDiagramOfSphere_link _,
    fun hK N _ _ _ hP _ _ hP' => coloredJones_eq_of_isDiagramOfSphere hK hP hP' N⟩

/-- An adequate diagram of a knot whose reduced coloured Jones polynomial of colour `2` is `1`
has no crossing. -/
theorem numCrossings_eq_zero_of_coloredJonesRatio_eq_one
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hP : P.IsDiagramOf o L)
    (ha : P.IsAdequate) (h : coloredJonesRatio P o 2 = 1) : P.numCrossings = 0 := by
  obtain ⟨-, -, h3⟩ := qDegree_coloredJonesRatio_of_isAdequate P o P.isPlanar
    _ _ _ _ rfl rfl rfl rfl
  obtain ⟨-, -, hmin, -, -, hmax, -⟩ := h3 hP.numComponents_eq
  have h1 := hmin ha.1 2 (by norm_num)
  have h2 := hmax ha.2 2 (by norm_num)
  rw [h, minQDegree_one] at h1
  rw [h, maxQDegree_one] at h2
  have hA := PD.numCircles_pos P (by rw [hP.numComponents_eq]; omega) (fun _ => false)
  have hB := PD.numCircles_pos P (by rw [hP.numComponents_eq]; omega) (fun _ => true)
  have hs : P.numCrossings = (Finset.univ.filter fun c => P.sign o c = 1).card +
      (Finset.univ.filter fun c => P.sign o c = -1).card := by
    have hc := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset P.Crossing)) (fun c => P.sign o c = 1)
    have he : (Finset.univ.filter fun c => ¬ P.sign o c = 1) =
        Finset.univ.filter fun c => P.sign o c = -1 := Finset.filter_congr fun c _ => by
      unfold PD.sign
      split_ifs <;> simp
    rw [he, Finset.card_univ, Fintype.card_fin] at hc
    exact hc.symm
  have hq : (P.numCrossings : ℚ) = ((Finset.univ.filter fun c => P.sign o c = 1).card : ℚ) +
      ((Finset.univ.filter fun c => P.sign o c = -1).card : ℚ) := by exact_mod_cast hs
  have h0 : (P.numCrossings : ℚ) + P.numCircles (fun _ => false) +
      P.numCircles (fun _ => true) = 2 := by
    push_cast at h1 h2
    linarith
  have h0' : P.numCrossings + P.numCircles (fun _ => false) + P.numCircles (fun _ => true) = 2 := by
    exact_mod_cast h0
  omega

/-- The coloured Jones polynomials detect the unknot among the knots with an adequate diagram. -/
theorem isotopic_unknot_of_coloredJones_eq_of_isAdequate
    (hJ : ∀ N : ℕ, 1 ≤ N → ∃ (P : PD) (o : P.Orientation) (P' : PD) (o' : P'.Orientation),
      P.IsDiagramOfSphere o K ∧ P'.IsDiagramOfSphere o' Knot.unknot.toSphere ∧
        coloredJones P o N = coloredJones P' o' N)
    (hP : P.IsDiagramOfSphere o K) (ha : P.IsAdequate) : K.IsotopicB Knot.unknot.toSphere := by
  obtain ⟨Q, q, U, u, hQ, hU, h⟩ := hJ 2 (by norm_num)
  have hR : LinkPoly.roundCircle.IsDiagramOfSphere roundCircleOrientation
      (Knot.unlink 1).toSphere :=
    PD.isDiagramOfSphere_unlink_of_numCrossings_eq_zero _ _ rfl
  have hu : (Knot.unlink 1).IsotopicB Knot.unknot :=
    (Knot.unlink_isotopic_trivialLink 1).trans Knot.trivialLink_one_isotopic_unknot
  have hJ2 : coloredJones P o 2 = coloredJones roundCircle roundCircleOrientation 2 := by
    rw [coloredJones_eq_of_isDiagramOfSphere (Knot.Link.IsotopicB.refl K) hP hQ 2, h,
      coloredJones_eq_of_isDiagramOfSphere hu.toSphere.symm hU hR 2]
  have hr : coloredJonesRatio P o 2 = 1 := by
    rw [coloredJonesRatio, hJ2, ← coloredJonesRatio, coloredJonesRatio_roundCircle _ (by norm_num)]
  obtain ⟨L, hKL, hPL⟩ := hP
  exact isotopic_unknot_of_numCrossings_le_two ⟨L, hKL, hPL⟩
    (by have := numCrossings_eq_zero_of_coloredJonesRatio_eq_one hPL ha hr; omega)

end ConjectureProofs.JonesUnknot
