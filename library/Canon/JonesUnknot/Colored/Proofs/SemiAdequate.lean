/-
The coloured Jones polynomials detect the unknot among the knots with a semi-adequate diagram.
-/
import Canon.Bridge.Proofs.Knot.SeifertCircleSurface
import Canon.JonesUnknot.Colored.Proofs.Clauses
import Canon.Lemmas.Diagram.DualState
import Canon.Lemmas.Knot.GenusZero

/-!
# The coloured Jones polynomials and semi-adequate diagrams

A diagram is semi-adequate when it is `A`-adequate or `B`-adequate; every Montesinos knot has such
a diagram.  For an `A`-adequate diagram of a knot the least degrees of the coloured Jones
polynomials are known in every colour.  If they are those of the unknot, then all crossings are
positive and the all-`A` state, which is then the Seifert resolution, has one circle more than the
diagram has crossings.  So Seifert's algorithm gives a disc and the knot is trivial.  This proves
the open clause of `JonesUnknot.isotopic_unknot_iff_coloredJones_eq` for these knots; it is a
partial result, not a proof of the conjecture.
-/

open scoped Manifold

namespace FurtherProofs

open Diagram LinkPoly Knot

variable {P : PD} {o : P.Orientation}

/-- A knot with a diagram whose Seifert circles are one more than its crossings is trivial: the
surface of Seifert's algorithm is a disc. -/
theorem isotopic_unknot_of_numSeifertCircles_eq
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hP : P.IsDiagramOf o L) (h : P.numCircles (P.seifertResolution o) = P.numCrossings + 1) :
    L.IsotopicB unknot := by
  obtain ⟨F, ν, g, hF, hg, he⟩ := exists_isOrientedSurface_seifertCircles L hP
    (P.isConnected_of_numComponents_eq_one hP.numComponents_eq)
  rw [PD.card_circle, h] at he
  obtain rfl : g = 0 := by omega
  exact IsSeifertSurface.isotopic_unknot_of_isOfType_zero ⟨hF.1, hF.2.1, hF.2.2.1⟩ hg

/-- Every crossing of an oriented code is positive or negative. -/
theorem card_sign_add_card_sign (P : PD) (o : P.Orientation) :
    (Finset.univ.filter fun c => P.sign o c = 1).card +
      (Finset.univ.filter fun c => P.sign o c = -1).card = P.numCrossings := by
  have hc := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset P.Crossing)) (fun c => P.sign o c = 1)
  have he : (Finset.univ.filter fun c => ¬ P.sign o c = 1) =
      Finset.univ.filter fun c => P.sign o c = -1 := Finset.filter_congr fun c _ => by
    unfold PD.sign
    split_ifs <;> simp
  rwa [he, Finset.card_univ, Fintype.card_fin] at hc

/-- **Semi-adequate diagrams.**  A knot with an `A`-adequate or `B`-adequate diagram whose reduced
coloured Jones polynomials of the colours `2` and `3` are `1` is trivial. -/
theorem isotopic_unknot_of_coloredJonesRatio_eq_one
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hP : P.IsDiagramOf o L) (ha : P.IsAAdequate ∨ P.IsBAdequate)
    (h2 : coloredJonesRatio P o 2 = 1) (h3 : coloredJonesRatio P o 3 = 1) :
    L.IsotopicB unknot := by
  obtain ⟨-, -, h⟩ := qDegree_coloredJonesRatio_of_isAdequate P o P.isPlanar _ _ _ _ rfl rfl rfl rfl
  obtain ⟨-, -, hmin, -, -, hmax, -⟩ := h hP.numComponents_eq
  have hs := card_sign_add_card_sign P o
  have hq : ((Finset.univ.filter fun c => P.sign o c = 1).card : ℚ) +
      ((Finset.univ.filter fun c => P.sign o c = -1).card : ℚ) = P.numCrossings := by
    exact_mod_cast hs
  refine isotopic_unknot_of_numSeifertCircles_eq hP ?_
  rcases ha with ha | ha
  · have e2 := hmin ha 2 (by norm_num)
    have e3 := hmin ha 3 (by norm_num)
    rw [h2, minQDegree_one] at e2
    rw [h3, minQDegree_one] at e3
    push_cast at e2 e3
    have hm : ((Finset.univ.filter fun c => P.sign o c = -1).card : ℚ) = 0 := by linarith
    have hm' : (Finset.univ.filter fun c => P.sign o c = -1) = ∅ :=
      Finset.card_eq_zero.1 (by exact_mod_cast hm)
    have hst : P.seifertResolution o = fun _ => false := funext fun c => by
      simpa [PD.seifertResolution] using Finset.eq_empty_iff_forall_notMem.1 hm' c
    have : (P.numCircles (fun _ => false) : ℚ) = P.numCrossings + 1 := by linarith
    rw [hst]
    exact_mod_cast this
  · have e2 := hmax ha 2 (by norm_num)
    have e3 := hmax ha 3 (by norm_num)
    rw [h2, maxQDegree_one] at e2
    rw [h3, maxQDegree_one] at e3
    push_cast at e2 e3
    have hm : ((Finset.univ.filter fun c => P.sign o c = 1).card : ℚ) = 0 := by linarith
    have hm' : (Finset.univ.filter fun c => P.sign o c = 1) = ∅ :=
      Finset.card_eq_zero.1 (by exact_mod_cast hm)
    have hst : P.seifertResolution o = fun _ => true := funext fun c => by
      have hc := Finset.eq_empty_iff_forall_notMem.1 hm' c
      rw [Finset.mem_filter] at hc
      unfold PD.seifertResolution
      unfold PD.sign at hc ⊢
      split_ifs at hc ⊢ <;> simp_all
    have : (P.numCircles (fun _ => true) : ℚ) = P.numCrossings + 1 := by linarith
    rw [hst]
    exact_mod_cast this

/-- If the coloured Jones polynomials of a knot are those of the unknot, its reduced coloured Jones
polynomials are `1` in every diagram. -/
theorem coloredJonesRatio_eq_one_of_coloredJones_eq
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {N : ℕ} (hN : 1 ≤ N)
    (hJ : ∃ (P : PD) (o : P.Orientation) (P' : PD) (o' : P'.Orientation),
      P.IsDiagramOfSphere o K ∧ P'.IsDiagramOfSphere o' unknot.toSphere ∧
        coloredJones P o N = coloredJones P' o' N)
    (hP : P.IsDiagramOfSphere o K) : coloredJonesRatio P o N = 1 := by
  obtain ⟨Q, q, U, u, hQ, hU, h⟩ := hJ
  have hR : LinkPoly.roundCircle.IsDiagramOfSphere roundCircleOrientation
      (Knot.unlink 1).toSphere :=
    PD.isDiagramOfSphere_unlink_of_numCrossings_eq_zero _ _ rfl
  have hu : (Knot.unlink 1).IsotopicB unknot :=
    (unlink_isotopic_trivialLink 1).trans trivialLink_one_isotopic_unknot
  have he : coloredJones P o N = coloredJones roundCircle roundCircleOrientation N := by
    rw [coloredJones_eq_of_isDiagramOfSphere
        (Link.IsotopicB.refl K) hP hQ N, h,
      coloredJones_eq_of_isDiagramOfSphere hu.toSphere.symm hU hR N]
  rw [coloredJonesRatio, he, ← coloredJonesRatio, coloredJonesRatio_roundCircle _ hN]

/-- **The coloured Jones polynomials detect the unknot among the knots with a semi-adequate
diagram.** -/
theorem isotopic_unknot_of_coloredJones_eq_of_isAAdequate_or_isBAdequate
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hJ : ∀ N : ℕ, 1 ≤ N → ∃ (P : PD) (o : P.Orientation) (P' : PD) (o' : P'.Orientation),
      P.IsDiagramOfSphere o K ∧ P'.IsDiagramOfSphere o' unknot.toSphere ∧
        coloredJones P o N = coloredJones P' o' N)
    (hP : P.IsDiagramOfSphere o K) (ha : P.IsAAdequate ∨ P.IsBAdequate) :
    K.IsotopicB unknot.toSphere := by
  have h2 := coloredJonesRatio_eq_one_of_coloredJones_eq (by norm_num) (hJ 2 (by norm_num)) hP
  have h3 := coloredJonesRatio_eq_one_of_coloredJones_eq (by norm_num) (hJ 3 (by norm_num)) hP
  obtain ⟨L, hKL, hPL⟩ := hP
  exact hKL.trans (isotopic_unknot_of_coloredJonesRatio_eq_one hPL ha h2 h3).toSphere

end FurtherProofs
