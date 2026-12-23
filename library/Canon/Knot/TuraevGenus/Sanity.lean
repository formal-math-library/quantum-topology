/-
Tests of the Turaev genus of a link.
-/
import Canon.Knot.TuraevGenus
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Knot.AlternatingDiagrams
import Canon.Lemmas.TuraevGenus.JonesSigns
import Canon.Lemmas.TuraevGenus.RibbonGraph

/-!
# Tests of the Turaev genus of a link

* The least value is attained and bounds every diagram from below; it is an isotopy invariant and
  the same for the mirror image.
* Genus zero: a link with a connected alternating diagram, so the unknot, the trefoils, the
  figure-eight knot and the Hopf link.
* Genus not zero: the torus knot `T(5, 3)`.
-/

namespace Knot.TuraevGenusSanity

open scoped Manifold

open Diagram

variable {n : ℕ} {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- Some diagram of the link has the Turaev genus of the link: the minimum is attained. -/
theorem exists_isDiagramOf_turaevGenus_eq
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (P : PD) (o : P.Orientation), P.IsDiagramOf o L ∧ P.turaevGenus = (L.turaevGenus : ℤ) := by
  refine Nat.sInf_mem (s := {g : ℕ | ∃ (P : PD) (o : P.Orientation),
    P.IsDiagramOf o L ∧ P.turaevGenus = (g : ℤ)}) ?_
  obtain ⟨P, o, h⟩ := PD.exists_isDiagramOf_link L
  exact ⟨P.turaevGenus.toNat, P, o, h, (Int.toNat_of_nonneg P.turaevGenus_nonneg).symm⟩

/-- The genus of a link is at most that of each of its diagrams. -/
theorem turaevGenus_le {P : PD} {o : P.Orientation} (h : P.IsDiagramOf o L) :
    (L.turaevGenus : ℤ) ≤ P.turaevGenus := by
  have h0 := P.turaevGenus_nonneg
  have := Nat.sInf_le (s := {g : ℕ | ∃ (P : PD) (o : P.Orientation),
    P.IsDiagramOf o L ∧ P.turaevGenus = (g : ℤ)})
    (show P.turaevGenus.toNat ∈ _ from ⟨P, o, h, (Int.toNat_of_nonneg h0).symm⟩)
  show ((sInf _ : ℕ) : ℤ) ≤ _
  omega

/-- It is an isotopy invariant. -/
theorem turaevGenus_eq_of_isotopic (h : L.IsotopicB L') : L.turaevGenus = L'.turaevGenus := by
  obtain ⟨P, o, hP, hg⟩ := exists_isDiagramOf_turaevGenus_eq L
  obtain ⟨Q, q, hQ, hg'⟩ := exists_isDiagramOf_turaevGenus_eq L'
  have h1 := turaevGenus_le (hP.of_isotopic h)
  have h2 := turaevGenus_le (hQ.of_isotopic h.symm)
  omega

/-- A link with a connected alternating diagram has genus zero. -/
theorem turaevGenus_eq_zero {P : PD} {o : P.Orientation} (h : P.IsDiagramOf o L)
    (hc : P.IsConnected) (ha : P.IsAlternating) : L.turaevGenus = 0 := by
  have h0 : P.turaevGenus = 0 := hc.turaevGenus_eq_zero_iff_numCircles.2
    (PD.hasMaxCircles_of_isAlternating hc ha).numCircles_add
  have := turaevGenus_le h
  omega

/-- An alternating knot has genus zero. -/
theorem turaevGenus_eq_zero_of_isAlternating
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {P : PD}
    {o : P.Orientation} (h : P.IsDiagramOf o K) (ha : P.IsAlternating) : K.turaevGenus = 0 :=
  turaevGenus_eq_zero h (PD.isConnected_of_numComponents_eq_one P h.numComponents_eq) ha

/-- The unknot, both trefoils, the figure-eight knot and the Hopf link have genus zero. -/
theorem turaevGenus_values :
    unknot.turaevGenus = 0 ∧ leftTrefoil.turaevGenus = 0 ∧ rightTrefoil.turaevGenus = 0 ∧
      figureEight.turaevGenus = 0 ∧ hopfLink.turaevGenus = 0 := by
  obtain ⟨_, _, h1, a1⟩ := PD.exists_isDiagramOf_unknot_isAlternating
  obtain ⟨_, _, h2, a2⟩ := PD.exists_isDiagramOf_leftTrefoil_isAlternating
  obtain ⟨_, _, h3, a3⟩ := PD.exists_isDiagramOf_rightTrefoil_isAlternating
  obtain ⟨_, _, h4, a4⟩ := PD.exists_isDiagramOf_figureEight_isAlternating
  exact ⟨turaevGenus_eq_zero_of_isAlternating h1 a1, turaevGenus_eq_zero_of_isAlternating h2 a2,
    turaevGenus_eq_zero_of_isAlternating h3 a3, turaevGenus_eq_zero_of_isAlternating h4 a4,
    turaevGenus_eq_zero PD.isDiagramOf_hopfCode_hopfLink
      (PD.isConnected_iff_numPieces_add_loops _ |>.2 (by decide)) (by decide)⟩

/-- **The genus is not always zero**: for a knot of `ℝ³` whose image in the 3-sphere is the torus
knot `T(5, 3)` it is positive, since the Jones polynomial `t ^ 4 + t ^ 6 - t ^ 10` of this knot is
not that of a diagram with `s_A + s_B = c + 2`. -/
theorem turaevGenus_torusKnot_five_three_pos
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : (Knot.torusKnot 5 3 (by decide)).IsotopicB K.toSphere) : 0 < K.turaevGenus := by
  obtain ⟨P, o, hP, hg⟩ := exists_isDiagramOf_turaevGenus_eq K
  by_contra h0
  have hc : P.IsConnected := PD.isConnected_of_numComponents_eq_one P hP.numComponents_eq
  have hm : P.HasMaxCircles :=
    ⟨hc, hc.turaevGenus_eq_zero_iff_numCircles.1 (by omega)⟩
  have h1 := hm.coeff_jones_mul_nonneg o (a := 8) (b := 20) (by norm_num)
  have h2 : P.IsDiagramOfSphere o (Knot.torusKnot ((5 : ℕ) : ℤ) ((3 : ℕ) : ℤ) (by decide)) :=
    ⟨K, hK, hP⟩
  rw [h2.jones_eq (Knot.isDiagramOfSphere_closureDiagram_torusKnot (by norm_num) (by norm_num) _)
    (Knot.Link.IsotopicB.refl _), PD.jones_closureDiagram_torus_five_three] at h1
  simp [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub] at h1

/-- There is such a knot. -/
theorem exists_turaevGenus_pos :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      0 < K.turaevGenus := by
  obtain ⟨K, hK, -⟩ := Knot.isDiagramOfSphere_closureDiagram_torusKnot (p := 5) (q := 3)
    (by norm_num) (by norm_num) (by decide)
  exact ⟨K, turaevGenus_torusKnot_five_three_pos hK⟩

end Knot.TuraevGenusSanity
