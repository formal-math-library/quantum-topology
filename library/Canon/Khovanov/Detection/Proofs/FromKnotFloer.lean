/-
Detection of the trefoils by Khovanov homology.
-/
import Canon.Khovanov.Detection.Proofs.Endgame
import Canon.Khovanov.Detection.Proofs.Trichotomy

/-!
# The trefoils by Khovanov homology

Khovanov homology over two elements determines the Jones polynomial, so a knot with that of a
trefoil has `z ^ 2` Conway coefficient `1`, and its reduced Khovanov homology has dimension at most
three.  It is a trefoil or the figure-eight knot, and the Jones polynomial and the bidegree
`(-3, -9)` decide which.

## Main results

* `KhovanovB.isotopic_rightTrefoil_of_knotFloer`: the right-handed trefoil.
* `KhovanovB.isotopic_leftTrefoil_of_knotFloer`: the left-handed trefoil.
-/

open scoped Manifold DirectSum
open Metric LaurentPolynomial

namespace KhovanovB

open Diagram

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}

/-- A diagram with the Khovanov homology of a trefoil over two elements has reduced homology over
two elements of dimension at most three. -/
theorem finrank_directSum_reducedHomology_le_three (p : D.Edge)
    (hT : D'.IsDiagramOfSphere o' Knot.rightTrefoil.toSphere ∨
      D'.IsDiagramOfSphere o' Knot.leftTrefoil.toSphere)
    (h : ∀ i j : ℤ, Nonempty (homology (ZMod 2) D o i j ≃ₗ[ZMod 2] homology (ZMod 2) D' o' i j)) :
    Module.finrank (ZMod 2) (⨁ b : ℤ × ℤ, reducedHomology (ZMod 2) D o p b.1 b.2) ≤ 3 := by
  have h1 := finrank_directSum_homology_eq_two_mul p o
  have h2 := (finrank_directSum_homology_congr h).trans (finrank_directSum_homology_of_trefoil hT)
  omega

/-- A knot with the Khovanov homology of a trefoil over two elements is a trefoil. -/
theorem isotopic_trefoil_of_knotFloer (hD : D.IsDiagramOfSphere o K)
    (hT : D'.IsDiagramOfSphere o' Knot.rightTrefoil.toSphere ∨
      D'.IsDiagramOfSphere o' Knot.leftTrefoil.toSphere)
    (h : ∀ i j : ℤ, Nonempty (homology (ZMod 2) D o i j ≃ₗ[ZMod 2] homology (ZMod 2) D' o' i j)) :
    K.IsotopicB Knot.rightTrefoil.toSphere ∨ K.IsotopicB Knot.leftTrefoil.toSphere := by
  obtain ⟨K', hK'⟩ : ∃ K', D'.IsDiagramOfSphere o' K' := hT.elim (⟨_, ·⟩) (⟨_, ·⟩)
  have hj : LinkPoly.jones D o = LinkPoly.jones D' o' :=
    jones_eq_of_homology hD.isPlanar hK'.isPlanar (by rw [hD.numComponents_eq]; omega)
      (by rw [hK'.numComponents_eq]; omega) h
  have hv := conway_coeff_two_eq hD
  rw [hj, coeff_two_expExpansion_jones_trefoil hT] at hv
  have ha : (LinkPoly.conway D o).coeff 2 = 1 := by
    have : ((LinkPoly.conway D o).coeff 2 : ℚ) = 1 := by linarith
    exact_mod_cast this
  obtain ⟨p⟩ := CubeDegree.nonempty_edge_of_numComponents_eq_one hD.numComponents_eq
  rcases isotopicB_of_finrank_reducedHomology_le_five hD (ha ▸ isUnit_one) p
    ((finrank_directSum_reducedHomology_le_three p hT h).trans (by norm_num)) with hR | hL | h8
  · exact Or.inl hR
  · exact Or.inr hL
  · obtain ⟨P, q, hP⟩ := PD.exists_isDiagramOf_link Knot.figureEight
    have h3 := coeff_two_expExpansion_jones_figureEight hP.toSphere
    rw [← hD.jones_eq hP.toSphere h8, hj, coeff_two_expExpansion_jones_trefoil hT] at h3
    norm_num at h3

/-- **The right-handed trefoil.**  A knot with its Khovanov homology is isotopic to it. -/
theorem isotopic_rightTrefoil_of_knotFloer
    (hD : D.IsDiagramOfSphere o K) (hD' : D'.IsDiagramOfSphere o' Knot.rightTrefoil.toSphere)
    (h : ∀ i j : ℤ, Nonempty (homology (ZMod 2) D o i j ≃ₗ[ZMod 2] homology (ZMod 2) D' o' i j)) :
    K.IsotopicB Knot.rightTrefoil.toSphere := by
  rcases isotopic_trefoil_of_knotFloer hD (Or.inl hD') h with hR | hL
  · exact hR
  · exact (false_of_right_left (hD.of_isotopic hL) hD' (h _ _)).elim

/-- **The left-handed trefoil.**  A knot with its Khovanov homology is isotopic to it. -/
theorem isotopic_leftTrefoil_of_knotFloer
    (hD : D.IsDiagramOfSphere o K) (hD' : D'.IsDiagramOfSphere o' Knot.leftTrefoil.toSphere)
    (h : ∀ i j : ℤ, Nonempty (homology (ZMod 2) D o i j ≃ₗ[ZMod 2] homology (ZMod 2) D' o' i j)) :
    K.IsotopicB Knot.leftTrefoil.toSphere := by
  rcases isotopic_trefoil_of_knotFloer hD (Or.inr hD') h with hR | hL
  · exact (false_of_right_left hD' (hD.of_isotopic hR) ⟨(h _ _).some.symm⟩).elim
  · exact hL

end KhovanovB
