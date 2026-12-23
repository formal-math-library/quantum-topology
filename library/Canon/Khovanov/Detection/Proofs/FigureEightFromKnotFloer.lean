/-
Detection of the figure-eight knot by Khovanov homology.
-/
import Canon.Khovanov.Detection.Proofs.FigureEightRank
import Canon.Khovanov.Detection.Proofs.Trichotomy

/-!
# The figure-eight knot by Khovanov homology

A knot with the Khovanov homology of the figure-eight knot over two elements has `z ^ 2` Conway
coefficient `-1` and reduced Khovanov homology of dimension at most five.  It is a trefoil or the
figure-eight knot, and the Jones polynomial excludes the trefoils.

## Main results

* `KhovanovB.isotopic_figureEight_of_knotFloer`: the figure-eight knot.
-/

open scoped Manifold
open Metric LaurentPolynomial

namespace KhovanovB

open Diagram

/-- **The figure-eight knot.**  A knot with its Khovanov homology is isotopic to it. -/
theorem isotopic_figureEight_of_knotFloer
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {D D' : PD}
    {o : D.Orientation} {o' : D'.Orientation} (hD : D.IsDiagramOfSphere o K)
    (hD' : D'.IsDiagramOfSphere o' Knot.figureEight.toSphere)
    (h : ∀ i j : ℤ, Module.finrank (ZMod 2) (homology (ZMod 2) D o i j) =
      Module.finrank (ZMod 2) (homology (ZMod 2) D' o' i j)) :
    K.IsotopicB Knot.figureEight.toSphere := by
  have he : ∀ i j : ℤ,
      Nonempty (homology (ZMod 2) D o i j ≃ₗ[ZMod 2] homology (ZMod 2) D' o' i j) := fun i j =>
    have := finiteDimensional_homology (ZMod 2) o i j
    have := finiteDimensional_homology (ZMod 2) o' i j
    ⟨LinearEquiv.ofFinrankEq _ _ (h i j)⟩
  have hj : LinkPoly.jones D o = LinkPoly.jones D' o' :=
    jones_eq_of_homology hD.isPlanar hD'.isPlanar (by rw [hD.numComponents_eq]; omega)
      (by rw [hD'.numComponents_eq]; omega) he
  have hv := conway_coeff_two_eq hD
  rw [hj, coeff_two_expExpansion_jones_figureEight hD'] at hv
  have ha : (LinkPoly.conway D o).coeff 2 = -1 := by
    have : ((LinkPoly.conway D o).coeff 2 : ℚ) = -1 := by linarith
    exact_mod_cast this
  obtain ⟨p⟩ := CubeDegree.nonempty_edge_of_numComponents_eq_one hD.numComponents_eq
  have hne : ∀ {P : PD} {u : P.Orientation}
      {k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1},
      P.IsDiagramOf u k → (P.IsDiagramOfSphere u Knot.rightTrefoil.toSphere ∨
        P.IsDiagramOfSphere u Knot.leftTrefoil.toSphere) → ¬ K.IsotopicB k.toSphere := by
    intro P u k hP hT hK
    have h3 := coeff_two_expExpansion_jones_trefoil hT
    rw [← hD.jones_eq hP.toSphere hK, hj, coeff_two_expExpansion_jones_figureEight hD'] at h3
    norm_num at h3
  rcases isotopicB_of_finrank_reducedHomology_le_five hD (ha ▸ isUnit_one.neg) p
    (finrank_directSum_reducedHomology_le_five p hD' h) with hR | hL | h8
  · obtain ⟨P, u, hP⟩ := PD.exists_isDiagramOf_link Knot.rightTrefoil
    exact absurd hR (hne hP (Or.inl hP.toSphere))
  · obtain ⟨P, u, hP⟩ := PD.exists_isDiagramOf_link Knot.leftTrefoil
    exact absurd hL (hne hP (Or.inr hP.toSphere))
  · exact h8

end KhovanovB
