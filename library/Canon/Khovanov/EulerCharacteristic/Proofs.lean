/-
Khovanov homology categorifies the Jones polynomial: proof.
-/
import Canon.Khovanov.EulerCharacteristic.Statements
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.LinkPoly.JonesLink

/-!
# Proof that the graded Euler characteristic of Khovanov homology is the Jones polynomial

The proof is the one of the source, for every planar oriented code: the Euler characteristic of
the homology is that of the chain groups, because the differential squares to zero and preserves
the degree, and the chain groups are counted state by state.  The statement about a link follows
because a diagram of a link is a planar code with as many components as the link, and because the
Jones polynomial does not depend on the diagram.
-/

open LaurentPolynomial

open scoped Manifold

namespace KhovanovB

/-- **The graded Euler characteristic of the Khovanov homology of a planar diagram**, Theorem 1
of the source for one diagram: for a planar oriented code `D` and a field `F` the Khovanov
homology groups are finite-dimensional, finitely many are nonzero, and if `D` has a component
their graded Euler characteristic, and their Khovanov polynomial at `t = -1`, are `q⁻¹ + q`
times the Jones polynomial of `D` with `-q` put for `t ^ (1 / 2)`; on the empty code the graded
Euler characteristic is `1`.

Route: the homology groups are subquotients of the finite-dimensional space of functions on the
enhanced states, which gives the finiteness claims.  For a planar code the differential squares to
zero (the cube of resolutions commutes, every edge being a merge or a split) and has bidegree
`(1, 0)`, so by the Euler–Poincaré principle the alternating sum of the graded dimensions of the
homology groups is the signed count of the enhanced states by height and degree
(`KhovanovB.PlanarCube.finsum_negOnePow_finrank_eq_sum`).  A state with `r` crossings smoothed by
`1` and `k` circles contributes `(-1) ^ r * q ^ r * (q + q⁻¹) ^ k`, and with the shifts by the
numbers of positive and negative crossings this is the state sum of the Jones polynomial at
`t ^ (1 / 2) = -q`, times `q + q⁻¹` (`LinkPoly.mul_eval₂_neg_jones`).  The Khovanov polynomial at
`t = -1` is the graded Euler characteristic term by term.  This is the comparison of the two
cubes that the source calls trivial by design; the planarity of the code is used only for the
square and the degree of the differential. -/
theorem gradedEulerChar_eq_jones_of_isPlanar (F : Type*) [Field F] (D : Diagram.PD)
    (hD : D.IsPlanar) (o : D.Orientation) :
    (∀ i j : ℤ, FiniteDimensional F (homology F D o i j)) ∧
      {p : ℤ × ℤ | Nontrivial (homology F D o p.1 p.2)}.Finite ∧
      (0 < D.numComponentsB →
        gradedEulerChar F D o =
            (T (-1) + T 1) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit)
              (LinkPoly.jones D o) ∧
          eval₂ (RingHom.id ℤ[T;T⁻¹]) (-1) (khovanovPolynomial F D o) =
            (T (-1) + T 1) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit)
              (LinkPoly.jones D o)) ∧
      (D.numComponentsB = 0 → gradedEulerChar F D o = 1) := by
  have hC : Int.castRingHom ℤ[T;T⁻¹] = C := RingHom.ext_int _ _
  refine ⟨finiteDimensional_homology F o, finite_setOf_nontrivial_homology F o, fun hc => ?_,
    fun hc => finsum_negOnePow_finrank_homology_eq_one F hD o hc⟩
  have h := finsum_negOnePow_finrank_homology_eq_jones F hD o hc
  rw [hC, add_comm (T (-1)) (T 1)]
  exact ⟨h, (eval₂_neg_one_finsum_finrank_homology F o).trans h⟩

/- The ambient space `ℝ³` is a manifold by its identity chart, as in the statement's file. -/
attribute [local instance 2000] chartedSpaceSelf

/-- **Khovanov homology categorifies the Jones polynomial**, proved.

Route: every link in `ℝ³` has a diagram (`Diagram.PD.exists_isDiagramOf_link`).  A diagram of a
link is a planar code (`Diagram.PD.IsDiagramOf.isPlanar`) with as many components as the link
(`Diagram.PD.IsDiagramOf.numComponents_eq`), so the claims for the diagram `(D, o)` are those of
`KhovanovB.gradedEulerChar_eq_jones_of_isPlanar`, the theorem of the source for one diagram, with
the Jones polynomial of the same diagram.  The Jones polynomial of a second diagram of the link
is the same (`LinkPoly.jones_eq_of_isDiagramOf`: two diagrams of a link are joined by
Reidemeister moves, under which the Jones polynomial is invariant). -/
theorem gradedEulerChar_eq_jones_proved (F : Type*) [Field F] (n : ℕ)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    (∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L) ∧
      ∀ (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
        D.IsDiagramOf o L → D'.IsDiagramOf o' L →
        (∀ i j : ℤ, FiniteDimensional F (homology F D o i j)) ∧
          {p : ℤ × ℤ | Nontrivial (homology F D o p.1 p.2)}.Finite ∧
          (0 < n →
            gradedEulerChar F D o =
                (T (-1) + T 1) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit)
                  (LinkPoly.jones D' o') ∧
              eval₂ (RingHom.id ℤ[T;T⁻¹]) (-1) (khovanovPolynomial F D o) =
                (T (-1) + T 1) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit)
                  (LinkPoly.jones D' o')) ∧
          (n = 0 → gradedEulerChar F D o = 1) := by
  refine ⟨Diagram.PD.exists_isDiagramOf_link L, fun D D' o o' hD hD' => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := gradedEulerChar_eq_jones_of_isPlanar F D hD.isPlanar o
  rw [hD.numComponents_eq] at h3 h4
  rw [← LinkPoly.jones_eq_of_isDiagramOf hD hD']
  exact ⟨h1, h2, h3, h4⟩

end KhovanovB
