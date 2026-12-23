import Canon.Khovanov.Rasmussen.Statements
import Canon.Lemmas.Khovanov.MoveInvariance
import Canon.Lemmas.Reidemeister.Assembly
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Lee.HomologicalGrading

/-!
# Lee homology of a knot and Rasmussen's invariant

Lee homology of a knot, the numbers `s_min` and `s_max`, and Rasmussen's invariant: proof.
-/

open scoped Manifold DirectSum

namespace KhovanovB

open Diagram Diagram.PD

/-- **Lee homology of a knot and Rasmussen's invariant.**  For every oriented diagram of a knot
in the 3-sphere, Lee homology over `ℚ` is `ℚ ⊕ ℚ`, with a basis of two classes of gradings
`s_min` and `s_max = s_min + 2`, both odd; `s = s_max - 1 = s_min + 1` is even; and `s_min`,
`s_max` and `s` are the same for all oriented diagrams of the knot.

Route: the source assembles Theorem 2.2 (Lee), Definition 3.1, Proposition 3.3, Corollary 3.7,
Definition 3.4 and the invariance of Lee's spectral sequence (Theorem 2.1, Proposition 3.2).
A diagram of a knot is planar with one component (`Diagram.PD.IsDiagramOfSphere.isPlanar`,
`Diagram.PD.IsDiagramOfSphere.numComponents_eq`).  Theorem 2.2 for a knot is
`KhovanovB.finrank_leeHomology_of_numComponents_eq_one`; that all q-gradings of a knot diagram
are odd is `KhovanovB.CubeDegree.odd_qDegree_add`; Proposition 3.3 and Corollary 3.7, with the
two classes of gradings s_min and s_max, are `KhovanovB.CubeDegree.grading_of_planar_lee`,
assembled in `KhovanovB.leeHomology_of_isPlanar`; the homology of the complex is the direct sum
of its parts in the homological degrees (`KhovanovB.isInternal_leeHomologyDegree`).  Departure:
the splitting of the complex by the q-grading modulo four of Lemma 3.5 is kept, but in place of
the canonical generators and of the exact sequence of Lemma 3.8 the two summands are exchanged
by the involution that changes the label of the circle through a fixed arc and shifts the degree
by two
(`KhovanovB.CubeDegree.grading_of_lee_cube`).  Invariance: two diagrams of the knot are joined
by Reidemeister moves through planar diagrams (`Diagram.PD.IsDiagramOf.planarChain`, after
`Knot.Link.isotopic_of_isotopic_toSphere_both`), and s_min, s_max and s are unchanged
along such a chain (`KhovanovB.sMin_eq_of_planarChain`, `KhovanovB.sMax_eq_of_planarChain`,
`KhovanovB.rasmussenS_eq_of_planarChain`).  Departure: the filtered chain maps ρ′ of
Proposition 3.2 for the three moves are replaced by the cancellation of matched pairs of
generators of the cube of resolutions, which keeps the filtered homology
(`FilteredComplex.filteredEquiv_matching`): `KhovanovB.filteredEquiv_of_addsOrientedCurl`,
`KhovanovB.filteredEquiv_of_addsOrientedBigon`,
`KhovanovB.filteredEquiv_of_flipsOrientedTriangle`. -/
theorem leeHomology_knot_rasmussenS_even_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOfSphere o K) :
    Nonempty ((⨁ i, leeHomologyDegree D o i) ≃ₗ[ℚ] ℚ × ℚ) ∧
      DirectSum.IsInternal (leeHomologyDegree D o) ∧
      (∃ b : Module.Basis (Fin 2) ℚ (⨁ i, leeHomologyDegree D o i),
        (DirectSum.coeLinearMap (leeHomologyDegree D o) (b 0) ∈ leeFiltration D o (sMin D o) ∧
          DirectSum.coeLinearMap (leeHomologyDegree D o) (b 0) ∉
            leeFiltration D o (sMin D o + 1)) ∧
        (DirectSum.coeLinearMap (leeHomologyDegree D o) (b 1) ∈ leeFiltration D o (sMax D o) ∧
          DirectSum.coeLinearMap (leeHomologyDegree D o) (b 1) ∉
            leeFiltration D o (sMax D o + 1))) ∧
      sMax D o = sMin D o + 2 ∧ Odd (sMin D o) ∧ Odd (sMax D o) ∧
      rasmussenS D o = sMin D o + 1 ∧ Even (rasmussenS D o) ∧
      ∀ (D' : Diagram.PD) (o' : D'.Orientation), D'.IsDiagramOfSphere o' K →
        sMin D' o' = sMin D o ∧ sMax D' o' = sMax D o ∧ rasmussenS D' o' = rasmussenS D o := by
  obtain ⟨⟨e₀⟩, ⟨b, hb0, hb1⟩, h3, h4, h5, h6, h7⟩ :=
    leeHomology_of_isPlanar o hD.isPlanar hD.numComponents_eq
  obtain ⟨e, he⟩ : ∃ e : (⨁ i, leeHomologyDegree D o i) ≃ₗ[ℚ] LeeHomology D,
      ∀ x, DirectSum.coeLinearMap (leeHomologyDegree D o) x = e x :=
    ⟨LinearEquiv.ofBijective (DirectSum.coeLinearMap (leeHomologyDegree D o))
      (isInternal_leeHomologyDegree D o), fun _ => rfl⟩
  refine ⟨⟨e.trans e₀⟩, isInternal_leeHomologyDegree D o, ⟨b.map e.symm, ?_, ?_⟩,
    h3, h4, h5, h6, h7, ?_⟩
  · rw [he, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
    exact hb0
  · rw [he, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
    exact hb1
  intro D' o' hD'
  obtain ⟨L, hK, hL⟩ := hD
  obtain ⟨L', hK', Dp, hpres, hdiag⟩ := hD'
  have hiso := Knot.Link.isotopic_of_isotopic_toSphere_both hK' hK
  have hchain : PlanarChain (⟨D', o'⟩ : Σ D : PD, D.Orientation) ⟨D, o⟩ :=
    IsDiagramOf.planarChain ⟨Dp, hpres, hdiag.of_isotopic hiso⟩ hL
  exact ⟨sMin_eq_of_planarChain (X := ⟨D', o'⟩) (Y := ⟨D, o⟩) hchain,
    sMax_eq_of_planarChain (X := ⟨D', o'⟩) (Y := ⟨D, o⟩) hchain,
    rasmussenS_eq_of_planarChain (X := ⟨D', o'⟩) (Y := ⟨D, o⟩) hchain⟩

end KhovanovB
