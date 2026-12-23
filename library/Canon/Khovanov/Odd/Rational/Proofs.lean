/-
Odd and even Khovanov homology with rational coefficients: proof.
-/
import Canon.Khovanov.Odd.Rational.Statements
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Khovanov.Odd.LinkInvariance
import Canon.Lemmas.Khovanov.Odd.TrefoilWitness
import Canon.Lemmas.Khovanov.Odd.TypeAssignments

/-!
# Proof that odd and even Khovanov homology differ over the rationals

The right-handed trefoil has vanishing even and non-vanishing odd homology over `ℚ` in the
bidegree `(3, 7)`, and both homologies are invariants of the link.
-/

open scoped Manifold

namespace OddKhovanov

/-- **Odd and even Khovanov homology differ over `ℚ`**, proved.

Route: both homologies over `ℚ` are invariants of the link
(`KhovanovOdd.nonempty_homologyEquiv_of_isDiagramOfSphere`,
`KhovanovB.nonempty_homologyEquiv_of_planarChain` along
`Diagram.PD.IsDiagramOfSphere.planarChain_of_isotopic`).  The link is the right-handed trefoil,
the source's first example of the difference; in the bidegree `(3, 7)` its even homology
vanishes (`KhovanovOdd.subsingleton_homology_trefoil_three_seven`) and its odd homology does not,
for all arrows and signs (`KhovanovOdd.nontrivial_homology_trefoil_three_seven`), and invariance
carries this to every diagram of the knot, with any signs under which the squares anticommute
(`OddKhovanov.exists_pointHomology_of_isAnticommuting`).  Departure: only this bidegree is
computed, on the complexes themselves, not the whole of both homologies.  The reduced homologies, by
which the source explains the difference of the ranks (odd homology is the sum of two shifted copies
of the reduced one, even homology only lies in an exact sequence with them), are not used. -/
theorem exists_link_homology_rat_not_linearEquiv_proved :
    (∀ (D : Diagram.PD) (a : Arrows D), ∃ ε, IsAnticommuting a ε) ∧
    (∀ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      ∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o L) ∧
    (∀ (n : ℕ) (L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      L.IsotopicB L' → ∀ (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
        D.IsDiagramOfSphere o L → D'.IsDiagramOfSphere o' L' →
          (∀ i j : ℤ,
            Nonempty (KhovanovB.homology ℚ D o i j ≃ₗ[ℚ] KhovanovB.homology ℚ D' o' i j)) ∧
          ∀ (a : Arrows D) (a' : Arrows D') (ε : Edge D → ℤˣ) (ε' : Edge D' → ℤˣ),
            IsAnticommuting a ε → IsAnticommuting a' ε' → ∀ i j : ℤ,
              Nonempty (homology ℚ D o a ε i j ≃ₗ[ℚ] homology ℚ D' o' a' ε' i j)) ∧
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o L →
        ∀ (a : Arrows D) (ε : Edge D → ℤˣ), IsAnticommuting a ε →
          ∃ i j : ℤ, IsEmpty (homology ℚ D o a ε i j ≃ₗ[ℚ] KhovanovB.homology ℚ D o i j) := by
  classical
  have heven : ∀ {n : ℕ}
      {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      (h : L.IsotopicB L') {D D' : Diagram.PD} {o : D.Orientation} {o' : D'.Orientation}
      (hD : D.IsDiagramOfSphere o L) (hD' : D'.IsDiagramOfSphere o' L') (i j : ℤ),
      Nonempty (KhovanovB.homology ℚ D o i j ≃ₗ[ℚ] KhovanovB.homology ℚ D' o' i j) :=
    fun h _ _ _ _ hD hD' =>
      KhovanovB.nonempty_homologyEquiv_of_planarChain ℚ (hD.planarChain_of_isotopic h hD')
  refine ⟨fun _ a => exists_isAnticommuting a,
    fun _ L => Diagram.PD.exists_isDiagramOfSphere_link L,
    fun n L L' h D D' o o' hD hD' => ⟨heven h hD hD', fun a a' ε ε' hε hε' =>
      KhovanovOdd.nonempty_homologyEquiv_of_isDiagramOfSphere ℚ h hD hD' hε hε'⟩, ?_⟩
  have hT := KhovanovOdd.isDiagramOf_trefoilCode_false.toSphere
  refine ⟨_, Knot.leftTrefoil.mirror.toSphere, fun D o hD a ε hε => ⟨3, 7, ?_⟩⟩
  obtain ⟨ε₀, hε₀⟩ := exists_isAnticommuting
    (fun _ => false : Arrows (Diagram.Example.trefoilCode false))
  obtain ⟨eodd⟩ := KhovanovOdd.nonempty_homologyEquiv_of_isDiagramOfSphere ℚ
    (Knot.Link.IsotopicB.refl _) hT hD hε₀ hε 3 7
  obtain ⟨eev⟩ := heven (Knot.Link.IsotopicB.refl _) hT hD 3 7
  refine ⟨fun e => ?_⟩
  have := KhovanovOdd.nontrivial_homology_trefoil_three_seven
    (fun _ => false : Arrows (Diagram.Example.trefoilCode false)) ε₀
  have := KhovanovOdd.subsingleton_homology_trefoil_three_seven
  exact not_subsingleton
    (homology ℚ (Diagram.Example.trefoilCode false) (Diagram.Example.trefoilCodeOrientation false)
      (fun _ => false) ε₀ 3 7)
    (eodd.trans (e.trans eev.symm)).toEquiv.subsingleton

end OddKhovanov
