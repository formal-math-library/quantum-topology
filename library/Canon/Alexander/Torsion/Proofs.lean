/-
The Reidemeister torsion of a knot exterior and the Alexander polynomial: proof.
-/
import Canon.Alexander.Torsion.Statements
import Canon.Lemmas.Alexander.ExteriorTorsion
import Canon.Lemmas.Alexander.KnotComplement

/-!
# The torsion of a knot exterior: proof

The statement of `Canon.Alexander.Torsion.Statements` holds for every regular covering of the
knot exterior with path connected total space and every homomorphism from its group onto the
infinite cyclic group (`Alexander.isReidemeisterTorsion_exterior_of_surjective`); a ring
homomorphism from the group ring to the rational functions that maps the group onto the powers
of `t` comes from such a homomorphism (`Alexander.exists_monoidHom_eq_comp_groupRingHom`).
-/

open scoped Manifold LaurentPolynomial

namespace Alexander

/-- For a smooth knot `K` in the 3-sphere, the exterior `X` of `K` with a finite CW structure,
its universal covering `p : E → X` with group `G`, and a ring homomorphism `φ : ℤ[G] → ℚ(t)`
that maps `G` onto the powers of `t`: the complex `ℚ(t) ⊗_φ C_*(E)` is acyclic, the Reidemeister
torsion of `X` with respect to `φ` exists, `K` has an Alexander polynomial, and every value of
the torsion is non-zero and equal to `ε t ^ k Δ(t) / (t - 1)` for a sign `ε` and an integer `k`,
where `Δ` is any Alexander polynomial of `K`; proved.

Route: the published proof (Friedl and Vidussi, Propositions 3.1 and 3.2, after Turaev,
Introduction to combinatorial torsions, Theorem 4.7, and Milnor) writes the torsion as the
alternating product of the orders of the homology modules of `ℤ[t, t⁻¹] ⊗ C_*(X̃)`: `t - 1` in
degree `0`, the Alexander polynomial in degree `1`, and `1` in higher degrees. Here `φ` factors
through `ℤ[t, t⁻¹]` (`Alexander.exists_monoidHom_eq_comp_groupRingHom`), and every value of the
torsion is the torsion of `ℚ(t) ⊗ D`, where `D = ℤ[t, t⁻¹] ⊗ C_*(X̃)` carries bases of lifted
cells (`Topology.CWComplex.IsReidemeisterTorsion.exists_basis_of_comp`). The homology of `D` is
the singular homology of an infinite cyclic covering of `X`, with `t` acting by a generator of
the group of covering transformations
(`Topology.CWComplex.exists_cyclicCovering_homology_addEquiv`). In degree `0` it is
`ℤ[t, t⁻¹] / (t - 1)` (`Alexander.nonempty_linearEquiv_quotient_of_homology_zero`; Proposition
3.2 (1)). In degree `1` it is the Alexander module
(`Alexander.nonempty_linearEquiv_module_of_homology_one`, by the Hurewicz theorem for the
covering, `Alexander.exists_addEquiv_homology_vadd`), which has a square presentation matrix
`P` whose determinant is an order of the module and hence an Alexander polynomial of `K`
(`Alexander.Module.exists_square_presentation_of_knot`, from a presentation of the knot group
with one relator less than generators, `Knot.Link.exists_deficiency_one_presentation`, and the
Fox calculus; `Alexander.isAlexanderPolynomial_complement_of_isOrder_of_mulEquiv`). In degrees
at least `2` it vanishes (`Knot.Tube.subsingleton_singularHomology_cyclicCovering_exterior`;
Proposition 3.2 (5)). Turaev's theorem, in the case at hand, is
`Torsion.exists_unit_acyclicTorsion_extendScalars_eq_det_div`: a based complex of free modules
over a domain with these homology modules becomes acyclic over the field, with torsion
`det P / (t - 1)` up to a unit of the domain. The units of `ℤ[t, t⁻¹]` are the `± t ^ k`
(`LaurentPolynomial.int_isUnit_iff`), and any two Alexander polynomials of a knot are
associated (`Alexander.IsAlexanderPolynomial.associated_or`,
`Alexander.IsAlexanderPolynomial.associated_invert_of_knot`); that the knot has an Alexander
polynomial at all is `Alexander.exists_isAlexanderPolynomial_knot_complement`.
Departures: Turaev's theorem is not proved for arbitrary torsion homology modules; the complex
`D` is compared with the model complex `Λⁿ → Λⁿ⁺¹ → Λ` of `P` and `t - 1`
(`Torsion.acyclicTorsion_modelMatrix`) by a quasi-isomorphism, and quasi-isomorphic based
complexes of free modules have the same torsion up to a unit
(`Torsion.exists_unit_acyclicTorsion_eq_of_quasiIso`, through the mapping cone and
`Torsion.exists_unit_acyclicTorsion_of_contraction`). The vanishing of the homology of the
infinite cyclic covering in degrees at least `2` is not read off a two-dimensional spine of
the exterior: the knot is put in the form of a closed braid on `2 ^ a` strands (Alexander's
theorem, `Alexander.exists_isClosure_of_knot`, and Markov stabilisation,
`Braid.IsClosedBraid.exists_isotopic_stabilised`), its complement in the sphere is cut into
contractible pieces along the pages around the braid axis
(`Braid.IsClosedBraid.isBookDecomposition`), and the Mayer–Vietoris sequences in the covering
(`CyclicCovering.subsingleton_singularHomology_of_isBookDecomposition`) show that its homology
vanishes in degrees at least `3` and that in degree `2` no nonzero subgroup is mapped onto
itself by `t - 1` (`AddMonoidHom.IsReduced`; the loop around the axis is sent to `± 2 ^ a` by
the homomorphisms onto the integers, `Braid.IsClosedBraid.exists_path_axis_monodromy`), whereas
`t - 1` is onto in degree `2` (`CyclicCovering.exists_vadd_sub_eq_of_subsingleton`) because the
second homology of a knot complement vanishes
(`SingularHomology.subsingleton_singularHomology_compl_range_circle`); the exterior is a
deformation retract of the complement (`Knot.Tube.exteriorHomotopyEquiv`). The statement is
proved for both ring homomorphisms that map the group onto the powers of `t`, not only for
the one that sends a meridian to `t`. -/
theorem isReidemeisterTorsion_exterior_eq_alexander_div_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (N : Knot.Tube K)
    [Topology.CWComplex (Set.univ : Set ↥N.exterior)]
    [Topology.CWComplex.Finite (Set.univ : Set ↥N.exterior)]
    {E : Type} [TopologicalSpace E] {G : Type} [Group G] [MulAction G E]
    {p : E → ↥N.exterior} (e₀ : E) (x₀ : ↥N.exterior) (hu : IsUniversalCovering p e₀ x₀)
    (hp : IsQuotientCoveringMap p G)
    (φ : MonoidAlgebra ℤ G →+* RatFunc ℚ)
    (hφ : Set.range (fun g : G => φ (MonoidAlgebra.of ℤ G g)) =
      Set.range fun k : ℤ => (RatFunc.X : RatFunc ℚ) ^ k) :
    (Topology.CWComplex.twistedCellularChainComplex hp φ).Acyclic ∧
      (∃ τ, Topology.CWComplex.IsReidemeisterTorsion hp φ τ) ∧
      (∃ Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial ↥K.complement Δ) ∧
      ∀ τ, Topology.CWComplex.IsReidemeisterTorsion hp φ τ →
        τ ≠ 0 ∧ ∀ Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial ↥K.complement Δ →
          ∃ (ε : ℤˣ) (k : ℤ),
            τ = ((ε : ℤ) : RatFunc ℚ) * RatFunc.X ^ k *
              LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
                (Units.mk0 RatFunc.X RatFunc.X_ne_zero) Δ / (RatFunc.X - 1) := by
  obtain ⟨ψ, hψ, rfl⟩ := exists_monoidHom_eq_comp_groupRingHom φ hφ
  have hsc : SimplyConnectedSpace E := hu.2.1
  obtain ⟨hac, hex, hall⟩ := isReidemeisterTorsion_exterior_of_surjective K N hp ψ hψ
  exact ⟨hac, hex, exists_isAlexanderPolynomial_knot_complement K, hall⟩

end Alexander
