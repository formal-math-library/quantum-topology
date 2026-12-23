/-
Proof: well-definedness, sign and equivariance of Turaev's torsion of an Euler structure, and
its invariance under cellular subdivision.
-/
import Canon.EulerStructure.Torsion.Statements
import Canon.Lemmas.EulerStructure.TorsionSubdivision

/-!
# Properties of the torsion of an Euler structure: proof

The four assertions of `Canon.EulerStructure.Torsion.Statements` are the lemmas
`Topology.CWComplex.IsEulerTorsion.existsUnique`, `Topology.CWComplex.IsEulerTorsion.neg`,
`Topology.CWComplex.IsEulerTorsion.vadd`,
`Topology.CWComplex.EulerStructure.exists_isSubdivisionImage` and
`Topology.CWComplex.IsEulerTorsion.iff_of_isSubdivisionImage`.
-/

universe u v

set_option linter.unusedVariables false in
/-- The torsion `τ^φ(X, e, ω)` of an Euler structure and a homology orientation of a finite
connected CW complex has exactly one value, changes sign with `ω`, is multiplied by `φ(h)` when
`e` is moved by `h ∈ H₁(X)`, and is the torsion of the image of `e` in every cellular
subdivision; proved.

Route: the source recalls these properties without proof from Turaev's paper on Euler
structures, nonsingular vector fields and torsions of Reidemeister type. (1) Well-definedness is
`Topology.CWComplex.IsEulerTorsion.existsUnique`: a finite connected CW complex has a maximal
abelian covering (`Topology.CWComplex.exists_isMaximalAbelianCovering`); the value does not
depend on it, two such coverings being isomorphic over `X` compatibly with the translations by
`H₁(X)` (`Topology.CWComplex.IsEulerTorsion.OfCovering.of_isMaximalAbelianCovering`), nor on the
fundamental family, two families of one Euler structure differing by translations with trivial
alternating sum (`Topology.CWComplex.IsEulerTorsion.IsFamilyOf.isTorsion_of_isFamilyOf`); and a
change of the order and the orientations of the cells, or of the basis of the homology, changes
the two factors of the torsion by the same sign
(`Topology.CWComplex.IsEulerTorsion.OfCovering.unique`).
(2) The sign is `Topology.CWComplex.IsEulerTorsion.neg`: negating one vector of the basis of
`H₀(X; ℝ)` gives a basis of the opposite homology orientation and negates the sign-refined
torsion of the real complex. (3) Equivariance is `Topology.CWComplex.IsEulerTorsion.vadd`: the
Euler structure `h e` arises from the family in which the lift of one vertex is translated by
`h`, which multiplies the torsion of the twisted complex by `φ(h)`. (4) The image of `e` in a
subdivision exists by `Topology.CWComplex.EulerStructure.exists_isSubdivisionImage`, and its
torsion is that of `e` by `Topology.CWComplex.IsEulerTorsion.iff_of_isSubdivisionImage`.
Departures: the invariance under subdivision is proved by induction along elementary
subdivisions, which subdivide cells of one dimension only
(`Topology.CWComplex.induction_elementary`). Along one of them the new cells are lifted into the
cells of the fundamental family that contain them
(`Topology.CWComplex.FundamentalFamily.exists_lift_subset`), the Euler structure of the refined
family is the image of the Euler structure
(`Topology.CWComplex.IsEulerTorsion.IsFamilyOf.of_refines`), and the product of the torsion of
the twisted complex with the sign of the real one does not change
(`Topology.CWComplex.FundamentalFamily.IsTorsion.exists_of_elementary`). In this elementary step
the cellular complexes of a CW structure and of an elementary subdivision are compared through
the chain maps induced by the identity of the covering and of the base
(`Topology.CWComplex.twistedFilteredMap`, `Topology.RelCWComplex.filteredChainComplexMap`). The
integral chain map is a quasi-isomorphism
(`Topology.RelCWComplex.bijective_homologyMap_filteredChainComplexMap_id_id`), so the integral
complex of the subdivision is an expansion of the first by a split acyclic complex
(`Torsion.exists_integral_expansion`); since each new cell lies in one cell of a fundamental
family, the coefficients involved are the same integers in the twisted complex
(`Topology.CWComplex.FundamentalFamily.repr_d_twistedCellClass`,
`Topology.CWComplex.FundamentalFamily.repr_twistedFilteredMap_twistedCellClass`), and the
torsion of the twisted complex and the sign of the sign-refined torsion of the real complex
change by the same sign, the determinant of an integral change of basis
(`Torsion.coe_sign_signRefinedTorsion_mul_acyclicTorsion_eq_of_integral`). The hypothesis
`χ(X) = 0` of the statement is not used: the complex carries the Euler structure `e`. -/
theorem Topology.CWComplex.isEulerTorsion_existsUnique_and_neg_and_vadd_and_subdivision_proved
    {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [cw : Topology.CWComplex (Set.univ : Set X)]
    [fin : Topology.CWComplex.Finite (Set.univ : Set X)]
    (hχ : AlgebraicTopology.eulerCharacteristic X = 0) {F : Type v} [Field F]
    (φ : MonoidAlgebra ℤ (Multiplicative
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F)
    (e : Topology.CWComplex.EulerStructure X) (ω : AlgebraicTopology.HomologyOrientation X) :
    (∃! t : F, Topology.CWComplex.IsEulerTorsion φ e ω t) ∧
    (∀ t : F, Topology.CWComplex.IsEulerTorsion φ e ω t →
      Topology.CWComplex.IsEulerTorsion φ e (-ω) (-t)) ∧
    (∀ (h : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) (t : F),
      Topology.CWComplex.IsEulerTorsion φ e ω t →
      Topology.CWComplex.IsEulerTorsion φ (h +ᵥ e) ω
        (φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd h)) * t)) ∧
    (∀ (cw' : Topology.CWComplex (Set.univ : Set X))
      (fin' : @Topology.RelCWComplex.Finite X _ Set.univ ∅
        (@Topology.CWComplex.instRelCWComplex X _ Set.univ cw')),
      Topology.CWComplex.IsSubdivision cw' cw →
      (∃ e' : Topology.CWComplex.EulerStructure X (cw := cw') (fin := fin'),
        Topology.CWComplex.EulerStructure.IsSubdivisionImage e e') ∧
      ∀ e' : Topology.CWComplex.EulerStructure X (cw := cw') (fin := fin'),
        Topology.CWComplex.EulerStructure.IsSubdivisionImage e e' →
        ∀ t : F, Topology.CWComplex.IsEulerTorsion (cw := cw') (fin := fin') φ e' ω t ↔
          Topology.CWComplex.IsEulerTorsion (cw := cw) (fin := fin) φ e ω t) :=
  ⟨Topology.CWComplex.IsEulerTorsion.existsUnique φ e ω,
    fun _ h => h.neg, fun g _ h => h.vadd g,
    fun _ _ hsub =>
      ⟨Topology.CWComplex.EulerStructure.exists_isSubdivisionImage (cw := cw) (fin := fin) hsub e,
        fun _ he t => Topology.CWComplex.IsEulerTorsion.iff_of_isSubdivisionImage he t⟩⟩
