/-
Statement: well-definedness, sign and equivariance of Turaev's torsion of an Euler structure.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.EulerStructure.Torsion

/-!
# Properties of the torsion of an Euler structure

The torsion `τ^φ(X, e, ω)` of a combinatorial Euler structure `e` and a homology orientation `ω`
of a finite connected CW complex `X` with `χ(X) = 0` is well defined, changes sign with `ω`,
is multiplied by `φ(h)` when `e` is moved by `h ∈ H₁(X)`, and is invariant under cellular
subdivision (Turaev, (4.2.a)).
-/

universe u v

/-- Let `X` be a finite connected CW complex with `χ(X) = 0`, `F` a field and
`φ : ℤ[H₁(X)] → F` a ring homomorphism, `e` a combinatorial Euler structure and `ω` a homology
orientation of `X`. Then

1. exactly one element `t` of `F` is a value of the torsion `τ^φ(X, e, ω)`, whatever maximal
   abelian covering, fundamental family of cells representing `e`, order and orientation of its
   cells, and basis of `H_*(X; ℝ)` determining `ω` are used;
2. `τ^φ(X, e, -ω) = -τ^φ(X, e, ω)`;
3. `τ^φ(X, h e, ω) = φ(h) τ^φ(X, e, ω)` for every `h` in `H₁(X)`;
4. for every cellular subdivision of `X`, the Euler structure `e` has an image `e'` among the
   Euler structures of the subdivision, and the torsion of `e'` and `ω` computed in the
   subdivision equals `τ^φ(X, e, ω)`. The homology orientation and `φ` are those of the
   underlying space, which the subdivision does not change.

Catalogue: qt-prop-equivariance-of-turaev-torsion
First proved or stated (we believe): Turaev (1986), Reidemeister torsion in knot theory; Turaev (1989), Euler structures, nonsingular vector fields, and torsions of Reidemeister type. -/
theorem Topology.CWComplex.isEulerTorsion_existsUnique_and_neg_and_vadd_and_subdivision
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
  sorry
