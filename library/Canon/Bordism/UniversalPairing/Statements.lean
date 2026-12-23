/-
Statements on the universal pairing of three-dimensional manifolds.
-/
import Canon.Bordism.UniversalPairing

/-!
# The universal pairing in dimension three

The universal pairing along a closed oriented surface is well defined and Hermitian, and it is
positive: first for closed manifolds, then along every surface.
-/

noncomputable section

namespace BordismB

/-- The universal pairing along a closed oriented surface `S` is a well-defined Hermitian form.
Boundaries have collars, and every pair of collars gives a union of `A` and the reverse of `B`
along `S`; its class is independent of the collars and depends on the classes of `A` and `B`
alone; exactly one sesquilinear form has these classes as values; and exchanging the two
arguments applies the conjugation that reverses every manifold.

Catalogue: qt-thm-w-the-universal-pairing-along-a-surface-is-a-well
First proved or stated (we believe): Freedman, Kitaev, Nayak, Slingerland, Walker, Wang (2005), Universal manifold pairings and positivity [introduced the pairing; its Hermitian symmetry is immediate and not stated there]. -/
theorem universalPairing_wellDefined (S : ClosedOrientedManifold 2) :
    ((∀ A : SigmaManifold S, ∃ a, A.IsCollar a) ∧
      (∀ (A B : SigmaManifold S) (a : EuclideanHalfSpace 1 × S.carrier → A.carrier)
        (b : EuclideanHalfSpace 1 × S.carrier → B.carrier), A.IsCollar a → B.IsCollar b →
          ∃ (X : ClosedOrientedManifold 3) (i : A.carrier → X.carrier)
            (j : B.carrier → X.carrier), A.IsUnionAlong B a b X i j) ∧
      ∀ (A A' B B' : SigmaManifold S) (X X' : ClosedOrientedManifold 3),
        SigmaManifold.Class.mk A = SigmaManifold.Class.mk A' →
          SigmaManifold.Class.mk B = SigmaManifold.Class.mk B' →
            A.IsUnion B X → A'.IsUnion B' X' → DiffeoClass.mk X = DiffeoClass.mk X') ∧
    (∃! f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
        (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass 3 →₀ ℂ),
      IsUniversalPairing S f) ∧
    ∀ f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
        (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass 3 →₀ ℂ),
      IsUniversalPairing S f → ∀ x y, f y x = DiffeoClass.reverseConj 3 (f x y) :=
  sorry

/-- The universal pairing of closed oriented three-manifolds, by disjoint union with the reverse,
is positive: the pairing of a non-zero combination of manifolds with itself is non-zero.

Catalogue: qt-thm-w-positivity-of-the-universal-pairing-for-closed-3
First proved or stated (we believe): Freedman, Kitaev, Nayak, Slingerland, Walker, Wang (2005), Universal manifold pairings and positivity. -/
theorem closedUniversalPairing_positive (x : DiffeoClass 3 →₀ ℂ) (hx : x ≠ 0) :
    closedUniversalPairing 3 x x ≠ 0 :=
  sorry

/-- Theorem of Calegari, Freedman and Walker: along every closed oriented surface `S` the
universal pairing is positive.  The statement includes that any two manifolds with boundary `S`
have a union, whose class depends on their classes alone, and that the pairing exists.

Catalogue: qt-thm-w-positivity-of-the-universal-3-manifold-pairing-c
First proved or stated (we believe): Calegari, Freedman, Walker (2008), Positivity of the universal pairing in 3 dimensions [general case]; Freedman, Kitaev, Nayak, Slingerland, Walker, Wang (2005), Universal manifold pairings and positivity [posed as Conjecture 2.2; proved when the boundary is a union of 2-spheres, Theorem 3.1]. -/
theorem universalPairing_positive (S : ClosedOrientedManifold 2) :
    (∀ A B : SigmaManifold S, ∃ X : ClosedOrientedManifold 3, A.IsUnion B X) ∧
    (∀ (A A' B B' : SigmaManifold S) (X X' : ClosedOrientedManifold 3),
      SigmaManifold.Class.mk A = SigmaManifold.Class.mk A' →
        SigmaManifold.Class.mk B = SigmaManifold.Class.mk B' →
          A.IsUnion B X → A'.IsUnion B' X' → DiffeoClass.mk X = DiffeoClass.mk X') ∧
    (∃ f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
        (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass 3 →₀ ℂ),
      IsUniversalPairing S f) ∧
    ∀ f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
        (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass 3 →₀ ℂ),
      IsUniversalPairing S f → ∀ x : SigmaManifold.Class S →₀ ℂ, x ≠ 0 → f x x ≠ 0 :=
  sorry

end BordismB
