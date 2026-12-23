/-
The Reidemeister torsion of a knot exterior and the Alexander polynomial: statement.
-/
import Canon.AlgebraicTopology.ReidemeisterTorsion
import Canon.Alexander.Module
import Canon.Knot.Complement
import Canon.Knot.Tube
import Canon.Topology.UniversalCover
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The torsion of a knot exterior (Milnor, Turaev)

The exterior `X` of a knot `K` in the 3-sphere, with any finite CW structure, has a universal
covering whose cellular chain complex is a complex of modules over the group ring of the knot
group.  The abelianisation of the knot group, written as a surjection onto the powers of `t`,
gives a ring homomorphism `φ` from this group ring to the field `ℚ(t)` of rational functions.
The complex `ℚ(t) ⊗_φ C_*(X̃)` is acyclic, and its torsion is, up to a factor `± t ^ k`, the
quotient `Δ_K(t) / (t - 1)` of the Alexander polynomial of `K` by `t - 1`.
-/

open scoped Manifold LaurentPolynomial

namespace Alexander

/-- Let `K` be a smooth knot in the 3-sphere and `X` its exterior, the complement of an open
tubular neighbourhood, with a finite CW structure and a base point `x₀`.  Let `p : E → X`, with
a base point `e₀` over `x₀`, be the universal covering of `X`, and let a group `G` act on `E` as
the group of covering transformations, so that `p` is the quotient covering map of this action;
`G` is then a copy of the fundamental group of `X`.  Let `φ : ℤ[G] → ℚ(t)` be a ring
homomorphism that maps `G` onto the powers of `t`.  Then the complex `ℚ(t) ⊗_φ C_*(E)` is
acyclic; the Reidemeister torsion of `X` with respect to `φ` exists; the knot `K` has an
Alexander polynomial; and every value `τ` of the torsion, for any lifts, orientations and order
of the cells, is non-zero and equal to `ε t ^ k Δ(t) / (t - 1)` for a sign `ε` and an integer
`k`, where `Δ` is the Alexander polynomial of `K` (any one of them: they differ by factors
`± t ^ m`).

Catalogue: qt-thm-newst-003

Convention: `φ` is any ring homomorphism mapping `G` onto the powers of `t` (there are two, exchanged by `t ↦ t⁻¹`; one sends a meridian to `t`); `Δ` is any Alexander polynomial of the knot; a based complex `F → F` in degrees `1`, `0` with differential `a` has torsion `a⁻¹`, as in Turaev.
First proved or stated (we believe): Milnor (1962), A duality theorem for Reidemeister torsion. -/
theorem isReidemeisterTorsion_exterior_eq_alexander_div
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
                (Units.mk0 RatFunc.X RatFunc.X_ne_zero) Δ / (RatFunc.X - 1) :=
  sorry

end Alexander
