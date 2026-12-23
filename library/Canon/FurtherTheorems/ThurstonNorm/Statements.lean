/-
The Thurston seminorm and the vertices of its dual ball, for arbitrary boundary: statements.
-/
import Canon.Manifold.Orientation
import Canon.Manifold3.IntegralFirstCohomology
import Canon.Manifold3.RealClass
import Canon.Manifold3.ThurstonSeminorm
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The Thurston seminorm without conditions on the boundary: statements

Let `M` be a compact, connected, oriented 3-manifold, with any boundary and irreducible or not.

* `FurtherTheorems.ThurstonNorm.existsUnique_isThurstonSeminorm`: the Thurston norm on `H¹(M; ℤ)`
  extends to exactly one seminorm on `H¹(M; ℝ)`.
* `FurtherTheorems.ThurstonNorm.exists_vertices_dualUnitBall`: the dual ball is a polytope with
  integral vertices `±αᵢ`, and the norm ball is cut out by the inequalities `|⟨φ, αᵢ⟩| ≤ 1`.
-/

open Manifold3
open scoped Manifold ContDiff

namespace FurtherTheorems.ThurstonNorm

/-- **The Thurston seminorm** (Thurston).  Let `M` be a compact, connected, oriented 3-manifold,
with arbitrary boundary and not necessarily irreducible.  The Thurston norm on `H¹(M; ℤ)`, the
least complexity of a dual surface, extends uniquely to a seminorm on `H¹(M; ℝ)`.

Catalogue: qt-thm-w-part-thurston-norm-fibred-faces-3 -/
theorem existsUnique_isThurstonSeminorm
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (x₀ : M) :
    ∃! p : Seminorm ℝ (RealFirstCohomology M x₀), IsThurstonSeminorm p := sorry

/-- **The vertices of the dual Thurston norm ball** (Thurston).  Let `M` be a compact, connected,
oriented 3-manifold, with arbitrary boundary and not necessarily irreducible, and let `x` be the
Thurston seminorm on `H¹(M; ℝ)`.  There are finitely many integral classes `αᵢ` in `H₁(M; ℝ)`,
zero on the classes `φ` with `x(φ) = 0`, such that the vertices of the dual ball are exactly the
classes `±αᵢ`, and the dual ball is their convex hull.  The norm ball `{φ | x(φ) ≤ 1}`, which need
not be compact, is `{φ | |⟨φ, αᵢ⟩| ≤ 1 for all i}`, and it has finitely many vertices, all of them
rational, that is, in the rational span `H¹(M; ℚ)` of the integral classes.

Catalogue: qt-thm-w-part-thurston-norm-fibred-faces-4
Convention: the vertices of a convex set are its extreme points. -/
theorem exists_vertices_dualUnitBall
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (x₀ : M) :
    ∃ p : Seminorm ℝ (RealFirstCohomology M x₀), IsThurstonSeminorm p ∧
      (∀ q : Seminorm ℝ (RealFirstCohomology M x₀), IsThurstonSeminorm q → q = p) ∧
      ∃ (k : ℕ) (α : Fin k → RealFirstHomology M x₀),
        (∀ i, α i ∈ integralLattice M x₀) ∧
        (∀ i v, p v = 0 → kroneckerPairing v (α i) = 0) ∧
        (dualUnitBall p).extremePoints ℝ = Set.range α ∪ Set.range (-α) ∧
        dualUnitBall p = convexHull ℝ (Set.range α ∪ Set.range (-α)) ∧
        p.closedBall 0 1 = {v | ∀ i, |kroneckerPairing v (α i)| ≤ 1} ∧
        ((p.closedBall 0 1).extremePoints ℝ).Finite ∧
        (p.closedBall 0 1).extremePoints ℝ ⊆
          Submodule.span ℚ (Set.range fun φ : IntegralFirstCohomology M x₀ => realClass φ) := sorry

end FurtherTheorems.ThurstonNorm
