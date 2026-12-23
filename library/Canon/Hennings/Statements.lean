/-
The Hennings invariant of closed oriented 3-manifolds: statement.
-/
import Canon.Hennings.Invariant
import Canon.Hopf.Ribbon
import Canon.Hopf.Integral
import Canon.Manifold.OrientedHomeomorphic

/-!
# The Hennings invariant of closed oriented 3-manifolds

The theorem of Hennings, with a right integral as in the work of Kauffman and Radford: for a
finite-dimensional ribbon Hopf algebra `H` over a field and a non-zero right integral `λ` on `H`
with `λ(v) λ(v⁻¹) ≠ 0`, the scalar `Z_λ(L) = λ(v)^(-b₊) λ(v⁻¹)^(-b₋) T_λ(L)` computed by the
Hennings algorithm from a diagram of a framed link `L` in the 3-sphere, where `b₊` and `b₋` are
the numbers of positive and of negative eigenvalues of the linking matrix of `L`, is an invariant
of the closed oriented 3-manifold obtained by surgery on `L`.
-/

open scoped Manifold ContDiff TensorProduct

namespace Hennings

/-- The Hennings invariant of closed oriented 3-manifolds.  Let `H` be a finite-dimensional ribbon
Hopf algebra over a field `k`, with universal R-matrix `R = ∑ j, s j ⊗ t j` and ribbon element
`v`, and let `λ` be a non-zero right integral on `H` with `λ(v) λ(v⁻¹) ≠ 0`.  Let `M` be a closed
connected oriented 3-manifold.  Then:

* the balancing element `u v⁻¹` of `H` is invertible; let `G` be this unit;
* every framed link `L` in the 3-sphere with surgery on it giving `M` has a diagram and base
  points to which the algorithm applies, so `L` has a value;
* the Hennings invariant of `M` has exactly one value: there are a framed link `L` in the
  3-sphere with surgery on `L` giving `M`, a plane diagram of `L` whose blackboard framing is the
  framing of `L`, and base points on its components, to which the Hennings algorithm assigns a
  scalar `Z_λ(L) = λ(v)^(-b₊) λ(v⁻¹)^(-b₋) T_λ(L)`, and every other choice of the surgery link,
  of its diagram with its directions and of the base points gives the same scalar;
* this scalar depends only on `M` up to orientation-preserving homeomorphism: if `M'` is a
  closed connected oriented 3-manifold related to `M` by such a homeomorphism, every scalar
  obtained for `M'` is equal to every scalar obtained for `M`.

Catalogue: qt-thm-newst-059
First proved or stated (we believe): Hennings (1996), Invariants of links and 3-manifolds obtained from Hopf algebras. -/
theorem existsUnique_isValue_and_eq_of_homeomorphPreserves
    (k : Type*) [Field k] (H : Type*) [Ring H] [HopfAlgebra k H] [Module.Finite k H]
    (R : H ⊗[k] H) (v : H) (hv : Hopf.IsRibbonElement k R v)
    {ι : Type*} [Fintype ι] (s t : ι → H) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (lam : H →ₗ[k] k) (hlam : Hopf.IsRightIntegralOn k lam) (hlam0 : lam ≠ 0)
    (hne : lam v * lam (Ring.inverse v) ≠ 0)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M) :
    ∃ G : Hˣ, (G : H) = Hopf.balancingElement k R v ∧
      (∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        Kirby.IsSurgery L M o → ∃ z, IsLinkValue lam G s t v L z) ∧
      (∃! z, IsValue lam G s t v M o z) ∧
      ∀ (M' : Type) [TopologicalSpace M'] [T2Space M'] [SecondCountableTopology M']
        [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M']
        [BoundarylessManifold (𝓡∂ 3) M'] [ConnectedSpace M']
        (o' : Manifold.Orientation (𝓡∂ 3) M') (h : M ≃ₜ M'), o.HomeomorphPreserves o' h →
        ∀ z z', IsValue lam G s t v M o z → IsValue lam G s t v M' o' z' → z = z' :=
  sorry

end Hennings
