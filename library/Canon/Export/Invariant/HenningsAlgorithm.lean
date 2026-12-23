/-
The scalar that the Hennings algorithm gives to a framed link, before normalisation.
-/
import Canon.Hennings.Invariant

/-!
# Values of the Hennings algorithm

`Hennings.IsLinkValue` is the normalised scalar `λ(v)^(-b₊) λ(v⁻¹)^(-b₋) T` of a framed link, and
so needs `λ(v) λ(v⁻¹) ≠ 0`. The number `T` itself, which the algorithm gives for any right
integral `λ` and in any dimension of the Hopf algebra, is the relation defined here.

## Main definition

* `Export.IsHenningsAlgorithmValue lam G s t v L T`: `T` is a value of the algorithm on the
  framed link `L`.
-/

open scoped Manifold ContDiff TensorProduct
open Metric

namespace Export

variable {k : Type*} [Field k] {H : Type*} [Ring H] [HopfAlgebra k H] {ι : Type*} [Fintype ι]

/-- The scalar `T` is a value of the Hennings algorithm on the framed link `L` in the 3-sphere,
for a ribbon Hopf algebra `H` with universal R-matrix `∑ j, s j ⊗ t j`, ribbon element `v`,
balancing element `G = u v⁻¹` and a right integral `lam` on `H`.

There are a link `K` in space whose image in the sphere is isotopic to `L`, component by component
and with the same directions, a plane diagram `D` of `K` whose blackboard framing is the framing
of `L`, and base points on the components, such that `T` is the bead sum `Hennings.bracket` of
the rotational Gauss code read from these: the legs of `R^(±1)` are put on the crossings, slid to
the base point of their component and multiplied there with the power of `G` given by the Whitney
degree; `lam` is applied to each product, and the products over the components are summed over
the terms of the R-matrices.

See more: Kauffman, Right integrals and invariants of three-manifolds, arXiv:math/9911252, §4.1 and §5
(after Hennings, 1996); L. H. Kauffman and D. E. Radford, Invariants of 3-manifolds derived from
finite dimensional Hopf algebras (1995)
Convention: Kauffman–Radford's crossings and component trace `λ(G x)`, as in `Hennings.IsLinkValue`, so a curl of framing `±1` gives `λ(v^(±1))`; any dimension of `H`; `λ` any right integral, zero allowed; not normalised; a relation over all diagrams, directions of `L` and base points. -/
def IsHenningsAlgorithmValue (lam : H →ₗ[k] k) (G : Hˣ) (s t : ι → H) (v : H) {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (T : k) : Prop :=
  Hopf.IsRibbonElement k (∑ j, s j ⊗ₜ[k] t j) v ∧
    (G : H) = Hopf.balancingElement k (∑ j, s j ⊗ₜ[k] t j) v ∧
    Hopf.IsRightIntegralOn k lam ∧
    ∃ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D : Diagram.PlaneDiagram n) (b : Fin n → ℝ) (m : ℕ) (pos : Fin m → Bool) (W : Fin n → ℤ)
      (code : Fin n → List (Fin m × Bool × ℤ)),
      L.toLink.IsotopicB K.toSphere ∧ D.IsProjectionOf K ∧ (∀ i, D.selfWrithe i = L.framing i) ∧
        Hennings.IsRotationalGaussCode D b pos W code ∧
        T = Hennings.bracket lam G s t pos W code

end Export
