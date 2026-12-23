/-
The Alexander polynomial of a knot as a characteristic polynomial on the infinite cyclic
covering: statement.
-/
import Canon.Alexander.Module
import Canon.Knot.Basic
import Canon.Topology.Covering.Deck
import Canon.Topology.Covering.InfiniteCyclicCover.Knot
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# The Alexander polynomial and the infinite cyclic covering of a knot complement

The rational first homology of the infinite cyclic covering of a knot complement is a finite
dimensional vector space, and the characteristic polynomial of a generating covering
transformation acting on it is the Alexander polynomial of the knot, up to a unit of
`ℚ[T;T⁻¹]`.

The knot is a `Knot.Link` with one component in the 3-sphere; `f` is the map of the unit circle
that it defines, sending `exp (i t)` to the point of the knot at `t`, and the complement of the
knot is the complement of the image of `f`. The infinite cyclic covering is `knotInfiniteCyclicCover`: the
fibre product of the real line with a map `φ` from the complement to the circle `ℝ / ℤ` whose
induced homomorphism of the fundamental group to the integers is onto. The covering
transformation `t` is a generator of the group `deckTransformations` of the projection of the
fibre product onto the complement; the up shift `(p, r) ↦ (p, r + 1)` and the down shift are the
two generators.

The Alexander polynomial is only defined up to units and up to the choice of a generator of the
first homology of the complement, so the statement asserts that the knot has an Alexander
polynomial and that every one of them agrees with the characteristic polynomial.
-/

open scoped Manifold ContDiff LaurentPolynomial

namespace Alexander

/-- Let `K` be a knot in the 3-sphere, that is a link with one component, let `f` be the map of
the unit circle that sends `exp (i t)` to the point of `K` at `t`, so that its image is `K`,
and let `φ` be a continuous map from the complement of `K` to the circle `ℝ / ℤ` whose induced
homomorphism from the fundamental group at `x₀` to the integers is onto. Let `X̃` be the infinite
cyclic cover of the complement induced by `φ`, and let `t` be a homeomorphism of `X̃` that
generates the group of deck transformations of the projection of `X̃` onto the complement. Then
the singular homology `H₁(X̃; ℚ)` is a finite dimensional rational vector space, the knot has an
Alexander polynomial, and the image in `ℚ[T;T⁻¹]` of every Alexander polynomial `Δ` of `K`
differs by a unit of `ℚ[T;T⁻¹]` from the characteristic polynomial of the linear map induced by
`t` on `H₁(X̃; ℚ)`.

Catalogue: qt-thm-alexander-polynomial-via-the-infinite-cyclic-cover

First proved or stated (we believe): Alexander (1928), Topological invariants of knots and links [polynomial introduced]; Milnor (1968), Infinite cyclic coverings [characteristic polynomial formulation].
See more: ohtsuki-problems-invariants p.11

Convention: the knot is a parametrized smooth knot in the unit sphere of `ℝ⁴`, `f` that knot on the unit circle; the covering is the fibred product of the line with any map of the complement to `ℝ / ℤ` onto on fundamental groups; `t` is either generator of its deck group; Alexander polynomials are up to units. -/
theorem associated_charpoly_deckTransformation
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hf : ∀ s : ℝ, f (Circle.exp s) = K 0 s)
    (x₀ : ↥(Set.range f)ᶜ)
    (φ : {φ : C(↥(Set.range f)ᶜ, AddCircle (1 : ℝ)) //
      Function.Surjective (Circle.inducedClassOfMap
        ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) :
          C(AddCircle (1 : ℝ), Circle)).comp φ) x₀)})
    (t : (knotInfiniteCyclicCover f x₀ φ).left ≃ₜ (knotInfiniteCyclicCover f x₀ φ).left)
    (ht : Subgroup.zpowers t = deckTransformations ⇑(knotInfiniteCyclicCover f x₀ φ).hom) :
    ∃ _ : Module.Finite ℚ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) 1).obj
          (ModuleCat.of ℚ ℚ)).obj (knotInfiniteCyclicCover f x₀ φ).left),
      (∃ Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial ↥(Set.range f)ᶜ Δ) ∧
        ∀ Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial ↥(Set.range f)ᶜ Δ →
          Associated (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ)
            (Polynomial.toLaurent (LinearMap.charpoly
              (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) 1).obj
                (ModuleCat.of ℚ ℚ)).map (TopCat.isoOfHomeo t).hom).hom)) :=
  sorry

end Alexander
