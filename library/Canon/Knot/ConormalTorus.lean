/-
Unit conormal tori of knots in the three-sphere and Legendrian isotopy in the unit cotangent
bundle.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Conormal tori

The three-sphere carries its round metric, which identifies cotangent with tangent vectors.  So
the unit cotangent bundle `U*S³` is the set of the pairs `(q, p)` of orthonormal vectors of `ℝ⁴`,
with the contact structure that is the kernel of the restriction of `p dq`.

## Main definitions

* `Knot.unitConormalTorus K`: the unit covectors at the points of `K` that vanish on its tangent
  lines.
* `Knot.IsLegendrianEmbedding φ`: `φ` is a Legendrian embedding of the two-torus in `U*S³`.
* `Knot.LegendrianIsotopic Λ Λ'`: a smooth family of Legendrian embeddings of the two-torus joins
  `Λ` to `Λ'`.
-/

open scoped Manifold ContDiff RealInnerProductSpace

open Metric

namespace Knot

/-- The unit conormal torus `Λ_K` of a knot `K` of the three-sphere with its round metric, in the
unit cotangent bundle seen as the set of the pairs `(q, p)` of orthonormal vectors of `ℝ⁴`: the
pairs with `q` on `K` and `p` a unit vector of the tangent space at `q` that is orthogonal to the
tangent line of `K` at `q`.

See more: shende-conormal-torus-complete p.2
Convention: the metric identifies covectors with tangent vectors, a covector being paired by the inner product of `ℝ⁴`; the sphere with its round metric stands where the source has Euclidean space; the knot is given by a parametrization, and the set does not depend on it. -/
def unitConormalTorus (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
  {x | ∃ t : ℝ, x.1 = K 0 t ∧ ‖x.2‖ = 1 ∧ ⟪x.1, x.2⟫ = 0 ∧
    ⟪x.2, deriv (fun s => (K 0 s : EuclideanSpace ℝ (Fin 4))) t⟫ = 0}

/-- The map `φ` of the two-torus into `ℝ⁴ × ℝ⁴` is a *Legendrian embedding* in the unit cotangent
bundle `U*S³`: it is smooth, its values are pairs of orthonormal vectors, it is injective with
injective differential everywhere, and the form `p dq` vanishes on the image of every
differential.

See more: shende-conormal-torus-complete p.2
Convention: `U*S³` is the set of orthonormal pairs `(q, p)` of `ℝ⁴` through the round metric, with the contact structure `ker p dq`; an injective immersion of the compact torus is an embedding. -/
def IsLegendrianEmbedding
    (φ : Circle × Circle → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : Prop :=
  ContMDiff ((𝓡 1).prod (𝓡 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ∞ φ ∧
    (∀ x, ‖(φ x).1‖ = 1 ∧ ‖(φ x).2‖ = 1 ∧ ⟪(φ x).1, (φ x).2⟫ = 0) ∧
    Function.Injective φ ∧
    (∀ x, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) φ x)) ∧
    ∀ x v, ⟪(φ x).2,
      (show EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) from
        mfderiv ((𝓡 1).prod (𝓡 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) φ x v).1⟫ = 0

/-- Two subsets `Λ`, `Λ'` of the unit cotangent bundle of the three-sphere, Legendrian tori, are
*Legendrian isotopic*: a smooth one-parameter family of Legendrian embeddings of the two-torus
has the image `Λ` at time `0` and the image `Λ'` at time `1`.

See more: shende-conormal-torus-complete p.2
Convention: an isotopy is of the submanifolds, with no condition on how the end embeddings parametrize them; the parameter runs over the real line, and only the times from `0` to `1` matter. -/
def LegendrianIsotopic (Λ Λ' : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))) :
    Prop :=
  ∃ Φ : ℝ → Circle × Circle → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ∞
      (fun p : ℝ × (Circle × Circle) => Φ p.1 p.2) ∧
    (∀ t, IsLegendrianEmbedding (Φ t)) ∧ Set.range (Φ 0) = Λ ∧ Set.range (Φ 1) = Λ'

end Knot
