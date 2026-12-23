/-
Primitive curves on handlebodies and doubly primitive knots of the 3-sphere.
-/
import Canon.GroupTheory.PrimitiveElement
import Canon.Knot.Basic
import Canon.Manifold3.HeegaardSplitting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Doubly primitive knots

A curve on a handlebody is primitive if its class is a primitive element of the free fundamental
group of the handlebody.  A knot of the 3-sphere is doubly primitive if it can be isotoped into a
Heegaard surface of genus two so as to be primitive in both handlebodies.

## Main definitions

* `Manifold3.IsPrimitiveCurve H k`: the knot `k` lies in `H` and represents a primitive element
  of the fundamental group of `H`.
* `Knot.IsDoublyPrimitive K`: the knot `K` of the 3-sphere is doubly primitive.
-/

open scoped Manifold ContDiff unitInterval

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The parametrisation `s ↦ k (2πs)` of a knot that lies in `H`, as a loop in `H` based at the
point of parameter `0`. -/
noncomputable def curveLoop (H : Set M) (k : Knot.Link (𝓡 3) M 1) (hk : ∀ t, k 0 t ∈ H) :
    Path (⟨k 0 0, hk 0⟩ : H) ⟨k 0 0, hk 0⟩ where
  toFun s := ⟨k 0 (2 * Real.pi * s), hk _⟩
  continuous_toFun := ((k.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _
  source' := by simp
  target' := Subtype.ext <| by simpa using k.periodic 0 0

/-- The knot `k` is a **primitive curve** of the subset `H`, in the intended use a handlebody with
`k` on its boundary: every point of `k` is in `H`, and the loop run through by `k` represents a
primitive element of the fundamental group of `H` at the point of parameter `0`.

See more: moriah-boundary-primitive-manifolds p.7
Convention: the base point is the point of parameter `0` of the parametrised curve; another base point or the other direction of the curve changes neither freeness nor primitivity. -/
def IsPrimitiveCurve (H : Set M) (k : Knot.Link (𝓡 3) M 1) : Prop :=
  ∃ hk : ∀ t, k 0 t ∈ H, IsFreeGroup.IsPrimitiveElement
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (curveLoop H k hk)))

end Manifold3

namespace Knot

/-- The knot `K` of the 3-sphere is **doubly primitive**: there are a Heegaard splitting of genus
two of the sphere and a knot isotopic to `K`, up to reversal, which lies in both handlebodies,
hence on their common surface, and is a primitive curve of each of them.

See more: greene-lens-space-realization p.1 ; saito-teragaito-knots-yielding-homeomorphic p.3
Convention: smooth category: the splitting and the isotopy are smooth, and the orientation of the knot is immaterial. -/
def IsDoublyPrimitive
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (k : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
    Manifold3.IsSmoothHeegaardSplitting 2 H₁ H₂ ∧ K.UnorientedEquivalent k ∧
      Manifold3.IsPrimitiveCurve H₁ k ∧ Manifold3.IsPrimitiveCurve H₂ k

end Knot
