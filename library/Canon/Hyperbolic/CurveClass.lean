/-
Closed curves that represent covering transformations of a complete hyperbolic 3-manifold, and
slopes of closed curves with respect to the generators of the group of a cusp.
-/
import Canon.Hyperbolic.GeneralizedDehnSurgery
import Canon.TopManifold.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval

/-!
# Closed curves and covering transformations

Let `S` be a complete hyperbolic structure on a space `X`, so that hyperbolic 3-space `H³` with
the projection `S.proj : H³ → X` is the universal cover of `X` and the group `Γ` of `S` is its
group of covering transformations.

* `Hyperbolic.CompleteStructure.Represents S ι c γ`: the closed curve `c` of a space `M`, which
  receives `X` by the map `ι`, represents the covering transformation `γ`: it is freely homotopic
  in `M` to the image of a closed curve of `X` whose lift from a point `p` of `H³` ends at `γ p`.
* `Hyperbolic.CompleteStructure.HasSlope S ι c m l p q`: for a 3-manifold with boundary `M`
  whose interior is `X`, embedded by `ι`, and generators `m` and `l` of the fundamental group of
  a boundary torus, the group of a cusp of `X`, the closed curve `c` has slope `(p, q)`: it lies
  on the torus and has there the class `p m + q l`.
-/

open scoped Manifold

namespace Hyperbolic

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X]

/-- The closed curve `c` in a space `M` represents the covering transformation `γ` of the
complete hyperbolic structure `S` on `X`, where `ι : X → M` is a map, in the applications the
inclusion of `X` into a manifold with interior `X`: there is a path `a` in `H³` from a point `p`
to the point `γ p`, whose projection to `X` is therefore a closed curve, and `c` is freely
homotopic in `M` to the image of this closed curve under `ι`, by a homotopy `H` with
`H (w, 0) = c w` and `H (e^{2πis}, 1) = ι (S.proj (a s))`.

For `M = X` this is the correspondence between closed curves and covering transformations of the
universal cover `H³ → X`: a lift of the curve that starts at `p` ends at `γ p`. The curve has no
base point, so it represents the conjugates of `γ` in `Γ` as well. -/
def Represents {M : Type*} [TopologicalSpace M] (S : CompleteStructure X) (ι : X → M)
    (c : Circle → M) (γ : S.Γ) : Prop :=
  ∃ (a : C(unitInterval, UpperHalfSpace)) (H : C(Circle × unitInterval, M)),
    a 1 = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (a 0) ∧ (∀ w, H (w, 0) = c w) ∧
    ∀ s : unitInterval, H (Circle.exp (2 * Real.pi * s), 1) = ι (S.proj (a s))

/-- Let `M` be a 3-manifold with boundary whose interior is the complete hyperbolic manifold
`X`, with structure `S`, embedded by `ι`, and let the covering transformations `m` and `l` be
generators of the fundamental group of a torus component `T` of the boundary of `M`: they
generate the group of a cusp of `X`, and some parametrisation `f` of `T` by `S¹ × S¹` induces on
fundamental groups the map `(a, b) ↦ m ^ a * l ^ b`, that is, for all integers `a` and `b` the
closed curve `w ↦ f (w ^ a, w ^ b)` of `T` represents `m ^ a * l ^ b`.

A closed curve `c` has slope `(p, q)` with respect to `m` and `l` when it is a curve on this
torus in the class `p m + q l`: it is a closed curve `k` of `S¹ × S¹` followed by `f`, and `k` is
freely homotopic in the torus to `w ↦ (w ^ p, w ^ q)`. For coprime `p` and `q` the simple closed
curves of slope `(p, q)` form the slope along which the Dehn filling with coefficient `(p, q)` is
made (`Manifold3.IsDehnFilling`).

See more: thurston-gt3m-notes p.67 ; thurston-gt3m-notes p.68 ; purcell-hyperbolic-knot-theory p.127
Convention: the class of a closed curve in `π₁ T = H₁ T` is its free homotopy class in `T`; the curve is parametrised, so reversed it has slope `(-p, -q)`, it need not be simple, and `p`, `q` need not be coprime; `M` is a topological manifold and need not be compact. -/
def HasSlope {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    (S : CompleteStructure X) (ι : X → M) (c : Circle → M) (m l : S.Γ) (p q : ℤ) : Prop :=
  TopManifold.IsTopologicalManifold 3 M ∧
    Topology.IsEmbedding ι ∧ Set.range ι = (𝓡∂ 3).interior M ∧ S.IsCuspGenerators m l ∧
    ∃ f : Circle × Circle → M, Topology.IsEmbedding f ∧
      Set.range f = connectedComponentIn ((𝓡∂ 3).boundary M) (c 1) ∧
      (∀ a b : ℤ, S.Represents ι (fun w => f (w ^ a, w ^ b)) (m ^ a * l ^ b)) ∧
      ∃ k : C(Circle, Circle × Circle), (∀ w, f (k w) = c w) ∧
        k.Homotopic ⟨fun w => (w ^ p, w ^ q), by fun_prop⟩

end CompleteStructure

end Hyperbolic
