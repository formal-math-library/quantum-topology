import Canon.Geometry.Manifold.Bordism.FullyExtended
import Mathlib.Topology.UnitInterval

/-!
# Isotopy of framings of a manifold

For a manifold `M` of dimension `n` and an integer `D ≥ n`, a `D`-framing of `M` is a
trivialization of the bundle `ℝ^(D - n) ⊕ TM` of rank `D` (`Manifold.DFraming`). An isotopy of
`D`-framings is a family of `D`-framings indexed by the unit interval that is continuous in the
parameter and the point together; two `D`-framings are isotopic when such a family joins them.

## Main definition

* `Manifold.DFraming.Isotopic φ ψ`: the `D`-framings `φ` and `ψ` of `M` are isotopic.
-/

open Bundle Module

namespace Manifold.DFraming

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {D : ℕ}

/-- The `D`-framings `φ` and `ψ` of the manifold `M` are isotopic: there is an isotopy of
`D`-framings from `φ` to `ψ`, that is, a family `K t` of `D`-framings of `M` indexed by the
points `t` of the unit interval `[0, 1]`, with `K 0 = φ` and `K 1 = ψ`, which depends
continuously on `t` and on the point of `M` together.

Here `M` is a manifold of dimension `n`, possibly with boundary or corners, `D ≥ n`, and a
`D`-framing is a trivialization of the bundle `ℝ^(D - n) ⊕ TM` of rank `D` over `M`: an
isomorphism of this bundle with `M × ℝ^D`, or equivalently `D` sections whose values at each
point form a basis of the fibre (the sections that the trivialization sends to the constant
basis vectors).

See more: pstragowski-dualizable-objects-bicategories p.11
Convention: the family is continuous as the map `(t, p) ↦ K t p` from `[0, 1]` times the total space of `ℝ^(D - n) ⊕ TM` to `M × ℝ^D`; the trivial summand is written first; `M` need not be compact. -/
def Isotopic (φ ψ : DFraming I M D) : Prop :=
  ∃ K : unitInterval → DFraming I M D, K 0 = φ ∧ K 1 = ψ ∧
    Continuous fun q : unitInterval ×
        TotalSpace (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
          (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I) =>
      (K q.1).toFraming.toTrivialization q.2

end Manifold.DFraming
