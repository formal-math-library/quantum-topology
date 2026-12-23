import Canon.Lemmas.Manifold.FramingOrientation
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Framed 3-manifolds

For an integer `D ≥ 3`, a `D`-framing of a smooth 3-manifold `M` is a trivialization of the
bundle `ℝ^(D - 3) ⊕ TM` of rank `D` (`Manifold.DFraming`).  Two `D`-framings are equivalent when
a one-parameter family of `D`-framings joins them and does not move over the boundary of `M`.
A framed 3-manifold is a compact smooth 3-manifold with a class of `D`-framings; it carries the
orientation for which the framings of the class preserve orientation.

## Main definitions

* `Manifold.DFramedThreeManifold.IsotopicRelBoundary φ ψ`: the `D`-framings `φ` and `ψ` coincide
  over the boundary and are homotopic relative to it.
* `Manifold.DFramedThreeManifold.PreservesOrientationAt φ x o`: the `D`-framing `φ` preserves
  orientation at `x`, for the orientation `o` of the tangent space at `x`.
* `Manifold.DFramedThreeManifold D`: framed 3-manifolds, for the given `D`.
-/

open Bundle Module

open scoped Manifold ContDiff

universe u

namespace Manifold

namespace DFramedThreeManifold

section Equivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {D : ℕ}

/-- The `D`-framings `φ` and `ψ` of the manifold `M` coincide over the boundary of `M` and are
homotopic relative to the boundary: there is a family `K t` of `D`-framings of `M`, indexed by
the points `t` of the unit interval, with `K 0 = φ` and `K 1 = ψ`, which depends continuously on
`t` and on the vector of `ℝ^(D - dim M) ⊕ TM` together, and such that every `K t` agrees with
`φ` on the fibres over the boundary points of `M`. -/
def IsotopicRelBoundary (φ ψ : DFraming I M D) : Prop :=
  ∃ K : unitInterval → DFraming I M D, K 0 = φ ∧ K 1 = ψ ∧
    (Continuous fun q : unitInterval ×
        TotalSpace (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
          (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I) =>
      (K q.1).toFraming.toTrivialization q.2) ∧
    ∀ (t : unitInterval) (p : TotalSpace (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
        (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I)),
      p.proj ∈ I.boundary M →
        (K t).toFraming.toTrivialization p = φ.toFraming.toTrivialization p

end Equivalence

/-- The `D`-framing `φ` of a manifold `M` of dimension `n` preserves orientation at the point
`x`, for the orientation `o` of the tangent space of `M` at `x`: the linear isomorphism of
`ℝ^(D - n) × T_x M` with `ℝ^(D - n) × ℝⁿ` that `φ` gives on the fibre over `x` carries the
product of the standard orientation of `ℝ^(D - n)` and `o` to the product of the standard
orientations of `ℝ^(D - n)` and `ℝⁿ`. -/
def PreservesOrientationAt {n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {D : ℕ} (φ : DFraming I M D) (x : M)
    (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) :
    Prop :=
  _root_.Orientation.map
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ (EuclideanSpace ℝ (Fin n)))) ×
        TangentSpace I x)))
      (φ.fiberEquiv x)
      (_root_.Orientation.prod
        ((Orientation.euclidean (D - finrank ℝ (EuclideanSpace ℝ (Fin n)))).toFun 0) o) =
    _root_.Orientation.prod
      ((Orientation.euclidean (D - finrank ℝ (EuclideanSpace ℝ (Fin n)))).toFun 0)
      ((Orientation.euclidean n).toFun 0)

end DFramedThreeManifold

/-- A *framed 3-manifold*, for the integer `D`: a compact smooth 3-manifold `M`, possibly with
boundary, together with a chosen equivalence class of `D`-framings of `M` and the orientation
of `M` that the class determines.

A `D`-framing of `M` is an isomorphism of the vector bundle `ℝ^(D - 3) ⊕ TM` with the product
bundle `M × ℝ^D` over the identity of `M` (`Manifold.DFraming`; there are none unless `D ≥ 3`,
and for `D = 3` it is a framing of the tangent bundle).  Two `D`-framings are equivalent when
they coincide over the boundary of `M` and are homotopic relative to the boundary, that is,
joined by a continuous one-parameter family of `D`-framings that all agree over the boundary
(`Manifold.DFramedThreeManifold.IsotopicRelBoundary`); for `M` without boundary this is
homotopy.  The orientation is the one for which every framing `τ` of the class preserves
orientation, with the standard orientations of `ℝ^(D - 3)` and of `ℝ^D = ℝ^(D - 3) × ℝ³`
(`Manifold.DFramedThreeManifold.PreservesOrientationAt`).

See more: teleman-five-lectures-tft p.21
See more: teleman-five-lectures-tft p.22
See more: teleman-five-lectures-tft p.21
Convention: `M` has a smooth atlas on any Mathlib model with corners over `ℝ³`, so corners are allowed; `D` is any natural number, and there is no framed 3-manifold for `D < 3`; `ℝ^D` is `ℝ^(D - 3) × ℝ³`, the added summand first; the orientation is a field, determined by the class. -/
structure DFramedThreeManifold (D : ℕ) where
  /-- The underlying space. -/
  carrier : Type u
  /-- The model space of the charts. -/
  model : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [topologicalSpaceModel : TopologicalSpace model]
  /-- The model with corners over `ℝ³`. -/
  modelWithCorners : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) model
  [chartedSpace : ChartedSpace model carrier]
  [isManifold : IsManifold modelWithCorners ∞ carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  /-- The class of `D`-framings. -/
  framing : Quot (DFramedThreeManifold.IsotopicRelBoundary (I := modelWithCorners) (M := carrier)
    (D := D))
  /-- The orientation. -/
  orientation : Orientation modelWithCorners carrier
  /-- Every framing of the class preserves orientation. -/
  preservesOrientationAt : ∀ τ : DFraming modelWithCorners carrier D,
    Quot.mk _ τ = framing →
      ∀ x : carrier, DFramedThreeManifold.PreservesOrientationAt τ x (orientation.toFun x)

end Manifold
