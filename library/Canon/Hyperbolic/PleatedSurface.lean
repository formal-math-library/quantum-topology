/-
Pleated surfaces with pleating locus an ideal triangulation, and the characters that realize
an ideal triangulation.
-/
import Canon.CharacterVariety.Character
import Canon.Hyperbolic.Geodesic
import Canon.Surface.IdealTriangulation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Covering.Basic

/-!
# Pleated surfaces and realization of ideal triangulations

Let `S` be a punctured surface with an ideal triangulation `λ` and let `p : X → S` be its
universal cover.  A pleated surface with pleating locus `λ` is a map `f : X → ℍ³` together with
a homomorphism from the fundamental group of `S` to the isometries of `ℍ³`, such that `f` sends
every edge of the lifted triangulation homeomorphically onto a complete geodesic, every face of
the lifted triangulation homeomorphically onto an ideal triangle, and is equivariant.  A character
of the fundamental group realizes `λ` when one of the homomorphisms that it is the character of
carries such a pleated surface.

## Main definitions

* `Hyperbolic.deckClass p h₀ a b h`: the element of the fundamental group of the base of a
  covering that moves the end point of the path `a` to the end point of the path `b`, two points
  of one fibre.
* `Hyperbolic.IsPleatedSurface T p x₀' ρ f`: the pair `(f, ρ)` is a pleated surface with pleating
  locus the ideal triangulation `T`, on the universal cover `p`.
* `Hyperbolic.RealizesIdealTriangulation T r`: the `SL(2, ℂ)`-character `r` realizes `T`.
-/

universe u

namespace Hyperbolic

variable {S : Type u} [TopologicalSpace S] {F E : Type*} {X : Type*} [TopologicalSpace X]

/-- For a continuous map `p : X → S`, a base point `x₀'` of `X` over the point `x₀` of `S`, and
two paths `a`, `b` in `X` from `x₀'` to points `x`, `y` with the same image in `S`: the element of
the fundamental group `π₁(S, x₀)` represented by the loop that follows the image of `a` from `x₀`
to `p x = p y` and returns along the image of `b` backwards.

When `p` is a universal covering, this is the element of the fundamental group whose deck
transformation carries `x` to `y`, for the action in which `Hyperbolic.deckClass` of `(b, c)`
times that of `(a, b)` is that of `(a, c)`.

Convention: Mathlib multiplies loop classes with the second factor run first; with the loop of `a` followed by the reverse of `b` the classes compose as a left action of the group on `X`. -/
noncomputable def deckClass (p : C(X, S)) {x₀' x y : X} {x₀ : S} (h₀ : p x₀' = x₀) (a : Path x₀' x)
    (b : Path x₀' y) (h : p x = p y) : FundamentalGroup S x₀ :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (((a.map p.continuous).cast h₀.symm rfl).trans ((b.map p.continuous).symm.cast h h₀.symm)))

/-- The pair `(f, ρ)` is a *pleated surface with pleating locus* the ideal triangulation `T` of
the space `S`, on the covering `p : X → S` with base point `x₀'`:

* `p` is a surjective covering map and `X` is simply connected, so `p` is a universal covering
  of `S`, and `S` is connected;
* for every edge `e` of `T`, the map `f : X → ℍ³` restricted to any connected component of the
  preimage of the edge under `p` (an edge of the lifted triangulation) is a homeomorphism onto
  its image, and that image is a geodesic line;
* `f` restricted to the closure of any connected component of the complement in `X` of the
  preimage of all the edges (a face of the lifted triangulation) is a homeomorphism onto its
  image, and that image is an ideal triangle;
* `f` is equivariant for `ρ : π₁(S, x₀) →* SL(2, ℂ)`, where `x₀ = p x₀'` and `SL(2, ℂ)` acts on
  `ℍ³` by Möbius transformations: whenever two points `x`, `y` of `X` lie over the same point of
  `S`, the point `f y` is the image of `f x` under `ρ` of the element `Hyperbolic.deckClass` of
  the fundamental group that moves `x` to `y`.

See more: bonahon-wong-representations-II p.10 ; bonahon-liu-quantum-teichmuller-representations p.28
Convention: the homomorphism to the isometry group `PSL(2, ℂ)` of `ℍ³` is given by a lift `ρ` to `SL(2, ℂ)` acting through the Möbius action; the fundamental group acts on the universal cover on the left as fixed by `Hyperbolic.deckClass`. -/
def IsPleatedSurface (T : Surface.IdealTriangulation S F E) (p : C(X, S)) (x₀' : X) {x₀ : S}
    (ρ : FundamentalGroup S x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (f : X → UpperHalfSpace) : Prop :=
  IsCoveringMap p ∧ Function.Surjective p ∧ SimplyConnectedSpace X ∧
    (∀ e : E, ∀ x ∈ p ⁻¹' T.edgeSet e,
      Topology.IsEmbedding ((connectedComponentIn (p ⁻¹' T.edgeSet e) x).domRestrict f) ∧
        IsGeodesicLine (f '' connectedComponentIn (p ⁻¹' T.edgeSet e) x)) ∧
    (∀ x ∈ (p ⁻¹' ⋃ e, T.edgeSet e)ᶜ,
      Topology.IsEmbedding
          ((closure (connectedComponentIn (p ⁻¹' ⋃ e, T.edgeSet e)ᶜ x)).domRestrict f) ∧
        IsIdealTriangle (f '' closure (connectedComponentIn (p ⁻¹' ⋃ e, T.edgeSet e)ᶜ x))) ∧
    ∃ h₀ : p x₀' = x₀, ∀ (x y : X) (a : Path x₀' x) (b : Path x₀' y) (h : p x = p y),
      f y = ρ (deckClass p h₀ a b h) • f x

/-- The complex function `r` on the fundamental group `π₁(S, x₀)` is an `SL(2, ℂ)`-character
that *realizes the ideal triangulation* `T` of `S`: it is the character of a homomorphism
`ρ : π₁(S, x₀) →* SL(2, ℂ)` for which there are a universal covering `p : X → S`, a base point of
`X` over `x₀` and a map `f : X → ℍ³` such that `(f, ρ)` is a pleated surface with pleating locus
`T`.

See more: bonahon-wong-representations-II p.10
Convention: the source passes through the image of the character in the `PSL(2, ℂ)`-character variety; here one asks for a representative `ρ` of the character itself whose projection to `PSL(2, ℂ)` carries the pleated surface, which is the same for the free fundamental group of a punctured surface. -/
def RealizesIdealTriangulation (T : Surface.IdealTriangulation S F E) {x₀ : S}
    (r : FundamentalGroup S x₀ → ℂ) : Prop :=
  ∃ ρ : FundamentalGroup S x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ,
    CharacterVariety.character ρ = r ∧
      ∃ (X : Type u) (_ : TopologicalSpace X) (p : C(X, S)) (x₀' : X) (f : X → UpperHalfSpace),
        IsPleatedSurface T p x₀' ρ f

end Hyperbolic
