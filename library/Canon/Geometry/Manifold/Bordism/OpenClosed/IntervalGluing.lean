import Canon.Geometry.Manifold.Bordism.OpenClosed

/-!
# Gluing two coloured open-closed cobordisms along an interval

Two `S`-coloured open-closed cobordisms `M` and `N` are glued along an interval of their black
boundaries: `f` parametrises an interval component of `∂₀ M` from the reversed interval
`[0, 1]*`, `g` parametrises an interval component of `∂₀ N` from `[0, 1]`, the colours at the end
points match, and the glued cobordism is the pushout of `M` and `N` along `f` and `g`.

## Main definitions

* `OpenClosedCobordism.IsGluingAlongInterval M N T f g j j'`: the coloured open-closed cobordism
  `T`, with the maps `j : M → T` and `j' : N → T`, is the gluing of `M` and `N` along the
  interval via `f` and `g`.
-/

universe u v

namespace OpenClosedCobordism

open Set Topology Manifold Module
open scoped ContDiff

variable {S : Type v}

/-- The map `φ` from the standard interval of the plane, the segment from `(3/4, 0)` to
`(5/4, 0)`, into the coloured open-closed cobordism `C` is an orientation preserving
diffeomorphism onto a connected component of the black boundary `∂₀ C`, where the interval is
oriented by the tangent vector `τ` and `∂₀ C` carries the boundary orientation of `C`, outward
vector first.

In detail: the image of `φ` lies in `∂₀ C` and is open and closed in `∂₀ C`; `φ` is smooth and
has a smooth inverse on its image; and at each point `φ p` that is no corner of `C`, every basis
of the tangent plane of `C` whose first vector points out of `C` and whose second vector is the
image of `τ` under the derivative of `φ` is positive for the orientation of `C`. -/
def IsBlackIntervalChart (C : OpenClosedCobordism.{u} S) (τ : EuclideanSpace ℝ (Fin 2))
    (φ : stdOneManifold 0 ![1] → C.carrier) : Prop :=
  range φ ⊆ C.faces.face 0 ∧
    IsClopen (((↑) : C.faces.face 0 → C.carrier) ⁻¹' range φ) ∧
    (∃ ψ : C.carrier → EuclideanSpace ℝ (Fin 2),
      ContMDiffOn (modelWithCornersEuclideanQuadrant 2) (𝓡 2) ∞ ψ (range φ) ∧
        ∀ p, ψ (φ p) = p) ∧
    ∀ p : stdOneManifold 0 ![1],
      ContMDiffWithinAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) ∞
          (Function.extend Subtype.val φ fun _ => φ p) (stdOneManifold 0 ![1]) p ∧
        (ChartedSpace.cornerIndex (m := 2) (φ p) = 1 →
          ∀ b : Basis (Fin 2) ℝ (TangentSpace (modelWithCornersEuclideanQuadrant 2) (φ p)),
            EuclideanQuadrant.IsOutward
                (extChartAt (modelWithCornersEuclideanQuadrant 2) (φ p) (φ p)) (b 0) →
              b 1 = mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2)
                  (Function.extend Subtype.val φ fun _ => φ p) (stdOneManifold 0 ![1]) p τ →
                b.orientation = C.orientation.toFun (φ p))

/-- The `S`-coloured open-closed cobordism `T`, together with the maps `j : M → T` and
`j' : N → T`, is the *gluing of `M` and `N` along the interval* via `f` and `g`.

Here `f` is an orientation preserving diffeomorphism from the reversed interval `[0, 1]*` onto a
connected component of the black boundary `∂₀ M`, and `g` is an orientation preserving
diffeomorphism from the interval `[0, 1]` onto a connected component of `∂₀ N`. The colours
match: where the glued points `f p` and `g p` lie in the coloured boundaries, that is at the two
end points, they lie in components of `∂₁ M` and of `∂₁ N` of the same colour.

The cobordism `T` is the pushout of `M` and `N` along `f` and `g`, with a smooth structure
for which `M` and `N` are smoothly embedded: `j` and `j'` are smooth closed embeddings with
injective derivatives that preserve the orientations, they agree on the glued interval,
`j (f p) = j' (g p)`, their images cover `T`, and the images meet exactly in the glued interval.
The black boundary of `T` is what remains of the black boundaries of `M` and `N` when the glued
intervals are removed, the coloured boundary of `T` is `∂₁ M ∪ ∂₁ N`, and the colouring of `T`
restricts to the colourings of `M` and of `N`.

See more: lauda-pfeiffer-open-closed-strings p.15
See more: lauda-pfeiffer-open-closed-strings p.14
Convention: the unit interval `I` of the source is the standard interval of this library in the plane, the segment from `(3/4, 0)` to `(5/4, 0)` that models an open string, with standard orientation the tangent vector `(1, 0)`; the reversed interval `I*` is the same segment oriented by `(-1, 0)`.
Convention: the black boundary carries the boundary orientation with the outward vector first: a tangent vector `v` of `∂₀` is positive when an outward vector followed by `v` is a positive basis of the surface.
Convention: the source asks that `M` equip the interval `f([0, 1]*)` with the colours `(γ₊, γ₋)` and that `N` equip `g([0, 1])` with exactly `(γ₋, γ₊)`; as `f` reverses the parameter these pairs are `(γ_M[f 0], γ_M[f 1])` and `(γ_N[g 1], γ_N[g 0])`, so the condition says that the colours of `M` and of `N` agree at the two pairs of glued end points, which is how it is written here.
Convention: the gluing is given as a relation between `M`, `N`, `f`, `g` and a cobordism `T` with the two inclusions, not as a construction: the smooth structure of the pushout exists by the collar neighbourhoods and is unique only up to a diffeomorphism that is the identity on the black boundaries, and every `T` with the stated properties is one such choice. -/
def IsGluingAlongInterval (M N T : OpenClosedCobordism.{u} S)
    (f : stdOneManifold 0 ![1] → M.carrier) (g : stdOneManifold 0 ![1] → N.carrier)
    (j : M.carrier → T.carrier) (j' : N.carrier → T.carrier) : Prop :=
  M.IsBlackIntervalChart !₂[-1, 0] f ∧ N.IsBlackIntervalChart !₂[1, 0] g ∧
    (∀ (p : stdOneManifold 0 ![1]) (hM : f p ∈ M.faces.face 1) (hN : g p ∈ N.faces.face 1),
      M.colouring (.mk ⟨f p, hM⟩) = N.colouring (.mk ⟨g p, hN⟩)) ∧
    ContMDiff (modelWithCornersEuclideanQuadrant 2) (modelWithCornersEuclideanQuadrant 2) ∞ j ∧
    IsClosedEmbedding j ∧
    (∀ x, Function.Injective
      (mfderiv (modelWithCornersEuclideanQuadrant 2) (modelWithCornersEuclideanQuadrant 2) j x)) ∧
    M.orientation.IsPreservedBy T.orientation j ∧
    ContMDiff (modelWithCornersEuclideanQuadrant 2) (modelWithCornersEuclideanQuadrant 2) ∞ j' ∧
    IsClosedEmbedding j' ∧
    (∀ x, Function.Injective
      (mfderiv (modelWithCornersEuclideanQuadrant 2) (modelWithCornersEuclideanQuadrant 2) j' x)) ∧
    N.orientation.IsPreservedBy T.orientation j' ∧
    (∀ p, j (f p) = j' (g p)) ∧
    range j ∪ range j' = univ ∧
    range j ∩ range j' = range (j ∘ f) ∧
    T.faces.face 0 = j '' (M.faces.face 0 \ range f) ∪ j' '' (N.faces.face 0 \ range g) ∧
    T.faces.face 1 = j '' M.faces.face 1 ∪ j' '' N.faces.face 1 ∧
    (∀ (x : T.faces.face 1) (y : M.faces.face 1), (x : T.carrier) = j y →
      T.colouring (.mk x) = M.colouring (.mk y)) ∧
    ∀ (x : T.faces.face 1) (y : N.faces.face 1), (x : T.carrier) = j' y →
      T.colouring (.mk x) = N.colouring (.mk y)

end OpenClosedCobordism
