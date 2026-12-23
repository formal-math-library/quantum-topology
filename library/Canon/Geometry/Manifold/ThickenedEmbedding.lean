/-
Thickened embeddings of a 1-manifold in the boundary of a surface.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Thickened embeddings of a 1-manifold in the boundary of a surface

Let `M` be a surface with boundary and `C` a 1-manifold. A thickened right embedding of `C` in
the boundary of `M` is a collar `C × (-ε, 1] → M` whose end `C × {1}` lies in the boundary of
`M`, together with an embedding of `M` into itself that misses the part `C × [0, 1]` of the
collar and an isotopy from the identity to that embedding which moves nothing outside the
collar. A thickened left embedding is the same with the collar `C × [0, 1 + ε) → M`, whose end
`C × {0}` lies in the boundary.

## Main definitions

* `Manifold.IsEmbeddingOn`: a map is a smooth embedding of a subset of a manifold.
* `Manifold.ThickenedEmbedding`: the thickened right and left embeddings of a 1-manifold in the
  boundary of a surface.
-/

open Set
open scoped ContDiff Manifold

namespace Manifold

section

variable {E E' H H' M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']

/-- The map `f` is a smooth embedding of the subset `s` of a manifold into another manifold: it
is smooth on `s`, its differential within `s` is injective at every point of `s`, and its
restriction to `s` is a homeomorphism onto its image. On `s = univ` this says that `f` is smooth
with injective differentials and a topological embedding. -/
def IsEmbeddingOn (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H') (f : M → M')
    (s : Set M) : Prop :=
  ContMDiffOn I I' ∞ f s ∧ (∀ x ∈ s, Function.Injective (mfderivWithin I I' f s x)) ∧
    Topology.IsEmbedding (s.domRestrict f)

end

/-- The interval of the collar coordinate of a thickened embedding of width `ε`: `(-ε, 1]` on
the right and `[0, 1 + ε)` on the left. -/
def collarInterval (right : Bool) (ε : ℝ) : Set ℝ :=
  if right then Ioc (-ε) 1 else Ico 0 (1 + ε)

/-- The end of the collar interval whose level is sent to the boundary: `1` on the right and
`0` on the left. -/
def collarEnd (right : Bool) : ℝ :=
  if right then 1 else 0

/-- A thickened embedding of the 1-manifold `C` in the boundary of the surface `M`: a thickened
right embedding for `right = true` and a thickened left embedding for `right = false`.

It consists of a width `ε > 0` and three maps.

* The collar `Ξ = collar`, a smooth embedding of `C × (-ε, 1]` into `M` on the right and of
  `C × [0, 1 + ε)` on the left, which sends the end `C × {1}` on the right, `C × {0}` on the
  left, into the boundary of `M`. The map is given on all of `C × ℝ` and only its values on the
  collar matter. Its restriction to `C × [0, 1]` is the `Φ` of the source and its restriction
  to `C × {0}` the `μ`.
* The embedding `E = push` of `M` into itself, whose image does not meet `Φ (C × [0, 1])`.
* The isotopy `λ (x, t) = isotopy t x`, read for `t` in `[0, 1]`: it is smooth on
  `M × [0, 1]`, every `isotopy t` is an embedding of `M` into itself, `isotopy 0` is the
  identity and `isotopy 1` is `push`, and a point of `M` outside the image of the collar stays
  fixed at all times.

See more: cooke-excision-skein-categories p.9
See more: cooke-excision-skein-categories p.9
Convention: orientations and finiteness are not assumed (no clause uses them); `collar` and `isotopy` are maps on all of `C × ℝ` and `ℝ × M`, constrained only on the collar's domain and at the times from 0 to 1; an embedding is a smooth map with injective differentials that is a homeomorphism onto its image. -/
structure ThickenedEmbedding (right : Bool) (C : Type*) [TopologicalSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C] [IsManifold (𝓡 1) ∞ C] (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] where
  /-- The width of the collar beyond the part `C × [0, 1]`. -/
  ε : ℝ
  /-- The width is positive. -/
  ε_pos : 0 < ε
  /-- The collar `Ξ`, read on `C × (-ε, 1]` on the right and on `C × [0, 1 + ε)` on the left. -/
  collar : C × ℝ → M
  /-- The embedding `E` of the surface into itself. -/
  push : M → M
  /-- The isotopy `λ`: `isotopy t x` is `λ (x, t)`, read for `t` in `[0, 1]`. -/
  isotopy : ℝ → M → M
  /-- The collar is a smooth embedding of `C` times the collar interval. -/
  isEmbeddingOn_collar :
    IsEmbeddingOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) collar (univ ×ˢ collarInterval right ε)
  /-- The end of the collar lies in the boundary of the surface. -/
  collar_mem_boundary : ∀ c, collar (c, collarEnd right) ∈ (𝓡∂ 2).boundary M
  /-- `push` is a smooth embedding of the surface into itself. -/
  isEmbeddingOn_push : IsEmbeddingOn (𝓡∂ 2) (𝓡∂ 2) push univ
  /-- The image of `push` does not meet the image of `C × [0, 1]` under the collar. -/
  disjoint : Disjoint (range push) (collar '' univ ×ˢ Icc 0 1)
  /-- The isotopy is smooth on `M × [0, 1]`. -/
  contMDiffOn_isotopy : ContMDiffOn ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
    (fun p : M × ℝ => isotopy p.2 p.1) (univ ×ˢ Icc 0 1)
  /-- At every time of `[0, 1]` the isotopy is a smooth embedding of the surface into itself. -/
  isEmbeddingOn_isotopy : ∀ t ∈ Icc (0 : ℝ) 1, IsEmbeddingOn (𝓡∂ 2) (𝓡∂ 2) (isotopy t) univ
  /-- The isotopy begins at the identity. -/
  isotopy_zero : isotopy 0 = id
  /-- The isotopy ends at `push`. -/
  isotopy_one : isotopy 1 = push
  /-- The isotopy fixes every point outside the image of the collar. -/
  isotopy_of_notMem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
    x ∉ collar '' univ ×ˢ collarInterval right ε → isotopy t x = x

end Manifold
