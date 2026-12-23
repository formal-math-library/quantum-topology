/-
Named maps exhibiting one oriented cobordism as the gluing of two others.
-/
import Canon.Geometry.Manifold.Bordism.Cobordism

/-!
# Oriented cobordisms glued by specified maps

## Main definitions

* `ClosedOrientedManifold.Cobordism.IsGluedVia`: the predicate that two given maps present a
  cobordism as the result of gluing two composable cobordisms.
-/

open scoped Manifold ContDiff

universe u

local notation "𝓑" d:max =>
  ModelWithCorners.prod (𝓡 d) (𝓡∂ 1)

namespace ClosedOrientedManifold
namespace Cobordism

variable {d : ℕ}
  {X Y Z : ClosedOrientedManifold.{u} d}

/-- Let `A : X → Y`, `B : Y → Z` and `M : X → Z` be oriented cobordisms. The maps `f` and `g`
*glue* `A` *and* `B` *along* `Y` *into* `M` when the following hold:

* each of `f` and `g` is a smooth closed embedding with injective differential at every point, and
  preserves orientation;
* the images of `f` and `g` together fill `M`, and their intersection is precisely the image of
  `Y`, where the two maps agree;
* `f` carries the incoming end of `A` to that of `M`, and `g` carries the outgoing end of `B` to
  that of `M`.

`IsGluing` only asserts that some such pair of maps exists. Here the pair is part of the data, which
makes it possible to restrict a field on `M` to each of the two pieces.

See more: kock-frobenius-algebras-2d-tqft-notes p.9 -/
def IsGluedVia (A : Cobordism X Y) (B : Cobordism Y Z) (M : Cobordism X Z)
    (f : A.W → M.W) (g : B.W → M.W) : Prop :=
  ContMDiff (𝓑 d) (𝓑 d) ∞ f ∧
  Topology.IsClosedEmbedding f ∧
  (∀ p, Function.Injective (mfderiv (𝓑 d) (𝓑 d) f p)) ∧
  ContMDiff (𝓑 d) (𝓑 d) ∞ g ∧
  Topology.IsClosedEmbedding g ∧
  (∀ q, Function.Injective (mfderiv (𝓑 d) (𝓑 d) g q)) ∧
  A.orientation.IsPreservedBy M.orientation f ∧
  B.orientation.IsPreservedBy M.orientation g ∧
  Set.range f ∪ Set.range g = Set.univ ∧
  Set.range f ∩ Set.range g = Set.range (f ∘ A.inclOut) ∧
  f ∘ A.inclOut = g ∘ B.inclIn ∧
  f ∘ A.inclIn = M.inclIn ∧
  g ∘ B.inclOut = M.inclOut

end Cobordism
end ClosedOrientedManifold
