/-
The bundles on a space whose restriction along a map is identified with a given bundle.
-/
import Canon.FiniteGauge.PullbackFunctor
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Core

/-!
# Bundles with a given boundary value

Freed and Quinn fix a principal `Γ`-bundle `Q` over the boundary of a manifold `M` and form the
category `C_M(Q)` of the bundles over `M` whose restriction to the boundary is identified with
`Q`.  The path integral over `M` is a sum over the equivalence classes of this category, each
counted with the inverse of the order of its automorphism group.

Here the boundary with its inclusion is any space `Y` with a continuous map `f : Y → X`, and the
restriction of a bundle is its pull-back along `f`.  For the inclusion of the outgoing end of a
bordism these are the bundles with a given value on the outgoing end, the fibre of the
restriction over which the push-forward of the push-pull formula sums; when the incoming end is
empty the outgoing end is the whole boundary.

## Main definitions

* `FiniteGauge.RelativeBundle f Q`: the groupoid of the bundles on `X` whose restriction along
  `f : Y → X` is identified with the bundle `Q` on `Y`.
-/

universe u v

namespace FiniteGauge

open CategoryTheory PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

noncomputable section

/-- The category `C_X(Q)` of the principal `Γ`-bundles over `X` **with boundary value `Q`**,
the boundary being a space `Y` with a continuous map `f : Y → X` and `Q` a principal `Γ`-bundle
over `Y`.  An object is a pair `⟨P, θ⟩` of a principal `Γ`-bundle `P` over `X` and an
isomorphism `θ` of bundles over `Y` from the restriction of `P`, its pull-back `f^*P` along
`f`, to `Q`.  A morphism from `⟨P', θ'⟩` to `⟨P, θ⟩` is an isomorphism `φ : P' ≅ P` of bundles
over `X` with `θ' = θ ∘ f^*φ`, where `f^*φ` is the restriction of `φ`.  The category is a
groupoid, and the automorphisms of `⟨P, θ⟩` are the automorphisms of `P` whose restriction
along `f` is the identity.

See more: freed-quinn-finite-gauge-group p.9
Convention: the boundary with its inclusion is any space `Y` with a continuous map `f : Y → X`, and restriction to the boundary is pull-back along `f`; Mathlib's comma category `CostructuredArrow` of the pull-back functor between the groupoids `Core` of bundles and their isomorphisms, over `Q`. -/
def RelativeBundle (f : C(Y, X)) (Q : PrincipalBundleB Γ Y) : Type (max (u + 1) (v + 1)) :=
  CostructuredArrow (pullbackFunctor Γ f).core (Core.mk Q)
deriving Category

end

end FiniteGauge
