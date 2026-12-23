/-
Matchings of path classes along a homeomorphism of subspaces.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Matchings of path classes

For a subspace `A` of a space `X`, the fundamental groupoid of `X` on the base points `A` has the
points of `A` as objects and the homotopy classes, relative to the end points, of the paths of `X`
between them as arrows. A matching of path classes along a homeomorphism `h : A → B` with a
subspace `B` of `Y` is an isomorphism of these groupoids that is `h` on objects and agrees with
the map induced by `h` on the classes of paths running in `A`. It is the base-point free form of
an isomorphism of fundamental groups that respects the structure carried by the subspaces.

## Main definitions

* `Export.PathClassMatching h`: a matching of path classes along `h`.
* `Export.PathClassMatching.IsRealisedBy Θ H`: the homeomorphism `H : X → Y` extends `h` and
  carries path classes as `Θ` does.
-/

open Path.Homotopic (Quotient)

namespace Export

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}

/-- A *matching of path classes* along a homeomorphism `h : A → B` of subspaces of `X` and `Y`:
for any two points `p`, `q` of `A` a bijection between the homotopy classes relative to the end
points of paths of `X` from `p` to `q` and those of paths of `Y` from `h p` to `h q`, compatible
with composition and taking the class of a path that runs in `A` to the class of its image under
`h`. In other words it is an isomorphism of the fundamental groupoids of `X` on the base points
`A` and of `Y` on the base points `B` that lies over `h` and restricts to the isomorphism of the
fundamental groupoids of `A` and `B` induced by `h`.

See more: standard textbooks -/
@[ext]
structure PathClassMatching (h : A ≃ₜ B) where
  /-- The bijection of the classes of paths between two points of `A`. -/
  toEquiv : ∀ p q : A, Quotient (p : X) q ≃ Quotient (h p : Y) (h q)
  map_trans : ∀ (p q r : A) (γ : Quotient (p : X) q) (δ : Quotient (q : X) r),
    toEquiv p r (γ.trans δ) = (toEquiv p q γ).trans (toEquiv q r δ)
  map_subspace : ∀ (p q : A) (α : Quotient p q),
    toEquiv p q (α.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X))) =
      (α.map (h : C(A, B))).map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, Y))

/-- A homeomorphism `H : X → Y` *realises* the matching `Θ` along `h : A → B` if it extends `h`
and, for any two points of `A`, takes each class of paths between them to the class that `Θ`
assigns to it.

See more: standard textbooks -/
def PathClassMatching.IsRealisedBy {h : A ≃ₜ B} (Θ : PathClassMatching h) (H : X ≃ₜ Y) : Prop :=
  ∃ hH : ∀ p : A, H p = (h p : Y), ∀ (p q : A) (γ : Quotient (p : X) q),
    Θ.toEquiv p q γ = (γ.map (H : C(X, Y))).cast (hH p).symm (hH q).symm

end Export
