/-
Stable diffeomorphism of four-dimensional bordisms by complex projective planes.
-/
import Canon.Bordism.StablyDiffeomorphic
import Canon.Bordism.TQFT
import Canon.Lemmas.Kirby.ProjectivePlane
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# `CP²`-stability

Two connected bordisms of dimension four are `CP²`-stably diffeomorphic when they become
diffeomorphic after interior connected sums with the same numbers of copies of `CP²` and of
`CP²` with the opposite orientation.  A theory is `CP²`-stable when it does not tell such
bordisms apart.

## Main definitions

* `BordismB.IsProjectivePlaneSum o W W'`: `W'` is `W # (CP², o)`.
* `BordismB.IsProjectivePlaneStablyDiffeomorphic W W'`.
* `BordismB.TQFT.IsProjectivePlaneStable Z`.
-/

open scoped Manifold ContDiff

noncomputable section

universe u

namespace BordismB

variable {A B : ClosedOrientedManifold 3}

/-- The bordism `W'` is a connected sum of `W` in its interior with the complex projective plane
oriented by `o`: an interior sum (`BordismB.IsInteriorSum`) with a closed oriented 4-manifold
diffeomorphic to it by a map preserving orientation. -/
def IsProjectivePlaneSum (o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane)
    (W W' : BordismB A B) : Prop :=
  ∃ (S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3))
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡 4⟯ Kirby.ProjectivePlane),
    S.orientation.Preserves o ψ ∧ IsInteriorSum S W W'

/-- The bordism `W'` is obtained from `W` by `n` successive interior sums with the projective plane
oriented by `o`, up to diffeomorphism of bordisms. -/
def IsProjectivePlaneSums (o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane) :
    ℕ → BordismB A B → BordismB A B → Prop
  | 0, W, W' => W.Equiv W'
  | n + 1, W, W' => ∃ V, IsProjectivePlaneSums o n W V ∧ IsProjectivePlaneSum o V W'

/-- Two compact oriented bordisms `W`, `W'` of dimension four between the same closed 3-manifolds
are **`CP²`-stably diffeomorphic** if, for some `n, m ≥ 0`, their interior connected sums with `n`
copies of `CP²` in its complex orientation and `m` copies with the opposite orientation are
diffeomorphic as bordisms, preserving orientation and the identifications of the ends.

See more: reutter-semisimple-4-dimensional p.3
See more: reutter-semisimple-4-dimensional p.13
Convention: the source takes connected bordisms, for which the sum does not depend on the balls or on the order; for others any choice is allowed, and the notions using this ask connectedness. -/
def IsProjectivePlaneStablyDiffeomorphic (W W' : BordismB A B) : Prop :=
  ∃ (n m : ℕ) (U V U' V' : BordismB A B),
    IsProjectivePlaneSums Kirby.ProjectivePlane.orientation n W U ∧
    IsProjectivePlaneSums (-Kirby.ProjectivePlane.orientation) m U V ∧
    IsProjectivePlaneSums Kirby.ProjectivePlane.orientation n W' U' ∧
    IsProjectivePlaneSums (-Kirby.ProjectivePlane.orientation) m U' V' ∧
    V.Equiv V'

namespace TQFT

open CategoryTheory

/-- A four-dimensional theory is **`CP²`-stable** when it has the same value on every two
connected compact oriented bordisms which are `CP²`-stably diffeomorphic.

See more: reutter-semisimple-4-dimensional p.13
Convention: the source's `X`-stability for `X = CP²`, the case of its main theorem. -/
def IsProjectivePlaneStable {k : Type u} [CommRing k] (Z : TQFT 3 (ModuleCat.{u} k)) : Prop :=
  ∀ {A B : ClosedOrientedManifold 3} (W W' : BordismB A B),
    ConnectedSpace W.carrier → ConnectedSpace W'.carrier →
      W.IsProjectivePlaneStablyDiffeomorphic W' →
        Z.map (Hom.mk W : A ⟶ B) = Z.map (Hom.mk W' : A ⟶ B)

end TQFT

end BordismB
