/-
The bordism given by a diffeomorphism of closed manifolds.
-/
import Canon.Bordism.Unoriented.CobBicat

/-!
# The bordism of a diffeomorphism

A diffeomorphism of closed manifolds gives a bordism between them, the cylinder with one end read
through it.

## Main definitions

* `Unoriented.CobBicat.companion φ`: the bordism of a diffeomorphism.
-/

open scoped ContDiff
open CategoryTheory Bicategory

namespace Unoriented

noncomputable section

open Unoriented.BordismB

namespace CobBicat

variable {m : ℕ}

open scoped Manifold in
/-- The diffeomorphisms between two objects of the bordism bicategory. -/
abbrev Tight (X Y : CobBicat m) : Type :=
  (ClosedManifold.carrier X) ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (ClosedManifold.carrier Y)

open scoped Manifold in
/-- The identity diffeomorphism of an object. -/
abbrev Tight.refl (X : CobBicat m) : Tight X X :=
  Diffeomorph.refl (𝓡 m) (ClosedManifold.carrier X) ∞

variable {X Y : CobBicat m}

/-- **The bordism of a diffeomorphism** `φ : X ≃ Y`: the cylinder `[0, 1] × X`, whose incoming end is
`X` itself and whose outgoing end is parametrised by `Y` through `φ`, that is, the point `(1, x)` is
the point `φ x` of `Y`.

See more: schommer-pries-thesis-2d-extended-tqft p.210
Convention: the bordism goes from `X` to `Y`, with the collars of the cylinder. -/
def companion (φ : Tight X Y) : X ⟶ Y :=
  BordismB.ofDiffeo φ

end CobBicat

end

end Unoriented
