/-
The bordism given by a diffeomorphism of closed oriented manifolds.
-/
import Canon.Bordism.CobBicat
import Canon.Bordism.Cylinder
import Canon.Lemmas.Bordism.Oriented.Double.DiffeoCat

/-!
# The bordism of an oriented diffeomorphism

An orientation-preserving diffeomorphism of closed oriented manifolds gives a bordism between
them, the cylinder with its outgoing end read through the diffeomorphism (Schommer-Pries, after
Proposition 3.13).

## Main definitions

* `Oriented.CobBicat.Tight X Y`: the orientation-preserving diffeomorphisms from `X` to `Y`.
* `Oriented.CobBicat.companion φ`: the bordism of a diffeomorphism.
-/

open CategoryTheory BordismB

noncomputable section

namespace Oriented

namespace CobBicat

variable {m : ℕ}

/-- The orientation-preserving diffeomorphisms between two objects of the bordism bicategory. -/
abbrev Tight (X Y : CobBicat m) : Type :=
  ClosedOrientedManifold.OrientedDiffeo X.as Y.as

/-- The identity diffeomorphism of an object. -/
abbrev Tight.refl (X : CobBicat m) : Tight X X :=
  ClosedOrientedManifold.OrientedDiffeo.refl X.as

/-- The composite of two diffeomorphisms. -/
abbrev Tight.trans {X Y Z : CobBicat m} (φ : Tight X Y) (ψ : Tight Y Z) : Tight X Z :=
  ClosedOrientedManifold.OrientedDiffeo.comp φ ψ

variable {X X' X'' Y Y' Y'' Z Z' : CobBicat m}

/-- The 1-morphism of an orientation-preserving diffeomorphism `φ : X ≃ Y` of closed oriented
manifolds: the cylinder `[0, 1] × X` with the product orientation, whose incoming end `{0} × X`
is identified with `X` by the identity and whose outgoing end `{1} × X` is identified with `Y`
by `φ`.

See more: schommer-pries-thesis-2d-extended-tqft p.210
Convention: the collars are those of `BordismB.cylinder`, `(t, x) ↦ (t / (1 + 2 t), x)` at the incoming and `(t, y) ↦ (1 - t / (1 + 2 t), φ⁻¹ y)` at the outgoing end. -/
def companion (φ : Tight X Y) : X ⟶ Y :=
  BordismB.ofDiffeo φ.1 φ.2

end CobBicat

end Oriented
