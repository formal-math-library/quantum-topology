import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Mod

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry

variable {S : Scheme.{u}}

/-- Let a monoid object `G` of schemes over `S` act on `Z` over `S` by `a : G ×_S Z → Z`. An open
subscheme `U ⊆ Z` is stable (preserved) under the action if `G · U ⊆ U`, i.e. the preimage of `U`
under the second projection `pr₂ : G ×_S Z → Z` lies in its preimage under the action map
`a`; equivalently the restricted action `G ×_S U → Z` factors through `U`. For a group object
this is `a⁻¹(U) = pr₂⁻¹(U)`.
See more: Drinfeld–Gaitsgory, On a theorem of Braden, Definition 1.5.5.
Catalogue: rt-def-locally-linear-action. -/
def IsStableOpen (G : Over S) [MonObj G] {Z : Over S} [ModObj G Z] (U : Z.left.Opens) :
    Prop :=
  (snd G Z).left ⁻¹ᵁ U ≤ (ModObj.smul (M := G) (X := Z)).left ⁻¹ᵁ U

/-- An action of a monoid object `G` of schemes over `S` (e.g. `𝔾ₘ`) on a scheme `Z` over `S` is
locally linear if `Z` is covered by affine opens that are stable under the action: every point
`z ∈ Z` lies in an affine open `U ⊆ Z` that is `G`-stable.
See more: Drinfeld–Gaitsgory, On a theorem of Braden, Definition 1.5.5.
Catalogue: rt-def-locally-linear-action. -/
def IsLocallyLinearAction (G Z : Over S) [MonObj G] [ModObj G Z] : Prop :=
  ∀ z : Z.left, ∃ U : Z.left.Opens, IsAffineOpen U ∧ z ∈ U ∧ IsStableOpen G U

end AlgebraicGeometry
