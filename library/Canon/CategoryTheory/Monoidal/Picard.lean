import Mathlib.Algebra.Group.Units.Defs
import Mathlib.CategoryTheory.Monoidal.Skeleton

namespace CategoryTheory

namespace MonoidalCategory

universe v u

section Invertible

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object `X` of a symmetric monoidal category `C` is *invertible* when some object `Y` of `C`
has `X ⊗ Y` isomorphic to the unit object `𝟙_ C`.

The symmetric structure is the standing hypothesis of the sources; the condition itself reads only
the monoidal structure. Through the braiding such a `Y` is also a left inverse, `Y ⊗ X ≅ 𝟙_ C`.

See more: schwede-symmetric-spectra p.295
See more: schwede-symmetric-spectra p.250 -/
@[nolint unusedArguments]
def IsInvertible [SymmetricCategory C] (X : C) : Prop :=
  ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C)

end Invertible

section PicardGroup

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The *Picard group* `Pic(C)` of a symmetric monoidal category `(C, ⊗, 𝟙_ C)`: the abelian
group of isomorphism classes of invertible objects of `C`, with product `[X] * [Y] = [X ⊗ Y]`,
identity `[𝟙_ C]`, and inverse `[X]⁻¹ = [Y]` for any `Y` with `X ⊗ Y ≅ 𝟙_ C`.

It is the group of units `(Skeleton C)ˣ` of Mathlib's monoid `Skeleton C` of isomorphism classes
of objects of `C` under `⊗` (`Skeleton.instMonoid`). The source phrases the definition in terms
of the invertible objects themselves; it is read as their isomorphism classes, as the source
itself does later in the same section. The binder `[SymmetricCategory C]` is the source's
standing hypothesis and is not read by the body. It makes
`Skeleton C` a commutative monoid (`Skeleton.instCommMonoid`), and `Pic C` is a `CommGroup`
through `Units.instCommGroupUnits`. The classes live in `Type u`, the universe of the objects of
`C`; `v` is the universe of its morphisms.

Not claimed:
* Smallness. `Pic C : Type u` exists for every `C`. The source's proviso that the invertible
  objects form a set is a smallness statement about `Pic C`
  (`Small.{w} (Pic (ModuleCat.{w} R))` for `C = ModuleCat.{w} R`), which is not part of this
  definition.
* The ∞-categorical clause. For a symmetric monoidal ∞-category `C` the source sets
  `Pic(C) := Pic(Ho C)`. No declaration is made for it here: it is this `Pic` applied to the
  homotopy category once that category carries its symmetric monoidal structure, which neither
  Mathlib nor this module provides.
* No map sending an invertible object to its class and no functoriality in `C` are declared.

Regime: the source assumes that the collection of invertible objects forms a set; here
`Pic C : Type u` exists for every `C`, with no smallness hypothesis; recovered by adding the
separate hypothesis `Small.{w} (Pic C)` for the universe `w` of sets, which has content only when
`w` lies below `u` (as for `C = ModuleCat.{w} R`, where `u = w + 1`), since `Small.{u} (Pic C)`
always holds (`small_self`).

See more: Barthel–Beaudry, *Chromatic structures in stable homotopy theory*, §6.2, unnumbered
  definition (p. 51).
Catalogue: ht-def-picard-group. -/
@[nolint unusedArguments]
abbrev Pic [SymmetricCategory C] : Type u :=
  (Skeleton C)ˣ

end PicardGroup

end MonoidalCategory

end CategoryTheory
