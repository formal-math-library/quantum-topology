/-
The mapping class group of an extended surface.
-/
import Canon.Bordism.ExtendedMorphism
import Canon.Bordism.ParametrizedSurface
import Canon.Lemmas.Bordism.ExtendedMorphismLaws
import Canon.Lemmas.FurtherTheory.Bordism.ParametrizedMorphismLaws
import Mathlib.Algebra.Category.Grp.Basic

/-!
# The mapping class group of an extended surface

In Walker's treatment of the invariants of Witten, Reshetikhin and Turaev, a surface carries a
Lagrangian subspace of its first homology, and its mapping classes come with an integer.  The
integers do not simply add up when two such pairs are composed: the composite receives Wall's triple
index of three Lagrangian subspaces.  The pairs form a group, a central extension by the integers of
the mapping class group of the surface.

## Main definitions

* `BordismB.ExtendedSurface.extendedMappingClassGroup Y`: the extended mapping class group of the
  extended surface `Y`.
* `FurtherTheory.parametrizedMappingClassGroup S`: the same group for a surface `S` with
  parametrised boundary, such as the disc, the annulus or the pair of pants.

The pairs are the extended morphisms of `Y` to itself, and their product
`BordismB.ExtendedSurface.extendedMul` is the composition `BordismB.ExtendedMorphism.comp`.  So the
group laws are the laws of that composition, proved in `Canon.Lemmas.Bordism.ExtendedMorphismLaws`;
associativity is the cocycle identity of Wall's triple index.  A closed extended surface is a
surface with parametrised boundary without circles, and forgetting smoothness is then a homomorphism
of the two groups.
-/

noncomputable section

namespace BordismB

namespace ExtendedSurface

open ClosedOrientedManifold

/-- The product `(g, m) (f, n) = (g f, m + n + σ((g f)_* L, g_* L, L))` of two pairs of a mapping
class of the extended surface `(Y, L)` and an integer, where `σ` is Wall's triple index. -/
def extendedMul (Y : ExtendedSurface) (g f : IsotopyClass Y.surface Y.surface × ℤ) :
    IsotopyClass Y.surface Y.surface × ℤ :=
  (g.1.comp f.1, g.2 + f.2 + Y.wallIndex ((g.1.comp f.1).push Y.lagrangian)
    (g.1.push Y.lagrangian) Y.lagrangian (Y.intersectionForm_push_apply_eq_zero _)
    (Y.intersectionForm_push_apply_eq_zero _) Y.intersectionForm_apply_eq_zero)

/-- The product of pairs is associative. -/
theorem extendedMul_assoc (Y : ExtendedSurface) (h g f : IsotopyClass Y.surface Y.surface × ℤ) :
    Y.extendedMul (Y.extendedMul h g) f = Y.extendedMul h (Y.extendedMul g f) :=
  ExtendedMorphism.assoc (Y₁ := Y) (Y₂ := Y) (Y₃ := Y) (Y₄ := Y) h g f

/-- The pair `(id, 0)` is a left unit. -/
theorem one_extendedMul (Y : ExtendedSurface) (f : IsotopyClass Y.surface Y.surface × ℤ) :
    Y.extendedMul (IsotopyClass.id Y.surface, 0) f = f :=
  ExtendedMorphism.id_comp (Y₁ := Y) (Y₂ := Y) f

/-- The pair `(id, 0)` is a right unit. -/
theorem extendedMul_one (Y : ExtendedSurface) (f : IsotopyClass Y.surface Y.surface × ℤ) :
    Y.extendedMul f (IsotopyClass.id Y.surface, 0) = f :=
  ExtendedMorphism.comp_id (Y₁ := Y) (Y₂ := Y) f

/-- The pair `(f⁻¹, -n)` is a left inverse of `(f, n)`. -/
theorem inv_extendedMul (Y : ExtendedSurface) (f : IsotopyClass Y.surface Y.surface × ℤ) :
    Y.extendedMul (f.1.inv, -f.2) f = (IsotopyClass.id Y.surface, 0) :=
  ExtendedMorphism.inv_comp (Y₁ := Y) (Y₂ := Y) f

/-- The **extended mapping class group** of an extended surface `(Y, L)`: the pairs `(f, n)` of an
isotopy class `f` of orientation-preserving diffeomorphisms of `Y` onto itself and an integer `n`,
the weight of the mapping cylinder of `f`, with the product

`(f₂, n₂) * (f₁, n₁) = (f₂ f₁, n₂ + n₁ + σ((f₂ f₁)_* L, (f₂)_* L, L))`,

where `σ` is Wall's triple index for the intersection form of `Y`; this is the gluing of weighted
mapping cylinders (`BordismB.ExtendedBordismB.IsGluing.mul_mappingCylinder`).  The unit is the class
of the identity with the integer `0`, and the inverse of `(f, n)` is `(f⁻¹, -n)`.  Mapping cylinders
of diffeomorphisms are equivalent exactly when the diffeomorphisms are isotopic
(`BordismB.isotopic_iff_equiv_mappingCylinder`).

See more: gilmer-masbaum-integral-lattices-tqft p.25
See more: standard textbooks
See more: standard textbooks
Convention: closed smooth surfaces without coloured points; `(f, n)` is the mapping cylinder of `f` with weight `n`; the weight of `g * f`, `f` followed by `g`, adds `+σ(g f L, g L, L)`, `σ` Wall's triple index; diffeomorphisms up to smooth isotopy; `f_* L` lies in real cohomology, by Poincaré duality; sources differ in sign: this is Walker's (Andersen and Ueno's integer is `-n`). -/
def extendedMappingClassGroup (Y : ExtendedSurface) : GrpCat where
  carrier := IsotopyClass Y.surface Y.surface × ℤ
  str :=
    { mul := Y.extendedMul
      mul_assoc := Y.extendedMul_assoc
      one := (IsotopyClass.id Y.surface, 0)
      one_mul := Y.one_extendedMul
      mul_one := Y.extendedMul_one
      inv := fun f => (f.1.inv, -f.2)
      inv_mul_cancel := Y.inv_extendedMul }

end ExtendedSurface

end BordismB

namespace FurtherTheory

open BordismB BordismB.ParametrizedSurface

/-- The **mapping class group** `M(Σ)` of an extended surface `Σ` with parametrised boundary:
the morphisms from `Σ` to itself under their composition.  An element is an isotopy class of
orientation-preserving homeomorphisms, permuting the circles with their parametrisations, and
an integer; the unit is `(id, 0)` and the inverse of `(f, n)` is `(f⁻¹, -n)`.

See more: standard textbooks
Convention: the morphisms and their composition are those of `BordismB.ParametrizedSurface.Morphism`, with its conventions; `g * f` is `f` followed by `g`; the group is not an instance. -/
@[reducible] def parametrizedMappingClassGroup (S : ParametrizedSurface) :
    Group (Morphism S S) where
  mul g f := g.comp f
  mul_assoc h g f := ParametrizedMorphism.comp_assoc h g f
  one := Morphism.id S
  one_mul f := ParametrizedMorphism.id_comp f
  mul_one f := ParametrizedMorphism.comp_id f
  inv f := ParametrizedMorphism.inverse f
  inv_mul_cancel f := ParametrizedMorphism.inverse_comp f

end FurtherTheory
