/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/FiberedCategory/Fibered.lean
  Copyright (c) 2024 Paul Lezeau. Authors: Paul Lezeau, Calle Sönne
-/
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
import Mathlib.CategoryTheory.FiberedCategory.Fibered
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

/-!
# Algebraic stacks as categories fibred in groupoids

A stack in groupoids on schemes over a base `B` is given by a category with a projection to
schemes over `B`. An object `x` over a scheme `U` is the same as a morphism from `U` to the
stack, and the fibre product of two such morphisms, given by `x` and `t`, is represented by a
scheme exactly when `x` and `t` have a product in the total category.

## Main definitions

* `CategoryTheory.Functor.IsFiberedInGroupoids`: categories fibred in groupoids.
* `CategoryTheory.Functor.IsStackInGroupoids`: descent of objects and isomorphisms.
* `CategoryTheory.Functor.IsSchematicAt`: the morphism given by an object is representable by
  schemes and has a given property.
* `CategoryTheory.Functor.HasSchematicDiagonal`: the diagonal is representable by schemes and has
  a given property.
* `CategoryTheory.Functor.IsAlgebraicStack`, `CategoryTheory.Functor.IsLocallyOfFiniteType`,
  `CategoryTheory.Functor.IsSmoothOfDimension`.
-/

noncomputable section

universe w v w' v' u

open CategoryTheory Limits AlgebraicGeometry

namespace CategoryTheory.Functor

section General

variable {𝒮 : Type w'} [Category.{v'} 𝒮] {𝒳 : Type w} [Category.{v} 𝒳]

/-- A functor `p` makes its source a category **fibred in groupoids** over its target: every map
into `p a` has a lift with target `a`, and every map of the source is strongly cartesian, that
is, the lifts are unique up to a unique isomorphism.

See more: standard notion (Stacks Project, Tag 003T) -/
class IsFiberedInGroupoids (p : 𝒳 ⥤ 𝒮) : Prop where
  /-- Every map into the image of an object lifts. -/
  exists_lift {a : 𝒳} {R : 𝒮} (f : R ⟶ p.obj a) : ∃ (b : 𝒳) (φ : b ⟶ a), p.IsHomLift f φ
  /-- Every map is strongly cartesian. -/
  isStronglyCartesian {a b : 𝒳} (φ : a ⟶ b) : p.IsStronglyCartesian (p.map φ) φ

variable (p : 𝒳 ⥤ 𝒮)

instance isStronglyCartesian_of_isFiberedInGroupoids [p.IsFiberedInGroupoids] {R S : 𝒮}
    (f : R ⟶ S) {a b : 𝒳} (φ : a ⟶ b) [p.IsHomLift f φ] : p.IsStronglyCartesian f φ := by
  subst_hom_lift p f φ
  exact IsFiberedInGroupoids.isStronglyCartesian φ

instance [p.IsFiberedInGroupoids] : p.IsFibered :=
  IsFibered.of_exists_isStronglyCartesian fun a _ f => by
    obtain ⟨b, φ, hφ⟩ := IsFiberedInGroupoids.exists_lift (p := p) f
    exact ⟨b, φ, inferInstance⟩

/-- A sieve on `S`, as a category over the base. -/
abbrev sieveBasedCategory {S : 𝒮} (R : Sieve S) : BasedCategory 𝒮 :=
  BasedCategory.ofFunctor R.arrows.diagram

/-- The inclusion of a sieve on `S` into the category of objects over `S`. -/
def sieveInclusion {S : 𝒮} (R : Sieve S) :
    BasedFunctor (sieveBasedCategory R) (BasedCategory.ofFunctor (Over.forget S)) where
  toFunctor := ObjectProperty.ι _

/-- Restriction of maps from `S` into the category `p` to a sieve on `S`: the target consists of
the descent data of objects relative to the sieve. -/
def restrictionFunctor {S : 𝒮} (R : Sieve S) :
    BasedFunctor (BasedCategory.ofFunctor (Over.forget S)) (BasedCategory.ofFunctor p) ⥤
      BasedFunctor (sieveBasedCategory R) (BasedCategory.ofFunctor p) where
  obj F := (sieveInclusion R).comp F
  map α := BasedCategory.whiskerLeft (sieveInclusion R) α

/-- A category fibred in groupoids is a **stack in groupoids** for a topology `J` if for every
covering sieve `R` of every object `S` restriction is an equivalence from the maps `S ⟶ p` (up
to equivalence, the objects over `S`) to the maps `R ⟶ p` (the descent data relative to `R`).

Original citation: Giraud, Cohomologie non abélienne.
See more: standard notion (Vistoli, Notes on Grothendieck topologies, fibered categories and descent theory,
arXiv:math/0412512, Proposition 4.14; Stacks Project, Tag 02ZI). -/
class IsStackInGroupoids (p : 𝒳 ⥤ 𝒮) (J : GrothendieckTopology 𝒮) : Prop
    extends IsFiberedInGroupoids p where
  /-- Isomorphisms and objects descend along covering sieves. -/
  isEquivalence_restriction {S : 𝒮} (R : Sieve S) (hR : R ∈ J S) :
    (p.restrictionFunctor R).IsEquivalence

end General

variable {B : Scheme.{u}} {𝒳 : Type w} [Category.{v} 𝒳] (p : 𝒳 ⥤ Over B)

/-- The morphism to the stack `p` given by an object `x` over a scheme is **representable by
schemes and has the property `P`**: for every object `t` over a scheme `T` the fibre product is a
scheme `W`, that is, `x` and `t` have a product `c` over some `W`, and the map `W ⟶ T` has the
property `P`.

Original citation: Laumon, Moret-Bailly, Champs algébriques.
See more: standard notion (Stacks Project, Tag 04ST and Tag 03YK; Edidin, Notes on the construction of the
moduli space of curves, arXiv:math/9805101, Definition 2.4; Wang, The moduli stack of G-bundles,
arXiv:1104.4828)
Convention: representable means representable by schemes. -/
def IsSchematicAt (P : MorphismProperty Scheme.{u}) (x : 𝒳) : Prop :=
  ∀ t : 𝒳, ∃ (c : 𝒳) (φ : c ⟶ x) (ψ : c ⟶ t),
    Nonempty (IsLimit (BinaryFan.mk φ ψ)) ∧ P (p.map ψ).left

/-- The **diagonal** of the stack `p` is representable by schemes and has the property `P`: for
two objects `a`, `b` over one scheme `T` the isomorphisms between their pullbacks are represented
by a scheme `W ⟶ T` with the property `P`. So there are maps from an object `c` over `W` to `a`
and to `b` lying over one map, and every such pair of maps factors uniquely through it.

Original citation: Laumon, Moret-Bailly, Champs algébriques.
See more: standard notion (Stacks Project, Tag 045G and Tag 03YK; Drinfeld, Gaitsgory, On some finiteness
questions for algebraic stacks, arXiv:1108.5351)
Convention: representable means representable by schemes. -/
def HasSchematicDiagonal (P : MorphismProperty Scheme.{u}) : Prop :=
  ∀ (a b : 𝒳) (h : p.obj a = p.obj b), ∃ (c : 𝒳) (φ : c ⟶ a) (ψ : c ⟶ b),
    p.map φ ≫ eqToHom h = p.map ψ ∧ P (p.map φ).left ∧
      ∀ (c' : 𝒳) (φ' : c' ⟶ a) (ψ' : c' ⟶ b), p.map φ' ≫ eqToHom h = p.map ψ' →
        ∃! χ : c' ⟶ c, χ ≫ φ = φ' ∧ χ ≫ ψ = ψ'

/-- An **algebraic stack** over `B`: a stack in groupoids for the étale topology on schemes over
`B` with representable diagonal and a smooth surjection from a scheme.

Original citation: Laumon, Moret-Bailly, Champs algébriques.
See more: standard notion (Stacks Project, Tag 076U; Gómez, Algebraic stacks, arXiv:math/9911199, Definition
2.22)
Convention: the stacks with schematic diagonal: representable means representable by schemes, and the diagonal need be neither separated nor quasi-compact; the other conditions are the usual ones. -/
class IsAlgebraicStack (p : 𝒳 ⥤ Over B) : Prop
    extends IsStackInGroupoids p (Scheme.etaleTopology.over B) where
  /-- The diagonal is representable. -/
  hasSchematicDiagonal : p.HasSchematicDiagonal ⊤
  /-- There is a smooth surjection from a scheme. -/
  exists_atlas : ∃ x : 𝒳, p.IsSchematicAt (@Smooth ⊓ @Surjective) x

/-- The stack `p` is **locally of finite type** over `B`: some smooth surjection onto it from a
scheme has a source locally of finite type over `B`.

Original citation: Laumon, Moret-Bailly, Champs algébriques.
See more: standard notion (Stacks Project, Tag 06FS and Tag 06FM) -/
def IsLocallyOfFiniteType : Prop :=
  ∃ x : 𝒳, p.IsSchematicAt (@Smooth ⊓ @Surjective) x ∧
    AlgebraicGeometry.LocallyOfFiniteType (p.obj x).hom

/-- The stack `p` is **smooth of dimension `d` at every point** over `B`: some smooth surjection
onto it from a scheme `U` is, near every point of `U`, smooth of some relative dimension `r`,
while `U` is smooth over `B` of relative dimension `n` there, and `n - r = d`.

Original citation: Laumon, Moret-Bailly, Champs algébriques.
See more: standard notion (Stacks Project, Tag 075U and Tag 0AFN; Gómez, Algebraic stacks, arXiv:math/9911199;
Sun, L-series of Artin stacks over finite fields, arXiv:1008.3689)
Convention: the dimension is relative to `B`, so it is the absolute one over a field, and it may be negative. -/
def IsSmoothOfDimension (d : ℤ) : Prop :=
  ∃ x : 𝒳, p.IsSchematicAt (@Smooth ⊓ @Surjective) x ∧
    ∀ u : (p.obj x).left, ∃ (x' : 𝒳) (j : x' ⟶ x) (r n : ℕ),
      IsOpenImmersion (p.map j).left ∧ u ∈ Set.range (p.map j).left ∧
        p.IsSchematicAt (@SmoothOfRelativeDimension r) x' ∧
          SmoothOfRelativeDimension n (p.obj x').hom ∧ (n : ℤ) - r = d

end CategoryTheory.Functor
