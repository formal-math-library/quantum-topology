import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism.Basic
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal

/-!
# Symmetric monoidal categories as symmetric monoidal bicategories

The bundled forms of `Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal`.

* `CategoryTheory.LocallyDiscrete.symMonBicat C`: the symmetric monoidal bicategory of a
  symmetric monoidal category `C`.
* `CategoryTheory.LocallyDiscrete.symmetricMonoidalHomomorphism F`: the symmetric monoidal
  homomorphism of a braided monoidal functor `F`; its underlying homomorphism is an equivalence
  of bicategories exactly when `F` is an equivalence of categories.
* `CategoryTheory.LocallyDiscrete.symmetricMonoidalTransformation τ`: the symmetric monoidal
  transformation of a monoidal natural transformation `τ`.
* For a homomorphism `f` of commutative monoids, seen as a braided functor between discrete
  categories, the underlying homomorphism of the homomorphism of `f` is an equivalence of
  bicategories exactly when `f` is bijective.
-/

universe v u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory MonoidalCategory

namespace CategoryTheory.LocallyDiscrete

/-- The symmetric monoidal bicategory `LocallyDiscrete C` of a symmetric monoidal category `C`:
the objects and morphisms of `C` with only identity 2-cells; tensor product, unit, associator,
unitors and braiding are those of `C`, and every structure 2-cell is an identity of `C`
(pentagon, triangles, hexagons, symmetry).

See more: schommer-pries-thesis-2d-extended-tqft p.185 -/
def symMonBicat (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] :
    SymMonBicat.{v, v, u} where
  carrier := LocallyDiscrete C
  monoidal := monoidalBicategory C
  sylleptic := (symmetricMonoidalBicategory C).toSyllepticMonoidalBicategory
  isSymmetric := (symmetricMonoidalBicategory C).symmetric

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]

section Functor

variable (F : C ⥤ D) [F.Braided]

/-- The symmetric monoidal homomorphism `LocallyDiscrete C → LocallyDiscrete D` of a braided
monoidal functor `F : C ⥤ D` between symmetric monoidal categories: the homomorphism is `F`,
the comparison `χ` is the tensorator `μ` of `F`, the unit comparison `ι` is its unit `ε`, and
the modifications `ω`, `γ`, `δ`, `u` are the associativity, the two unitalities and the braiding
compatibility of `F`.

See more: standard textbooks -/
def symmetricMonoidalHomomorphism :
    SymmetricMonoidalHomomorphism (symMonBicat C) (symMonBicat D) where
  __ := syllepticMonoidalHomomorphismData F
  hta1 := hta1 F
  hta2 := hta2 F
  bha1 := bha1 F
  bha2 := bha2 F

/-- On objects, the symmetric monoidal homomorphism of a braided monoidal functor `F` is `F`. -/
@[simp]
theorem symmetricMonoidalHomomorphism_obj_as (X : LocallyDiscrete C) :
    ((symmetricMonoidalHomomorphism F).obj X).as = F.obj X.as := rfl

/-- On 1-morphisms, the symmetric monoidal homomorphism of a braided monoidal functor `F` is `F`. -/
@[simp]
theorem symmetricMonoidalHomomorphism_map_as {X Y : LocallyDiscrete C} (f : X ⟶ Y) :
    ((symmetricMonoidalHomomorphism F).map f).as = F.map f.as := rfl

/-- On locally discrete bicategories, the underlying homomorphism of the homomorphism of a
braided functor is an equivalence of bicategories exactly when the functor is an equivalence of
categories. -/
theorem symmetricMonoidalHomomorphism_isBiequivalence_iff :
    (symmetricMonoidalHomomorphism F).toPseudofunctor.IsBiequivalence ↔ F.IsEquivalence :=
  toPseudofunctor_isBiequivalence_iff F

end Functor

section Transformation

variable {F G : C ⥤ D} [F.Braided] [G.Braided] (τ : F ⟶ G) [NatTrans.IsMonoidal τ]

/-- The symmetric monoidal transformation of a monoidal natural transformation `τ : F ⟶ G`
between braided monoidal functors: its components are those of `τ`, and the modifications `Π`
and `M` are the compatibilities of `τ` with the tensorators and with the units.

See more: standard textbooks -/
def symmetricMonoidalTransformation :
    SymmetricMonoidalTransformation (symmetricMonoidalHomomorphism F)
      (symmetricMonoidalHomomorphism G) where
  __ := braidedMonoidalTransformationData τ
  mbta1 := mbta1 τ
  mbta2 := mbta2 τ
  mbta3 := mbta3 τ

/-- The components of the symmetric monoidal transformation of a monoidal natural transformation `τ`
are those of `τ`. -/
@[simp]
theorem symmetricMonoidalTransformation_app_as (X : LocallyDiscrete C) :
    ((symmetricMonoidalTransformation τ).app X).as = τ.app X.as := rfl

end Transformation

section CommMonoid

variable {M N : Type u} [CommMonoid M] [CommMonoid N]

attribute [local instance] discreteSymmetricCategory

/-- The underlying homomorphism of the symmetric monoidal homomorphism of a homomorphism
`f : M →* N` of commutative monoids, between the symmetric monoidal bicategories of the discrete
categories of `M` and `N`, is an equivalence of bicategories exactly when `f` is bijective. -/
theorem symmetricMonoidalHomomorphism_monoidalFunctor_isBiequivalence_iff (f : M →* N) :
    (symmetricMonoidalHomomorphism (Discrete.monoidalFunctor f)).toPseudofunctor.IsBiequivalence ↔
      Function.Bijective f :=
  (symmetricMonoidalHomomorphism_isBiequivalence_iff _).trans
    (monoidalFunctor_isEquivalence_iff f)

/-- A symmetric monoidal homomorphism whose underlying homomorphism is not an equivalence of
bicategories: the one of the trivial homomorphism `Multiplicative ℕ →* Multiplicative ℕ`, which
is not injective. -/
theorem symmetricMonoidalHomomorphism_one_not_isBiequivalence :
    ¬ (symmetricMonoidalHomomorphism (Discrete.monoidalFunctor
      (1 : Multiplicative ℕ →* Multiplicative ℕ))).toPseudofunctor.IsBiequivalence := by
  rw [symmetricMonoidalHomomorphism_monoidalFunctor_isBiequivalence_iff]
  intro h
  have h01 : Multiplicative.ofAdd (0 : ℕ) = Multiplicative.ofAdd 1 := h.1 rfl
  exact absurd (Multiplicative.ofAdd.injective h01) (by decide)

end CommMonoid

end CategoryTheory.LocallyDiscrete
