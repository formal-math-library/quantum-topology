/-
Homomorphisms out of a presented symmetric monoidal bicategory with given values on the
generators.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval
import Canon.CategoryTheory.Bicategory.Monoidal.StrictHomomorphism

/-!
# Homomorphisms with given values on generators

* `BordismPresentation.CarriesTo Z κ φ`: the homomorphism `Z` is strict and has, on the cells
  which the model `κ` of a presentation gives, the values which the model `φ` gives.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ u

open CategoryTheory Bicategory

namespace BordismPresentation

variable {P : SymmetricMonoidalPresentation.{u}} {M : SymMonBicat.{w₁, v₁, u₁}}
  {N : SymMonBicat.{w₂, v₂, u₂}}

/-- The symmetric monoidal homomorphism `Z : M → N` *carries* the model `κ` of `P` in `M` *to*
the model `φ` of `P` in `N`: it is strict, and it sends each generating object, generating
1-morphism and generating 2-morphism of `P`, as `κ` finds it in `M`, to the value which `φ`
assigns to it, the source and the target of a generating 2-morphism going to its source and its
target.  On words and on composites of 1-morphisms nothing further is asked.  For `M` generated
by `P` through `κ` this is to be a strict homomorphism with that assignment of generators.

See more: bdsv-modular-categories-bordism p.8
See more: schommer-pries-thesis-2d-extended-tqft p.177
Convention: `χ`, `ι` of a strict `Z` are identities, so values compare on the nose, by heterogeneous equality where ends agree only by earlier clauses; ends of generating 2-morphisms are matched explicitly, as strictness leaves inverses of structure 1-cells free; ends of generating 1-morphisms follow from it. -/
structure CarriesTo (Z : SymmetricMonoidalHomomorphism M N) (κ : P.Model M) (φ : P.Model N) :
    Prop where
  /-- The homomorphism is strict. -/
  strict : Z.IsStrict
  /-- The generating objects go to their values. -/
  obj (x : P.gen₀) : Z.obj (κ.obj x) = φ.obj x
  /-- The generating 1-morphisms go to their values. -/
  hom {a b : FreeMonoidalCategory P.gen₀} (x : P.gen₁ a b) : Z.map (κ.hom x) ≍ φ.hom x
  /-- The source of a generating 2-morphism goes to its source. -/
  source {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (x : P.gen₂ f g) : Z.map (κ.sentence f) ≍ φ.sentence f
  /-- The target of a generating 2-morphism goes to its target. -/
  target {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (x : P.gen₂ f g) : Z.map (κ.sentence g) ≍ φ.sentence g
  /-- The generating 2-morphisms go to their values. -/
  hom₂ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (x : P.gen₂ f g) : Z.map₂ (κ.hom₂ x) ≍ φ.hom₂ x

end BordismPresentation
