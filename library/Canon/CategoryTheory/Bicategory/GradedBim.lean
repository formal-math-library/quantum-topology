import Canon.Algebra.Module.GradedModule.Basic
import Canon.Lemmas.Bimod.Biproducts
import Canon.Lemmas.Bimod.MonoidalLinear
import Canon.Lemmas.CategoryTheory.GradedModuleObject
import Mathlib.CategoryTheory.Monoidal.Bimod

/-!
# The bicategory `Bim` of graded rings and graded bimodules

A graded ring is a monoid object of the monoidal category of `ℤ`-graded abelian groups, and a
graded bimodule over two graded rings is a bimodule object there. Mathlib's bicategory of monoid
objects and bimodule objects, applied to this category, is the bicategory `Bim`.

* `GradedBim`: the type of graded rings, the objects of `Bim`.
* `GradedBim.bicategory`: the bicategory. A 1-morphism `R ⟶ S` is a graded `(R, S)`-bimodule, a
  2-morphism is a homomorphism of bimodules that preserves the degree, the composite of
  `N : R ⟶ S` and `M : S ⟶ T` is `N ⊗_S M`, and the identity of `R` is `R`.
* `GradedBim.homPreadditive`, `GradedBim.hasFiniteBiproducts_hom`: the categories `R ⟶ S` are
  additive.
* `GradedBim.whiskerLeft_add`, `GradedBim.add_whiskerRight`: composition is additive in each
  variable.
-/

open CategoryTheory Limits

namespace CategoryTheory

/-- The graded rings, which are the objects of the bicategory `Bim`. A graded ring `R` is a
monoid object of the monoidal category of `ℤ`-graded abelian groups, whose tensor product is
`(X ⊗ Y)_n = ⨁_{i + j = n} X_i ⊗ Y_j` and whose unit is `ℤ` in degree `0`: abelian groups
`R.X n` for `n : ℤ`, with an associative product `R_i ⊗ R_j ⟶ R_{i + j}` and a unit, which lies
in degree `0`.

Convention: this type is the objects of `Bim`, the graded rings, taken in `Type` and graded by `ℤ`; the graded bimodules, their maps of degree zero, the composition `N ⊗_S M`, the identities, associator and unitors are the instance `GradedBim.bicategory`, the sums of maps `GradedBim.homPreadditive`.

See more: lauda-categorification-quantum-sl2 p.26; lauda-categorification-quantum-sl2 p.26 -/
def GradedBim : Type 1 :=
  Mon (GradedModuleCat.{0, 0} ℤ)

namespace GradedBim

/-- The bicategory `Bim`. Its objects are the graded rings. A 1-morphism `R ⟶ S` is a graded
`(R, S)`-bimodule: a `ℤ`-graded abelian group with a left action of `R` and a right action of
`S` that commute. A 2-morphism is a map of graded abelian groups, so of degree zero, that
commutes with both actions. The composite of `N : R ⟶ S` and `M : S ⟶ T` is the tensor product
`N ⊗_S M` over the middle ring, the coequalizer of the two maps `N ⊗ S ⊗ M ⟶ N ⊗ M`, and the
identity of `R` is `R` as a bimodule over itself. The associator and the unitors are the
canonical isomorphisms `(N ⊗_S M) ⊗_T P ≅ N ⊗_S (M ⊗_T P)`, `R ⊗_R N ≅ N` and `N ⊗_S S ≅ N`.

Convention: graded rings are taken in `Type`; additivity is a property of this bicategory and is stated apart: sums of 2-morphisms are `GradedBim.homPreadditive`, direct sums `GradedBim.hasFiniteBiproducts_hom`, additivity of composition `GradedBim.whiskerLeft_add` and `GradedBim.add_whiskerRight`.

See more: lauda-categorification-quantum-sl2 p.26; lauda-categorification-quantum-sl2 p.26 -/
noncomputable instance bicategory : Bicategory GradedBim :=
  Bimod.monBicategory

open Bicategory

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive
  GradedModuleObject.monoidalPreadditive GradedModuleObject.hasFiniteBiproducts
  Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive

/-- The graded `(R, S)`-bimodules form a preadditive category: two homomorphisms of bimodules
are added degree by degree, as maps of abelian groups. -/
noncomputable instance homPreadditive (R S : GradedBim) : Preadditive (R ⟶ S) :=
  Bimod.bimodPreadditive

/-- The graded `(R, S)`-bimodules have a zero object and finite direct sums, computed degree by
degree; with `GradedBim.homPreadditive` they form an additive category. -/
instance hasFiniteBiproducts_hom (R S : GradedBim) : HasFiniteBiproducts (R ⟶ S) :=
  TensorCat.Bimod.hasFiniteBiproducts

/-- Composition in `Bim` is additive in the second variable: `N ⊗_S (f + g) = N ⊗_S f + N ⊗_S g`
for homomorphisms `f`, `g` of graded `(S, T)`-bimodules. -/
theorem whiskerLeft_add {R S T : GradedBim} (N : R ⟶ S) {M M' : S ⟶ T} (f g : M ⟶ M') :
    N ◁ (f + g) = N ◁ f + N ◁ g :=
  Bimod.whiskerLeft_add N f g

/-- Composition in `Bim` is additive in the first variable: `(f + g) ⊗_S M = f ⊗_S M + g ⊗_S M`
for homomorphisms `f`, `g` of graded `(R, S)`-bimodules. -/
theorem add_whiskerRight {R S T : GradedBim} {N N' : R ⟶ S} (f g : N ⟶ N') (M : S ⟶ T) :
    (f + g) ▷ M = f ▷ M + g ▷ M :=
  Bimod.add_whiskerRight f g M

end GradedBim

end CategoryTheory
