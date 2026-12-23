/-
The cells of a braided linear category give back its braided monoidal structure.
-/
import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory
import Canon.Lemmas.DelignePseudomonoid.BalancedModel
import Canon.Lemmas.DelignePseudomonoid.IdentityImage

/-!
# The braided category of the cells of a braided category

* `DeligneSymMonBicat.BraidedCells.isBraidedEquivalenceOf_refl`: the identity of `A` is a
  braided monoidal equivalence for the structure which the cells of `A` give.
* `DeligneSymMonBicat.BraidedCells.isBalancedCategoryOfImage_idHom`: a balanced category is the
  balanced category of the image of its pseudomonoid under the identity homomorphism.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A] [BraidedCategory A]
  (K : V.BraidedCells A)

/-- The associativity isomorphism which the cells give is that of `A`, read through `μ`. -/
theorem BraidedCells.assocObj_eq (x y z : A) :
    V.assocObj K.m K.α x y z = K.assocIso x y z := by
  ext
  simp [assocObj, K.appIso_assoc]

/-- The left unit isomorphism which the cells give is that of `A`, read through `μ`. -/
theorem BraidedCells.leftUnitObj_eq (x : A) :
    V.leftUnitObj K.m K.e K.l x = K.leftUnitIso x := by
  ext
  simp [leftUnitObj, K.appIso_leftUnit]

/-- The right unit isomorphism which the cells give is that of `A`, read through `μ`. -/
theorem BraidedCells.rightUnitObj_eq (x : A) :
    V.rightUnitObj K.m K.e K.r x = K.rightUnitIso x := by
  ext
  simp [rightUnitObj, K.appIso_rightUnit]

/-- The braiding isomorphism which the cells give is that of `A`, read through `μ`. -/
theorem BraidedCells.braidObj_eq (x y : A) : V.braidObj K.m K.c x y = K.braidIso x y := by
  ext
  simp [braidObj, K.appIso_braid]

/-- The identity of `A` is a braided monoidal equivalence for the structure which the cells of
`A` give to the category `A`. -/
theorem BraidedCells.isBraidedEquivalenceOf_refl :
    V.IsBraidedEquivalenceOf K.m K.e K.α K.l K.r K.c
      (CategoryTheory.Equivalence.refl (C := A.carrier)) := by
  refine ⟨inferInstanceAs (𝟭 A.carrier).Additive, inferInstanceAs ((𝟭 A.carrier).Linear k),
    K.μ, K.ν, fun f g => K.μ_natural f g, fun X Y W => ?_, fun X => ?_, fun X => ?_,
    fun X Y => ?_⟩
  · change (α_ X Y W).hom ≫ (K.μ X (Y ⊗ W)).hom ≫ K.mulMap (𝟙 X) (K.μ Y W).hom =
      (K.μ (X ⊗ Y) W).hom ≫ K.mulMap (K.μ X Y).hom (𝟙 W) ≫ (V.assocObj K.m K.α X Y W).hom
    simp [K.assocObj_eq, K.assocIso_hom, K.mulMap_eq]
  · change (λ_ X).hom = (K.μ (𝟙_ A.carrier) X).hom ≫ K.mulMap K.ν.hom (𝟙 X) ≫
      (V.leftUnitObj K.m K.e K.l X).hom
    simp [K.leftUnitObj_eq, leftUnitIso, pureIso, K.mulMap_eq]
  · change (ρ_ X).hom = (K.μ X (𝟙_ A.carrier)).hom ≫ K.mulMap (𝟙 X) K.ν.hom ≫
      (V.rightUnitObj K.m K.e K.r X).hom
    simp [K.rightUnitObj_eq, rightUnitIso, pureIso, K.mulMap_eq]
  · change (β_ X Y).hom ≫ (K.μ Y X).hom = (K.μ X Y).hom ≫ (V.braidObj K.m K.c X Y).hom
    simp [K.braidObj_eq, braidIso]

variable {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hθ : TensorCat.IsTwist θ)

/-- A balanced category is the balanced category of the image of its pseudomonoid under the
identity homomorphism. -/
theorem BraidedCells.isBalancedCategoryOfImage_idHom :
    V.IsBalancedCategoryOfImage (SymMonBicat.idHom V.toSymMonBicat) (K.balancedPseudomonoid hθ)
      A.carrier θ := by
  let P : Pseudomonoid V.monoidal := (K.balancedPseudomonoid hθ).toPseudomonoid
  refine ⟨hθ, CategoryTheory.Equivalence.refl (C := A.carrier),
    inferInstanceAs (𝟭 A.carrier).Additive, inferInstanceAs ((𝟭 A.carrier).Linear k), ?_, fun X =>
    (V.appIso_mapTwist_id (twistCell θ) X).symm⟩
  obtain ⟨h₀, h₁, τ, ε, hnat, hassoc, hleft, hright, hbraid⟩ := K.isBraidedEquivalenceOf_refl
  refine ⟨h₀, h₁, τ, ε, hnat, fun X Y W => ?_, fun X => ?_, fun X => ?_, fun X Y => ?_⟩
  · exact (hassoc X Y W).trans (congrArg (fun t => (τ (X ⊗ Y) W).hom ≫
      V.mulHom K.m (τ X Y).hom (𝟙 W) ≫ t) (V.assocObj_id P X Y W).symm)
  · exact (hleft X).trans (congrArg (fun t => (τ (𝟙_ A.carrier) X).hom ≫
      V.mulHom K.m ε.hom (𝟙 X) ≫ t) (V.leftUnitObj_id P X).symm)
  · exact (hright X).trans (congrArg (fun t => (τ X (𝟙_ A.carrier)).hom ≫
      V.mulHom K.m (𝟙 X) ε.hom ≫ t) (V.rightUnitObj_id P X).symm)
  · exact (hbraid X Y).trans (congrArg (fun t => (τ X Y).hom ≫ t) (V.braidObj_id K.c X Y).symm)

end CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
