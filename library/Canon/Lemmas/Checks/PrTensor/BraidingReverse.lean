/-
The braiding reverse of a braided tensor category is its opposite for the order of tensor products.
-/
import Canon.PrTensor.MultiplicationOpposite

/-!
# The braiding reverse and the multiplication opposite

A braided tensor category has two opposites: the braiding may be reversed, and the tensor product
may be taken in the other order. The two agree.

## Main statements

* `Checks.exists_braided_bop_mulOpposite`: the multiplication opposite of `A`, with the inverse of
  the braiding of `A` as its braiding, is braided equivalent to the braiding reverse of `A`.
-/

open CategoryTheory MonoidalCategory PrTensor

namespace Checks

universe v u

section

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The inverse of the braiding is a braiding of the reversed tensor product. -/
@[instance_reducible]
def reverseMonoidalBraiding :
    @BraidedCategory C _ (PrTensorLemmas.reverseMonoidal C) :=
  @BraidedCategory.mk C _ (PrTensorLemmas.reverseMonoidal C) (fun x y => (β_ x y).symm)
    (fun x _ _ f => by
      change f ▷ x ≫ (β_ x _).inv = (β_ x _).inv ≫ x ◁ f
      simp)
    (fun f z => by
      change z ◁ f ≫ (β_ _ z).inv = (β_ _ z).inv ≫ f ▷ z
      simp)
    (fun x y z => by
      change (α_ z y x).inv ≫ (β_ x (z ⊗ y)).inv ≫ (α_ x z y).inv =
        z ◁ (β_ x y).inv ≫ (α_ z x y).inv ≫ (β_ x z).inv ▷ y
      simp)
    (fun x y z => by
      change (α_ z y x).hom ≫ (β_ (y ⊗ x) z).inv ≫ (α_ y x z).hom =
        (β_ y z).inv ▷ x ≫ (α_ y z x).hom ≫ y ◁ (β_ x z).inv
      simp)

/-- The identity functor, from a braided category to the same category with the reversed tensor
product, is monoidal: the inverse of the braiding compares the two tensor products. -/
@[instance_reducible]
def toReverseMonoidal :
    @Functor.Monoidal C _ _ C _ (PrTensorLemmas.reverseMonoidal C) (𝟭 C) :=
  @Functor.CoreMonoidal.toMonoidal C _ _ C _ (PrTensorLemmas.reverseMonoidal C) (𝟭 C)
    (@Functor.CoreMonoidal.mk C _ _ C _ (PrTensorLemmas.reverseMonoidal C) (𝟭 C) (Iso.refl _)
      (fun x y => (β_ x y).symm)
      (fun f z => by
        change z ◁ f ≫ (β_ _ z).inv = (β_ _ z).inv ≫ f ▷ z
        simp)
      (fun z f => by
        change f ▷ z ≫ (β_ z _).inv = (β_ z _).inv ≫ z ◁ f
        simp)
      (fun x y z => by
        change z ◁ (β_ x y).inv ≫ (β_ (x ⊗ y) z).inv ≫ (α_ x y z).hom =
          (α_ z y x).inv ≫ (β_ y z).inv ▷ x ≫ (β_ x (y ⊗ z)).inv
        have h : (α_ z y x).inv ≫ (β_ y z).inv ▷ x ≫ (α_ y z x).hom ≫ y ◁ (β_ x z).inv ≫
            (α_ y x z).inv ≫ (β_ x y).inv ▷ z ≫ (α_ x y z).hom =
              z ◁ (β_ x y).inv ≫ (α_ z x y).inv ≫ (β_ x z).inv ▷ y ≫ (α_ x z y).hom ≫
                x ◁ (β_ y z).inv :=
          @BraidedCategory.yang_baxter C _ _ (reverseBraiding C) z y x
        simp [h])
      (fun x => by
        change (ρ_ x).hom = x ◁ 𝟙 (𝟙_ C) ≫ (β_ (𝟙_ C) x).inv ≫ (λ_ x).hom
        simp)
      (fun x => by
        change (λ_ x).hom = 𝟙 (𝟙_ C) ▷ x ≫ (β_ x (𝟙_ C)).inv ≫ (ρ_ x).hom
        simp))

end

variable {k : Type u} [Field k]

/-- The multiplication opposite of a braided tensor category `A` has a braiding that is the inverse
of the braiding of `A`, from `y ⊗ x` to `x ⊗ y`. With it the multiplication opposite is braided
equivalent to the braiding reverse of `A`, by the identity on objects. -/
theorem exists_braided_bop_mulOpposite (A : BrTensCat k) :
    ∃ b : BraidedCategory A.toTensCat.mulOpposite.carrier,
      (∀ x y : A.carrier, (b.braiding (A.toTensCat.toMulOpposite.obj x)
        (A.toTensCat.toMulOpposite.obj y)).hom = A.toTensCat.toMulOpposite.map (β_ x y).inv) ∧
      ∃ (F : A.bop.carrier ⥤ A.toTensCat.mulOpposite.carrier) (_ : F.Braided),
        F.IsEquivalence ∧ ∀ x : A.carrier, F.obj x = A.toTensCat.toMulOpposite.obj x := by
  let b : BraidedCategory A.toTensCat.mulOpposite.carrier := reverseMonoidalBraiding A.carrier
  let F : A.bop.carrier ⥤ A.toTensCat.mulOpposite.carrier := A.toTensCat.toMulOpposite
  let m : F.Monoidal := toReverseMonoidal A.carrier
  exact ⟨b, fun _ _ => rfl, F, { toMonoidal := m, braided := fun x y => rfl },
    inferInstanceAs (𝟭 A.carrier).IsEquivalence, fun _ => rfl⟩

end Checks
