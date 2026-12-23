import Canon.TensorCat.Basic
import Canon.TensorCat.Centralizer
import Canon.TensorCat.DrinfeldCenter
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Witt equivalence over a symmetric multifusion category

Let `E` be a symmetric multifusion category.  A braided multifusion category is nondegenerate over
`E` when its Müger centre is identified with `E`.  A Witt equivalence over `E` between two of them
is a multifusion category on which both act centrally, such that `E` acts in one way and makes up
the whole centraliser of the two actions in the Drinfeld centre.

## Main definitions

* `TensorCat.IsNondegenerateOver k e`: the functor `e` identifies `E` with the Müger centre of a
  braided multifusion category.
* `TensorCat.IsWittEquivalenceOver k eA eB L R α`: the central actions `L` and `R` on a monoidal
  category are a Witt equivalence over `E`.
-/

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

/-- A braided functor `e : E ⥤ B` makes `B` an *`E`-nondegenerate braided multifusion category*
when `B` is multifusion and `e` is a linear equivalence of `E` with the Müger centre of `B`: it is
fully faithful, and its essential image is the class of transparent objects.

See more: dhjnppry-classification-fusion-2 p.31
Convention: `E` is any linear braided category; an equivalence with a Müger centre makes it symmetric and multifusion, as in the source. -/
structure IsNondegenerateOver (k : Type w) [Field k] {E : Type u} [Category.{v} E] [Preadditive E]
    [Linear k E] [MonoidalCategory E] [BraidedCategory E] {B : Type u₁} [Category.{v₁} B]
    [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] (e : E ⥤ B)
    [e.Braided] : Prop where
  /-- The category `B` is multifusion. -/
  isMultifusion : IsMultifusion k B
  /-- The functor is linear. -/
  linear : e.Additive ∧ e.Linear k
  /-- The functor is an equivalence with its image. -/
  fullyFaithful : e.Full ∧ e.Faithful
  /-- Its image is the Müger centre. -/
  essImage_eq : e.essImage = mugerCenter B

/-- Let `eA : E ⥤ A` and `eB : E ⥤ B` make the braided multifusion categories `A` and `B`
nondegenerate over `E`.  A *Witt equivalence over `E`* from `A` to `B` is a multifusion category `C`
with a braided functor `A ⊠ B^rev ⟶ Z(C)` to its Drinfeld centre that factors through
`A ⊠_E B^rev` and has centraliser `E`.  Here

* the functor is given by its restrictions `L` and `R`: linear functors from `A` and `B` to `Z(C)`,
  braided for the braiding of `A` and the reversed braiding of `B`, whose images centralise each
  other;
* it factors through `A ⊠_E B^rev` by the monoidal isomorphism `α` between the two functors that it
  gives from `E` to `Z(C)`;
* this functor from `E` is an equivalence with the centraliser in `Z(C)` of the images of `A` and
  `B`, which is that of the image of either product.

See more: dhjnppry-classification-fusion-2 p.31
See more: dhjnppry-classification-fusion-2 p.55
Convention: the functor on `A ⊠ B^rev` is given on the two factors, by the universal property of the product, and the factorisation by the identification of the two functors from `E`, as on p.55; `eA` and `eB` may be any monoidal functors. -/
structure IsWittEquivalenceOver (k : Type w) [Field k] {E : Type u} [Category.{v} E]
    [MonoidalCategory E] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [BraidedCategory A] {B : Type u₂} [Category.{v₂} B] [Preadditive B]
    [Linear k B] [MonoidalCategory B] [BraidedCategory B] {C : Type u₃} [Category.{v₃} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] (eA : E ⥤ A) [eA.Monoidal] (eB : E ⥤ B)
    [eB.Monoidal] (L : A ⥤ DrinfeldCenter C) [L.Braided] (R : B ⥤ DrinfeldCenter C) [R.Monoidal]
    (α : eB ⋙ R ≅ eA ⋙ L) : Prop where
  /-- The category `C` is multifusion. -/
  isMultifusion : IsMultifusion k C
  /-- The functor from `A` is linear. -/
  linear_left : (L ⋙ DrinfeldCenter.forget C).Additive ∧ (L ⋙ DrinfeldCenter.forget C).Linear k
  /-- The functor from `B` is linear. -/
  linear_right : (R ⋙ DrinfeldCenter.forget C).Additive ∧ (R ⋙ DrinfeldCenter.forget C).Linear k
  /-- The functor from `B` is braided for the reversed braiding of `B`. -/
  braided_right (b b' : B) :
    μ R b b' ≫ R.map (β_ b' b).inv = (β_ (R.obj b) (R.obj b')).hom ≫ μ R b' b
  /-- The images of `A` and `B` centralise each other. -/
  centralize (a : A) (b : B) : Centralize (L.obj a) (R.obj b)
  /-- The identification of the two functors from `E` is monoidal. -/
  isMonoidal : NatTrans.IsMonoidal α.hom
  /-- The functor from `E` is an equivalence with its image. -/
  fullyFaithful : (eA ⋙ L).Full ∧ (eA ⋙ L).Faithful
  /-- Its image is the centraliser of the images of `A` and `B`. -/
  essImage_eq : (eA ⋙ L).essImage = centralizer (L.essImage ⊔ R.essImage)

end TensorCat
