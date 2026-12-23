/-
The 2-groupoid of braided fusion categories.
-/
import Canon.CategoryTheory.Monoidal.Fusion.BraidedAutoequivalence
import Canon.TensorCat.Basic

/-!
# The 2-groupoid of braided fusion categories

* `CategoryTheory.BraidedFusionCat k`: braided fusion categories over `k`, bundled.
* `CategoryTheory.MonoidalCategory.BraidedEquivalenceBicategory`: the bicategory `EqBr` of
  braided fusion categories, braided equivalences and their monoidal natural isomorphisms.
-/

universe w v u

noncomputable section

namespace CategoryTheory

open MonoidalCategory

set_option linter.checkUnivs false in
/-- A braided fusion category over `k`, bundled: a fusion category with a chosen braiding.

See more: dgno-braided-fusion-i p.2
See more: rowell-wang-math-tqc p.12
Convention: `k` is any field; the source takes it algebraically closed of characteristic zero. -/
structure BraidedFusionCat (k : Type w) [Field k] where
  /-- The underlying category. -/
  carrier : Type u
  [category : Category.{v} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear k carrier]
  [monoidal : MonoidalCategory carrier]
  [braided : BraidedCategory carrier]
  [isFusion : TensorCat.IsFusion k carrier]

namespace BraidedFusionCat

variable {k : Type w} [Field k] (A : BraidedFusionCat.{w, v, u} k)

instance categoryCarrier : Category.{v} A.carrier := A.category

instance preadditiveCarrier : Preadditive A.carrier := A.preadditive

instance linearCarrier : Linear k A.carrier := A.linear

instance monoidalCarrier : MonoidalCategory A.carrier := A.monoidal

instance braidedCarrier : BraidedCategory A.carrier := A.braided

instance isFusionCarrier : TensorCat.IsFusion k A.carrier := A.isFusion

end BraidedFusionCat

namespace MonoidalCategory

open BraidedEquivalenceGroupoid

variable (k : Type w) [Field k]

/-- The 2-groupoid `EqBr` of braided fusion categories: 1-morphisms are the `k`-linear braided
equivalences and 2-morphisms the monoidal natural isomorphisms between them, with composition of
functors.  Its 1-morphisms are invertible up to a 2-morphism (`BraidedEquivalenceGroupoid.inv`),
and the groupoid of its truncation has `BraidedEquivalenceClasses` as morphisms.

See more: standard textbooks
Convention: equivalences of `k`-linear categories are taken `k`-linear. -/
instance BraidedEquivalenceBicategory : Bicategory (BraidedFusionCat.{w, v, u} k) where
  Hom A B := BraidedEquivalenceGroupoid k A.carrier B.carrier
  id A := BraidedEquivalenceGroupoid.id k A.carrier
  comp F G := BraidedEquivalenceGroupoid.comp _ F G
  homCategory A B := inferInstanceAs (Category (BraidedEquivalenceGroupoid k A.carrier B.carrier))
  whiskerLeft F _ _ η := BraidedEquivalenceGroupoid.whiskerLeft F η
  whiskerRight η H := BraidedEquivalenceGroupoid.whiskerRight η H
  associator F G H := BraidedEquivalenceGroupoid.associator F G H
  leftUnitor F := BraidedEquivalenceGroupoid.leftUnitor F
  rightUnitor F := BraidedEquivalenceGroupoid.rightUnitor F
  whiskerLeft_id F G := hom_ext fun _ => rfl
  whiskerLeft_comp _ _ _ _ _ _ := hom_ext fun _ => rfl
  id_whiskerLeft η := hom_ext fun _ =>
    ((congrArg (fun f => _ ≫ f) (Category.comp_id _)).trans (Category.id_comp _)).symm
  comp_whiskerLeft F G _ _ η := hom_ext fun _ =>
    ((congrArg (fun f => _ ≫ f) (Category.comp_id _)).trans (Category.id_comp _)).symm
  id_whiskerRight F H := hom_ext fun _ => H.of.obj.toFunctor.map_id _
  comp_whiskerRight _ _ H := hom_ext fun _ => H.of.obj.toFunctor.map_comp _ _
  whiskerRight_id η := hom_ext fun _ =>
    ((congrArg (fun f => _ ≫ f) (Category.comp_id _)).trans (Category.id_comp _)).symm
  whiskerRight_comp η G H := hom_ext fun _ =>
    ((congrArg (fun f => _ ≫ f) (Category.comp_id _)).trans (Category.id_comp _)).symm
  whisker_assoc F _ _ η H := hom_ext fun _ =>
    ((congrArg (fun f => _ ≫ f) (Category.comp_id _)).trans (Category.id_comp _)).symm
  whisker_exchange η θ := hom_ext fun _ => ((natTrans θ).naturality _).symm
  pentagon F G H I := hom_ext fun X => by
    change I.of.obj.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    simp
  triangle F G := hom_ext fun X => by
    change 𝟙 _ ≫ 𝟙 _ = G.of.obj.toFunctor.map (𝟙 _)
    simp

end MonoidalCategory

end CategoryTheory

end
