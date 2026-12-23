/-
Braided functors out of a Deligne product, from a pair of braided functors with centralizing
images.
-/
import Canon.Lemmas.DeligneProduct.LinearLift
import Canon.Lemmas.DeligneProduct.ProductFunctor

/-!
# Braided functors out of a braided Deligne product

`TensorCat.IsDeligneProduct.exists_braided_extension`: let `T : C × D ⥤ R` exhibit a braided
Deligne product, and let `F : C ⥤ M` and `G : D ⥤ M` be linear braided functors with centralizing
images to a braided linear category with finite direct sums.  Then a linear braided functor
`Φ : R ⥤ M` takes `T (X, Y)` to an object isomorphic to `F X ⊗ G Y`.

It is the functor induced on additive envelopes by the functor from the linear product
(`TensorCat.bilinearLift`), between the equivalences of `R` and of `M` with envelopes.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon TensorCat.matCompletionLinear
  CategoryTheory.Mat_.embeddingFunctorMonoidal CategoryTheory.Mat_.embeddingBraided
  CategoryTheory.Mat_.mapMatMonoidal CategoryTheory.Mat_.mapMatBraided

universe w v u₁ u₂ u₃ u₄

namespace TensorCat

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D]
  {R : Type u₃} [Category.{v} R] [Preadditive R] [Linear k R] [MonoidalCategory R]
  [MonoidalPreadditive R] [BraidedCategory R]
  {M : Type u₄} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  [MonoidalPreadditive M] [MonoidalLinear k M] [BraidedCategory M] [HasFiniteBiproducts M]

/-- **The universal property of a braided Deligne product.**  Linear braided functors `F` and `G`
on the factors with centralizing images extend to a linear braided functor `Φ` on the product,
with `Φ (T (X, Y)) ≅ F X ⊗ G Y`. -/
theorem IsDeligneProduct.exists_braided_extension {T : C × D ⥤ R} [T.Monoidal]
    (hT : IsDeligneProduct k T) (hb : IsProdBraided T) (F : C ⥤ M) [F.Braided] [F.Additive]
    [F.Linear k] (G : D ⥤ M) [G.Braided] [G.Additive] [G.Linear k]
    (h : ∀ X Y, Centralize (F.obj X) (G.obj Y)) :
    ∃ (Φ : R ⥤ M) (_ : Φ.Braided) (_ : Φ.Additive) (_ : Φ.Linear k),
      ∀ X Y, Nonempty (Φ.obj (T.obj (X, Y)) ≅ F.obj X ⊗ G.obj Y) := by
  have := hT.hasFiniteBiproducts
  have hS : ∀ (X X' : C) (Y Y' : D), ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) →ₗ[k]
      ((F.prod G ⋙ tensor M).obj (X, Y) ⟶ (F.prod G ⋙ tensor M).obj (X', Y')),
      ∀ f g, e (f ⊗ₜ[k] g) = (F.prod G ⋙ tensor M).map (Prod.mkHom f g) := fun X X' Y Y' =>
    ⟨TensorProduct.lift ((tensorHomₗ k (F.obj X) (F.obj X') (G.obj Y) (G.obj Y')).compl₁₂
      (F.mapLinearMap k) (G.mapLinearMap k)), fun f g => TensorProduct.lift.tmul f g⟩
  let _ := hT.linearLiftBraided hb
  let _ := bilinearLiftBraided hS (isProdBraided_prod_comp_tensor F G h)
  let J := hT.linearLift
  let L := bilinearLift hS
  -- the three equivalences with additive envelopes
  have := isEquivalence_embedding R
  have := isEquivalence_embedding M
  have := isEquivalence_mapMat J hT.exists_bicone_linearLift
  have := Mat_.embedding_linear (C := R) k
  have := Mat_.embedding_linear (C := M) k
  let eJ := J.mapMat_.asEquivalence
  let eM := (Mat_.embedding M).asEquivalence
  let _ : eJ.functor.Braided := Mat_.mapMatBraided J
  let _ : eM.functor.Braided := Mat_.embeddingBraided
  have : eJ.functor.Additive := inferInstanceAs J.mapMat_.Additive
  have : eM.functor.Additive := inferInstanceAs (Mat_.embedding M).Additive
  have : eJ.functor.Linear k := inferInstanceAs (J.mapMat_.Linear k)
  have : eM.functor.Linear k := inferInstanceAs ((Mat_.embedding M).Linear k)
  let _ := inverseBraided eJ
  let _ := inverseBraided eM
  refine ⟨Mat_.embedding R ⋙ eJ.inverse ⋙ L.mapMat_ ⋙ eM.inverse, inferInstance, inferInstance,
    inferInstance, fun X Y => ?_⟩
  let p : LinearProduct k C D := (X, Y)
  let i₁ : eJ.inverse.obj ((Mat_.embedding R).obj (T.obj (X, Y))) ≅
      (Mat_.embedding (LinearProduct k C D)).obj p :=
    (eJ.unitIso.app ((Mat_.embedding (LinearProduct k C D)).obj p)).symm
  exact ⟨eM.inverse.mapIso (L.mapMat_.mapIso i₁) ≪≫ (eM.unitIso.app (L.obj p)).symm⟩

end TensorCat
