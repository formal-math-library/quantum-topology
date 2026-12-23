import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.FoldedProduct
import Canon.Lemmas.CategoryTheory.MatMonoidal.MapMat
import Canon.Lemmas.DeligneProduct.BilinearLift
import Canon.Lemmas.TensorCat.BraidedEnvelope
import Canon.Lemmas.TensorCat.Functor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal extensions along the constructed folded product

A monoidal functor of pairs that is bilinear on morphisms extends to the constructed folded
product; this gives the functors that carry the algebras of the walls at a line to the product of
the regions.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Limits
open TensorCat (DeligneProduct LinearProduct RevBraided bilinearLift bilinearLiftMonoidal)
open scoped TensorProduct

noncomputable section

universe v

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon TensorCat.matCompletionLinear
  CategoryTheory.Mat_.embeddingFunctorMonoidal

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k]
  {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D]
  {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  [MonoidalPreadditive M] [MonoidalLinear k M]

omit [MonoidalLinear k M] in
/-- A bilinear monoidal functor of pairs extends to a linear monoidal functor on the sums of
pairs. -/
theorem exists_monoidal_extension [HasFiniteBiproducts M]
    (S : C × RevBraided D ⥤ M) [S.Monoidal]
    (hS : ∀ (X X' : C) (Y Y' : RevBraided D), ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) →ₗ[k]
      (S.obj (X, Y) ⟶ S.obj (X', Y')), ∀ f g, e (f ⊗ₜ[k] g) = S.map (Prod.mkHom f g)) :
    ∃ (Φ : DeligneProduct k C (RevBraided D) ⥤ M) (_ : Φ.Monoidal) (_ : Φ.Additive)
      (_ : Φ.Linear k) (e : DeligneProduct.box k C (RevBraided D) ⋙ Φ ≅ S),
      NatTrans.IsMonoidal e.hom := by
  have := TensorCat.isEquivalence_embedding (W := M)
  have := Mat_.embedding_linear (C := M) k
  let eM := (Mat_.embedding M).asEquivalence
  let _ : eM.functor.Monoidal := Mat_.embeddingFunctorMonoidal
  have : eM.functor.Additive := inferInstanceAs (Mat_.embedding M).Additive
  have : eM.functor.Linear k := inferInstanceAs ((Mat_.embedding M).Linear k)
  let _ := eM.inverseMonoidal
  have := TensorCat.isMonoidal_inverseMonoidal eM
  have : NatTrans.IsMonoidal eM.unitIso.hom := inferInstanceAs (NatTrans.IsMonoidal eM.unit)
  let _ := bilinearLiftMonoidal hS
  let _ := Mat_.mapMatMonoidal (bilinearLift hS)
  let _ := DeligneProduct.boxMonoidal k C (RevBraided D)
  let i₀ : DeligneProduct.box k C (RevBraided D) ⋙ (bilinearLift hS).mapMat_ ≅
      S ⋙ eM.functor :=
    NatIso.ofComponents (fun Z => Iso.refl _) (fun {Z Z'} f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      funext a b
      exact (TensorCat.bilinearLift_map_homMk hS (p := Z) (q := Z') f.1 f.2))
  have : NatTrans.IsMonoidal i₀.hom := by
    constructor
    · refine (Category.comp_id _).trans ?_
      ext ⟨⟩ ⟨⟩
      change ((Mat_.mapMatUnitIso (bilinearLift hS)).hom ≫ (bilinearLift hS).mapMat_.map (𝟙 _))
          PUnit.unit PUnit.unit =
        (𝟙 _ ≫ (Mat_.embedding M).map (Functor.LaxMonoidal.ε S)) PUnit.unit PUnit.unit
      rw [CategoryTheory.Functor.map_id]
      erw [Category.comp_id, Category.id_comp]
      exact Mat_.mono_apply_self (M := (Mat_.unitSingle : Mat_ M))
        (N := (bilinearLift hS).mapMat_.obj Mat_.unitSingle) id
        (fun _ => Functor.LaxMonoidal.ε (bilinearLift hS)) PUnit.unit
    · intro Z Z'
      refine (Category.comp_id _).trans ?_
      refine Eq.trans ?_ (Category.id_comp _).symm |>.trans
        (congrArg (· ≫ _) (id_tensorHom_id _ _).symm)
      ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟩
      refine (Mat_.comp_apply_of_forall_index_eq (Functor.LaxMonoidal.μ (bilinearLift hS).mapMat_
        ((DeligneProduct.box k C (RevBraided D)).obj Z)
        ((DeligneProduct.box k C (RevBraided D)).obj Z')) _ _ (PUnit.unit, PUnit.unit)
          (fun _ => rfl) _).trans ?_
      refine Eq.trans ?_ (Mat_.comp_apply_of_forall_index_eq
        (Mat_.embeddingTensorIso (S.obj Z) (S.obj Z')).hom _ _ PUnit.unit
          (fun _ => rfl) _).symm
      refine (congrArg₂ (· ≫ ·)
        (Mat_.mono_apply_self
          (M := Mat_.tensorObj ((bilinearLift hS).mapMat_.obj
              ((DeligneProduct.box k C (RevBraided D)).obj Z))
            ((bilinearLift hS).mapMat_.obj ((DeligneProduct.box k C (RevBraided D)).obj Z')))
          (N := (bilinearLift hS).mapMat_.obj (Mat_.tensorObj
            ((DeligneProduct.box k C (RevBraided D)).obj Z)
            ((DeligneProduct.box k C (RevBraided D)).obj Z'))) id
          (fun p => Functor.LaxMonoidal.μ (bilinearLift hS)
            (((DeligneProduct.box k C (RevBraided D)).obj Z).X p.1)
            (((DeligneProduct.box k C (RevBraided D)).obj Z').X p.2)) (PUnit.unit, PUnit.unit))
        ((congrArg (bilinearLift hS).map (Mat_.mono_apply_self
          (M := (DeligneProduct.box k C (RevBraided D)).obj Z ⊗
            (DeligneProduct.box k C (RevBraided D)).obj Z')
          (N := (DeligneProduct.box k C (RevBraided D)).obj (Z ⊗ Z'))
          (fun _ => PUnit.unit) (fun _ => 𝟙 (LinearProduct.tensorObj (k := k) Z Z'))
          (PUnit.unit, PUnit.unit))).trans ((bilinearLift hS).map_id _))).trans ?_
      refine (Category.comp_id _).trans (Eq.trans ?_
        (congrArg (· ≫ _) (Mat_.embeddingTensorIso_hom_apply _ _ _ _)).symm)
      exact (Category.id_comp _).symm
  refine ⟨(bilinearLift hS).mapMat_ ⋙ eM.inverse, inferInstance, inferInstance, inferInstance,
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i₀ eM.inverse ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft S eM.unitIso.symm ≪≫
        S.rightUnitor, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

omit [MonoidalLinear k M] in
/-- A bilinear monoidal functor of pairs extends along the pairing of the constructed folded
product. -/
theorem exists_pairing_extension [BraidedCategory C] [BraidedCategory D] [RightRigidCategory C]
    [RightRigidCategory D] [HasFiniteBiproducts M] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}
    (h : TensorCat.IsTwist θ) (h' : TensorCat.IsTwist θ') (hC : IsSplitSemisimple k C)
    (hD : IsSplitSemisimple k D) (S : C × D ⥤ M) [hm : S.Monoidal]
    (hS : ∀ (X X' : C) (Y Y' : D), ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) →ₗ[k]
      (S.obj (X, Y) ⟶ S.obj (X', Y')), ∀ f g, e (f ⊗ₜ[k] g) = S.map (Prod.mkHom f g)) :
    ∃ (Φ : (constructedFoldedProduct (k := k) h h' hC hD).carrier ⥤ M) (_ : Φ.Monoidal)
      (_ : Φ.Additive) (_ : Φ.Linear k)
      (e : (constructedFoldedProduct (k := k) h h' hC hD).pairing ⋙ Φ ≅ S),
      NatTrans.IsMonoidal e.hom :=
  @exists_monoidal_extension k _ C _ _ _ _ _ _ D _ _ _ _ _ _ M _ _ _ _ _ _ S hm hS

end DefectTQFT.RTDefect

end
