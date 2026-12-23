/-
Products with the category of vector spaces that are unit constraints.
-/
import Canon.BraidedDualizability.Product
import Canon.Bridge.Proofs.PrTensor.Cells
import Canon.Lemmas.BraidedDualizability.ProductSwap
import Canon.Lemmas.BraidedDualizability.UnitProduct
import Canon.Lemmas.PrTensor.CenterAction
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.PrTensor.UnitFunctor
import Canon.Lemmas.PrTensor.VectProduct
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Duality.Scalars

/-!
# Products with vector spaces

A tensor category `C` is a product `C ⊠ Vect` and a product `Vect ⊠ C` through unit
constraints: vector spaces map to the centre of `C`, and act on `C` by the tensor product.
For a braided tensor category the products may be taken braided.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal PrTensor

universe u

attribute [local instance] PrTensorLemmas.actCenterMonoidal TensorCat.monoidalProdSwap

variable {k : Type u} [Field k]

/-- A tensor category is its product with vector spaces on the right, by a unit constraint. -/
theorem exists_rightUnitProduct (C : TensCat k) :
    ∃ U : TensCat.Product C (BrTensCat.vect k).toTensCat C, IsRightUnitProduct U.functor := by
  obtain ⟨R, hmon, hR, -, -⟩ :=
    Canon.TensorCat.exists_scalars_centerFunctor (Canon.Bridge.PrTensorCells.tens C)
  let R' : ModuleCat.{u} k ⥤ Center C.carrier := R
  let _ : R'.Monoidal := hmon
  let U : C.carrier × ModuleCat.{u} k ⥤ C.carrier :=
    (𝟭 C.carrier).prod R' ⋙ PrTensorLemmas.actCenter C.carrier
  let T : ModuleCat.{u} k ⥤ C.carrier ⥤ C.carrier := (Functor.curry.obj U).flip
  have hR' : IsCocontinuousLinear k (R' ⋙ Center.forget C.carrier) :=
    ⟨hR.additive, hR.linear, hR.preservesColimits⟩
  obtain ⟨hl, hr⟩ := C.isPrTensor.isCocontinuousBilinear_curriedTensor
  have hT : IsCocontinuousBilinear k T := by
    refine ⟨fun V => ?_, fun c => ?_⟩
    · let e : (curriedTensor C.carrier).flip.obj (R'.obj V).1 ≅ T.obj V :=
        NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
          change f ▷ _ ≫ 𝟙 _ = 𝟙 _ ≫ (f ⊗ₘ (R'.map (𝟙 V)).f)
          rw [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id, Center.id_f]
          exact (tensorHom_id f _).symm
      exact PrTensor.IsCocontinuousLinear.of_iso e (hr (R'.obj V).1)
    · let e : (R' ⋙ Center.forget C.carrier) ⋙ (curriedTensor C.carrier).obj c ≅ T.flip.obj c :=
        NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
          change c ◁ (R'.map f).f ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 c ⊗ₘ (R'.map f).f)
          rw [Category.comp_id, Category.id_comp]
          exact (id_tensorHom c _).symm
      exact PrTensor.IsCocontinuousLinear.of_iso e (hR'.comp k (hl c))
  obtain ⟨ψ, hψ, hψ', hψ''⟩ := isRightUnitProduct_act R'
  have e : T.obj (ModuleCat.of k k) ≅ 𝟭 C.carrier := NatIso.ofComponents ψ fun f => hψ f
  have := C.isPrTensor.locallyPresentable
  exact ⟨{ functor := U
           monoidal :=
             (inferInstance : ((𝟭 C.carrier).prod R' ⋙ PrTensorLemmas.actCenter C.carrier).Monoidal)
           isDeligneKellyProduct := isDeligneKellyProduct_flip
             (PrTensorLemmas.isDeligneKellyProduct_of_unit k T hT e) },
    ψ, hψ, hψ', hψ''⟩

/-- A tensor category is its product with vector spaces on the left, by a unit constraint. -/
theorem exists_leftUnitProduct (C : TensCat k) :
    ∃ U : TensCat.Product (BrTensCat.vect k).toTensCat C C, IsLeftUnitProduct U.functor := by
  obtain ⟨U, hU⟩ := exists_rightUnitProduct C
  exact ⟨{ functor :=
            CategoryTheory.Prod.swap (BrTensCat.vect k).toTensCat.carrier C.carrier ⋙ U.functor
           monoidal := inferInstance
           isDeligneKellyProduct := isDeligneKellyProduct_flip U.isDeligneKellyProduct },
    isLeftUnitProduct_swap hU⟩

end BraidedDualizability
