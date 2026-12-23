import Canon.Bridge.Proofs.PrTensor.Cells
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.DeligneProduct.ProductFunctor
import Canon.PrTensor.Central

/-!
# Cells of the Morita theories in the two parts of the library: central algebras

A central algebra of this library has one central functor on pairs; the other part of the library keeps its two
restrictions. `Canon.Bridge.PrTensorCells.alg` passes from the first form to the second.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal

namespace Canon.Bridge.PrTensorCells

universe u

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal brBraided

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} (C : PrTensor.CentralAlg A B)

/-- The restriction of a central functor to the first factor is braided. -/
@[instance_reducible]
noncomputable def leftBraided : C.left.Braided :=
  { toMonoidal := inferInstance
    braided := fun x y => by
      have h := PrTensorLemmas.braided_sectL C.isProdBraided x y
      exact h }

/-- The restriction of a central functor to the second factor carries the inverse braiding to
the braiding of the centre. -/
theorem right_braided (x y : B.carrier) :
    μ C.right x y ≫ C.right.map (B.braided.braiding y x).inv =
      (β_ (C.right.obj x) (C.right.obj y)).hom ≫ μ C.right y x :=
  PrTensorLemmas.braided_sectR C.isProdBraided x y

/-- The restriction of a central functor to the first factor is cocontinuous linear. -/
theorem left_cocontinuous :
    PrTensor.IsCocontinuousLinear k (C.left ⋙ Center.forget C.carrier) :=
  PrTensorLemmas.isCocontinuousLinear_of_iso k (NatIso.ofComponents (fun _ => Iso.refl _)
    (by intros; exact (Category.comp_id _).trans (Category.id_comp _).symm))
    (C.isCocontinuousBilinear.2 (𝟙_ B.bop.carrier))

/-- The restriction of a central functor to the second factor is cocontinuous linear. -/
theorem right_cocontinuous :
    PrTensor.IsCocontinuousLinear k (C.right ⋙ Center.forget C.carrier) :=
  PrTensorLemmas.isCocontinuousLinear_of_iso k (NatIso.ofComponents (fun _ => Iso.refl _)
    (by intros; exact (Category.comp_id _).trans (Category.id_comp _).symm))
    (C.isCocontinuousBilinear.1 (𝟙_ A.carrier))

/-- A central algebra as one of the other part of the library, the same tensor category with the two
restrictions of its central functor. -/
@[reducible]
noncomputable def alg : Canon.CentralAlgebra (br A) (br B) :=
  letI : MonoidalPreadditive C.carrier := C.toTensCat.isPrTensor.monoidalPreadditiveB
  letI : MonoidalLinear k C.carrier := C.toTensCat.isPrTensor.monoidalLinear
  Canon.CentralAlgebra.mk (tens C.toTensCat)
  (
    { left := C.left
      leftBraided := leftBraided C
      right := C.right
      rightMonoidal := (inferInstance : C.right.Monoidal)
      right_braided := right_braided C
      centralize := fun a b => PrTensorLemmas.centralize_sectL_sectR C.isProdBraided a b
      left_additive := (left_cocontinuous C).1
      left_linear := (left_cocontinuous C).2.1
      left_preservesColimits := (left_cocontinuous C).2.2
      right_additive := (right_cocontinuous C).1
      right_linear := (right_cocontinuous C).2.1
      right_preservesColimits := (right_cocontinuous C).2.2 })

section Back

variable {A B : PrTensor.BrTensCat k}

/-- A central algebra from a braided functor to the centre on the first category and one from
the braiding reverse of the second whose images centralize each other. -/
@[reducible]
noncomputable def ofPair (T : PrTensor.TensCat k) (L : A.carrier ⥤ Center T.carrier) [L.Braided]
    (R : B.carrier ⥤ Center T.carrier) [R.Monoidal]
    (hR : ∀ x y : B.carrier, μ R x y ≫ R.map (B.braided.braiding y x).inv =
      (β_ (R.obj x) (R.obj y)).hom ≫ μ R y x)
    (hc : ∀ (a : A.carrier) (b : B.carrier),
      (β_ (L.obj a) (R.obj b)).hom ≫ (β_ (R.obj b) (L.obj a)).hom = 𝟙 _)
    (hLc : PrTensor.IsCocontinuousLinear k (L ⋙ Center.forget T.carrier))
    (hRc : PrTensor.IsCocontinuousLinear k (R ⋙ Center.forget T.carrier)) :
    PrTensor.CentralAlg A B where
  toTensCat := T
  functor := L.prod (R : B.bop.carrier ⥤ Center T.carrier) ⋙ tensor (Center T.carrier)
  monoidal :=
    (inferInstance : (L.prod R ⋙ tensor (Center T.carrier)).Monoidal)
  isProdBraided :=
    @TensorCat.isProdBraided_prod_comp_tensor (Center T.carrier) _ _ _
      A.carrier _ _ _ B.carrier _ _ (reverseBraiding B.carrier) L R _
      (@Functor.Braided.mk B.carrier _ _ (reverseBraiding B.carrier) (Center T.carrier) _ _ _
        R inferInstance hR) hc
  isCocontinuousBilinear := by
    obtain ⟨hl, hr⟩ := T.isPrTensor.isCocontinuousBilinear_curriedTensor
    refine ⟨fun a => PrTensorLemmas.isCocontinuousLinear_of_iso k ?_
        (PrTensor.IsCocontinuousLinear.comp k hRc (hl (L.obj a).1)),
      fun b => PrTensorLemmas.isCocontinuousLinear_of_iso k ?_
        (PrTensor.IsCocontinuousLinear.comp k hLc (hr (R.obj b).1))⟩
    · refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
      intro b b' g
      change (L.obj a).1 ◁ (R.map g).f ≫ 𝟙 _ = 𝟙 _ ≫ ((L.map (𝟙 a)).f ⊗ₘ (R.map g).f)
      rw [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id, Center.id_f,
        id_tensorHom]
    · refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
      intro a a' f
      change (L.map f).f ▷ (R.obj b).1 ≫ 𝟙 _ = 𝟙 _ ≫ ((L.map f).f ⊗ₘ (R.map (𝟙 b)).f)
      rw [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id, Center.id_f,
        tensorHom_id]

/-- A central algebra of the other part of the library in this library: its central functor is the tensor
product in the centre of the two restrictions. -/
@[reducible]
noncomputable def algBack (Z : Canon.CentralAlgebra (br A) (br B)) : PrTensor.CentralAlg A B :=
  @ofPair k _ A B (tensBack Z.toTensorCat) Z.central.left Z.central.leftBraided
    Z.central.right Z.central.rightMonoidal Z.central.right_braided Z.central.centralize
    ⟨Z.central.left_additive, Z.central.left_linear, Z.central.left_preservesColimits⟩
    ⟨Z.central.right_additive, Z.central.right_linear, Z.central.right_preservesColimits⟩

end Back

end Canon.Bridge.PrTensorCells
