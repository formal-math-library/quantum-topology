/-
The chosen unit and counit of a tensor category on labels.
-/
import Canon.BraidedDualizability.Base.Proofs.Product
import Canon.BraidedDualizability.TensDuality.Proofs.Evaluation
import Canon.BraidedDualizability.TensDuality.Proofs.MopProduct
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.DualPairs

/-!
# The chosen unit and counit

For each tensor category `C` a product of `C.mulOpposite` and `C` is chosen, over which the
coevaluation of `TensDual.coevaluation` gives the unit and, read over the opposites and followed
by the identification of vector spaces with their opposite, the counit.

* `BraidedDualizability.TensBridge.vectReversal`: vector spaces with the opposite multiplication
  as a bimodule category to vector spaces.
* `BraidedDualizability.TensBridge.LabelData.coev`, `ev`: the unit and the counit.
-/

universe w v u

open CategoryTheory MonoidalCategory PrTensor
open Functor.LaxMonoidal

namespace BraidedDualizability.TensBridge

variable (k : Type u) [Field k]

/-- The identity of vector spaces as a functor to their multiplication opposite. -/
def vectToReverse :
    (BrTensCat.vect k).toTensCat.carrier ⥤ (BrTensCat.vect k).toTensCat.mulOpposite.carrier :=
  𝟭 (ModuleCat.{u} k)

/-- Through the symmetry the identity of vector spaces is monoidal for the opposite
multiplication. -/
noncomputable instance vectToReverseMonoidal : (vectToReverse k).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ (ModuleCat.{u} k))
      μIso := fun x y =>
        show ((y : ModuleCat.{u} k) ⊗ (x : ModuleCat.{u} k) : ModuleCat.{u} k) ≅ _ from β_ _ _
      μIso_hom_natural_left := fun {x y : ModuleCat.{u} k} (f : x ⟶ y) (z : ModuleCat.{u} k) =>
        BraidedCategory.braiding_naturality_right z f
      μIso_hom_natural_right := fun {x y : ModuleCat.{u} k} (z : ModuleCat.{u} k) (f : x ⟶ y) =>
        BraidedCategory.braiding_naturality_left f z
      associativity := fun (x y z : ModuleCat.{u} k) => by
        change z ◁ (β_ y x).hom ≫ (β_ z (x ⊗ y)).hom ≫ (α_ x y z).hom =
          (α_ z y x).inv ≫ (β_ z y).hom ▷ x ≫ (β_ (y ⊗ z) x).hom
        rw [BraidedCategory.braiding_naturality_right_assoc,
          BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom]
        simp only [Category.assoc]
      left_unitality := fun (x : ModuleCat.{u} k) => by
        change (ρ_ x).hom = x ◁ 𝟙 _ ≫ (β_ x (𝟙_ _)).hom ≫ (λ_ x).hom
        simp
      right_unitality := fun (x : ModuleCat.{u} k) => by
        change (λ_ x).hom = 𝟙 _ ▷ x ≫ (β_ (𝟙_ _) x).hom ≫ (ρ_ x).hom
        simp }

/-- The identification of vector spaces with their opposite is cocontinuous and linear. -/
theorem isCocontinuousLinear_vectToReverse : IsCocontinuousLinear k (vectToReverse k) :=
  ⟨inferInstanceAs (𝟭 (ModuleCat.{u} k)).Additive,
    inferInstanceAs ((𝟭 (ModuleCat.{u} k)).Linear k),
    (inferInstance :
      Limits.PreservesColimitsOfSize.{u, u} (𝟭 (ModuleCat.{u} k)))⟩

/-- Vector spaces with the opposite multiplication as a bimodule category to vector spaces. -/
noncomputable def vectReversal :
    BimodCatB (BrTensCat.vect k).toTensCat.mulOpposite (BrTensCat.vect k).toTensCat :=
  restrictRight (vectToReverse k) (isCocontinuousLinear_vectToReverse k) (BimodCatB.regular _)

variable {k}

/-- A chosen product of the monoidal opposite of `C` and `C`. -/
noncomputable def pairTarget (C : TensCat k) : TensCat k :=
  (exists_tensProduct (TensDual.mop C) C).choose

/-- A chosen product of the monoidal opposite of `C` and `C`. -/
noncomputable def pairProduct (C : TensCat k) :
    TensCat.Product (TensDual.mop C) C (pairTarget C) :=
  (exists_tensProduct (TensDual.mop C) C).choose_spec.some

variable {H : Type w} [Category.{v} H] [MonoidalCategory H] (L : LabelData k H)

/-- The unit of a tensor category on labels. -/
noncomputable def LabelData.coev (C : TensCat k) :
    𝟙_ H ⟶ L.obj C.mulOpposite ⊗ L.obj C :=
  L.unitHom (TensDual.leftMopProduct (pairProduct C)) (TensDual.coevaluation (pairProduct C))

/-- The counit of a tensor category on labels. -/
noncomputable def LabelData.ev (C : TensCat k) :
    L.obj C ⊗ L.obj C.mulOpposite ⟶ 𝟙_ H :=
  L.counitHom (TensDual.leftMopProduct (pairProduct C)) (TensDual.coevaluation (pairProduct C))
    (vectReversal k)

end BraidedDualizability.TensBridge
