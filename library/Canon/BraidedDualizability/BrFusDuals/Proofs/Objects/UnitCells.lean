import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Restriction
import Canon.BraidedDualizability.Base.Proofs.Universal
import Canon.BraidedDualizability.BrTensDuality.Proofs.Cells
import Canon.Bridge.Proofs.PrTensor.Central
import Canon.Lemmas.PrTensor.UnitFunctor

/-!
# The point and the copoint of a braided tensor category

The vector spaces map to a braided tensor category `X` by `V ↦ V ⊗ 𝟙`. The identity algebra of
`X`, restricted along this functor on either side, is a 1-morphism from vector spaces to `X` and
one back. The two inclusions of the factors into a product are braided as well.

## Main definitions

* `BraidedDualizability.Objects.scalars`: the functor from vector spaces.
* `BraidedDualizability.Objects.point`, `copoint`: the two algebras.
* `BraidedDualizability.Objects.inFst`, `inSnd`: the inclusions into a product.
-/

open CategoryTheory Limits MonoidalCategory
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.Objects

universe u

variable {k : Type u} [Field k] (X : PrTensor.BrTensCat k)

attribute [local instance] brBraided PrTensor.sectLMonoidal PrTensor.sectRMonoidal

/-- A braided tensor category in the presentable setting has coproducts. -/
theorem hasCoproducts : HasCoproducts.{u} X.carrier := by
  obtain ⟨κ, hκ, h'⟩ := IsLocallyPresentable.exists_cardinal (C := X.carrier)
    (self := X.isPrTensor.locallyPresentable)
  exact fun J => inferInstance

/-- Its tensor product is additive. -/
theorem monoidalPreadditive : MonoidalPreadditive X.carrier :=
  X.isPrTensor.monoidalPreadditiveB

/-- Its tensor product is linear. -/
theorem monoidalLinear :
    haveI := monoidalPreadditive X
    MonoidalLinear k X.carrier :=
  X.isPrTensor.monoidalLinear

/-- Tensoring on the right preserves small colimits. -/
theorem preservesColimits_tensorRight (x : X.carrier) :
    PreservesColimitsOfSize.{u, u} (tensorRight x) :=
  X.isPrTensor.preservesColimits_tensorRight x

attribute [local instance] hasCoproducts monoidalPreadditive monoidalLinear
  preservesColimits_tensorRight

/-- The functor `V ↦ V ⊗ 𝟙` from vector spaces to a braided tensor category. -/
noncomputable abbrev scalars : (br (PrTensor.BrTensCat.vect k)).carrier ⥤ (br X).carrier :=
  PrTensorLemmas.unitFunctor k X.carrier

/-- The functor from vector spaces is braided. -/
noncomputable instance scalarsBraided : (scalars X).Braided :=
  PrTensorLemmas.unitFunctorBraided k X.carrier

/-- The functor from vector spaces is cocontinuous and linear. -/
theorem isCocontinuousLinear_scalars : Canon.IsCocontinuousLinear k (scalars X) :=
  ⟨inferInstanceAs (PrTensorLemmas.unitFunctor k X.carrier).Additive,
    inferInstanceAs ((PrTensorLemmas.unitFunctor k X.carrier).Linear k),
    inferInstanceAs (PreservesColimitsOfSize.{u, u} (PrTensorLemmas.unitFunctor k X.carrier))⟩

/-- The identity of `X` restricted to vector spaces on the first side. -/
noncomputable abbrev point :
    Canon.CentralAlgebra (br (PrTensor.BrTensCat.vect k)) (br X) :=
  restrictSource (Canon.CentralAlgebra.id (br X)) (scalars X) (isCocontinuousLinear_scalars X)

/-- The identity of `X` restricted to vector spaces on the second side. -/
noncomputable abbrev copoint :
    Canon.CentralAlgebra (br X) (br (PrTensor.BrTensCat.vect k)) :=
  restrictTarget (Canon.CentralAlgebra.id (br X)) (scalars X) (isCocontinuousLinear_scalars X)

section Membership

variable {S : PrTensor.SubBrTens k} (hS : S.IsBrFus) (Z : S.Obj)

include hS

/-- The point of an object of `BrFus` is a 1-morphism of it. -/
theorem one_point : S.one (algBack (point Z.1)) :=
  one_of_toTensCat_eq hS Z.2 S.obj_vect Z.2 rfl

/-- The copoint of an object of `BrFus` is a 1-morphism of it. -/
theorem one_copoint : S.one (algBack (copoint Z.1)) :=
  one_of_toTensCat_eq hS Z.2 Z.2 S.obj_vect rfl

end Membership

section Inclusions

variable {X} {Y P : PrTensor.BrTensCat k} (π : PrTensor.BrTensCat.Product X Y P)

/-- The inclusion of the first factor into a product. -/
noncomputable abbrev inFst : (br X).carrier ⥤ (br P).carrier :=
  Prod.sectL X.carrier (𝟙_ Y.carrier) ⋙ π.functor

/-- The inclusion of the second factor into a product. -/
noncomputable abbrev inSnd : (br Y).carrier ⥤ (br P).carrier :=
  Prod.sectR (𝟙_ X.carrier) Y.carrier ⋙ π.functor

/-- The inclusion of the first factor is braided. -/
noncomputable instance inFstBraided : (inFst π).Braided where
  toMonoidal := (inferInstance : (Prod.sectL X.carrier (𝟙_ Y.carrier) ⋙ π.functor).Monoidal)
  braided := fun x y => by
    have h := PrTensorLemmas.braided_sectL π.isProdBraided x y
    exact h

/-- The inclusion of the second factor is braided. -/
noncomputable instance inSndBraided : (inSnd π).Braided where
  toMonoidal := (inferInstance : (Prod.sectR (𝟙_ X.carrier) Y.carrier ⋙ π.functor).Monoidal)
  braided := fun x y => by
    have h := PrTensorLemmas.braided_sectR π.isProdBraided x y
    exact h

/-- The inclusion of the first factor is cocontinuous and linear. -/
theorem isCocontinuousLinear_inFst : Canon.IsCocontinuousLinear k (inFst π) :=
  isCocontinuousLinear_iff.1 (PrTensorLemmas.isCocontinuousLinear_of_iso k
    (NatIso.ofComponents (fun _ => Iso.refl _)
      (by intros; exact (Category.comp_id _).trans (Category.id_comp _).symm))
    (π.isDeligneKellyProduct.isCocontinuousBilinear.2 (𝟙_ Y.carrier)))

/-- The inclusion of the second factor is cocontinuous and linear. -/
theorem isCocontinuousLinear_inSnd : Canon.IsCocontinuousLinear k (inSnd π) :=
  isCocontinuousLinear_iff.1 (PrTensorLemmas.isCocontinuousLinear_of_iso k
    (NatIso.ofComponents (fun _ => Iso.refl _)
      (by intros; exact (Category.comp_id _).trans (Category.id_comp _).symm))
    (π.isDeligneKellyProduct.isCocontinuousBilinear.1 (𝟙_ X.carrier)))

end Inclusions

end BraidedDualizability.Objects
