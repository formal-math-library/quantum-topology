/-
The monoidal opposite of a tensor category in the presentable setting.
-/
import Canon.Lemmas.TensorCat.Dual.MonoidalOppositeCat
import Canon.PrTensor.Cells
import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# The monoidal opposite of a tensor category in the presentable setting

The monoidal opposite `Cᴹᵒᵖ` of a tensor category `C` in the presentable setting, with the
linear structure of `C`, is again one (`BraidedDualizability.TensDual.mop`). It is written on
Mathlib's copy of the category, so that the lemmas on monoidal opposites apply; it is the
dual of `C`.
-/

namespace BraidedDualizability.TensDual

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite

universe u

variable {k : Type u} [Field k]

attribute [local instance] TensorCat.mopPreadditiveStructure TensorCat.mopLinearStructure

/-- The functor from a linear category to its monoidal opposite is cocontinuous linear. -/
theorem isCocontinuousLinear_mopFunctor (C : Type (u + 1)) [Category.{u} C] [Preadditive C]
    [Linear k C] : PrTensor.IsCocontinuousLinear k (mopFunctor C) :=
  ⟨TensorCat.mopFunctor_additive C, TensorCat.mopFunctor_linear C k,
    inferInstanceAs (PreservesColimitsOfSize.{u, u} (mopEquiv C).functor)⟩

/-- The functor from the monoidal opposite to the category is cocontinuous linear. -/
theorem isCocontinuousLinear_unmopFunctor (C : Type (u + 1)) [Category.{u} C] [Preadditive C]
    [Linear k C] : PrTensor.IsCocontinuousLinear k (unmopFunctor C) :=
  ⟨TensorCat.unmopFunctor_additive C, TensorCat.unmopFunctor_linear C k,
    inferInstanceAs (PreservesColimitsOfSize.{u, u} (mopEquiv C).inverse)⟩

section Whiskering

variable (C : Type (u + 1)) [Category.{u} C] [Preadditive C] [MonoidalCategory C]

/-- The tensor product of the monoidal opposite is additive in each variable. -/
theorem monoidalPreadditive_mop (h : MonoidalPreadditive C) : MonoidalPreadditive Cᴹᵒᵖ := by
  have := TensorCat.unmopFunctor_additive C
  refine ⟨fun {X Y Z} => ?_, fun {X Y Z} => ?_, fun {X Y Z} f g => ?_, fun {X Y Z} f g => ?_⟩ <;>
    apply (unmopEquiv C).fullyFaithfulFunctor.map_injective
  · change (unmopFunctor C).map (0 : Y ⟶ Z) ▷ X.unmop = (unmopFunctor C).map 0
    simp only [Functor.map_zero]
    exact h.zero_whiskerRight
  · change X.unmop ◁ (unmopFunctor C).map (0 : Y ⟶ Z) = (unmopFunctor C).map 0
    simp only [Functor.map_zero]
    exact h.whiskerLeft_zero
  · change (unmopFunctor C).map (f + g) ▷ X.unmop = (unmopFunctor C).map (X ◁ f + X ◁ g)
    simp only [Functor.map_add]
    exact h.add_whiskerRight _ _
  · change X.unmop ◁ (unmopFunctor C).map (f + g) = (unmopFunctor C).map (f ▷ X + g ▷ X)
    simp only [Functor.map_add]
    exact h.whiskerLeft_add _ _

/-- The tensor product of the monoidal opposite is linear in each variable. -/
theorem monoidalLinear_mop [MonoidalPreadditive C] [MonoidalPreadditive Cᴹᵒᵖ] [Linear k C]
    (h : MonoidalLinear k C) : MonoidalLinear k Cᴹᵒᵖ := by
  have := TensorCat.unmopFunctor_additive C
  have := TensorCat.unmopFunctor_linear C k
  refine ⟨fun X {Y Z} r f => ?_, fun r {Y Z} f X => ?_⟩ <;>
    apply (unmopEquiv C).fullyFaithfulFunctor.map_injective
  · change (unmopFunctor C).map (r • f) ▷ X.unmop = (unmopFunctor C).map (r • X ◁ f)
    simp only [Functor.map_smul]
    exact h.smul_whiskerRight _ _ _
  · change X.unmop ◁ (unmopFunctor C).map (r • f) = (unmopFunctor C).map (r • f ▷ X)
    simp only [Functor.map_smul]
    exact h.whiskerLeft_smul _ _ _

end Whiskering

/-- The monoidal opposite of a tensor category in the presentable setting: the same linear
category, with the tensor product in the reverse order. -/
def mop (C : PrTensor.TensCat k) : PrTensor.TensCat k where
  carrier := C.carrierᴹᵒᵖ
  preadditive := TensorCat.mopPreadditiveStructure C.carrier
  linear := TensorCat.mopLinearStructure C.carrier k
  isPrTensor :=
    { locallyPresentable :=
        have := C.isPrTensor.locallyPresentable
        (mopEquiv C.carrier).isLocallyPresentable
      monoidalPreadditiveB := monoidalPreadditive_mop C.carrier C.isPrTensor.monoidalPreadditiveB
      monoidalLinear :=
        letI := C.isPrTensor.monoidalPreadditiveB
        letI := monoidalPreadditive_mop C.carrier C.isPrTensor.monoidalPreadditiveB
        monoidalLinear_mop (k := k) C.carrier C.isPrTensor.monoidalLinear
      preservesColimits_tensorLeft := fun X =>
        have := C.isPrTensor.preservesColimits_tensorRight X.unmop
        have := (isCocontinuousLinear_mopFunctor (k := k) C.carrier).2.2
        have := (isCocontinuousLinear_unmopFunctor (k := k) C.carrier).2.2
        preservesColimits_of_natIso (NatIso.ofComponents (fun _ => Iso.refl _)
          (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
          unmopFunctor C.carrier ⋙ tensorRight X.unmop ⋙ mopFunctor C.carrier ≅ tensorLeft X)
      preservesColimits_tensorRight := fun X =>
        have := C.isPrTensor.preservesColimits_tensorLeft X.unmop
        have := (isCocontinuousLinear_mopFunctor (k := k) C.carrier).2.2
        have := (isCocontinuousLinear_unmopFunctor (k := k) C.carrier).2.2
        preservesColimits_of_natIso (NatIso.ofComponents (fun _ => Iso.refl _)
          (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
          unmopFunctor C.carrier ⋙ tensorLeft X.unmop ⋙ mopFunctor C.carrier ≅ tensorRight X) }

end BraidedDualizability.TensDual
