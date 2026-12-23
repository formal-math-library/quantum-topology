import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Augmentation
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Descent
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.TensorHomSheaf
import Canon.Lemmas.ClassicalLanglands.SixOperations.FreeTensor
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Bimodules locally free from the right are flat

If every point has a neighbourhood below which the bimodule `T` is free from the right, then
`M ↦ T ⊗ M`, sheafified, is exact. So the derived tensor product of a module in degree zero with
`T` is the tensor product.

## Main results

* `ClassicalLanglands.RelativeBimodule.preservesFiniteLimits_sheafTensor`
* `ClassicalLanglands.RelativeBimodule.quasiIso_tensorResolutionAugmentation_app`
* `ClassicalLanglands.RelativeBimodule.quasiIso_tensorComplexAugmentation_single`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace ClassicalLanglands.RelativeBimodule

variable {Y : TopCat.{u}}

section Presheaf

variable {S R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} (T : RelativeBimodule (𝟙 Y) S R)

/-- Every point has a neighbourhood below which `T` is free from the right. -/
def IsLocallyFreeRight : Prop :=
  ∀ y : Y, ∃ W : Opens Y, y ∈ W ∧ ∃ (ι : Type u) (e : ι → T.carrier.obj (op W)), T.IsFreeBelow e

variable {W : Opens Y} {ι : Type u} {e : ι → T.carrier.obj (op W)} {M M' : PresheafOfModules.{u} R}

lemma tensorMapApp_scatter_mapRange (φ : M ⟶ M') {U : Opens Y} (i : U ⟶ W)
    (c : ι →₀ M.obj (op U)) :
    T.tensorMapApp φ U (T.scatter e M i c) =
      T.scatter e M' i (Finsupp.mapRange.addMonoidHom (φ.app (op U)).hom.toAddMonoidHom c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add c d hc hd => simp only [map_add, hc, hd]
  | single a m =>
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single, scatter_single,
      scatter_single]
    exact T.tensorMapApp_tmul φ _ _ _

variable {T} in
/-- Below an open on which `T` is free, tensoring preserves injectivity of sections. -/
theorem IsFreeBelow.injective_tensorMapApp (he : T.IsFreeBelow e) (φ : M ⟶ M') {U : Opens Y}
    (i : U ⟶ W) (hφ : Function.Injective (φ.app (op U))) :
    Function.Injective (T.tensorMapApp φ U) := by
  intro x y h
  obtain ⟨c, rfl⟩ := (he.bijective_scatter M i).2 x
  obtain ⟨d, rfl⟩ := (he.bijective_scatter M i).2 y
  rw [tensorMapApp_scatter_mapRange, tensorMapApp_scatter_mapRange] at h
  exact congrArg _ (Finsupp.mapRange_injective _ (map_zero _) hφ
    ((he.bijective_scatter M' i).1 h))

end Presheaf

variable {S R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  (T : RelativeBimodule (𝟙 Y) S.obj R.obj)

/-- Tensoring with a bimodule locally free from the right and sheafifying keeps monomorphisms. -/
theorem mono_sheafTensor_map (hT : T.IsLocallyFreeRight) {M M' : PresheafOfModules.{u} R.obj}
    (φ : M ⟶ M') [Mono φ] : Mono (T.sheafTensor.map φ) := by
  let E := PresheafOfModules.sheafification.{u} (𝟙 S.obj)
  have hzero : DerivedTensor.IsLocallyZero (kernel (T.tensor.map φ)) := by
    intro U m y hy
    obtain ⟨W, hyW, ι, e, he⟩ := hT y
    refine ⟨U ⊓ W, inf_le_left, ⟨hy, hyW⟩, ?_⟩
    have hinj : Function.Injective ((T.tensor.map φ).app (op (U ⊓ W))) :=
      he.injective_tensorMapApp φ (homOfLE inf_le_right)
        ((ModuleCat.mono_iff_injective _).1
          (inferInstanceAs (Mono ((PresheafOfModules.evaluation R.obj (op (U ⊓ W))).map φ))))
    have hι : Function.Injective ((kernel.ι (T.tensor.map φ)).app (op (U ⊓ W))) :=
      (ModuleCat.mono_iff_injective _).1
        (inferInstanceAs (Mono ((PresheafOfModules.evaluation S.obj (op (U ⊓ W))).map
          (kernel.ι (T.tensor.map φ)))))
    refine hι (hinj ?_)
    refine (congrArg (fun g : kernel (T.tensor.map φ) ⟶ T.tensor.obj M' => g.app (op (U ⊓ W)) _)
      (kernel.condition (T.tensor.map φ))).trans ?_
    exact ((congrArg ((T.tensor.map φ).app (op (U ⊓ W))) (map_zero _)).trans (map_zero _)).symm
  exact Preadditive.mono_of_isZero_kernel _
    (((DerivedTensor.isZero_sheafification_iff _).2 hzero).of_iso
      (PreservesKernel.iso E (T.tensor.map φ)).symm)

/-- **Flatness.** Tensoring with a bimodule locally free from the right and sheafifying is left
exact. -/
theorem preservesFiniteLimits_sheafTensor (hT : T.IsLocallyFreeRight) :
    PreservesFiniteLimits T.sheafTensor := by
  rw [Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]
  intro C hC
  have : PreservesColimitsOfSize.{0, 0} T.sheafTensor :=
    T.presheafSheafTensorAdjunction.leftAdjoint_preservesColimits
  have := hC.mono_f
  have := hC.epi_g
  exact ⟨hC.exact.map_of_epi_of_preservesCokernel _ inferInstance inferInstance,
    T.mono_sheafTensor_map hT C.f⟩

variable {k : Type u} [CommRing k] (α : constRing Y k ⟶ R.obj)

/-- An exact functor keeps the augmentation of a resolution a quasi-isomorphism. -/
private theorem quasiIso_whiskerLeft_mapAugmentation_app {C A D : Type*} [Category C] [Category A]
    [Category D] [Abelian A] [Preadditive D] [HasZeroObject D] [CategoryWithHomology D]
    (K : C ⥤ A) (Λ : Abelian.LeftResolution (𝟭 A)) (H : A ⥤ D)
    [H.Additive] [H.PreservesHomology] (X : C) :
    QuasiIso ((Functor.whiskerLeft K (Λ.mapAugmentation H)).app X) := by
  have := Λ.quasiIso_extendAugmentation_app (K.obj X)
  exact inferInstanceAs (QuasiIso ((H.mapHomologicalComplex _).map
    (Λ.extendAugmentation.app (K.obj X)) ≫
      (HomologicalComplex.singleMapHomologicalComplex H (ComplexShape.up ℤ) 0).hom.app (K.obj X)))

/-- For a bimodule locally free from the right, the resolution of every module computes the
tensor product. -/
theorem quasiIso_tensorResolutionAugmentation_app (hT : T.IsLocallyFreeRight)
    (M : SheafOfModules.{u} R) : QuasiIso ((tensorResolutionAugmentation α T).app M) := by
  have := preservesFiniteLimits_sheafTensor T hT
  have : PreservesColimitsOfSize.{0, 0} T.sheafTensor :=
    T.presheafSheafTensorAdjunction.leftAdjoint_preservesColimits
  have : PreservesFiniteColimits T.sheafTensor :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  have : T.sheafTensor.PreservesHomology :=
    Functor.preservesHomologyOfExact _
  exact quasiIso_whiskerLeft_mapAugmentation_app (SheafOfModules.forget R) (inducedResolution α)
    T.sheafTensor M

/-- **The derived tensor product with a bimodule locally free from the right is the tensor
product** on a module in degree zero. -/
theorem quasiIso_tensorComplexAugmentation_single (hT : T.IsLocallyFreeRight)
    (M : SheafOfModules.{u} R) :
    QuasiIso ((tensorComplexAugmentation α T).app
      ((CochainComplex.singleFunctor (SheafOfModules.{u} R) 0).obj M)) :=
  quasiIso_tensorComplexAugmentation_app α T _
    (fun _ hp => HomologicalComplex.isZero_single_obj_X _ _ _ _ hp.ne')
    (fun _ => quasiIso_tensorResolutionAugmentation_app T α hT _)

end ClassicalLanglands.RelativeBimodule
