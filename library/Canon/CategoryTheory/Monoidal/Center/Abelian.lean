/-
The abelian structure of the Drinfeld centre.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory

/-!
# The abelian structure of the Drinfeld centre

For an abelian monoidal category `C` whose tensor product is exact in each variable, the Drinfeld
centre `Center C` is abelian: kernels, cokernels, the zero object and biproducts are those of `C`
with the half-braiding that they inherit.

## Main definitions

* `CategoryTheory.Center.kernelObj`, `CategoryTheory.Center.cokernelObj`: kernels and cokernels in
  the centre.
* `CategoryTheory.Center.biprodObj`: biproducts in the centre.
* `CategoryTheory.Center.abelian`: the centre is an abelian category.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory Limits

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- In a rigid monoidal category `X ⊗ -` preserves finite limits: it is right adjoint to
`Xᘁ ⊗ -`. -/
theorem MonoidalCategory.preservesFiniteLimits_tensorLeft_of_rigid (X : C) :
    PreservesFiniteLimits (tensorLeft X) :=
  haveI : PreservesLimitsOfSize.{0, 0} (tensorLeft X) :=
    (tensorLeftAdjunction X Xᘁ).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

/-- In a rigid monoidal category `X ⊗ -` preserves finite colimits: it is left adjoint to
`ᘁX ⊗ -`. -/
theorem MonoidalCategory.preservesFiniteColimits_tensorLeft_of_rigid (X : C) :
    PreservesFiniteColimits (tensorLeft X) :=
  haveI : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits _

/-- In a rigid monoidal category `- ⊗ X` preserves finite limits: it is right adjoint to
`- ⊗ ᘁX`. -/
theorem MonoidalCategory.preservesFiniteLimits_tensorRight_of_rigid (X : C) :
    PreservesFiniteLimits (tensorRight X) :=
  haveI : PreservesLimitsOfSize.{0, 0} (tensorRight X) :=
    (tensorRightAdjunction (ᘁX) X).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

/-- In a rigid monoidal category `- ⊗ X` preserves finite colimits: it is left adjoint to
`- ⊗ Xᘁ`. -/
theorem MonoidalCategory.preservesFiniteColimits_tensorRight_of_rigid (X : C) :
    PreservesFiniteColimits (tensorRight X) :=
  haveI : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    (tensorRightAdjunction X Xᘁ).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits _

end Rigid

namespace Center

section Kernels

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasKernels C]
  [∀ U : C, PreservesFiniteLimits (tensorLeft U)] [∀ U : C, PreservesFiniteLimits (tensorRight U)]

variable {X Y : Center C} (f : X ⟶ Y)

/-- `ker(f) ⊗ U` is a kernel of `f ▷ U` (`- ⊗ U` preserves kernels). -/
noncomputable def kernelTensorRightIsLimit (U : C) :=
  KernelFork.mapIsLimit _ (kernelIsKernel f.f) (tensorRight U)

/-- `U ⊗ ker(f)` is a kernel of `U ◁ f` (`U ⊗ -` preserves kernels). -/
noncomputable def kernelTensorLeftIsLimit (U : C) :=
  KernelFork.mapIsLimit _ (kernelIsKernel f.f) (tensorLeft U)

omit [∀ U : C, PreservesFiniteLimits (tensorLeft U)]
  [∀ U : C, PreservesFiniteLimits (tensorRight U)] in
/-- `(ι ▷ U ≫ β_X(U)) ≫ U ◁ f = 0`, `ι` the kernel of `f` in `C`. -/
theorem kernel_ι_whiskerRight_β_comp (U : C) :
    (kernel.ι f.f ▷ U ≫ (X.2.β U).hom) ≫ U ◁ f.f = 0 := by
  rw [Category.assoc, ← f.comm U, ← comp_whiskerRight_assoc, kernel.condition,
    MonoidalPreadditive.zero_whiskerRight, zero_comp]

omit [∀ U : C, PreservesFiniteLimits (tensorLeft U)]
  [∀ U : C, PreservesFiniteLimits (tensorRight U)] in
/-- `(U ◁ ι ≫ β_X(U)⁻¹) ≫ f ▷ U = 0`, `ι` the kernel of `f` in `C`. -/
theorem kernel_ι_whiskerLeft_βinv_comp (U : C) :
    (U ◁ kernel.ι f.f ≫ (X.2.β U).inv) ≫ f.f ▷ U = 0 := by
  rw [← cancel_mono (Y.2.β U).hom]
  simp only [Category.assoc]
  rw [f.comm U, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp, kernel.condition,
    MonoidalPreadditive.whiskerLeft_zero, zero_comp]

/-- The half-braiding of `ker(f)` at `U`, forward: the map `ker(f) ⊗ U → U ⊗ ker(f)` induced by
`β_X(U)`. -/
noncomputable def kernelβHom (U : C) : kernel f.f ⊗ U ⟶ U ⊗ kernel f.f :=
  (KernelFork.IsLimit.lift' (kernelTensorLeftIsLimit f U) _
    (kernel_ι_whiskerRight_β_comp f U)).1

omit [∀ U : C, PreservesFiniteLimits (tensorRight U)] in
/-- The forward half-braiding of `ker(f)` is the restriction of the one of `X`. -/
@[reassoc]
theorem kernelβHom_comp (U : C) :
    kernelβHom f U ≫ U ◁ kernel.ι f.f = kernel.ι f.f ▷ U ≫ (X.2.β U).hom :=
  (KernelFork.IsLimit.lift' (kernelTensorLeftIsLimit f U) _
    (kernel_ι_whiskerRight_β_comp f U)).2

/-- The half-braiding of `ker(f)` at `U`, backward, induced by `β_X(U)⁻¹`. -/
noncomputable def kernelβInv (U : C) : U ⊗ kernel f.f ⟶ kernel f.f ⊗ U :=
  (KernelFork.IsLimit.lift' (kernelTensorRightIsLimit f U) _
    (kernel_ι_whiskerLeft_βinv_comp f U)).1

omit [∀ U : C, PreservesFiniteLimits (tensorLeft U)] in
/-- The backward half-braiding of `ker(f)` is the restriction of the one of `X`. -/
@[reassoc]
theorem kernelβInv_comp (U : C) :
    kernelβInv f U ≫ kernel.ι f.f ▷ U = U ◁ kernel.ι f.f ≫ (X.2.β U).inv :=
  (KernelFork.IsLimit.lift' (kernelTensorRightIsLimit f U) _
    (kernel_ι_whiskerLeft_βinv_comp f U)).2

omit [∀ U : C, PreservesFiniteLimits (tensorRight U)] in
/-- `U ◁ ι` is a mono, `ι` the kernel of `f` in `C`. -/
theorem mono_whiskerLeft_kernel_ι (U : C) : Mono (U ◁ kernel.ι f.f) :=
  mono_of_isLimit_fork (kernelTensorLeftIsLimit f U)

omit [∀ U : C, PreservesFiniteLimits (tensorLeft U)] in
/-- `ι ▷ U` is a mono, `ι` the kernel of `f` in `C`. -/
theorem mono_whiskerRight_kernel_ι (U : C) : Mono (kernel.ι f.f ▷ U) :=
  mono_of_isLimit_fork (kernelTensorRightIsLimit f U)

/-- The half-braiding of `ker(f)`, restricted from the one of `X`. -/
noncomputable def kernelHalfBraiding : HalfBraiding (kernel f.f) where
  β U :=
    { hom := kernelβHom f U
      inv := kernelβInv f U
      hom_inv_id := by
        have := mono_whiskerRight_kernel_ι f U
        rw [← cancel_mono (kernel.ι f.f ▷ U), Category.assoc, kernelβInv_comp,
          kernelβHom_comp_assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        have := mono_whiskerLeft_kernel_ι f U
        rw [← cancel_mono (U ◁ kernel.ι f.f), Category.assoc, kernelβHom_comp,
          kernelβInv_comp_assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp] }
  monoidal U U' := by
    have := mono_whiskerLeft_kernel_ι f (U ⊗ U')
    rw [← cancel_mono ((U ⊗ U') ◁ kernel.ι f.f)]
    simp only [Category.assoc]
    rw [kernelβHom_comp, X.2.monoidal, ← associator_inv_naturality_right,
      ← MonoidalCategory.whiskerLeft_comp_assoc, kernelβHom_comp,
      MonoidalCategory.whiskerLeft_comp_assoc, ← associator_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, kernelβHom_comp, comp_whiskerRight_assoc,
      ← associator_inv_naturality_left_assoc]
  naturality {U U'} g := by
    have := mono_whiskerLeft_kernel_ι f U'
    rw [← cancel_mono (U' ◁ kernel.ι f.f)]
    simp only [Category.assoc]
    rw [kernelβHom_comp, whisker_exchange_assoc, X.2.naturality, ← whisker_exchange,
      kernelβHom_comp_assoc]

/-- The kernel of `f` in `Z(C)`: the kernel of `f` in `C` with the restricted half-braiding. -/
noncomputable def kernelObj : Center C := ⟨kernel f.f, kernelHalfBraiding f⟩

/-- The inclusion of the kernel of `f` in `Z(C)`. -/
noncomputable def kernelι : kernelObj f ⟶ X where
  f := kernel.ι f.f
  comm U := (kernelβHom_comp f U).symm

/-- `kernelι f ≫ f = 0`. -/
theorem kernelι_comp : kernelι f ≫ f = 0 :=
  Center.ext _ _ (kernel.condition f.f)

/-- The lift through `kernelι f` of a morphism of `Z(C)` killed by `f`. -/
noncomputable def kernelLift {W : Center C} (g : W ⟶ X) (hg : g ≫ f = 0) : W ⟶ kernelObj f where
  f := kernel.lift f.f g.f (congrArg Hom.f hg)
  comm U := by
    change kernel.lift f.f g.f _ ▷ U ≫ kernelβHom f U =
      (W.2.β U).hom ≫ U ◁ kernel.lift f.f g.f (congrArg Hom.f hg)
    have := mono_whiskerLeft_kernel_ι f U
    rw [← cancel_mono (U ◁ kernel.ι f.f)]
    simp only [Category.assoc]
    rw [kernelβHom_comp, ← comp_whiskerRight_assoc, kernel.lift_ι,
      ← MonoidalCategory.whiskerLeft_comp, kernel.lift_ι]
    exact g.comm U

/-- `kernelι f` is a kernel of `f` in `Z(C)`. -/
noncomputable def kernelIsLimit : IsLimit (KernelFork.ofι (kernelι f) (kernelι_comp f)) :=
  KernelFork.IsLimit.ofι _ _ (fun g hg => kernelLift f g hg)
    (fun _ _ => Center.ext _ _ (kernel.lift_ι _ _ _))
    (fun _ _ _ hm => Center.ext _ _ ((cancel_mono (kernel.ι f.f)).1
      ((congrArg Hom.f hm).trans (kernel.lift_ι _ _ _).symm)))

/-- `Z(C)` has kernels, computed in `C`. -/
theorem hasKernels : HasKernels (Center C) :=
  ⟨fun {_ _} f => HasLimit.mk ⟨_, kernelIsLimit f⟩⟩

end Kernels

section Cokernels

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasCokernels C]
  [∀ U : C, PreservesFiniteColimits (tensorLeft U)]
  [∀ U : C, PreservesFiniteColimits (tensorRight U)]

variable {X Y : Center C} (f : X ⟶ Y)

/-- `coker(f) ⊗ U` is a cokernel of `f ▷ U` (`- ⊗ U` preserves cokernels). -/
noncomputable def cokernelTensorRightIsColimit (U : C) :=
  CokernelCofork.mapIsColimit _ (cokernelIsCokernel f.f) (tensorRight U)

/-- `U ⊗ coker(f)` is a cokernel of `U ◁ f` (`U ⊗ -` preserves cokernels). -/
noncomputable def cokernelTensorLeftIsColimit (U : C) :=
  CokernelCofork.mapIsColimit _ (cokernelIsCokernel f.f) (tensorLeft U)

omit [∀ U : C, PreservesFiniteColimits (tensorLeft U)]
  [∀ U : C, PreservesFiniteColimits (tensorRight U)] in
/-- `f ▷ U ≫ β_Y(U) ≫ U ◁ π = 0`, `π` the cokernel of `f` in `C`. -/
theorem comp_β_whiskerLeft_cokernel_π (U : C) :
    f.f ▷ U ≫ (Y.2.β U).hom ≫ U ◁ cokernel.π f.f = 0 := by
  rw [f.comm_assoc U, ← MonoidalCategory.whiskerLeft_comp, cokernel.condition,
    MonoidalPreadditive.whiskerLeft_zero, comp_zero]

omit [∀ U : C, PreservesFiniteColimits (tensorLeft U)]
  [∀ U : C, PreservesFiniteColimits (tensorRight U)] in
/-- `U ◁ f ≫ β_Y(U)⁻¹ ≫ π ▷ U = 0`, `π` the cokernel of `f` in `C`. -/
theorem comp_βinv_whiskerRight_cokernel_π (U : C) :
    U ◁ f.f ≫ (Y.2.β U).inv ≫ cokernel.π f.f ▷ U = 0 := by
  rw [← cancel_epi (X.2.β U).hom, ← Category.assoc, ← f.comm U, Category.assoc,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight, cokernel.condition,
    MonoidalPreadditive.zero_whiskerRight, comp_zero]

/-- The half-braiding of `coker(f)` at `U`, forward, induced by `β_Y(U)`. -/
noncomputable def cokernelβHom (U : C) : cokernel f.f ⊗ U ⟶ U ⊗ cokernel f.f :=
  (CokernelCofork.IsColimit.desc' (cokernelTensorRightIsColimit f U) _
    (comp_β_whiskerLeft_cokernel_π f U)).1

omit [∀ U : C, PreservesFiniteColimits (tensorLeft U)] in
/-- The forward half-braiding of `coker(f)` is induced by the one of `Y`. -/
@[reassoc]
theorem cokernel_π_comp_βHom (U : C) :
    cokernel.π f.f ▷ U ≫ cokernelβHom f U = (Y.2.β U).hom ≫ U ◁ cokernel.π f.f :=
  (CokernelCofork.IsColimit.desc' (cokernelTensorRightIsColimit f U) _
    (comp_β_whiskerLeft_cokernel_π f U)).2

/-- The half-braiding of `coker(f)` at `U`, backward, induced by `β_Y(U)⁻¹`. -/
noncomputable def cokernelβInv (U : C) : U ⊗ cokernel f.f ⟶ cokernel f.f ⊗ U :=
  (CokernelCofork.IsColimit.desc' (cokernelTensorLeftIsColimit f U) _
    (comp_βinv_whiskerRight_cokernel_π f U)).1

omit [∀ U : C, PreservesFiniteColimits (tensorRight U)] in
/-- The backward half-braiding of `coker(f)` is induced by the one of `Y`. -/
@[reassoc]
theorem cokernel_π_comp_βInv (U : C) :
    U ◁ cokernel.π f.f ≫ cokernelβInv f U = (Y.2.β U).inv ≫ cokernel.π f.f ▷ U :=
  (CokernelCofork.IsColimit.desc' (cokernelTensorLeftIsColimit f U) _
    (comp_βinv_whiskerRight_cokernel_π f U)).2

omit [∀ U : C, PreservesFiniteColimits (tensorRight U)] in
/-- `U ◁ π` is an epi, `π` the cokernel of `f` in `C`. -/
theorem epi_whiskerLeft_cokernel_π (U : C) : Epi (U ◁ cokernel.π f.f) :=
  epi_of_isColimit_cofork (cokernelTensorLeftIsColimit f U)

omit [∀ U : C, PreservesFiniteColimits (tensorLeft U)] in
/-- `π ▷ U` is an epi, `π` the cokernel of `f` in `C`. -/
theorem epi_whiskerRight_cokernel_π (U : C) : Epi (cokernel.π f.f ▷ U) :=
  epi_of_isColimit_cofork (cokernelTensorRightIsColimit f U)

/-- The half-braiding of `coker(f)`, induced by the one of `Y`. -/
noncomputable def cokernelHalfBraiding : HalfBraiding (cokernel f.f) where
  β U :=
    { hom := cokernelβHom f U
      inv := cokernelβInv f U
      hom_inv_id := by
        have := epi_whiskerRight_cokernel_π f U
        rw [← cancel_epi (cokernel.π f.f ▷ U), cokernel_π_comp_βHom_assoc, cokernel_π_comp_βInv,
          Iso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := by
        have := epi_whiskerLeft_cokernel_π f U
        rw [← cancel_epi (U ◁ cokernel.π f.f), cokernel_π_comp_βInv_assoc, cokernel_π_comp_βHom,
          Iso.inv_hom_id_assoc, Category.comp_id] }
  monoidal U U' := by
    have := epi_whiskerRight_cokernel_π f (U ⊗ U')
    rw [← cancel_epi (cokernel.π f.f ▷ (U ⊗ U'))]
    change _ ≫ cokernelβHom f (U ⊗ U') = _ ≫ ((α_ _ _ _).inv ≫ cokernelβHom f U ▷ U' ≫
      (α_ _ _ _).hom ≫ U ◁ cokernelβHom f U' ≫ (α_ _ _ _).inv)
    rw [cokernel_π_comp_βHom, Y.2.monoidal, associator_inv_naturality_left_assoc,
      ← comp_whiskerRight_assoc, cokernel_π_comp_βHom, comp_whiskerRight_assoc,
      associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      cokernel_π_comp_βHom, MonoidalCategory.whiskerLeft_comp_assoc,
      associator_inv_naturality_right]
    simp only [Category.assoc]
  naturality {U U'} g := by
    have := epi_whiskerRight_cokernel_π f U
    rw [← cancel_epi (cokernel.π f.f ▷ U)]
    change _ ≫ _ ≫ cokernelβHom f U' = _ ≫ cokernelβHom f U ≫ _
    rw [← whisker_exchange_assoc, cokernel_π_comp_βHom, cokernel_π_comp_βHom_assoc,
      Y.2.naturality_assoc, whisker_exchange]

/-- The cokernel of `f` in `Z(C)`: the cokernel of `f` in `C` with the induced half-braiding. -/
noncomputable def cokernelObj : Center C := ⟨cokernel f.f, cokernelHalfBraiding f⟩

/-- The projection onto the cokernel of `f` in `Z(C)`. -/
noncomputable def cokernelπ : Y ⟶ cokernelObj f where
  f := cokernel.π f.f
  comm U := cokernel_π_comp_βHom f U

/-- `f ≫ cokernelπ f = 0`. -/
theorem comp_cokernelπ : f ≫ cokernelπ f = 0 :=
  Center.ext _ _ (cokernel.condition f.f)

/-- The descent through `cokernelπ f` of a morphism of `Z(C)` killing `f`. -/
noncomputable def cokernelDesc {W : Center C} (g : Y ⟶ W) (hg : f ≫ g = 0) :
    cokernelObj f ⟶ W where
  f := cokernel.desc f.f g.f (congrArg Hom.f hg)
  comm U := by
    change cokernel.desc f.f g.f (congrArg Hom.f hg) ▷ U ≫ (W.2.β U).hom =
      cokernelβHom f U ≫ U ◁ cokernel.desc f.f g.f (congrArg Hom.f hg)
    have := epi_whiskerRight_cokernel_π f U
    rw [← cancel_epi (cokernel.π f.f ▷ U), ← comp_whiskerRight_assoc, cokernel.π_desc,
      cokernel_π_comp_βHom_assoc, ← MonoidalCategory.whiskerLeft_comp, cokernel.π_desc]
    exact g.comm U

/-- `cokernelπ f` is a cokernel of `f` in `Z(C)`. -/
noncomputable def cokernelIsColimit :
    IsColimit (CokernelCofork.ofπ (cokernelπ f) (comp_cokernelπ f)) :=
  CokernelCofork.IsColimit.ofπ _ _ (fun g hg => cokernelDesc f g hg)
    (fun _ _ => Center.ext _ _ (cokernel.π_desc _ _ _))
    (fun _ _ _ hm => Center.ext _ _ ((cancel_epi (cokernel.π f.f)).1
      ((congrArg Hom.f hm).trans (cokernel.π_desc _ _ _).symm)))

/-- `Z(C)` has cokernels, computed in `C`. -/
theorem hasCokernels : HasCokernels (Center C) :=
  ⟨fun {_ _} f => HasColimit.mk ⟨_, cokernelIsColimit f⟩⟩

end Cokernels

section Zero

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasZeroObject C]

open ZeroObject

/-- The half-braiding of the zero object: the unique isomorphism `0 ⊗ U ≅ U ⊗ 0` of zero
objects. -/
noncomputable def zeroHalfBraiding : HalfBraiding (0 : C) where
  β U := (Functor.map_isZero (tensorRight U) (isZero_zero C)).iso
    (Functor.map_isZero (tensorLeft U) (isZero_zero C))
  monoidal U U' := (Functor.map_isZero (tensorRight (U ⊗ U')) (isZero_zero C)).eq_of_src _ _
  naturality {U _} _ := (Functor.map_isZero (tensorRight U) (isZero_zero C)).eq_of_src _ _

/-- The zero object of `Z(C)`: the zero object of `C` with its only half-braiding. -/
noncomputable def zeroObj : Center C := ⟨0, zeroHalfBraiding⟩

/-- `zeroObj` is a zero object of `Z(C)`. -/
theorem isZero_zeroObj : IsZero (zeroObj : Center C) :=
  ⟨fun _ => ⟨⟨⟨0⟩, fun _ => Center.ext _ _ ((isZero_zero C).eq_of_src _ _)⟩⟩,
    fun _ => ⟨⟨⟨0⟩, fun _ => Center.ext _ _ ((isZero_zero C).eq_of_tgt _ _)⟩⟩⟩

/-- `Z(C)` has a zero object. -/
theorem hasZeroObject : HasZeroObject (Center C) :=
  ⟨⟨zeroObj, isZero_zeroObj⟩⟩

end Zero

section Biproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasBinaryBiproducts C]

variable (X Y : Center C)

/-- The half-braiding of `X ⊞ Y` at `U`, forward: `β_X(U) ⊞ β_Y(U)`. -/
noncomputable def biprodβHom (U : C) : (X.1 ⊞ Y.1) ⊗ U ⟶ U ⊗ (X.1 ⊞ Y.1) :=
  biprod.fst ▷ U ≫ (X.2.β U).hom ≫ U ◁ biprod.inl +
    biprod.snd ▷ U ≫ (Y.2.β U).hom ≫ U ◁ biprod.inr

/-- The half-braiding of `X ⊞ Y` at `U`, backward: `β_X(U)⁻¹ ⊞ β_Y(U)⁻¹`. -/
noncomputable def biprodβInv (U : C) : U ⊗ (X.1 ⊞ Y.1) ⟶ (X.1 ⊞ Y.1) ⊗ U :=
  U ◁ biprod.fst ≫ (X.2.β U).inv ≫ biprod.inl ▷ U +
    U ◁ biprod.snd ≫ (Y.2.β U).inv ≫ biprod.inr ▷ U

/-- On the first summand, the forward half-braiding of `X ⊞ Y` is the one of `X`. -/
@[reassoc]
theorem inl_biprodβHom (U : C) :
    biprod.inl ▷ U ≫ biprodβHom X Y U = (X.2.β U).hom ≫ U ◁ biprod.inl := by
  simp [biprodβHom, ← comp_whiskerRight_assoc]

/-- On the second summand, the forward half-braiding of `X ⊞ Y` is the one of `Y`. -/
@[reassoc]
theorem inr_biprodβHom (U : C) :
    biprod.inr ▷ U ≫ biprodβHom X Y U = (Y.2.β U).hom ≫ U ◁ biprod.inr := by
  simp [biprodβHom, ← comp_whiskerRight_assoc]

/-- On the first summand, the backward half-braiding of `X ⊞ Y` is the one of `X`. -/
@[reassoc]
theorem inl_biprodβInv (U : C) :
    U ◁ biprod.inl ≫ biprodβInv X Y U = (X.2.β U).inv ≫ biprod.inl ▷ U := by
  simp [biprodβInv, ← MonoidalCategory.whiskerLeft_comp_assoc]

/-- On the second summand, the backward half-braiding of `X ⊞ Y` is the one of `Y`. -/
@[reassoc]
theorem inr_biprodβInv (U : C) :
    U ◁ biprod.inr ≫ biprodβInv X Y U = (Y.2.β U).inv ≫ biprod.inr ▷ U := by
  simp [biprodβInv, ← MonoidalCategory.whiskerLeft_comp_assoc]

/-- Followed by the first projection, the forward half-braiding of `X ⊞ Y` is the one of `X`. -/
theorem biprodβHom_fst (U : C) :
    biprodβHom X Y U ≫ U ◁ biprod.fst = biprod.fst ▷ U ≫ (X.2.β U).hom := by
  simp [biprodβHom, ← MonoidalCategory.whiskerLeft_comp]

/-- Followed by the second projection, the forward half-braiding of `X ⊞ Y` is the one of `Y`. -/
theorem biprodβHom_snd (U : C) :
    biprodβHom X Y U ≫ U ◁ biprod.snd = biprod.snd ▷ U ≫ (Y.2.β U).hom := by
  simp [biprodβHom, ← MonoidalCategory.whiskerLeft_comp]

/-- Morphisms out of `(X ⊞ Y) ⊗ U` agree if they agree on both summands. -/
theorem whiskerRight_biprod_hom_ext {U : C} {W : C} {a b : (X.1 ⊞ Y.1) ⊗ U ⟶ W}
    (hl : biprod.inl ▷ U ≫ a = biprod.inl ▷ U ≫ b)
    (hr : biprod.inr ▷ U ≫ a = biprod.inr ▷ U ≫ b) : a = b := by
  have h : (𝟙 ((X.1 ⊞ Y.1) ⊗ U)) =
      biprod.fst ▷ U ≫ biprod.inl ▷ U + biprod.snd ▷ U ≫ biprod.inr ▷ U := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, ← MonoidalPreadditive.add_whiskerRight,
      biprod.total, id_whiskerRight]
  rw [← Category.id_comp a, ← Category.id_comp b, h, Preadditive.add_comp, Preadditive.add_comp,
    Category.assoc, Category.assoc, hl, Category.assoc, Category.assoc, hr]

/-- Morphisms out of `U ⊗ (X ⊞ Y)` agree if they agree on both summands. -/
theorem whiskerLeft_biprod_hom_ext {U : C} {W : C} {a b : U ⊗ (X.1 ⊞ Y.1) ⟶ W}
    (hl : U ◁ biprod.inl ≫ a = U ◁ biprod.inl ≫ b)
    (hr : U ◁ biprod.inr ≫ a = U ◁ biprod.inr ≫ b) : a = b := by
  have h : (𝟙 (U ⊗ (X.1 ⊞ Y.1))) =
      U ◁ biprod.fst ≫ U ◁ biprod.inl + U ◁ biprod.snd ≫ U ◁ biprod.inr := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalPreadditive.whiskerLeft_add, biprod.total, MonoidalCategory.whiskerLeft_id]
  rw [← Category.id_comp a, ← Category.id_comp b, h, Preadditive.add_comp, Preadditive.add_comp,
    Category.assoc, Category.assoc, hl, Category.assoc, Category.assoc, hr]

/-- The half-braiding of `X ⊞ Y`, `β_X ⊞ β_Y`. -/
noncomputable def biprodHalfBraiding : HalfBraiding (X.1 ⊞ Y.1) where
  β U :=
    { hom := biprodβHom X Y U
      inv := biprodβInv X Y U
      hom_inv_id := whiskerRight_biprod_hom_ext X Y
        (by rw [inl_biprodβHom_assoc, inl_biprodβInv, Iso.hom_inv_id_assoc, Category.comp_id])
        (by rw [inr_biprodβHom_assoc, inr_biprodβInv, Iso.hom_inv_id_assoc, Category.comp_id])
      inv_hom_id := whiskerLeft_biprod_hom_ext X Y
        (by rw [inl_biprodβInv_assoc, inl_biprodβHom, Iso.inv_hom_id_assoc, Category.comp_id])
        (by rw [inr_biprodβInv_assoc, inr_biprodβHom, Iso.inv_hom_id_assoc, Category.comp_id]) }
  monoidal U U' := by
    apply whiskerRight_biprod_hom_ext X Y
    · rw [inl_biprodβHom, X.2.monoidal, associator_inv_naturality_left_assoc,
        ← comp_whiskerRight_assoc, inl_biprodβHom, comp_whiskerRight_assoc,
        associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        inl_biprodβHom, MonoidalCategory.whiskerLeft_comp_assoc,
        associator_inv_naturality_right]
      simp only [Category.assoc]
    · rw [inr_biprodβHom, Y.2.monoidal, associator_inv_naturality_left_assoc,
        ← comp_whiskerRight_assoc, inr_biprodβHom, comp_whiskerRight_assoc,
        associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        inr_biprodβHom, MonoidalCategory.whiskerLeft_comp_assoc,
        associator_inv_naturality_right]
      simp only [Category.assoc]
  naturality {U U'} g := by
    apply whiskerRight_biprod_hom_ext X Y
    · rw [← whisker_exchange_assoc, inl_biprodβHom, inl_biprodβHom_assoc,
        X.2.naturality_assoc, whisker_exchange]
    · rw [← whisker_exchange_assoc, inr_biprodβHom, inr_biprodβHom_assoc,
        Y.2.naturality_assoc, whisker_exchange]

/-- `X ⊞ Y` in `Z(C)`: the biproduct in `C` with the half-braiding `β_X ⊞ β_Y`. -/
noncomputable def biprodObj : Center C := ⟨X.1 ⊞ Y.1, biprodHalfBraiding X Y⟩

/-- The bicone of `X ⊞ Y` in `Z(C)`: the projections and inclusions of `C`. -/
noncomputable def biprodBicone : BinaryBicone X Y where
  pt := biprodObj X Y
  fst := ⟨biprod.fst, fun U => (biprodβHom_fst X Y U).symm⟩
  snd := ⟨biprod.snd, fun U => (biprodβHom_snd X Y U).symm⟩
  inl := ⟨biprod.inl, fun U => inl_biprodβHom X Y U⟩
  inr := ⟨biprod.inr, fun U => inr_biprodβHom X Y U⟩
  inl_fst := Center.ext _ _ biprod.inl_fst
  inl_snd := Center.ext _ _ biprod.inl_snd
  inr_fst := Center.ext _ _ biprod.inr_fst
  inr_snd := Center.ext _ _ biprod.inr_snd

/-- The bicone `biprodBicone X Y` is a biproduct in `Z(C)`. -/
noncomputable def biprodBiconeIsBilimit : (biprodBicone X Y).IsBilimit :=
  isBinaryBilimitOfTotal _ (Center.ext _ _ biprod.total)

/-- `Z(C)` has binary biproducts, computed in `C`. -/
theorem hasBinaryBiproductsOfLinear : HasBinaryBiproducts (Center C) :=
  ⟨fun X Y => HasBinaryBiproduct.mk ⟨_, biprodBiconeIsBilimit X Y⟩⟩

attribute [local instance] hasZeroObject hasBinaryBiproductsOfLinear in
/-- `Z(C)` has finite products (binary biproducts and a zero object). -/
theorem hasFiniteProducts [HasZeroObject C] : HasFiniteProducts (Center C) :=
  hasFiniteProducts_of_has_binary_and_terminal

end Biproducts

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ U : C, PreservesFiniteLimits (tensorLeft U)] [∀ U : C, PreservesFiniteLimits (tensorRight U)]
  [∀ U : C, PreservesFiniteColimits (tensorLeft U)]
  [∀ U : C, PreservesFiniteColimits (tensorRight U)]

attribute [local instance] hasKernels hasCokernels hasZeroObject hasFiniteProducts

omit [∀ U : C, PreservesFiniteColimits (tensorLeft U)]
  [∀ U : C, PreservesFiniteColimits (tensorRight U)] in
/-- A mono of `Z(C)` is a mono of `C`. -/
theorem mono_f {X Y : Center C} (m : X ⟶ Y) [Mono m] : Mono m.f := by
  have h : kernelι m = 0 := (cancel_mono m).1 ((kernelι_comp m).trans zero_comp.symm)
  exact Preadditive.mono_of_kernel_zero (congrArg Hom.f h)

omit [∀ U : C, PreservesFiniteLimits (tensorLeft U)]
  [∀ U : C, PreservesFiniteLimits (tensorRight U)] in
/-- An epi of `Z(C)` is an epi of `C`. -/
theorem epi_f {X Y : Center C} (m : X ⟶ Y) [Epi m] : Epi m.f := by
  have h : cokernelπ m = 0 := (cancel_epi m).1 ((comp_cokernelπ m).trans comp_zero.symm)
  exact Preadditive.epi_of_cokernel_zero (congrArg Hom.f h)

/-- For a mono `m` of `Z(C)`, the lift in `C` through `m` of a morphism killed by the cokernel
of `m`. -/
noncomputable def monoLift {X Y W : Center C} (m : X ⟶ Y) [Mono m] (g : W ⟶ Y)
    (hg : g ≫ cokernelπ m = 0) : W.1 ⟶ X.1 :=
  haveI := mono_f m
  (KernelFork.IsLimit.lift' (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel m.f)) g.f
    (congrArg Hom.f hg)).1

/-- `monoLift m g hg ≫ m = g` in `C`. -/
theorem monoLift_comp {X Y W : Center C} (m : X ⟶ Y) [Mono m] (g : W ⟶ Y)
    (hg : g ≫ cokernelπ m = 0) : monoLift m g hg ≫ m.f = g.f :=
  haveI := mono_f m
  (KernelFork.IsLimit.lift' (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel m.f)) g.f
    (congrArg Hom.f hg)).2

/-- A mono of `Z(C)` is the kernel of its cokernel. -/
@[instance_reducible]
noncomputable def normalMono {X Y : Center C} (m : X ⟶ Y) [Mono m] : NormalMono m where
  Z := cokernelObj m
  g := cokernelπ m
  w := comp_cokernelπ m
  isLimit := KernelFork.IsLimit.ofι _ _
    (fun g hg => ⟨monoLift m g hg, fun U => by
      have := mono_f m
      have : Mono (U ◁ m.f) := (tensorLeft U).map_mono m.f
      rw [← cancel_mono (U ◁ m.f)]
      simp only [Category.assoc]
      rw [← m.comm U, ← comp_whiskerRight_assoc, monoLift_comp,
        ← MonoidalCategory.whiskerLeft_comp, monoLift_comp]
      exact g.comm U⟩)
    (fun g hg => Center.ext _ _ (monoLift_comp m g hg))
    (fun g hg _ hn => by
      have := mono_f m
      exact Center.ext _ _ ((cancel_mono m.f).1
        ((congrArg Hom.f hn).trans (monoLift_comp m g hg).symm)))

/-- For an epi `m` of `Z(C)`, the descent in `C` through `m` of a morphism killed by the kernel
of `m`. -/
noncomputable def epiDesc {X Y W : Center C} (m : X ⟶ Y) [Epi m] (g : X ⟶ W)
    (hg : kernelι m ≫ g = 0) : Y.1 ⟶ W.1 :=
  haveI := epi_f m
  (CokernelCofork.IsColimit.desc' (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel m.f)) g.f
    (congrArg Hom.f hg)).1

/-- `m ≫ epiDesc m g hg = g` in `C`. -/
theorem comp_epiDesc {X Y W : Center C} (m : X ⟶ Y) [Epi m] (g : X ⟶ W)
    (hg : kernelι m ≫ g = 0) : m.f ≫ epiDesc m g hg = g.f :=
  haveI := epi_f m
  (CokernelCofork.IsColimit.desc' (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel m.f)) g.f
    (congrArg Hom.f hg)).2

/-- An epi of `Z(C)` is the cokernel of its kernel. -/
@[instance_reducible]
noncomputable def normalEpi {X Y : Center C} (m : X ⟶ Y) [Epi m] : NormalEpi m where
  W := kernelObj m
  g := kernelι m
  w := kernelι_comp m
  isColimit := CokernelCofork.IsColimit.ofπ _ _
    (fun g hg => ⟨epiDesc m g hg, fun U => by
      have := epi_f m
      have : Epi (m.f ▷ U) := (tensorRight U).map_epi m.f
      rw [← cancel_epi (m.f ▷ U), ← comp_whiskerRight_assoc, comp_epiDesc, m.comm_assoc,
        ← MonoidalCategory.whiskerLeft_comp, comp_epiDesc]
      exact g.comm U⟩)
    (fun g hg => Center.ext _ _ (comp_epiDesc m g hg))
    (fun g hg _ hn => by
      have := epi_f m
      exact Center.ext _ _ ((cancel_epi m.f).1
        ((congrArg Hom.f hn).trans (comp_epiDesc m g hg).symm)))

/-- The Drinfeld centre `Z(C)` of an abelian monoidal category `C` with additive `⊗` whose `⊗` is
exact in each variable (for instance a rigid one) is abelian, with kernels, cokernels, zero object
and biproducts computed in `C`. -/
noncomputable local instance abelian : Abelian (Center C) where
  normalMonoOfMono f _ := ⟨normalMono f⟩
  normalEpiOfEpi f _ := ⟨normalEpi f⟩

end Abelian

end Center

end CategoryTheory
