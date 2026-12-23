/-
The category of objects with a twisted half-braiding is abelian and locally finite.
-/
import Canon.CategoryTheory.Monoidal.Fusion.OverSymmetric.CenterOverLinear
import Canon.Lemmas.FieldTheoryResults.TVRT.AbelianOfForget
import Canon.Lemmas.FieldTheoryResults.TVRT.CocentreInduced
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# The abelian category of twisted half-braidings

In an abelian rigid category tensoring with an object is exact, so kernels, cokernels and direct
sums of objects with twisted half-braidings carry twisted half-braidings.

* `FieldTheoryResults.TVRT.isLocallyFinite_cocentre`: over a locally finite rigid category the objects with
  a twisted half-braiding form a locally finite category.
-/

noncomputable section

namespace FieldTheoryResults.TVRT

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open TensorCat.DrinfeldCocenter (ofRigid forget halfBraiding)

universe w v u

attribute [local instance] cocentrePreadditive

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C]

omit [RigidCategory C] in
/-- A composite that is zero has zero underlying composite. -/
theorem map_comp_eq_zero [RightRigidCategory C] {X Y Z : ofRigid C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : f ≫ g = 0) : (forget C).map f ≫ (forget C).map g = 0 :=
  congrArg (forget C).map h

section Kernel

variable {X Y : ofRigid C} (f : X ⟶ Y)

omit [MonoidalPreadditive C] in
/-- Tensoring the inclusion of a kernel on the left gives a monomorphism. -/
theorem mono_whiskerLeft_kernel (W : C) : Mono (W ◁ kernel.ι ((forget C).map f)) :=
  have := MonoidalCategory.preservesFiniteLimits_tensorLeft_of_rigid W
  inferInstanceAs (Mono ((tensorLeft W).map (kernel.ι ((forget C).map f))))

/-- The half-braiding of a kernel: both sides are kernels of `f` tensored with an object, and the
twisted half-braidings identify the two tensored morphisms. -/
def kernelBraiding (U : C) :
    kernel ((forget C).map f) ⊗ U ≅ ((Uᘁ : C)ᘁ : C) ⊗ kernel ((forget C).map f) :=
  have := MonoidalCategory.preservesFiniteLimits_tensorRight_of_rigid U
  have := MonoidalCategory.preservesFiniteLimits_tensorLeft_of_rigid ((Uᘁ : C)ᘁ : C)
  PreservesKernel.iso (tensorRight U) ((forget C).map f) ≪≫
    kernel.mapIso _ _ (halfBraiding X U) (halfBraiding Y U) (cocentre_comm f U) ≪≫
    (PreservesKernel.iso (tensorLeft ((Uᘁ : C)ᘁ : C)) ((forget C).map f)).symm

/-- The half-braiding of a kernel restricts that of the source. -/
theorem kernelBraiding_comp (U : C) :
    (kernelBraiding f U).hom ≫ ((Uᘁ : C)ᘁ : C) ◁ kernel.ι ((forget C).map f) =
      kernel.ι ((forget C).map f) ▷ U ≫ (halfBraiding X U).hom := by
  have := MonoidalCategory.preservesFiniteLimits_tensorRight_of_rigid U
  have := MonoidalCategory.preservesFiniteLimits_tensorLeft_of_rigid ((Uᘁ : C)ᘁ : C)
  change (kernelBraiding f U).hom ≫ (tensorLeft ((Uᘁ : C)ᘁ : C)).map _ =
    (tensorRight U).map _ ≫ _
  simp only [kernelBraiding, Iso.trans_hom, Iso.symm_hom, PreservesKernel.iso_hom,
    kernel.mapIso_hom, Category.assoc]
  erw [PreservesKernel.iso_inv_ι, kernel.lift_ι, kernelComparison_comp_ι_assoc]

/-- The kernel with its twisted half-braiding. -/
def kernelObj : ofRigid C :=
  ofJointlyMono (fun _ : Unit => X) (fun _ => kernel.ι ((forget C).map f)) (kernelBraiding f)
    (fun U _ => kernelBraiding_comp f U) fun W _ _ _ h =>
      have := mono_whiskerLeft_kernel f W
      (cancel_mono (W ◁ kernel.ι ((forget C).map f))).1 (h ())

/-- The inclusion of the kernel. -/
def kernelInc : kernelObj f ⟶ X :=
  cocentreHomMk (kernel.ι ((forget C).map f)) fun U => (kernelBraiding_comp f U).symm

/-- A morphism into the kernel that lifts a morphism commutes with the twisted half-braidings. -/
theorem comm_of_comp_kernel_ι {Z : ofRigid C} (g : Z ⟶ X)
    (h : (forget C).obj Z ⟶ kernel ((forget C).map f))
    (hh : h ≫ kernel.ι ((forget C).map f) = (forget C).map g) (U : C) :
    h ▷ U ≫ (kernelBraiding f U).hom = (halfBraiding Z U).hom ≫ ((Uᘁ : C)ᘁ : C) ◁ h := by
  have := mono_whiskerLeft_kernel f ((Uᘁ : C)ᘁ : C)
  rw [← cancel_mono (((Uᘁ : C)ᘁ : C) ◁ kernel.ι ((forget C).map f)), Category.assoc,
    kernelBraiding_comp, ← comp_whiskerRight_assoc, hh, cocentre_comm, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, hh]

/-- The inclusion of the kernel is killed by the morphism. -/
theorem kernelInc_comp : kernelInc f ≫ f = 0 :=
  cocentre_hom_ext (kernel.condition _)

/-- The kernel is one. -/
def kernelObjIsLimit : IsLimit (KernelFork.ofι (kernelInc f) (kernelInc_comp f)) :=
  KernelFork.IsLimit.ofι _ _
    (fun g hg => cocentreHomMk
      (kernel.lift _ ((forget C).map g)
        (map_comp_eq_zero hg)) fun U =>
        comm_of_comp_kernel_ι f g _ (kernel.lift_ι _ _ _) U)
    (fun _ _ => cocentre_hom_ext (kernel.lift_ι _ _ _))
    fun _ _ _ h => cocentre_hom_ext ((cancel_mono (kernel.ι ((forget C).map f))).1
      ((congrArg (forget C).map h).trans (kernel.lift_ι _ _ _).symm))

/-- The forgetful functor preserves the kernel. -/
theorem preservesKernel : PreservesLimit (parallelPair f 0) (forget C) :=
  have := forget_additive (C := C)
  preservesLimit_of_preserves_limit_cone (kernelObjIsLimit f)
    ((KernelFork.isLimitMapConeEquiv _ (forget C)).symm (kernelIsKernel _))

end Kernel

section Cokernel

variable {X Y : ofRigid C} (f : X ⟶ Y)

omit [MonoidalPreadditive C] in
/-- Tensoring the projection to a cokernel on the right gives an epimorphism. -/
theorem epi_whiskerRight_cokernel (W : C) : Epi (cokernel.π ((forget C).map f) ▷ W) :=
  have := MonoidalCategory.preservesFiniteColimits_tensorRight_of_rigid W
  inferInstanceAs (Epi ((tensorRight W).map (cokernel.π ((forget C).map f))))

/-- The half-braiding of a cokernel. -/
def cokernelBraiding (U : C) :
    cokernel ((forget C).map f) ⊗ U ≅ ((Uᘁ : C)ᘁ : C) ⊗ cokernel ((forget C).map f) :=
  have := MonoidalCategory.preservesFiniteColimits_tensorRight_of_rigid U
  have := MonoidalCategory.preservesFiniteColimits_tensorLeft_of_rigid ((Uᘁ : C)ᘁ : C)
  PreservesCokernel.iso (tensorRight U) ((forget C).map f) ≪≫
    cokernel.mapIso _ _ (halfBraiding X U) (halfBraiding Y U) (cocentre_comm f U) ≪≫
    (PreservesCokernel.iso (tensorLeft ((Uᘁ : C)ᘁ : C)) ((forget C).map f)).symm

/-- The half-braiding of a cokernel is induced by that of the target. -/
theorem comp_cokernelBraiding (U : C) :
    cokernel.π ((forget C).map f) ▷ U ≫ (cokernelBraiding f U).hom =
      (halfBraiding Y U).hom ≫ ((Uᘁ : C)ᘁ : C) ◁ cokernel.π ((forget C).map f) := by
  have := MonoidalCategory.preservesFiniteColimits_tensorRight_of_rigid U
  have := MonoidalCategory.preservesFiniteColimits_tensorLeft_of_rigid ((Uᘁ : C)ᘁ : C)
  change (tensorRight U).map _ ≫ (cokernelBraiding f U).hom =
    _ ≫ (tensorLeft ((Uᘁ : C)ᘁ : C)).map _
  simp only [cokernelBraiding, Iso.trans_hom, Iso.symm_hom, PreservesCokernel.iso_inv,
    cokernel.mapIso_hom]
  erw [PreservesCokernel.π_iso_hom_assoc, cokernel.π_desc_assoc, Category.assoc]
  exact congrArg ((halfBraiding Y U).hom ≫ ·)
    (π_comp_cokernelComparison ((forget C).map f) (tensorLeft ((Uᘁ : C)ᘁ : C)))

/-- The cokernel with its twisted half-braiding. -/
def cokernelObj : ofRigid C :=
  ofEpi Y (cokernel.π ((forget C).map f)) (cokernelBraiding f) (comp_cokernelBraiding f)
    (epi_whiskerRight_cokernel f)

/-- The projection to the cokernel. -/
def cokernelProj : Y ⟶ cokernelObj f :=
  cocentreHomMk (cokernel.π ((forget C).map f)) (comp_cokernelBraiding f)

/-- A morphism out of the cokernel that extends a morphism commutes with the twisted
half-braidings. -/
theorem comm_of_cokernel_π_comp {Z : ofRigid C} (g : Y ⟶ Z)
    (h : cokernel ((forget C).map f) ⟶ (forget C).obj Z)
    (hh : cokernel.π ((forget C).map f) ≫ h = (forget C).map g) (U : C) :
    h ▷ U ≫ (halfBraiding Z U).hom = (cokernelBraiding f U).hom ≫ ((Uᘁ : C)ᘁ : C) ◁ h := by
  have := epi_whiskerRight_cokernel f U
  rw [← cancel_epi (cokernel.π ((forget C).map f) ▷ U), ← comp_whiskerRight_assoc, hh,
    cocentre_comm, reassoc_of% (comp_cokernelBraiding f U),
    ← MonoidalCategory.whiskerLeft_comp, hh]

/-- The projection to the cokernel kills the morphism. -/
theorem comp_cokernelProj : f ≫ cokernelProj f = 0 :=
  cocentre_hom_ext (cokernel.condition _)

/-- The cokernel is one. -/
def cokernelObjIsColimit :
    IsColimit (CokernelCofork.ofπ (cokernelProj f) (comp_cokernelProj f)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun g hg => cocentreHomMk
      (cokernel.desc _ ((forget C).map g)
        (map_comp_eq_zero hg)) fun U =>
        comm_of_cokernel_π_comp f g _ (cokernel.π_desc _ _ _) U)
    (fun _ _ => cocentre_hom_ext (cokernel.π_desc _ _ _))
    fun _ _ _ h => cocentre_hom_ext ((cancel_epi (cokernel.π ((forget C).map f))).1
      ((congrArg (forget C).map h).trans (cokernel.π_desc _ _ _).symm))

/-- The forgetful functor preserves the cokernel. -/
theorem preservesCokernel : PreservesColimit (parallelPair f 0) (forget C) :=
  have := forget_additive (C := C)
  preservesColimit_of_preserves_colimit_cocone (cokernelObjIsColimit f)
    ((CokernelCofork.isColimitMapCoconeEquiv _ (forget C)).symm (cokernelIsCokernel _))

end Cokernel

section Sums

open ZeroObject

/-- Some object with a twisted half-braiding is zero. -/
theorem hasZeroObject_cocentre : HasZeroObject (ofRigid C) :=
  have h0 : IsZero (0 : C) := isZero_zero C
  have hr (U : C) : IsZero ((0 : C) ⊗ U) := ((tensorRight U).map_isZero h0)
  have hl (W : C) : IsZero (W ⊗ (0 : C)) := ((tensorLeft W).map_isZero h0)
  let Z : ofRigid C := ofMultiplicative 0 (fun U => (hr U).iso (hl _))
    (fun _ => (hl _).eq_of_tgt _ _) (fun _ _ => (hl _).eq_of_tgt _ _)
  ⟨⟨Z, (IsZero.iff_id_eq_zero Z).2 (cocentre_hom_ext (h0.eq_of_src _ _))⟩⟩

variable (X Y : ofRigid C)

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct
  preservesBinaryBiproducts_of_preservesBiproducts

/-- The half-braiding of a direct sum. -/
def sumBraiding (U : C) :
    ((forget C).obj X ⊞ (forget C).obj Y) ⊗ U ≅
      ((Uᘁ : C)ᘁ : C) ⊗ ((forget C).obj X ⊞ (forget C).obj Y) :=
  (tensorRight U).mapBiprod _ _ ≪≫ biprod.mapIso (halfBraiding X U) (halfBraiding Y U) ≪≫
    ((tensorLeft ((Uᘁ : C)ᘁ : C)).mapBiprod _ _).symm

omit [RigidCategory C] in
/-- The comparison of a sum of tensored objects, followed by a tensored projection. -/
theorem desc_whiskerLeft_fst (A B W : C) :
    biprod.desc (W ◁ (biprod.inl : A ⟶ A ⊞ B)) (W ◁ biprod.inr) ≫ W ◁ biprod.fst =
      biprod.fst := by
  ext <;> simp [← MonoidalCategory.whiskerLeft_comp]

omit [RigidCategory C] in
/-- The comparison of a sum of tensored objects, followed by the other tensored projection. -/
theorem desc_whiskerLeft_snd (A B W : C) :
    biprod.desc (W ◁ (biprod.inl : A ⟶ A ⊞ B)) (W ◁ biprod.inr) ≫ W ◁ biprod.snd =
      biprod.snd := by
  ext <;> simp [← MonoidalCategory.whiskerLeft_comp]

/-- The half-braiding of a direct sum is compared with those of the summands by the first
projection. -/
theorem sumBraiding_fst (U : C) :
    (sumBraiding X Y U).hom ≫ ((Uᘁ : C)ᘁ : C) ◁ biprod.fst =
      biprod.fst ▷ U ≫ (halfBraiding X U).hom := by
  dsimp [sumBraiding]
  erw [Category.assoc, Category.assoc, desc_whiskerLeft_fst, biprod.map_fst, biprod.lift_fst_assoc]
  rfl

/-- The half-braiding of a direct sum is compared with those of the summands by the second
projection. -/
theorem sumBraiding_snd (U : C) :
    (sumBraiding X Y U).hom ≫ ((Uᘁ : C)ᘁ : C) ◁ biprod.snd =
      biprod.snd ▷ U ≫ (halfBraiding Y U).hom := by
  dsimp [sumBraiding]
  erw [Category.assoc, Category.assoc, desc_whiskerLeft_snd, biprod.map_snd, biprod.lift_snd_assoc]
  rfl

/-- The projections of a direct sum are jointly monic after tensoring on the left. -/
theorem eq_of_comp_whiskerLeft {W Z : C}
    (a c : Z ⟶ W ⊗ ((forget C).obj X ⊞ (forget C).obj Y))
    (h₁ : a ≫ W ◁ biprod.fst = c ≫ W ◁ biprod.fst)
    (h₂ : a ≫ W ◁ biprod.snd = c ≫ W ◁ biprod.snd) : a = c := by
  rw [← cancel_mono ((tensorLeft W).mapBiprod _ _).hom]
  refine biprod.hom_ext _ _ ?_ ?_
  · simp only [Functor.mapBiprod_hom]
    erw [Category.assoc, Category.assoc, biprod.lift_fst]
    exact h₁
  · simp only [Functor.mapBiprod_hom]
    erw [Category.assoc, Category.assoc, biprod.lift_snd]
    exact h₂

/-- A morphism into a direct sum with components that commute with the twisted half-braidings
commutes with them. -/
theorem comm_of_components {Z : ofRigid C} (g₁ : Z ⟶ X) (g₂ : Z ⟶ Y)
    (h : (forget C).obj Z ⟶ (forget C).obj X ⊞ (forget C).obj Y)
    (h₁ : h ≫ biprod.fst = (forget C).map g₁) (h₂ : h ≫ biprod.snd = (forget C).map g₂) (U : C) :
    h ▷ U ≫ (sumBraiding X Y U).hom = (halfBraiding Z U).hom ≫ ((Uᘁ : C)ᘁ : C) ◁ h := by
  refine eq_of_comp_whiskerLeft X Y _ _ ?_ ?_ <;> simp only [Category.assoc]
  · rw [sumBraiding_fst, ← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp, h₁,
      cocentre_comm]
  · rw [sumBraiding_snd, ← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp, h₂,
      cocentre_comm]

/-- The direct sum with its twisted half-braiding. -/
def sumObj : ofRigid C :=
  ofJointlyMono (fun b : Bool => cond b X Y)
    (fun b => match b with | true => biprod.fst | false => biprod.snd) (sumBraiding X Y)
    (fun U b => match b with | true => sumBraiding_fst X Y U | false => sumBraiding_snd X Y U)
    fun _ _ a c h => eq_of_comp_whiskerLeft X Y a c (h true) (h false)

/-- Direct sums of objects with twisted half-braidings exist. -/
theorem hasBinaryBiproduct_cocentre : HasBinaryBiproduct X Y := by
  let fst : sumObj X Y ⟶ X := cocentreHomMk biprod.fst fun U => (sumBraiding_fst X Y U).symm
  let snd : sumObj X Y ⟶ Y := cocentreHomMk biprod.snd fun U => (sumBraiding_snd X Y U).symm
  let inl : X ⟶ sumObj X Y := cocentreHomMk biprod.inl fun U =>
    comm_of_components X Y (𝟙 X) 0 _ biprod.inl_fst biprod.inl_snd U
  let inr : Y ⟶ sumObj X Y := cocentreHomMk biprod.inr fun U =>
    comm_of_components X Y 0 (𝟙 Y) _ biprod.inr_fst biprod.inr_snd U
  exact hasBinaryBiproduct_of_total
    { pt := sumObj X Y
      fst := fst
      snd := snd
      inl := inl
      inr := inr
      inl_fst := cocentre_hom_ext biprod.inl_fst
      inl_snd := cocentre_hom_ext biprod.inl_snd
      inr_fst := cocentre_hom_ext biprod.inr_fst
      inr_snd := cocentre_hom_ext biprod.inr_snd }
    (cocentre_hom_ext biprod.total)

end Sums

/-- Kernels, cokernels and finite products exist among objects with a twisted half-braiding. -/
theorem hasLimits_cocentre : HasKernels (ofRigid C) ∧ HasCokernels (ofRigid C) ∧
    HasFiniteProducts (ofRigid C) :=
  have := hasZeroObject_cocentre (C := C)
  have : HasBinaryBiproducts (ofRigid C) := ⟨hasBinaryBiproduct_cocentre⟩
  ⟨⟨fun f => ⟨⟨⟨_, kernelObjIsLimit f⟩⟩⟩⟩, ⟨fun f => ⟨⟨⟨_, cokernelObjIsColimit f⟩⟩⟩⟩,
    hasFiniteProducts_of_has_binary_and_terminal⟩

/-- A functor to the objects with a twisted half-braiding that is exact after forgetting them is
exact. -/
theorem exact_of_comp_forget {B : Type*} [Category B] (G : B ⥤ ofRigid C)
    [PreservesFiniteLimits (G ⋙ forget C)] [PreservesFiniteColimits (G ⋙ forget C)] :
    PreservesFiniteLimits G ∧ PreservesFiniteColimits G := by
  have := forget_additive (C := C)
  obtain ⟨hk, hc, hp⟩ := hasLimits_cocentre (C := C)
  have : ∀ {X Y : ofRigid C} (f : X ⟶ Y), PreservesLimit (parallelPair f 0) (forget C) :=
    fun f => preservesKernel f
  have : ∀ {X Y : ofRigid C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) (forget C) :=
    fun f => preservesCokernel f
  obtain ⟨ab, hab⟩ := exists_abelian_of_forget (forget C)
  have : HasFiniteLimits (ofRigid C) := @Abelian.hasFiniteLimits _ _ ab
  have : HasFiniteColimits (ofRigid C) := @Abelian.hasFiniteColimits _ _ ab
  have : HasBinaryBiproducts (ofRigid C) := ⟨hasBinaryBiproduct_cocentre⟩
  have := hasZeroObject_cocentre (C := C)
  have : PreservesFiniteLimits (forget C) := (forget C).preservesFiniteLimits_of_preservesKernels
  have : PreservesFiniteColimits (forget C) :=
    (forget C).preservesFiniteColimits_of_preservesCokernels
  have : ReflectsFiniteLimits (forget C) :=
    ⟨fun J _ _ => reflectsLimitsOfShape_of_reflectsIsomorphisms⟩
  have : ReflectsFiniteColimits (forget C) :=
    { reflects := fun J _ _ => reflectsColimitsOfShape_of_reflectsIsomorphisms }
  exact ⟨preservesFiniteLimits_of_reflects_of_preserves G (forget C),
    preservesFiniteColimits_of_reflects_of_preserves G (forget C)⟩

variable (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]

attribute [local instance] cocentreLinear

/-- Over a locally finite rigid category the objects with a twisted half-braiding form a locally
finite category. -/
theorem isLocallyFinite_cocentre (hfin : ∀ A B : C, Module.Finite k (A ⟶ B))
    (hlen : ∀ A : C, HasFiniteLength A) : IsLocallyFinite k (ofRigid C) :=
  have := forget_additive (C := C)
  have := forget_linear (C := C) (k := k)
  have := (hasLimits_cocentre (C := C)).1
  have := (hasLimits_cocentre (C := C)).2.1
  have := (hasLimits_cocentre (C := C)).2.2
  have : ∀ {X Y : ofRigid C} (f : X ⟶ Y), PreservesLimit (parallelPair f 0) (forget C) :=
    fun f => preservesKernel f
  have : ∀ {X Y : ofRigid C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) (forget C) :=
    fun f => preservesCokernel f
  isLocallyFinite_of_forget (forget C) k hfin hlen

end FieldTheoryResults.TVRT
