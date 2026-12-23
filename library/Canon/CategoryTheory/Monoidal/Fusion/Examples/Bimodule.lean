import Canon.CategoryTheory.Monoidal.Fusion.Examples
import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.RingTheory.SimpleModule.WedderburnArtin


universe v₁ u₁ u

open CategoryTheory Limits MonoidalCategory

namespace Bimod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {A B : Mon C}

def ofJointlyMono {ι : Type} (M : ι → Bimod A B) (X : C) (p : ∀ i, X ⟶ (M i).X)
    (hp : ∀ {Z : C} (g h : Z ⟶ X), (∀ i, g ≫ p i = h ≫ p i) → g = h)
    (l : A.X ⊗ X ⟶ X) (hl : ∀ i, l ≫ p i = A.X ◁ p i ≫ (M i).actLeft)
    (r : X ⊗ B.X ⟶ X) (hr : ∀ i, r ≫ p i = p i ▷ B.X ≫ (M i).actRight) : Bimod A B where
  X := X
  actLeft := l
  actRight := r
  one_actLeft := hp _ _ fun i => by
    rw [Category.assoc, hl i, ← whisker_exchange_assoc, (M i).one_actLeft, leftUnitor_naturality]
  left_assoc := hp _ _ fun i => by
    simp only [Category.assoc]
    rw [hl i, ← whiskerLeft_comp_assoc, hl i, whiskerLeft_comp_assoc,
      ← associator_naturality_right_assoc, ← (M i).left_assoc, whisker_exchange_assoc]
  actRight_one := hp _ _ fun i => by
    rw [Category.assoc, hr i, whisker_exchange_assoc, (M i).actRight_one, rightUnitor_naturality]
  right_assoc := hp _ _ fun i => by
    simp only [Category.assoc]
    rw [hr i, whisker_exchange_assoc, (M i).right_assoc, ← comp_whiskerRight_assoc, hr i,
      comp_whiskerRight_assoc, ← associator_inv_naturality_left_assoc]
  middle_assoc := hp _ _ fun i => by
    simp only [Category.assoc]
    rw [hr i, hl i, ← comp_whiskerRight_assoc, hl i, comp_whiskerRight_assoc, (M i).middle_assoc,
      ← whiskerLeft_comp_assoc, hr i, whiskerLeft_comp_assoc, associator_naturality_middle_assoc]

def homOfJointlyMono {ι : Type} {M : ι → Bimod A B} {W Y : Bimod A B} (P : ∀ i, Y ⟶ M i)
    (hP : ∀ {Z : C} (g h : Z ⟶ Y.X), (∀ i, g ≫ (P i).hom = h ≫ (P i).hom) → g = h)
    (h : W.X ⟶ Y.X) (q : ∀ i, W ⟶ M i) (hq : ∀ i, h ≫ (P i).hom = (q i).hom) : W ⟶ Y where
  hom := h
  left_act_hom := hP _ _ fun i => by
    simp only [Category.assoc]
    rw [hq i, (q i).left_act_hom, (P i).left_act_hom, ← whiskerLeft_comp_assoc, hq i]
  right_act_hom := hP _ _ fun i => by
    simp only [Category.assoc]
    rw [hq i, (q i).right_act_hom, (P i).right_act_hom, ← comp_whiskerRight_assoc, hq i]

variable [Abelian C] [MonoidalPreadditive C]

open ZeroObject in
noncomputable def zeroBimod (A B : Mon C) : Bimod A B where
  X := 0
  actLeft := 0
  actRight := 0
  one_actLeft := (isZero_zero C).eq_of_tgt _ _
  left_assoc := (isZero_zero C).eq_of_tgt _ _
  actRight_one := (isZero_zero C).eq_of_tgt _ _
  right_assoc := (isZero_zero C).eq_of_tgt _ _
  middle_assoc := (isZero_zero C).eq_of_tgt _ _

noncomputable def kernelBimod {M N : Bimod A B} (f : M ⟶ N) : Bimod A B :=
  ofJointlyMono (fun _ : Unit => M) (kernel f.hom) (fun _ => kernel.ι f.hom)
    (fun g h H => (cancel_mono (kernel.ι f.hom)).1 (H ()))
    (kernel.lift f.hom (A.X ◁ kernel.ι f.hom ≫ M.actLeft) (by
      rw [Category.assoc, f.left_act_hom, ← whiskerLeft_comp_assoc, kernel.condition,
        MonoidalPreadditive.whiskerLeft_zero, zero_comp]))
    (fun _ => kernel.lift_ι _ _ _)
    (kernel.lift f.hom (kernel.ι f.hom ▷ B.X ≫ M.actRight) (by
      rw [Category.assoc, f.right_act_hom, ← comp_whiskerRight_assoc, kernel.condition,
        MonoidalPreadditive.zero_whiskerRight, zero_comp]))
    (fun _ => kernel.lift_ι _ _ _)

noncomputable def kernelι {M N : Bimod A B} (f : M ⟶ N) : kernelBimod f ⟶ M where
  hom := kernel.ι f.hom
  left_act_hom := kernel.lift_ι _ _ _
  right_act_hom := kernel.lift_ι _ _ _

noncomputable def kernelIsLimit {M N : Bimod A B} (f : M ⟶ N) :
    IsLimit (KernelFork.ofι (kernelι f) (Bimod.hom_ext _ _ (kernel.condition f.hom))) :=
  KernelFork.IsLimit.ofι _ _
    (fun g hg => homOfJointlyMono (fun _ : Unit => kernelι f)
      (fun _ _ H => (cancel_mono (kernel.ι f.hom)).1 (H ()))
      (kernel.lift f.hom g.hom (congrArg Hom.hom hg)) (fun _ => g) (fun _ => kernel.lift_ι _ _ _))
    (fun _ _ => Bimod.hom_ext _ _ (kernel.lift_ι _ _ _))
    (fun _ _ _ hm => Bimod.hom_ext _ _ ((cancel_mono (kernel.ι f.hom)).1
      ((congrArg Hom.hom hm).trans (kernel.lift_ι _ _ _).symm)))

variable [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

noncomputable def cokernelActLeft {M N : Bimod A B} (f : M ⟶ N) :
    { l : A.X ⊗ cokernel f.hom ⟶ cokernel f.hom //
      A.X ◁ cokernel.π f.hom ≫ l = N.actLeft ≫ cokernel.π f.hom } :=
  CokernelCofork.IsColimit.desc'
    (CokernelCofork.mapIsColimit _ (cokernelIsCokernel f.hom) (tensorLeft A.X)) _ (by
      change A.X ◁ f.hom ≫ _ = 0
      rw [← Category.assoc, ← f.left_act_hom, Category.assoc, cokernel.condition, comp_zero])

noncomputable def cokernelActRight {M N : Bimod A B} (f : M ⟶ N) :
    { r : cokernel f.hom ⊗ B.X ⟶ cokernel f.hom //
      cokernel.π f.hom ▷ B.X ≫ r = N.actRight ≫ cokernel.π f.hom } :=
  CokernelCofork.IsColimit.desc'
    (CokernelCofork.mapIsColimit _ (cokernelIsCokernel f.hom) (tensorRight B.X)) _ (by
      change f.hom ▷ B.X ≫ _ = 0
      rw [← Category.assoc, ← f.right_act_hom, Category.assoc, cokernel.condition, comp_zero])

noncomputable def cokernelBimod {M N : Bimod A B} (f : M ⟶ N) : Bimod A B where
  X := cokernel f.hom
  actLeft := (cokernelActLeft f).1
  actRight := (cokernelActRight f).1
  one_actLeft := by
    have : Epi (𝟙_ C ◁ cokernel.π f.hom) := (tensorLeft (𝟙_ C)).map_epi _
    rw [← cancel_epi (𝟙_ C ◁ cokernel.π f.hom), whisker_exchange_assoc,
      (cokernelActLeft f).2, N.one_actLeft_assoc, leftUnitor_naturality]
  left_assoc := by
    have : Epi ((A.X ⊗ A.X) ◁ cokernel.π f.hom) := (tensorLeft (A.X ⊗ A.X)).map_epi _
    rw [← cancel_epi ((A.X ⊗ A.X) ◁ cokernel.π f.hom), whisker_exchange_assoc,
      (cokernelActLeft f).2, N.left_assoc_assoc,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, (cokernelActLeft f).2,
      whiskerLeft_comp_assoc, (cokernelActLeft f).2]
  actRight_one := by
    have : Epi (cokernel.π f.hom ▷ 𝟙_ C) := (tensorRight (𝟙_ C)).map_epi _
    rw [← cancel_epi (cokernel.π f.hom ▷ 𝟙_ C), ← whisker_exchange_assoc,
      (cokernelActRight f).2, N.actRight_one_assoc,
      rightUnitor_naturality]
  right_assoc := by
    have : Epi (cokernel.π f.hom ▷ (B.X ⊗ B.X)) := (tensorRight (B.X ⊗ B.X)).map_epi _
    rw [← cancel_epi (cokernel.π f.hom ▷ (B.X ⊗ B.X)), ← whisker_exchange_assoc,
      (cokernelActRight f).2, N.right_assoc_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, (cokernelActRight f).2,
      comp_whiskerRight_assoc, (cokernelActRight f).2]
  middle_assoc := by
    have : Epi (A.X ◁ cokernel.π f.hom) := (tensorLeft A.X).map_epi _
    have : Epi ((A.X ◁ cokernel.π f.hom) ▷ B.X) := (tensorRight B.X).map_epi _
    rw [← cancel_epi ((A.X ◁ cokernel.π f.hom) ▷ B.X), ← comp_whiskerRight_assoc,
      (cokernelActLeft f).2, comp_whiskerRight_assoc, (cokernelActRight f).2, N.middle_assoc_assoc,
      associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, (cokernelActRight f).2,
      whiskerLeft_comp_assoc, (cokernelActLeft f).2]

noncomputable def cokernelπ {M N : Bimod A B} (f : M ⟶ N) : N ⟶ cokernelBimod f where
  hom := cokernel.π f.hom
  left_act_hom := (cokernelActLeft f).2.symm
  right_act_hom := (cokernelActRight f).2.symm

noncomputable def cokernelIsColimit {M N : Bimod A B} (f : M ⟶ N) :
    IsColimit (CokernelCofork.ofπ (cokernelπ f) (Bimod.hom_ext _ _ (cokernel.condition f.hom))) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {T} g hg => {
      hom := cokernel.desc f.hom g.hom (by rw [← comp_hom', hg]; rfl)
      left_act_hom := by
        have : Epi (A.X ◁ cokernel.π f.hom) := (tensorLeft A.X).map_epi _
        refine (cancel_epi (A.X ◁ cokernel.π f.hom)).1 ?_
        change A.X ◁ cokernel.π f.hom ≫ (cokernelActLeft f).1 ≫ cokernel.desc f.hom g.hom _ =
          A.X ◁ cokernel.π f.hom ≫ A.X ◁ (cokernel.desc f.hom g.hom _ : cokernel f.hom ⟶ T.X) ≫
            T.actLeft
        rw [← Category.assoc, (cokernelActLeft f).2,
          Category.assoc, cokernel.π_desc, g.left_act_hom, ← whiskerLeft_comp_assoc,
          cokernel.π_desc]
      right_act_hom := by
        have : Epi (cokernel.π f.hom ▷ B.X) := (tensorRight B.X).map_epi _
        refine (cancel_epi (cokernel.π f.hom ▷ B.X)).1 ?_
        change cokernel.π f.hom ▷ B.X ≫ (cokernelActRight f).1 ≫ cokernel.desc f.hom g.hom _ =
          cokernel.π f.hom ▷ B.X ≫ (cokernel.desc f.hom g.hom _ : cokernel f.hom ⟶ T.X) ▷ B.X ≫
            T.actRight
        rw [← Category.assoc, (cokernelActRight f).2,
          Category.assoc, cokernel.π_desc, g.right_act_hom, ← comp_whiskerRight_assoc,
          cokernel.π_desc] })
    (fun _ _ => Bimod.hom_ext _ _ (cokernel.π_desc _ _ _))
    (fun _ _ _ hm => Bimod.hom_ext _ _ ((cancel_epi (cokernel.π f.hom)).1
      ((congrArg Hom.hom hm).trans (cokernel.π_desc _ _ _).symm)))

noncomputable def biprodBimod (M N : Bimod A B) : Bimod A B :=
  ofJointlyMono (fun b => cond b M N) (M.X ⊞ N.X)
    (fun b => Bool.rec (motive := fun b => M.X ⊞ N.X ⟶ (cond b M N).X) biprod.snd biprod.fst b)
    (fun g h H => biprod.hom_ext _ _ (H true) (H false))
    (biprod.lift (A.X ◁ biprod.fst ≫ M.actLeft) (A.X ◁ biprod.snd ≫ N.actLeft))
    (by intro b; cases b; exacts [biprod.lift_snd _ _, biprod.lift_fst _ _])
    (biprod.lift (biprod.fst ▷ B.X ≫ M.actRight) (biprod.snd ▷ B.X ≫ N.actRight))
    (by intro b; cases b; exacts [biprod.lift_snd _ _, biprod.lift_fst _ _])

noncomputable def biprodBicone (M N : Bimod A B) : BinaryBicone M N :=
  let P : ∀ b, biprodBimod M N ⟶ cond b M N := fun b =>
    Bool.rec (motive := fun b => biprodBimod M N ⟶ cond b M N)
      ⟨biprod.snd, biprod.lift_snd _ _, biprod.lift_snd _ _⟩
      ⟨biprod.fst, biprod.lift_fst _ _, biprod.lift_fst _ _⟩ b
  have hP : ∀ {Z : C} (g h : Z ⟶ M.X ⊞ N.X), (∀ b, g ≫ (P b).hom = h ≫ (P b).hom) → g = h :=
    fun g h H => biprod.hom_ext _ _ (H true) (H false)
  { pt := biprodBimod M N
    fst := P true
    snd := P false
    inl := homOfJointlyMono P hP biprod.inl
      (fun b => Bool.rec (motive := fun b => M ⟶ cond b M N) 0 (𝟙 M) b)
      (by intro b; cases b; exacts [biprod.inl_snd, biprod.inl_fst])
    inr := homOfJointlyMono P hP biprod.inr
      (fun b => Bool.rec (motive := fun b => N ⟶ cond b M N) (𝟙 N) 0 b)
      (by intro b; cases b; exacts [biprod.inr_snd, biprod.inr_fst])
    inl_fst := Bimod.hom_ext _ _ biprod.inl_fst
    inl_snd := Bimod.hom_ext _ _ biprod.inl_snd
    inr_fst := Bimod.hom_ext _ _ biprod.inr_fst
    inr_snd := Bimod.hom_ext _ _ biprod.inr_snd }

@[instance_reducible]
noncomputable def abelian : Abelian (Bimod A B) :=
  haveI : HasKernels (Bimod A B) := ⟨fun f => HasLimit.mk ⟨_, kernelIsLimit f⟩⟩
  haveI : HasCokernels (Bimod A B) := ⟨fun f => HasColimit.mk ⟨_, cokernelIsColimit f⟩⟩
  haveI : HasBinaryBiproducts (Bimod A B) := ⟨fun M N => HasBinaryBiproduct.mk
    ⟨biprodBicone M N, isBinaryBilimitOfTotal _ (Bimod.hom_ext _ _ biprod.total)⟩⟩
  haveI : HasTerminal (Bimod A B) := IsTerminal.hasTerminal (IsZero.isTerminal
    ((IsZero.iff_id_eq_zero (zeroBimod A B)).2 (Bimod.hom_ext _ _ (IsZero.eq_of_src
      (isZero_zero C) _ _))))
  haveI : HasFiniteProducts (Bimod A B) := hasFiniteProducts_of_has_binary_and_terminal
  haveI : (Bimod.forget (B := B) A).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  haveI (X Y : Bimod A B) (f : X ⟶ Y) :
      PreservesLimit (parallelPair f 0) (Bimod.forget (B := B) A) :=
    preservesLimit_of_preserves_limit_cone (kernelIsLimit f)
      ((KernelFork.isLimitMapConeEquiv _ _).symm (kernelIsKernel f.hom))
  haveI (X Y : Bimod A B) (f : X ⟶ Y) :
      PreservesColimit (parallelPair f 0) (Bimod.forget (B := B) A) :=
    preservesColimit_of_preserves_colimit_cocone (cokernelIsColimit f)
      ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm (cokernelIsCokernel f.hom))
  haveI (X Y : Bimod A B) (f : X ⟶ Y) : IsIso (Abelian.coimageImageComparison f) := by
    have e := Abelian.PreservesCoimageImageComparison.iso (Bimod.forget (B := B) A) f
    have : IsIso ((Bimod.forget (B := B) A).map (Abelian.coimageImageComparison f)) := by
      rw [Arrow.isIso_iff_isIso_of_isIso e.hom]; infer_instance
    change IsIso (Abelian.coimageImageComparison f).hom at this
    exact (isoOfIso (asIso (Abelian.coimageImageComparison f).hom)
      (Abelian.coimageImageComparison f).left_act_hom
      (Abelian.coimageImageComparison f).right_act_hom).isIso_hom
  Abelian.ofCoimageImageComparisonIsIso

noncomputable instance : Abelian (Bimod A B) := abelian

end Bimod

namespace Bimod

variable {k : Type u} [Field k] {A B : Mon (ModuleCat.{u} k)}

instance : (Bimod.forget (B := B) A).Additive where
  map_add := rfl

end Bimod

@[instance_reducible]
noncomputable def AlgCat.FDBimodules.abelian (k : Type u) [Field k] (A : Type u) [Ring A]
    [Algebra k A] : Abelian (AlgCat.FDBimodules k A) :=
  let M := ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of k A)
  haveI (J : Type) [Finite J] : (ModuleCat.isFG k).IsClosedUnderLimitsOfShape (Discrete J) :=
    haveI : (ModuleCat.isFG k).IsClosedUnderIsomorphisms := ⟨fun e h => by
      have : Module.Finite k _ := h
      exact Module.Finite.equiv e.toLinearEquiv⟩
    .mk' (by
      rintro _ ⟨F, hF⟩
      have : ∀ j, Module.Finite k ((F.obj ∘ Discrete.mk) j) := fun j => hF ⟨j⟩
      exact Module.Finite.equiv
        (HasLimit.isoOfNatIso (Discrete.natIsoFunctor (F := F))).symm.toLinearEquiv)
  haveI : ((ModuleCat.isFG k).inverseImage (Bimod.forget (B := M) M)).IsClosedUnderSubobjects :=
    ⟨fun {X Y} f _ hY => by
      have h0 : Bimod.kernelι f = 0 :=
        zero_of_comp_mono f (Bimod.hom_ext _ _ (kernel.condition f.hom))
      have hm : Mono f.hom := Preadditive.mono_of_kernel_zero (congrArg Bimod.Hom.hom h0)
      have : Module.Finite k Y.X := hY
      exact Module.Finite.of_injective f.hom.hom ((ModuleCat.mono_iff_injective _).1 hm)⟩
  haveI : ((ModuleCat.isFG k).inverseImage (Bimod.forget (B := M) M)).IsClosedUnderQuotients :=
    ⟨fun {X Y} f _ hX => by
      have h0 : Bimod.cokernelπ f = 0 :=
        zero_of_epi_comp f (Bimod.hom_ext _ _ (cokernel.condition f.hom))
      have he : Epi f.hom := Preadditive.epi_of_cokernel_zero (congrArg Bimod.Hom.hom h0)
      have : Module.Finite k X.X := hX
      exact Module.Finite.of_surjective f.hom.hom ((ModuleCat.epi_iff_surjective _).1 he)⟩
  haveI : ((ModuleCat.isFG k).inverseImage (Bimod.forget (B := M) M)).ContainsZero :=
    ⟨⟨Bimod.zeroBimod M M, (IsZero.iff_id_eq_zero _).2 (Bimod.hom_ext _ _
      (IsZero.eq_of_src (isZero_zero _) _ _)), by
        have : Subsingleton ((Bimod.forget (B := M) M).obj (Bimod.zeroBimod M M)) :=
          ModuleCat.subsingleton_of_isZero (isZero_zero (ModuleCat.{u} k))
        exact Module.Finite.of_injective (0 : _ →ₗ[k] k) fun x y _ => Subsingleton.elim x y⟩⟩
  haveI : ((ModuleCat.isFG k).inverseImage (Bimod.forget (B := M) M)).IsClosedUnderFiniteProducts :=
    ⟨fun _ _ =>
      haveI := Functor.preservesFiniteProductsOfAdditive (Bimod.forget (B := M) M)
      ObjectProperty.IsClosedUnderLimitsOfShape.inverseImage _ _ _⟩
  inferInstanceAs
    (Abelian ((ModuleCat.isFG k).inverseImage (Bimod.forget (B := M) M)).FullSubcategory)

noncomputable instance (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] :
    Abelian (AlgCat.FDBimodules k A) :=
  AlgCat.FDBimodules.abelian k A

open scoped TensorProduct

namespace AlgCat.Bimodules

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A]

noncomputable def lsmul (M : AlgCat.Bimodules k A) (a : A) (m : M.X) : M.X :=
  M.actLeft.hom (a ⊗ₜ[k] m)

noncomputable def rsmul (M : AlgCat.Bimodules k A) (m : M.X) (a : A) : M.X :=
  M.actRight.hom (m ⊗ₜ[k] a)

noncomputable abbrev tensorπ (M N : AlgCat.Bimodules k A) : M.X ⊗ N.X ⟶ (M ⊗ N).X :=
  coequalizer.π (M.actRight ▷ N.X) ((α_ _ _ _).hom ≫ M.X ◁ N.actLeft)

noncomputable def tmul (M N : AlgCat.Bimodules k A) (m : M.X) (n : N.X) : (M ⊗ N).X :=
  (tensorπ M N).hom (m ⊗ₜ[k] n)

variable (M N P : AlgCat.Bimodules k A)



theorem one_lsmul (m : M.X) : lsmul M 1 m = m := by
  have h := congrArg (fun f => f.hom ((1 : k) ⊗ₜ m)) M.one_actLeft
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply, one_smul] at h
  rw [← map_one (algebraMap k A)]
  exact h

theorem mul_lsmul (a b : A) (m : M.X) : lsmul M (a * b) m = lsmul M a (lsmul M b m) := by
  have h := congrArg (fun f => f.hom ((a ⊗ₜ[k] b) ⊗ₜ m)) M.left_assoc
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply] at h
  exact h

theorem rsmul_one (m : M.X) : rsmul M m 1 = m := by
  have h := congrArg (fun f => f.hom (m ⊗ₜ (1 : k))) M.actRight_one
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply, one_smul] at h
  rw [← map_one (algebraMap k A)]
  exact h

theorem rsmul_mul (a b : A) (m : M.X) : rsmul M m (a * b) = rsmul M (rsmul M m a) b := by
  have h := congrArg (fun f => f.hom (m ⊗ₜ (a ⊗ₜ[k] b))) M.right_assoc
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply] at h
  exact h

theorem lsmul_rsmul (a b : A) (m : M.X) :
    rsmul M (lsmul M a m) b = lsmul M a (rsmul M m b) := by
  have h := congrArg (fun f => f.hom ((a ⊗ₜ[k] m) ⊗ₜ b)) M.middle_assoc
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at h
  exact h


theorem lsmul_add (a : A) (m m' : M.X) : lsmul M a (m + m') = lsmul M a m + lsmul M a m' :=
  (congrArg M.actLeft.hom (TensorProduct.tmul_add a m m')).trans (map_add _ _ _)
theorem add_lsmul (a b : A) (m : M.X) : lsmul M (a + b) m = lsmul M a m + lsmul M b m :=
  (congrArg M.actLeft.hom (TensorProduct.add_tmul a b m)).trans (map_add _ _ _)
theorem rsmul_add (a : A) (m m' : M.X) : rsmul M (m + m') a = rsmul M m a + rsmul M m' a :=
  (congrArg M.actRight.hom (TensorProduct.add_tmul m m' a)).trans (map_add _ _ _)
theorem add_rsmul (a b : A) (m : M.X) : rsmul M m (a + b) = rsmul M m a + rsmul M m b :=
  (congrArg M.actRight.hom (TensorProduct.tmul_add m a b)).trans (map_add _ _ _)

theorem hom_lsmul {M N : AlgCat.Bimodules k A} (f : M ⟶ N) (a : A) (m : M.X) :
    f.hom.hom (lsmul M a m) = lsmul N a (f.hom.hom m) :=
  congrArg (fun g => g.hom (a ⊗ₜ[k] m)) f.left_act_hom

theorem hom_rsmul {M N : AlgCat.Bimodules k A} (f : M ⟶ N) (a : A) (m : M.X) :
    f.hom.hom (rsmul M m a) = rsmul N (f.hom.hom m) a :=
  congrArg (fun g => g.hom (m ⊗ₜ[k] a)) f.right_act_hom

theorem tmul_add (m : M.X) (n n' : N.X) :
    tmul M N m (n + n') = tmul M N m n + tmul M N m n' :=
  (congrArg (tensorπ M N).hom (TensorProduct.tmul_add m n n')).trans (map_add _ _ _)
theorem add_tmul (m m' : M.X) (n : N.X) :
    tmul M N (m + m') n = tmul M N m n + tmul M N m' n :=
  (congrArg (tensorπ M N).hom (TensorProduct.add_tmul m m' n)).trans (map_add _ _ _)
theorem tmul_smul (c : k) (m : M.X) (n : N.X) : tmul M N m (c • n) = c • tmul M N m n :=
  (congrArg (tensorπ M N).hom (TensorProduct.tmul_smul c m n)).trans (map_smul _ _ _)
theorem smul_tmul (c : k) (m : M.X) (n : N.X) : tmul M N (c • m) n = c • tmul M N m n :=
  (congrArg (tensorπ M N).hom (TensorProduct.smul_tmul' c m n).symm).trans (map_smul _ _ _)

theorem rsmul_tmul (m : M.X) (a : A) (n : N.X) :
    tmul M N (rsmul M m a) n = tmul M N m (lsmul N a n) :=
  congrArg (fun g => g.hom ((m ⊗ₜ[k] a) ⊗ₜ n))
    (coequalizer.condition (M.actRight ▷ N.X) ((α_ _ _ _).hom ≫ M.X ◁ N.actLeft))

theorem tensor_hom_ext {Z : ModuleCat.{u} k} {f g : (M ⊗ N).X ⟶ Z}
    (h : ∀ m n, f.hom (tmul M N m n) = g.hom (tmul M N m n)) : f = g :=
  coequalizer.hom_ext (ModuleCat.MonoidalCategory.tensor_ext h)

theorem lsmul_tmul (a : A) (m : M.X) (n : N.X) :
    lsmul (M ⊗ N) a (tmul M N m n) = tmul M N (lsmul M a m) n :=
  congrArg (fun g => ModuleCat.Hom.hom g (a ⊗ₜ[k] (m ⊗ₜ[k] n)))
    (Bimod.TensorBimod.whiskerLeft_π_actLeft M N)

theorem tmul_rsmul (a : A) (m : M.X) (n : N.X) :
    rsmul (M ⊗ N) (tmul M N m n) a = tmul M N m (rsmul N n a) :=
  congrArg (fun g => ModuleCat.Hom.hom g ((m ⊗ₜ[k] n) ⊗ₜ[k] a))
    (Bimod.TensorBimod.π_tensor_id_actRight M N)


theorem whiskerRight_tmul {M M' : AlgCat.Bimodules k A} (f : M ⟶ M') (m : M.X) (n : N.X) :
    (f ▷ N).hom.hom (tmul M N m n) = tmul M' N (f.hom.hom m) n := by
  have h : tensorπ M N ≫ (f ▷ N).hom = (f.hom ▷ N.X) ≫ tensorπ M' N := by
    change coequalizer.π _ _ ≫ colimMap _ = _
    erw [ι_colimMap, parallelPairHom_app_one]
    rfl
  exact congrArg (fun g => ModuleCat.Hom.hom g (m ⊗ₜ[k] n)) h

theorem whiskerLeft_tmul {N N' : AlgCat.Bimodules k A} (f : N ⟶ N') (m : M.X) (n : N.X) :
    (M ◁ f).hom.hom (tmul M N m n) = tmul M N' m (f.hom.hom n) := by
  have h : tensorπ M N ≫ (M ◁ f).hom = (M.X ◁ f.hom) ≫ tensorπ M N' := by
    change coequalizer.π _ _ ≫ colimMap _ = _
    erw [ι_colimMap, parallelPairHom_app_one]
    rfl
  exact congrArg (fun g => ModuleCat.Hom.hom g (m ⊗ₜ[k] n)) h


theorem comp_apply {M N P : AlgCat.Bimodules k A} (f : M ⟶ N) (g : N ⟶ P) (m : M.X) :
    (f ≫ g).hom.hom m = g.hom.hom (f.hom.hom m) := rfl


theorem associator_hom_tmul (m : M.X) (n : N.X) (p : P.X) :
    (α_ M N P).hom.hom.hom (tmul (M ⊗ N) P (tmul M N m n) p) = tmul M (N ⊗ P) m (tmul N P n p) := by
  have h : (coequalizer.π _ _ ▷ P.X) ≫ coequalizer.π _ _ ≫ Bimod.AssociatorBimod.hom M N P =
      (α_ _ _ _).hom ≫ M.X ◁ coequalizer.π _ _ ≫ coequalizer.π _ _ :=
    (whisker_eq _ (coequalizer.π_desc _ _)).trans
      (π_tensor_id_preserves_coequalizer_inv_desc _ _ _ _)
  exact congrArg (fun g => ModuleCat.Hom.hom g ((m ⊗ₜ[k] n) ⊗ₜ[k] p)) h

theorem associator_inv_tmul (m : M.X) (n : N.X) (p : P.X) :
    (α_ M N P).inv.hom.hom (tmul M (N ⊗ P) m (tmul N P n p)) = tmul (M ⊗ N) P (tmul M N m n) p := by
  rw [← associator_hom_tmul]
  exact congrArg (fun g => g.hom.hom (tmul (M ⊗ N) P (tmul M N m n) p))
    (α_ M N P).hom_inv_id


def ofA (a : A) : (𝟙_ (AlgCat.Bimodules k A)).X := a

def toA (a : (𝟙_ (AlgCat.Bimodules k A)).X) : A := a


@[simp] theorem toA_ofA (a : A) : toA (ofA (k := k) a) = a := rfl

theorem leftUnitor_hom_tmul (a : (𝟙_ (AlgCat.Bimodules k A)).X) (m : M.X) :
    (λ_ M).hom.hom.hom (tmul (𝟙_ _) M a m) = lsmul M (toA a) m := by
  have h : tensorπ (𝟙_ _) M ≫ (λ_ M).hom.hom = M.actLeft := coequalizer.π_desc _ _
  exact congrArg (fun g => ModuleCat.Hom.hom g (a ⊗ₜ[k] m)) h

theorem rightUnitor_hom_tmul (a : (𝟙_ (AlgCat.Bimodules k A)).X) (m : M.X) :
    (ρ_ M).hom.hom.hom (tmul M (𝟙_ _) m a) = rsmul M m (toA a) := by
  have h : tensorπ M (𝟙_ _) ≫ (ρ_ M).hom.hom = M.actRight := coequalizer.π_desc _ _
  exact congrArg (fun g => ModuleCat.Hom.hom g (m ⊗ₜ[k] a)) h


theorem leftUnitor_inv_apply (m : M.X) :
    (λ_ M).inv.hom.hom m = tmul (𝟙_ _) M (ofA 1) m := by
  have h : ((λ_ M).hom ≫ (λ_ M).inv).hom.hom (tmul (𝟙_ _) M (ofA 1) m) =
      tmul (𝟙_ _) M (ofA 1) m := by
    rw [Iso.hom_inv_id]; rfl
  rwa [comp_apply, leftUnitor_hom_tmul, toA_ofA, one_lsmul] at h

theorem rightUnitor_inv_apply (m : M.X) :
    (ρ_ M).inv.hom.hom m = tmul M (𝟙_ _) m (ofA 1) := by
  have h : ((ρ_ M).hom ≫ (ρ_ M).inv).hom.hom (tmul M (𝟙_ _) m (ofA 1)) =
      tmul M (𝟙_ _) m (ofA 1) := by
    rw [Iso.hom_inv_id]; rfl
  rwa [comp_apply, rightUnitor_hom_tmul, toA_ofA, rsmul_one] at h


theorem lsmul_unit (a : A) (b : (𝟙_ (AlgCat.Bimodules k A)).X) :
    lsmul (𝟙_ (AlgCat.Bimodules k A)) a b = ofA (a * toA b) := rfl
theorem rsmul_unit (a : A) (b : (𝟙_ (AlgCat.Bimodules k A)).X) :
    rsmul (𝟙_ (AlgCat.Bimodules k A)) b a = ofA (toA b * a) := rfl


theorem smul_lsmul (c : k) (a : A) (m : M.X) : lsmul M (c • a) m = c • lsmul M a m := by
  unfold lsmul
  rw [← map_smul]
  exact congrArg M.actLeft.hom (LinearMap.map_smul₂ (TensorProduct.mk k A M.X) c a m)

theorem smul_rsmul (c : k) (a : A) (m : M.X) : rsmul M m (c • a) = c • rsmul M m a := by
  unfold rsmul
  rw [← map_smul]
  exact congrArg M.actRight.hom (map_smul (TensorProduct.mk k M.X A m) c a)

theorem zero_lsmul (m : M.X) : lsmul M 0 m = 0 := by
  simpa only [zero_smul] using smul_lsmul M (0 : k) (0 : A) m


noncomputable def actLeftₗ (m : M.X) : (𝟙_ (AlgCat.Bimodules k A)).X →ₗ[k] M.X :=
  M.actLeft.hom ∘ₗ (TensorProduct.mk k A M.X).flip m


theorem actLeftₗ_apply (a : (𝟙_ (AlgCat.Bimodules k A)).X) (m : M.X) :
    actLeftₗ M m a = lsmul M (toA a) m := rfl


noncomputable def actRightₗ (m : M.X) : (𝟙_ (AlgCat.Bimodules k A)).X →ₗ[k] M.X :=
  M.actRight.hom ∘ₗ TensorProduct.mk k M.X A m


theorem actRightₗ_apply (a : (𝟙_ (AlgCat.Bimodules k A)).X) (m : M.X) :
    actRightₗ M m a = rsmul M m (toA a) := rfl


noncomputable def lsmulₗ (a : A) : M.X →ₗ[k] M.X :=
  M.actLeft.hom ∘ₗ TensorProduct.mk k A M.X a

noncomputable def rsmulₗ (a : A) : M.X →ₗ[k] M.X :=
  M.actRight.hom ∘ₗ (TensorProduct.mk k M.X A).flip a


theorem lsmulₗ_apply (a : A) (m : M.X) : lsmulₗ M a m = lsmul M a m := rfl
theorem rsmulₗ_apply (a : A) (m : M.X) : rsmulₗ M a m = rsmul M m a := rfl


noncomputable def tmulₗ : M.X →ₗ[k] N.X →ₗ[k] (M ⊗ N).X :=
  (TensorProduct.mk k M.X N.X).compr₂ (tensorπ M N).hom


theorem tmulₗ_apply (m : M.X) (n : N.X) : tmulₗ M N m n = tmul M N m n := rfl

theorem sum_tmul {ι : Type*} (s : Finset ι) (m : ι → M.X) (n : N.X) :
    tmul M N (∑ i ∈ s, m i) n = ∑ i ∈ s, tmul M N (m i) n :=
  map_sum ((tmulₗ M N).flip n) m s

theorem tmul_sum {ι : Type*} (s : Finset ι) (m : M.X) (n : ι → N.X) :
    tmul M N m (∑ i ∈ s, n i) = ∑ i ∈ s, tmul M N m (n i) := by
  simp only [← tmulₗ_apply, map_sum]

theorem lsmul_sum {ι : Type*} (s : Finset ι) (a : A) (m : ι → M.X) :
    lsmul M a (∑ i ∈ s, m i) = ∑ i ∈ s, lsmul M a (m i) := by
  simp only [← lsmulₗ_apply, map_sum]

theorem rsmul_sum {ι : Type*} (s : Finset ι) (a : A) (m : ι → M.X) :
    rsmul M (∑ i ∈ s, m i) a = ∑ i ∈ s, rsmul M (m i) a := by
  simp only [← rsmulₗ_apply, map_sum]


theorem tensor_induction {p : (M ⊗ N).X → Prop} (x : (M ⊗ N).X) (h0 : p 0)
    (ht : ∀ m n, p (tmul M N m n)) (hadd : ∀ x y, p x → p y → p (x + y)) : p x := by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (coequalizer.π_epi (f := M.actRight ▷ N.X) (g := (α_ _ _ _).hom ≫ M.X ◁ N.actLeft)) x
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact h0
  | tmul m n => exact ht m n
  | add y z hy hz => rw [map_add]; exact hadd _ _ hy hz


variable {M N P} in
noncomputable def homMk (φ : M.X →ₗ[k] P.X) (hl : ∀ a m, φ (lsmul M a m) = lsmul P a (φ m))
    (hr : ∀ a m, φ (rsmul M m a) = rsmul P (φ m) a) : M ⟶ P where
  hom := ModuleCat.ofHom φ
  left_act_hom := ModuleCat.MonoidalCategory.tensor_ext fun a m => hl a m
  right_act_hom := ModuleCat.MonoidalCategory.tensor_ext fun m a => hr a m


variable {M N} in
theorem hom_ext {f g : M ⟶ N} (h : ∀ m, f.hom.hom m = g.hom.hom m) : f = g :=
  Bimod.Hom.ext (ModuleCat.hom_ext (LinearMap.ext h))

variable {M N P} in
theorem tensor_bimod_hom_ext {f g : M ⊗ N ⟶ P}
    (h : ∀ m n, f.hom.hom (tmul M N m n) = g.hom.hom (tmul M N m n)) : f = g :=
  Bimod.Hom.ext (tensor_hom_ext M N h)


def rightDualSpace : Submodule k (M.X →ₗ[k] A) where
  carrier := {f | ∀ m a, f (rsmul M m a) = f m * a}
  add_mem' {f g} hf hg m a := by
    simp only [LinearMap.add_apply, hf m a, hg m a, add_mul]
  zero_mem' m a := by simp only [LinearMap.zero_apply, zero_mul]
  smul_mem' c f hf m a := by
    simp only [LinearMap.smul_apply, hf m a, smul_mul_assoc]

variable {M} in
noncomputable def rightDualLeft (a : A) (f : rightDualSpace M) : rightDualSpace M :=
  ⟨LinearMap.mulLeft k a ∘ₗ f.1, fun m b => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, f.2 m b, mul_assoc]⟩

variable {M} in
noncomputable def rightDualRight (f : rightDualSpace M) (a : A) : rightDualSpace M :=
  ⟨f.1 ∘ₗ lsmulₗ M a, fun m b => by
    simp only [LinearMap.comp_apply, lsmulₗ_apply, ← lsmul_rsmul, f.2 _ b]⟩

noncomputable def rightDualLeftₗ : A →ₗ[k] rightDualSpace M →ₗ[k] rightDualSpace M :=
  LinearMap.mk₂ k rightDualLeft
    (fun (a b : A) f => Subtype.ext <| LinearMap.ext fun m => add_mul a b (f.1 m))
    (fun c (a : A) f => Subtype.ext <| LinearMap.ext fun m => smul_mul_assoc c a (f.1 m))
    (fun (a : A) f g => Subtype.ext <| LinearMap.ext fun m => mul_add a (f.1 m) (g.1 m))
    (fun c (a : A) f => Subtype.ext <| LinearMap.ext fun m => mul_smul_comm c a (f.1 m))

noncomputable def rightDualRightₗ : rightDualSpace M →ₗ[k] A →ₗ[k] rightDualSpace M :=
  LinearMap.mk₂ k rightDualRight
    (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)
    (fun f a b => Subtype.ext <| LinearMap.ext fun m =>
      (congrArg f.1 (add_lsmul M a b m)).trans (map_add _ _ _))
    (fun c f a => Subtype.ext <| LinearMap.ext fun m =>
      (congrArg f.1 (smul_lsmul M c a m)).trans (map_smul _ _ _))

noncomputable def rightDual : AlgCat.Bimodules k A where
  X := ModuleCat.of k (rightDualSpace M)
  actLeft := ModuleCat.ofHom <| TensorProduct.lift (rightDualLeftₗ M)
  actRight := ModuleCat.ofHom <| TensorProduct.lift (rightDualRightₗ M)
  one_actLeft := ModuleCat.MonoidalCategory.tensor_ext fun (c : k) f => Subtype.ext <| LinearMap.ext
    fun m => (Algebra.smul_def c (f.1 m)).symm
  left_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun (a b : A) f => Subtype.ext <|
    LinearMap.ext fun m => mul_assoc a b (f.1 m)
  actRight_one := ModuleCat.MonoidalCategory.tensor_ext fun f (c : k) => Subtype.ext <|
    LinearMap.ext fun m => by
      change f.1 (lsmul M (algebraMap k A c) m) = c • f.1 m
      rw [Algebra.algebraMap_eq_smul_one, smul_lsmul, one_lsmul, map_smul]
  right_assoc := ModuleCat.MonoidalCategory.tensor_ext₃ fun f (a b : A) => Subtype.ext <|
    LinearMap.ext fun m => congrArg f.1 (mul_lsmul M a b m)
  middle_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun (a : A) f (b : A) => rfl



theorem rightDual_lsmul (a : A) (f : (rightDual M).X) (m : M.X) :
    (lsmul (rightDual M) a f).1 m = a * f.1 m := rfl

theorem rightDual_rsmul (a : A) (f : (rightDual M).X) (m : M.X) :
    (rsmul (rightDual M) f a).1 m = f.1 (lsmul M a m) := rfl

theorem rightDual_map_rsmul (g : (rightDual M).X) (m : M.X) (a : A) :
    g.1 (rsmul M m a) = g.1 m * a :=
  (g : rightDualSpace M).2 m a


noncomputable def rightDualEvalₗ : (rightDual M).X →ₗ[k] M.X →ₗ[k] (𝟙_ (AlgCat.Bimodules k A)).X :=
  (rightDualSpace M).subtype


theorem rightDualEvalₗ_apply (g : (rightDual M).X) (m : M.X) : rightDualEvalₗ M g m = g.1 m := rfl

theorem rightDualEvalₗ_rsmul (g : (rightDual M).X) (a : A) (m : M.X) :
    rightDualEvalₗ M (rsmul (rightDual M) g a) m = rightDualEvalₗ M g (lsmul M a m) := rfl

theorem rightDual_sum_apply {ι : Type*} (s : Finset ι) (g : ι → (rightDual M).X) (m : M.X) :
    (∑ i ∈ s, g i).1 m = ∑ i ∈ s, (g i).1 m :=
  map_sum ((rightDualEvalₗ M).flip m) g s

theorem lsmul_zero (a : A) : lsmul M a 0 = 0 := map_zero (lsmulₗ M a)
theorem rsmul_zero (a : A) : rsmul M 0 a = 0 := map_zero (rsmulₗ M a)
theorem zero_rsmul (m : M.X) : rsmul M m 0 = 0 :=
  (congrArg M.actRight.hom (TensorProduct.tmul_zero A m)).trans (map_zero _)
theorem homMk_apply {M P : AlgCat.Bimodules k A} (φ : M.X →ₗ[k] P.X) (hl hr) (m : M.X) :
    (homMk φ hl hr).hom.hom m = φ m := rfl


variable {M N} in
noncomputable def tensorDesc {Z : ModuleCat.{u} k} (φ : M.X →ₗ[k] N.X →ₗ[k] Z)
    (h : ∀ m a n, φ (rsmul M m a) n = φ m (lsmul N a n)) : (M ⊗ N).X →ₗ[k] Z :=
  (coequalizer.desc (ModuleCat.ofHom (TensorProduct.lift φ))
    (ModuleCat.MonoidalCategory.tensor_ext₃' fun m (a : A) n => h m a n)).hom


variable {M N} in
theorem tensorDesc_tmul {Z : ModuleCat.{u} k} (φ : M.X →ₗ[k] N.X →ₗ[k] Z) (h) (m : M.X)
    (n : N.X) : tensorDesc φ h (tmul M N m n) = φ m n :=
  congrArg (fun g => ModuleCat.Hom.hom g (m ⊗ₜ[k] n))
    (coequalizer.π_desc (ModuleCat.ofHom (TensorProduct.lift φ)) _)


variable {M N P} in
noncomputable def tensorHomMk (φ : (M ⊗ N).X →ₗ[k] P.X)
    (hl : ∀ a m n, φ (tmul M N (lsmul M a m) n) = lsmul P a (φ (tmul M N m n)))
    (hr : ∀ a m n, φ (tmul M N m (rsmul N n a)) = rsmul P (φ (tmul M N m n)) a) : M ⊗ N ⟶ P :=
  homMk φ
    (fun a x => tensor_induction M N (p := fun x => φ (lsmul _ a x) = lsmul P a (φ x)) x
      (by rw [lsmul_zero, map_zero, lsmul_zero])
      (fun m n => by rw [lsmul_tmul, hl])
      (fun x y hx hy => by rw [lsmul_add, map_add, map_add, hx, hy, lsmul_add]))
    (fun a x => tensor_induction M N (p := fun x => φ (rsmul _ x a) = rsmul P (φ x) a) x
      (by rw [rsmul_zero, map_zero, rsmul_zero])
      (fun m n => by rw [tmul_rsmul, hr])
      (fun x y hx hy => by rw [rsmul_add, map_add, map_add, hx, hy, rsmul_add]))


theorem tmul_unit (m : M.X) (a : A) :
    tmul M (𝟙_ _) m (ofA a) = tmul M (𝟙_ _) (rsmul M m a) (ofA 1) :=
  (congrArg (tmul M (𝟙_ _) m) (congrArg ofA (mul_one a).symm)).trans
    (rsmul_tmul M (𝟙_ _) m a (ofA 1)).symm

theorem unit_tmul (a : A) (m : M.X) :
    tmul (𝟙_ _) M (ofA a) m = tmul (𝟙_ _) M (ofA 1) (lsmul M a m) :=
  (congrArg (tmul (𝟙_ _) M · m) (congrArg ofA (one_mul a).symm)).trans
    (rsmul_tmul (𝟙_ _) M (ofA 1) a m)


section RightPairing

variable {M} {n : ℕ} (x : Fin n → M.X) (f : Fin n → (rightDual M).X)
  (hxf : ∀ m, ∑ i, rsmul M (x i) ((f i).1 m) = m)

noncomputable def rightCoevₗ : (𝟙_ (AlgCat.Bimodules k A)).X →ₗ[k] (M ⊗ rightDual M).X :=
  ∑ i, (tmulₗ M (rightDual M)).flip (f i) ∘ₗ actLeftₗ M (x i)



omit hxf in
theorem rightCoevₗ_apply (a : (𝟙_ (AlgCat.Bimodules k A)).X) :
    rightCoevₗ x f a = ∑ i, tmul M (rightDual M) (lsmul M (toA a) (x i)) (f i) :=
  LinearMap.sum_apply _ _ _


noncomputable def rightCoev (hxf : ∀ m, ∑ i, rsmul M (x i) ((f i).1 m) = m) :
    𝟙_ (AlgCat.Bimodules k A) ⟶ M ⊗ rightDual M :=
  homMk (rightCoevₗ x f)
    (fun a b => by
      rw [rightCoevₗ_apply, rightCoevₗ_apply, lsmul_unit, toA_ofA]
      simp only [mul_lsmul, lsmul_sum, lsmul_tmul])
    (fun a b => by
      rw [rightCoevₗ_apply, rightCoevₗ_apply, rsmul_unit, toA_ofA, rsmul_sum]
      simp only [mul_lsmul, tmul_rsmul]
      have hsum : ∀ (g : (rightDual M).X) (a : A),
          ∑ i, lsmul (rightDual M) (g.1 (lsmul M a (x i))) (f i) = rsmul (rightDual M) g a := by
        intro g a
        refine Subtype.ext (LinearMap.ext fun m => ?_)
        rw [rightDual_rsmul, rightDual_sum_apply]
        simp only [rightDual_lsmul]
        calc ∑ i, g.1 (lsmul M a (x i)) * (f i).1 m
            = ∑ i, g.1 (rsmul M (lsmul M a (x i)) ((f i).1 m)) :=
              Finset.sum_congr rfl fun i _ => (rightDual_map_rsmul M g _ _).symm
          _ = g.1 (lsmul M a m) := by
              conv_rhs => rw [← hxf m, lsmul_sum, map_sum]
              simp only [lsmul_rsmul]
      have hcentral : ∑ i, tmul M (rightDual M) (lsmul M a (x i)) (f i) =
          ∑ i, tmul M (rightDual M) (x i) (rsmul (rightDual M) (f i) a) := by
        conv_lhs => enter [2, i]; rw [← hxf (lsmul M a (x i)), sum_tmul]
        simp only [rsmul_tmul]
        rw [Finset.sum_comm]
        simp only [← tmul_sum, hsum]
      have key := congrArg (lsmul (M ⊗ rightDual M) (toA b)) hcentral
      simp only [lsmul_sum, lsmul_tmul] at key
      exact key)

variable (M) in
noncomputable def rightEv : rightDual M ⊗ M ⟶ 𝟙_ (AlgCat.Bimodules k A) :=
  tensorHomMk (tensorDesc (rightDualEvalₗ M) (rightDualEvalₗ_rsmul M))
    (fun a g m => by simp only [tensorDesc_tmul]; rfl)
    (fun a g m => by simp only [tensorDesc_tmul]; exact g.2 m a)



theorem rightCoev_apply (b : (𝟙_ (AlgCat.Bimodules k A)).X) :
    (rightCoev x f hxf).hom.hom b = ∑ i, tmul M (rightDual M) (lsmul M (toA b) (x i)) (f i) :=
  rightCoevₗ_apply x f b

omit hxf in
theorem rightEv_tmul (g : (rightDual M).X) (m : M.X) :
    (rightEv M).hom.hom (tmul (rightDual M) M g m) = ofA (g.1 m) :=
  tensorDesc_tmul _ (rightDualEvalₗ_rsmul M) g m


@[instance_reducible]
noncomputable def exactPairingRightDual : ExactPairing M (rightDual M) where
  coevaluation' := rightCoev x f hxf
  evaluation' := rightEv M
  coevaluation_evaluation' := tensor_bimod_hom_ext fun g b => by
    rw [comp_apply, comp_apply, comp_apply, whiskerLeft_tmul, rightUnitor_hom_tmul,
      leftUnitor_inv_apply, rightCoev_apply, tmul_sum, map_sum, map_sum]
    simp only [associator_inv_tmul, whiskerRight_tmul, rightEv_tmul]
    have hsum : ∀ (g : (rightDual M).X) (a : A),
        ∑ i, lsmul (rightDual M) (g.1 (lsmul M a (x i))) (f i) = rsmul (rightDual M) g a := by
      intro g a
      refine Subtype.ext (LinearMap.ext fun m => ?_)
      rw [rightDual_rsmul, rightDual_sum_apply]
      simp only [rightDual_lsmul]
      calc ∑ i, g.1 (lsmul M a (x i)) * (f i).1 m
          = ∑ i, g.1 (rsmul M (lsmul M a (x i)) ((f i).1 m)) :=
            Finset.sum_congr rfl fun i _ => (rightDual_map_rsmul M g _ _).symm
        _ = g.1 (lsmul M a m) := by
            conv_rhs => rw [← hxf m, lsmul_sum, map_sum]
            simp only [lsmul_rsmul]
    rw [← hsum g (toA b), tmul_sum]
    exact Finset.sum_congr rfl fun i _ => unit_tmul _ _ _
  evaluation_coevaluation' := tensor_bimod_hom_ext fun b m => by
    rw [comp_apply, comp_apply, comp_apply, whiskerRight_tmul, leftUnitor_hom_tmul,
      rightUnitor_inv_apply, rightCoev_apply, sum_tmul, map_sum, map_sum]
    simp only [associator_hom_tmul, whiskerLeft_tmul, rightEv_tmul]
    conv_rhs => rw [← hxf m, lsmul_sum, sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tmul_unit, lsmul_rsmul]

end RightPairing


def leftDualSpace : Submodule k (M.X →ₗ[k] A) where
  carrier := {g | ∀ a m, g (lsmul M a m) = a * g m}
  add_mem' {f g} hf hg a m := by
    simp only [LinearMap.add_apply, hf a m, hg a m, mul_add]
  zero_mem' a m := by simp only [LinearMap.zero_apply, mul_zero]
  smul_mem' c f hf a m := by
    simp only [LinearMap.smul_apply, hf a m, mul_smul_comm]

variable {M} in
noncomputable def leftDualLeft (a : A) (g : leftDualSpace M) : leftDualSpace M :=
  ⟨g.1 ∘ₗ rsmulₗ M a, fun b m => by
    simp only [LinearMap.comp_apply, rsmulₗ_apply, lsmul_rsmul, g.2 b]⟩

variable {M} in
noncomputable def leftDualRight (g : leftDualSpace M) (a : A) : leftDualSpace M :=
  ⟨LinearMap.mulRight k a ∘ₗ g.1, fun b m => by
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, g.2 b m, mul_assoc]⟩

noncomputable def leftDualLeftₗ : A →ₗ[k] leftDualSpace M →ₗ[k] leftDualSpace M :=
  LinearMap.mk₂ k leftDualLeft
    (fun (a b : A) g => Subtype.ext <| LinearMap.ext fun m =>
      (congrArg g.1 (add_rsmul M a b m)).trans (map_add _ _ _))
    (fun c (a : A) g => Subtype.ext <| LinearMap.ext fun m =>
      (congrArg g.1 (smul_rsmul M c a m)).trans (map_smul _ _ _))
    (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)

noncomputable def leftDualRightₗ : leftDualSpace M →ₗ[k] A →ₗ[k] leftDualSpace M :=
  LinearMap.mk₂ k leftDualRight
    (fun f g (a : A) => Subtype.ext <| LinearMap.ext fun m => add_mul (f.1 m) (g.1 m) a)
    (fun c f (a : A) => Subtype.ext <| LinearMap.ext fun m => smul_mul_assoc c (f.1 m) a)
    (fun f (a b : A) => Subtype.ext <| LinearMap.ext fun m => mul_add (f.1 m) a b)
    (fun c f (a : A) => Subtype.ext <| LinearMap.ext fun m => mul_smul_comm c (f.1 m) a)

noncomputable def leftDual : AlgCat.Bimodules k A where
  X := ModuleCat.of k (leftDualSpace M)
  actLeft := ModuleCat.ofHom <| TensorProduct.lift (leftDualLeftₗ M)
  actRight := ModuleCat.ofHom <| TensorProduct.lift (leftDualRightₗ M)
  one_actLeft := ModuleCat.MonoidalCategory.tensor_ext fun (c : k) g => Subtype.ext <|
    LinearMap.ext fun m => by
      change g.1 (rsmul M m (algebraMap k A c)) = c • g.1 m
      rw [Algebra.algebraMap_eq_smul_one, smul_rsmul, rsmul_one, map_smul]
  left_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun (a b : A) g => Subtype.ext <|
    LinearMap.ext fun m => congrArg g.1 (rsmul_mul M a b m)
  actRight_one := ModuleCat.MonoidalCategory.tensor_ext fun g (c : k) => Subtype.ext <|
    LinearMap.ext fun m => by
      change g.1 m * algebraMap k A c = c • g.1 m
      rw [← Algebra.commutes, Algebra.smul_def]
  right_assoc := ModuleCat.MonoidalCategory.tensor_ext₃ fun g (a b : A) => Subtype.ext <|
    LinearMap.ext fun m => (mul_assoc (g.1 m) a b).symm
  middle_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun (a : A) g (b : A) => rfl



theorem leftDual_lsmul (a : A) (g : (leftDual M).X) (m : M.X) :
    (lsmul (leftDual M) a g).1 m = g.1 (rsmul M m a) := rfl

theorem leftDual_rsmul (a : A) (g : (leftDual M).X) (m : M.X) :
    (rsmul (leftDual M) g a).1 m = g.1 m * a := rfl

theorem leftDual_map_lsmul (g : (leftDual M).X) (a : A) (m : M.X) :
    g.1 (lsmul M a m) = a * g.1 m :=
  (g : leftDualSpace M).2 a m


noncomputable def leftDualEvalₗ : M.X →ₗ[k] (leftDual M).X →ₗ[k] (𝟙_ (AlgCat.Bimodules k A)).X :=
  (leftDualSpace M).subtype.flip


theorem leftDualEvalₗ_rsmul (m : M.X) (a : A) (g : (leftDual M).X) :
    leftDualEvalₗ M (rsmul M m a) g = leftDualEvalₗ M m (lsmul (leftDual M) a g) := rfl

theorem leftDual_sum_apply {ι : Type*} (s : Finset ι) (g : ι → (leftDual M).X) (m : M.X) :
    (∑ i ∈ s, g i).1 m = ∑ i ∈ s, (g i).1 m :=
  map_sum (leftDualEvalₗ M m) g s

section LeftPairing

variable {M} {n : ℕ} (y : Fin n → M.X) (g : Fin n → (leftDual M).X)
  (hgy : ∀ m, ∑ i, lsmul M ((g i).1 m) (y i) = m)

noncomputable def leftCoevₗ : (𝟙_ (AlgCat.Bimodules k A)).X →ₗ[k] (leftDual M ⊗ M).X :=
  ∑ i, tmulₗ (leftDual M) M (g i) ∘ₗ actRightₗ M (y i)



theorem leftCoevₗ_apply (b : (𝟙_ (AlgCat.Bimodules k A)).X) :
    leftCoevₗ y g b = ∑ i, tmul (leftDual M) M (g i) (rsmul M (y i) (toA b)) :=
  LinearMap.sum_apply _ _ _


noncomputable def leftCoev (hgy : ∀ m, ∑ i, lsmul M ((g i).1 m) (y i) = m) :
    𝟙_ (AlgCat.Bimodules k A) ⟶ leftDual M ⊗ M :=
  homMk (leftCoevₗ y g)
    (fun a b => by
      rw [leftCoevₗ_apply, leftCoevₗ_apply, lsmul_unit, toA_ofA, lsmul_sum]
      simp only [rsmul_mul, lsmul_tmul]
      have hsum : ∀ (h : (leftDual M).X) (a : A),
          ∑ i, rsmul (leftDual M) (g i) (h.1 (rsmul M (y i) a)) = lsmul (leftDual M) a h := by
        intro h a
        refine Subtype.ext (LinearMap.ext fun m => ?_)
        rw [leftDual_lsmul, leftDual_sum_apply]
        simp only [leftDual_rsmul]
        calc ∑ i, (g i).1 m * h.1 (rsmul M (y i) a)
            = ∑ i, h.1 (lsmul M ((g i).1 m) (rsmul M (y i) a)) :=
              Finset.sum_congr rfl fun i _ => (leftDual_map_lsmul M h _ _).symm
          _ = h.1 (rsmul M m a) := by
              conv_rhs => rw [← hgy m, rsmul_sum, map_sum]
              simp only [lsmul_rsmul]
      have hcentral : ∑ i, tmul (leftDual M) M (g i) (rsmul M (y i) a) =
          ∑ i, tmul (leftDual M) M (lsmul (leftDual M) a (g i)) (y i) := by
        conv_lhs => enter [2, i]; rw [← hgy (rsmul M (y i) a), tmul_sum]
        simp only [← rsmul_tmul]
        rw [Finset.sum_comm]
        simp only [← sum_tmul, hsum]
      have key := congrArg (rsmul (leftDual M ⊗ M) · (toA b)) hcentral
      simp only [rsmul_sum, tmul_rsmul] at key
      exact key)
    (fun a b => by
      rw [leftCoevₗ_apply, leftCoevₗ_apply, rsmul_unit, toA_ofA, rsmul_sum]
      simp only [rsmul_mul, tmul_rsmul])



theorem leftCoev_apply (b : (𝟙_ (AlgCat.Bimodules k A)).X) :
    (leftCoev y g hgy).hom.hom b = ∑ i, tmul (leftDual M) M (g i) (rsmul M (y i) (toA b)) :=
  leftCoevₗ_apply y g b


variable (M) in
noncomputable def leftEv : M ⊗ leftDual M ⟶ 𝟙_ (AlgCat.Bimodules k A) :=
  tensorHomMk (tensorDesc (leftDualEvalₗ M) (leftDualEvalₗ_rsmul M))
    (fun a m h => by simp only [tensorDesc_tmul]; exact leftDual_map_lsmul M h a m)
    (fun a m h => by simp only [tensorDesc_tmul]; rfl)



omit hgy in
theorem leftEv_tmul (m : M.X) (h : (leftDual M).X) :
    (leftEv M).hom.hom (tmul M (leftDual M) m h) = ofA (h.1 m) :=
  tensorDesc_tmul _ (leftDualEvalₗ_rsmul M) m h


@[instance_reducible]
noncomputable def exactPairingLeftDual : ExactPairing (leftDual M) M where
  coevaluation' := leftCoev y g hgy
  evaluation' := leftEv M
  coevaluation_evaluation' := tensor_bimod_hom_ext fun m b => by
    rw [comp_apply, comp_apply, comp_apply, whiskerLeft_tmul, rightUnitor_hom_tmul,
      leftUnitor_inv_apply, leftCoev_apply, tmul_sum, map_sum, map_sum]
    simp only [associator_inv_tmul, whiskerRight_tmul, leftEv_tmul]
    trans ∑ i, tmul (𝟙_ _) M (ofA 1) (lsmul M ((g i).1 m) (rsmul M (y i) (toA b)))
    · exact Finset.sum_congr rfl fun i _ => unit_tmul _ _ _
    rw [← tmul_sum]
    conv_rhs => rw [← hgy m, rsmul_sum]
    simp only [lsmul_rsmul]
  evaluation_coevaluation' := tensor_bimod_hom_ext fun b h => by
    rw [comp_apply, comp_apply, comp_apply, whiskerRight_tmul, leftUnitor_hom_tmul,
      rightUnitor_inv_apply, leftCoev_apply, sum_tmul, map_sum, map_sum]
    simp only [associator_hom_tmul, whiskerLeft_tmul, leftEv_tmul]
    trans ∑ i, tmul (leftDual M) (𝟙_ _)
      (rsmul (leftDual M) (g i) (h.1 (rsmul M (y i) (toA b)))) (ofA 1)
    · exact Finset.sum_congr rfl fun i _ => tmul_unit _ _ _
    have hsum : ∀ (h : (leftDual M).X) (a : A),
        ∑ i, rsmul (leftDual M) (g i) (h.1 (rsmul M (y i) a)) = lsmul (leftDual M) a h := by
      intro h a
      refine Subtype.ext (LinearMap.ext fun m => ?_)
      rw [leftDual_lsmul, leftDual_sum_apply]
      simp only [leftDual_rsmul]
      calc ∑ i, (g i).1 m * h.1 (rsmul M (y i) a)
          = ∑ i, h.1 (lsmul M ((g i).1 m) (rsmul M (y i) a)) :=
            Finset.sum_congr rfl fun i _ => (leftDual_map_lsmul M h _ _).symm
        _ = h.1 (rsmul M m a) := by
            conv_rhs => rw [← hgy m, rsmul_sum, map_sum]
            simp only [lsmul_rsmul]
    rw [← sum_tmul, hsum]

end LeftPairing

end AlgCat.Bimodules

namespace AlgCat.FDBimodules

open AlgCat.Bimodules

variable (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A]

@[instance_reducible]
noncomputable def rigidCategory [IsAlgClosed k] [FiniteDimensional k A] [IsSemisimpleRing A] :
    RigidCategory (AlgCat.FDBimodules k A) where
  rightDual X :=
    haveI : Module.Finite k X.obj.X := X.property
    let Y : AlgCat.FDBimodules k A :=
      ⟨rightDual X.obj, inferInstanceAs (Module.Finite k (rightDualSpace X.obj))⟩
    have hbasis : ∃ (n : ℕ) (x : Fin n → X.obj.X) (f : Fin n → (rightDual X.obj).X),
        ∀ m, ∑ i, rsmul X.obj (x i) ((f i).1 m) = m := by
      let _ : Module Aᵐᵒᵖ X.obj.X :=
        { smul := fun a m => rsmul X.obj m a.unop
          one_smul := rsmul_one X.obj
          mul_smul := fun a b m => rsmul_mul X.obj b.unop a.unop m
          smul_zero := fun a => rsmul_zero X.obj a.unop
          smul_add := fun a m m' => rsmul_add X.obj a.unop m m'
          add_smul := fun a b m => add_rsmul X.obj a.unop b.unop m
          zero_smul := zero_rsmul X.obj }
      have : IsScalarTower k Aᵐᵒᵖ X.obj.X := ⟨fun c a m => smul_rsmul X.obj c a.unop m⟩
      have : Module.Finite Aᵐᵒᵖ X.obj.X := Module.Finite.of_restrictScalars_finite k Aᵐᵒᵖ X.obj.X
      have := Module.projective_of_isSemisimpleRing Aᵐᵒᵖ X.obj.X
      obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin' Aᵐᵒᵖ X.obj.X
      obtain ⟨h, hh⟩ := Module.projective_lifting_property s LinearMap.id hs
      classical
      let f : Fin n → rightDualSpace X.obj := fun i =>
        ⟨(MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ LinearMap.proj i ∘ₗ h.restrictScalars k,
          fun m a => by
            change MulOpposite.unop (h (MulOpposite.op a • m) i) = MulOpposite.unop (h m i) * a
            rw [map_smul]
            rfl⟩
      refine ⟨n, fun i => s fun j => if i = j then 1 else 0, f, fun m => ?_⟩
      conv_rhs => rw [← LinearMap.id_apply (R := Aᵐᵒᵖ) m, ← hh, LinearMap.comp_apply,
        pi_eq_sum_univ (h m), map_sum]
      simp only [map_smul]
      rfl
    letI : ExactPairing ((AlgCat.Bimodules.isFiniteDimensional k A).ι.obj X)
        ((AlgCat.Bimodules.isFiniteDimensional k A).ι.obj Y) :=
      exactPairingRightDual _ _ hbasis.choose_spec.choose_spec.choose_spec
    { rightDual := Y
      exact := ExactPairing.ofFullyFaithful (AlgCat.Bimodules.isFiniteDimensional k A).ι _ _ }
  leftDual X :=
    haveI : Module.Finite k X.obj.X := X.property
    let Y : AlgCat.FDBimodules k A :=
      ⟨leftDual X.obj, inferInstanceAs (Module.Finite k (leftDualSpace X.obj))⟩
    have hbasis : ∃ (n : ℕ) (y : Fin n → X.obj.X) (g : Fin n → (leftDual X.obj).X),
        ∀ m, ∑ i, lsmul X.obj ((g i).1 m) (y i) = m := by
      let _ : Module A X.obj.X :=
        { smul := lsmul X.obj
          one_smul := one_lsmul X.obj
          mul_smul := mul_lsmul X.obj
          smul_zero := lsmul_zero X.obj
          smul_add := lsmul_add X.obj
          add_smul := add_lsmul X.obj
          zero_smul := zero_lsmul X.obj }
      have : IsScalarTower k A X.obj.X := ⟨fun c a m => smul_lsmul X.obj c a m⟩
      have : Module.Finite A X.obj.X := Module.Finite.of_restrictScalars_finite k A X.obj.X
      have := Module.projective_of_isSemisimpleRing A X.obj.X
      obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin' A X.obj.X
      obtain ⟨h, hh⟩ := Module.projective_lifting_property s LinearMap.id hs
      classical
      let g : Fin n → leftDualSpace X.obj := fun i =>
        ⟨LinearMap.proj i ∘ₗ h.restrictScalars k, fun a m => by
          change h (a • m) i = a * h m i
          rw [map_smul]
          rfl⟩
      refine ⟨n, fun i => s fun j => if i = j then 1 else 0, g, fun m => ?_⟩
      conv_rhs => rw [← LinearMap.id_apply (R := A) m, ← hh, LinearMap.comp_apply,
        pi_eq_sum_univ (h m), map_sum]
      simp only [map_smul]
      rfl
    letI : ExactPairing ((AlgCat.Bimodules.isFiniteDimensional k A).ι.obj Y)
        ((AlgCat.Bimodules.isFiniteDimensional k A).ι.obj X) :=
      exactPairingLeftDual _ _ hbasis.choose_spec.choose_spec.choose_spec
    { leftDual := Y
      exact := ExactPairing.ofFullyFaithful (AlgCat.Bimodules.isFiniteDimensional k A).ι _ _ }

noncomputable instance [IsAlgClosed k] [FiniteDimensional k A] [IsSemisimpleRing A] :
    RigidCategory (AlgCat.FDBimodules k A) :=
  rigidCategory k A

end AlgCat.FDBimodules
