import Canon.CategoryTheory.Abelian.DerivedFunctor
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.EnoughInjectives
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Ext
import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.CategoryTheory.Abelian.Opposite
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Preadditive.Yoneda.Injective
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits

namespace CategoryTheory

open Limits ZeroObject Opposite

universe w v₁ v₂ u₁ u₂

section ExactSequence

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C] {A B X : C}

/-- `0 → A → B → X` is Hom-wise exact iff `f ≫ g = 0` and `f` is a kernel of `g` in Mathlib's
sense (the kernel fork `f` is a limit).
Catalogue: nt-def-exact-sequence-in-an-additive-category. -/
theorem isLeftExactSequence_iff_isLimit (f : A ⟶ B) (g : B ⟶ X) :
    IsLeftExactSequence f g ↔ ∃ w : f ≫ g = 0, Nonempty (IsLimit (KernelFork.ofι f w)) := by
  constructor
  · intro h
    have w : f ≫ g = 0 := ((h A).2 f).mpr ⟨𝟙 A, Category.id_comp f⟩
    refine ⟨w, ⟨KernelFork.IsLimit.ofι f w (fun k hk => (((h _).2 k).mp hk).choose)
      (fun k hk => (((h _).2 k).mp hk).choose_spec) (fun k hk m hm => (h _).1 ?_)⟩⟩
    simp only [hm, (((h _).2 k).mp hk).choose_spec]
  · rintro ⟨w, ⟨hl⟩⟩
    have : Mono f := mono_of_isLimit_fork hl
    intro T
    refine ⟨fun a a' e => (cancel_mono f).mp e, fun b => ⟨fun hb => ?_, ?_⟩⟩
    · exact ⟨(KernelFork.IsLimit.lift' hl b hb).1, (KernelFork.IsLimit.lift' hl b hb).2⟩
    · rintro ⟨a, rfl⟩
      rw [Category.assoc, w, comp_zero]

/-- `A → B → X → 0` is Hom-wise exact iff `f ≫ g = 0` and `g` is a cokernel of `f` in Mathlib's
sense (the cokernel cofork `g` is a colimit).
Catalogue: nt-def-exact-sequence-in-an-additive-category. -/
theorem isRightExactSequence_iff_isColimit (f : A ⟶ B) (g : B ⟶ X) :
    IsRightExactSequence f g ↔
      ∃ w : f ≫ g = 0, Nonempty (IsColimit (CokernelCofork.ofπ g w)) := by
  constructor
  · intro h
    have w : f ≫ g = 0 := ((h X).2 g).mpr ⟨𝟙 X, Category.comp_id g⟩
    refine ⟨w, ⟨CokernelCofork.IsColimit.ofπ g w (fun k hk => (((h _).2 k).mp hk).choose)
      (fun k hk => (((h _).2 k).mp hk).choose_spec) (fun k hk m hm => (h _).1 ?_)⟩⟩
    simp only [hm, (((h _).2 k).mp hk).choose_spec]
  · rintro ⟨w, ⟨hl⟩⟩
    have : Epi g := epi_of_isColimit_cofork hl
    intro T
    refine ⟨fun c c' e => (cancel_epi g).mp e, fun b => ⟨fun hb => ?_, ?_⟩⟩
    · exact ⟨(CokernelCofork.IsColimit.desc' hl b hb).1,
        (CokernelCofork.IsColimit.desc' hl b hb).2⟩
    · rintro ⟨c, rfl⟩
      rw [← Category.assoc, w, zero_comp]

/-- A zero morphism out of a nonzero object is not a monomorphism.
Catalogue: nt-def-monomorphism. -/
theorem not_mono_zero (hA : ¬ IsZero A) : ¬ Mono (0 : A ⟶ B) :=
  fun _ => hA (IsZero.of_mono_zero A B)

/-- A zero morphism into a nonzero object is not an epimorphism.
Catalogue: nt-def-epimorphism. -/
theorem not_epi_zero (hB : ¬ IsZero B) : ¬ Epi (0 : A ⟶ B) :=
  fun _ => hB (IsZero.of_epi_zero A B)

end ExactSequence

/-- A category has enough injectives iff every object admits a monomorphism into an injective
object (Mathlib's class asks for a bundled `InjectivePresentation`).
Catalogue: nt-def-category-with-enough-injectives. -/
theorem enoughInjectives_iff (C : Type u₁) [Category.{v₁} C] :
    EnoughInjectives C ↔ ∀ X : C, ∃ I : C, Injective I ∧ ∃ f : X ⟶ I, Mono f := by
  constructor
  · intro _ X
    exact ⟨Injective.under X, inferInstance, Injective.ι X, inferInstance⟩
  · intro h
    refine ⟨fun X => ?_⟩
    obtain ⟨I, hI, f, hf⟩ := h X
    exact ⟨{ J := I, f := f }⟩

section ModuleCat

variable {R : Type u₁} [Ring R] {A B X : ModuleCat.{v₁} R}

/-- In `R`-modules, `0 → A → B → X` is exact in the Hom-wise sense iff `f` is injective and its
image is the kernel of `g`.
Catalogue: nt-def-exact-sequence-in-an-additive-category. -/
theorem isLeftExactSequence_moduleCat_iff (f : A ⟶ B) (g : B ⟶ X) :
    IsLeftExactSequence f g ↔
      Function.Injective f.hom ∧ LinearMap.range f.hom = LinearMap.ker g.hom := by
  rw [isLeftExactSequence_iff_isLimit]
  constructor
  · rintro ⟨w, hl⟩
    obtain ⟨hS, hm⟩ := (ShortComplex.mk f g w).exact_and_mono_f_iff_f_is_kernel.mpr hl
    exact ⟨(ModuleCat.mono_iff_injective f).mp hm,
      (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp hS⟩
  · rintro ⟨hi, hr⟩
    have w : f ≫ g = 0 := by
      ext a
      have : f.hom a ∈ LinearMap.ker g.hom := by
        rw [← hr]
        exact LinearMap.mem_range_self f.hom a
      simpa using this
    exact ⟨w, (ShortComplex.mk f g w).exact_and_mono_f_iff_f_is_kernel.mp
      ⟨(ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr hr,
        (ModuleCat.mono_iff_injective f).mpr hi⟩⟩

/-- In `R`-modules, `A → B → X → 0` is exact in the Hom-wise sense iff `g` is surjective and the
image of `f` is the kernel of `g`.
Catalogue: nt-def-exact-sequence-in-an-additive-category. -/
theorem isRightExactSequence_moduleCat_iff (f : A ⟶ B) (g : B ⟶ X) :
    IsRightExactSequence f g ↔
      Function.Surjective g.hom ∧ LinearMap.range f.hom = LinearMap.ker g.hom := by
  rw [isRightExactSequence_iff_isColimit]
  constructor
  · rintro ⟨w, hl⟩
    obtain ⟨hS, he⟩ := (ShortComplex.mk f g w).exact_and_epi_g_iff_g_is_cokernel.mpr hl
    exact ⟨(ModuleCat.epi_iff_surjective g).mp he,
      (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp hS⟩
  · rintro ⟨hs, hr⟩
    have w : f ≫ g = 0 := by
      ext a
      have : f.hom a ∈ LinearMap.ker g.hom := by
        rw [← hr]
        exact LinearMap.mem_range_self f.hom a
      simpa using this
    exact ⟨w, (ShortComplex.mk f g w).exact_and_epi_g_iff_g_is_cokernel.mp
      ⟨(ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr hr,
        (ModuleCat.epi_iff_surjective g).mpr hs⟩⟩

/-- A surjective linear map between vector spaces is an epimorphism of `ModuleCat k`.
Catalogue: nt-def-epimorphism. -/
theorem epi_of_surjective_moduleCat {k : Type u₁} [Field k] {V W : ModuleCat.{v₁} k}
    (f : V ⟶ W) (hf : Function.Surjective f.hom) : Epi f :=
  (ModuleCat.epi_iff_surjective f).mpr hf

/-- A free module `ι →₀ R` is a projective object of `ModuleCat R`.
Catalogue: nt-def-projective-resolution. -/
theorem projective_free_moduleCat (ι : Type u₁) :
    Projective (ModuleCat.of R (ι →₀ R)) :=
  ModuleCat.projective_of_free Finsupp.basisSingleOne

end ModuleCat

/-- The category of `R`-modules has enough projectives.
Catalogue: nt-def-projective-resolution. -/
theorem enoughProjectives_moduleCat (R : Type u₁) [Ring R] :
    EnoughProjectives (ModuleCat.{u₁} R) :=
  inferInstance

/-- The divisible group `ℚ` is an injective object of the category of abelian groups.
Catalogue: nt-def-injective-object. -/
theorem injective_rat_addCommGrpCat : Injective (AddCommGrpCat.of ℚ) :=
  inferInstance

/-- `ℤ` is not an injective abelian group: the identity does not extend along `ℤ →×2 ℤ`.
Catalogue: nt-def-injective-object. -/
theorem not_injective_int : ¬ Injective (AddCommGrpCat.of ℤ) := by
  intro hI
  let f : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ := AddCommGrpCat.ofHom (AddMonoidHom.mulLeft 2)
  have hf : Mono f := (AddCommGrpCat.mono_iff_injective f).2 fun a b h => by
    simpa [f] using h
  obtain ⟨h, hh⟩ := Injective.factors (𝟙 _) f
  let ψ : ℤ →+ ℤ := h.hom
  have h3 : ψ 2 = 1 := by simpa [f] using congrArg (fun χ => χ.hom (1 : ℤ)) hh
  have h4 : ψ 2 = ψ 1 + ψ 1 := by rw [← map_add]; norm_num
  omega

/-- The category of abelian groups has enough injectives.
Catalogue: nt-def-category-with-enough-injectives. -/
theorem enoughInjectives_addCommGrp : EnoughInjectives AddCommGrpCat.{u₁} :=
  inferInstance

section Abelian

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- `f` is a monomorphism iff `0 → A → B → coker f` is exact (Milne's definition).
Catalogue: nt-def-monomorphism. -/
theorem mono_iff_isLeftExactSequence_cokernel {A B : C} (f : A ⟶ B) :
    Mono f ↔ IsLeftExactSequence f (cokernel.π f) := by
  rw [isLeftExactSequence_iff_isLimit]
  refine ⟨fun hf => ⟨cokernel.condition f, ?_⟩, fun ⟨_, ⟨hl⟩⟩ => mono_of_isLimit_fork hl⟩
  exact (ShortComplex.mk f _ (cokernel.condition f)).exact_and_mono_f_iff_f_is_kernel.mp
    ⟨ShortComplex.exact_cokernel f, hf⟩

/-- `g` is an epimorphism iff `ker g → B → X → 0` is exact (Milne's definition).
Catalogue: nt-def-epimorphism. -/
theorem epi_iff_isRightExactSequence_kernel {B X : C} (g : B ⟶ X) :
    Epi g ↔ IsRightExactSequence (kernel.ι g) g := by
  rw [isRightExactSequence_iff_isColimit]
  refine ⟨fun hg => ⟨kernel.condition g, ?_⟩, fun ⟨_, ⟨hl⟩⟩ => epi_of_isColimit_cofork hl⟩
  exact (ShortComplex.mk _ g (kernel.condition g)).exact_and_epi_g_iff_g_is_cokernel.mp
    ⟨ShortComplex.exact_kernel g, hg⟩

/-- The image of `f` is the kernel of its cokernel: `0 → im f → B → coker f` is exact.
Catalogue: nt-def-image-and-coimage-of-a-morphism. -/
theorem isLeftExactSequence_image_ι {A B : C} (f : A ⟶ B) :
    IsLeftExactSequence (Abelian.image.ι f) (cokernel.π f) :=
  (isLeftExactSequence_iff_isLimit _ _).2 ⟨kernel.condition _, ⟨kernelIsKernel _⟩⟩

/-- The coimage of `f` is the cokernel of its kernel: `ker f → A → coim f → 0` is exact.
Catalogue: nt-def-image-and-coimage-of-a-morphism. -/
theorem isRightExactSequence_coimage_π {A B : C} (f : A ⟶ B) :
    IsRightExactSequence (kernel.ι f) (Abelian.coimage.π f) :=
  (isRightExactSequence_iff_isColimit _ _).2 ⟨cokernel.condition _, ⟨cokernelIsCokernel _⟩⟩

/-- The canonical map from the coimage to the image factors `f`.
Catalogue: nt-def-image-and-coimage-of-a-morphism. -/
theorem coimage_image_factorisation {A B : C} (f : A ⟶ B) :
    Abelian.coimage.π f ≫ Abelian.coimageImageComparison f ≫ Abelian.image.ι f = f :=
  Abelian.coimage_image_factorisation f

/-- `0 → Z → I⁰ → I¹` is exact for an injective resolution `Z → I^•`.
Catalogue: nt-def-injective-resolution. -/
theorem isLeftExactSequence_injectiveResolution {Z : C} (I : InjectiveResolution Z) :
    IsLeftExactSequence (I.ι.f 0) (I.cocomplex.d 0 1) :=
  (isLeftExactSequence_iff_isLimit _ _).2 ⟨I.ι_f_zero_comp_complex_d, ⟨I.isLimitKernelFork⟩⟩

/-- `P₁ → P₀ → Z → 0` is exact for a projective resolution `P_• → Z`.
Catalogue: nt-def-projective-resolution. -/
theorem isRightExactSequence_projectiveResolution {Z : C} (P : ProjectiveResolution Z) :
    IsRightExactSequence (P.complex.d 1 0) (P.π.f 0) :=
  (isRightExactSequence_iff_isColimit _ _).2
    ⟨P.complex_d_comp_π_f_zero, ⟨P.isColimitCokernelCofork⟩⟩

/-- Between abelian categories, an additive functor is exact in the Hom-wise sense iff it
preserves finite limits and finite colimits.
Catalogue: nt-def-exact-functor. -/
theorem Functor.isExact_iff (F : C ⥤ D) [F.Additive] :
    F.IsExact ↔ PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  constructor
  · rintro ⟨hl, hr⟩
    refine ⟨((Functor.preservesFiniteLimits_tfae F).out 0 3).mp fun S hS => ?_,
      ((Functor.preservesFiniteColimits_tfae F).out 0 3).mp fun S hS => ?_⟩
    · have := hS.mono_f
      obtain ⟨_, hk⟩ := (isLeftExactSequence_iff_isLimit _ _).mp
        (hl S.f S.g ((isLeftExactSequence_iff_isLimit _ _).mpr ⟨S.zero, ⟨hS.exact.fIsKernel⟩⟩))
      exact (S.map F).exact_and_mono_f_iff_f_is_kernel.mpr hk
    · have := hS.epi_g
      obtain ⟨_, hk⟩ := (isRightExactSequence_iff_isColimit _ _).mp
        (hr S.f S.g
          ((isRightExactSequence_iff_isColimit _ _).mpr ⟨S.zero, ⟨hS.exact.gIsCokernel⟩⟩))
      exact (S.map F).exact_and_epi_g_iff_g_is_cokernel.mpr hk
  · rintro ⟨_, _⟩
    refine ⟨fun f g h => ?_, fun f g h => ?_⟩
    · obtain ⟨w, ⟨hk⟩⟩ := (isLeftExactSequence_iff_isLimit f g).mp h
      exact (isLeftExactSequence_iff_isLimit _ _).mpr
        ⟨by rw [← F.map_comp, w, F.map_zero], ⟨KernelFork.mapIsLimit _ hk F⟩⟩
    · obtain ⟨w, ⟨hk⟩⟩ := (isRightExactSequence_iff_isColimit f g).mp h
      exact (isRightExactSequence_iff_isColimit _ _).mpr
        ⟨by rw [← F.map_comp, w, F.map_zero], ⟨CokernelCofork.mapIsColimit _ hk F⟩⟩

/-- For an injective object `I` of an abelian category, the functor `Hom(-, I)` to abelian groups
is exact.
Catalogue: nt-def-exact-functor. -/
theorem Functor.isExact_preadditiveYoneda_obj_of_injective (I : C) [Injective I] :
    (preadditiveYoneda.obj I).IsExact := by
  have : (preadditiveYoneda.obj I).PreservesEpimorphisms :=
    (Injective.injective_iff_preservesEpimorphisms_preadditiveYoneda_obj I).mp inferInstance
  have hl : ∀ S : ShortComplex Cᵒᵖ, S.ShortExact →
      (S.map (preadditiveYoneda.obj I)).Exact ∧ Mono ((preadditiveYoneda.obj I).map S.f) :=
    ((Functor.preservesFiniteLimits_tfae (preadditiveYoneda.obj I)).out 3 0).mp
      (inferInstance : PreservesFiniteLimits (preadditiveYoneda.obj I))
  refine (Functor.isExact_iff _).mpr ⟨inferInstance, ?_⟩
  refine ((Functor.preservesFiniteColimits_tfae (preadditiveYoneda.obj I)).out 0 3).mp
    fun S hS => ?_
  have := hS.epi_g
  exact ⟨(hl S hS).1, Functor.map_epi _ _⟩

/-- In an abelian category, `I` is injective iff `Hom(-, I)` is exact (Milne's primary
definition).
Catalogue: nt-def-injective-object. -/
theorem injective_iff_isExact_preadditiveYoneda_obj (I : C) :
    Injective I ↔ (preadditiveYoneda.obj I).IsExact := by
  refine ⟨fun _ => Functor.isExact_preadditiveYoneda_obj_of_injective I, fun h => ?_⟩
  have := ((Functor.isExact_iff _).mp h).2
  exact (Injective.injective_iff_preservesEpimorphisms_preadditiveYoneda_obj I).mpr inferInstance

/-- The zero object has the trivial injective resolution `0 → 0 → 0 → ⋯`: some injective
resolution of `0` is zero in every degree.
Catalogue: nt-def-injective-resolution. -/
theorem exists_injectiveResolution_zero_isZero :
    ∃ R : InjectiveResolution (0 : C), ∀ n, IsZero (R.cocomplex.X n) := by
  refine ⟨InjectiveResolution.self 0, fun n => ?_⟩
  cases n with
  | zero => exact (isZero_zero C).of_iso (HomologicalComplex.singleObjXSelf _ _ _)
  | succ n => exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)

/-- `Ext⁰(X, Y)` is `Hom(X, Y)` as an abelian group.
Catalogue: nt-def-ext-groups. -/
theorem nonempty_ext_zero_addEquiv [HasExt.{w} C] (X Y : C) :
    Nonempty (Abelian.Ext X Y 0 ≃+ (X ⟶ Y)) :=
  ⟨Abelian.Ext.addEquiv₀⟩

/-- `Extⁿ⁺¹(A, I) = 0` for `I` injective.
Catalogue: nt-def-ext-groups. -/
theorem subsingleton_ext_injective [HasExt.{w} C] (A I : C) [Injective I] (n : ℕ) :
    Subsingleton (Abelian.Ext.{w} A I (n + 1)) :=
  Abelian.Ext.subsingleton_of_injective A I n

/-- For Milne's projective description `Ext R C`, `Extⁿ⁺¹(P, Y) = 0` for `P` projective.
Catalogue: nt-def-ext-groups. -/
theorem isZero_ext_succ_obj_projective (R : Type w) [Ring R] [Linear R C] [EnoughProjectives C]
    (P Y : C) [Projective P] (n : ℕ) : IsZero (((Ext R C (n + 1)).obj (op P)).obj Y) :=
  isZero_Ext_succ_of_projective P Y n

/-- For Milne's projective description `Ext R C`, `Ext⁰(A, B)` is `Hom(A, B)` as an `R`-module.
Catalogue: nt-def-ext-groups. -/
theorem nonempty_ext_zero_obj_iso (R : Type w) [Ring R] [Linear R C] [EnoughProjectives C]
    (A B : C) : Nonempty (((Ext R C 0).obj (op A)).obj B ≅ ModuleCat.of R (A ⟶ B)) := by
  have : PreservesLimits ((linearYoneda R C).obj B) := by
    have : PreservesLimits ((linearYoneda R C).obj B ⋙ forget _) :=
      (inferInstance : PreservesLimits (yoneda.obj B))
    exact preservesLimits_of_reflects_of_preserves _ (forget _)
  have := preservesFiniteColimits_rightOp ((linearYoneda R C).obj B)
  exact ⟨(((linearYoneda R C).obj B).rightOp.leftDerivedZeroIsoSelf.app A).unop.symm⟩

section LeftDerived

variable [HasProjectiveResolutions C]

/-- For an exact functor `F`, `L₀F ≅ F`.
Catalogue: nt-def-left-derived-functor. -/
theorem nonempty_leftDerived_zero_iso (F : C ⥤ D) [F.Additive] (hF : F.IsExact) :
    Nonempty (F.leftDerived 0 ≅ F) := by
  have := ((Functor.isExact_iff F).1 hF).2
  exact ⟨F.leftDerivedZeroIsoSelf⟩

/-- The higher left derived functors vanish on projective objects: `Lₙ₊₁F(P) = 0`.
Catalogue: nt-def-left-derived-functor. -/
theorem isZero_leftDerived_projective (F : C ⥤ D) [F.Additive] (n : ℕ) (P : C)
    [Projective P] : IsZero ((F.leftDerived (n + 1)).obj P) :=
  F.isZero_leftDerived_obj_projective_succ n P

end LeftDerived

variable [HasInjectiveResolutions C]

/-- For a left exact additive functor `F`, `R⁰F ≅ F`.
Catalogue: nt-con-right-derived-functor. -/
theorem Functor.nonempty_rightDerived_zero_iso_self (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] : Nonempty (F.rightDerived 0 ≅ F) :=
  ⟨F.rightDerivedZeroIsoSelf⟩

/-- The higher right derived functors vanish on injective objects: `Rⁿ⁺¹F(I) = 0`.
Catalogue: nt-con-right-derived-functor. -/
theorem Functor.isZero_rightDerived_succ_obj_of_injective (F : C ⥤ D) [F.Additive] (n : ℕ)
    (I : C) [Injective I] : IsZero ((F.rightDerived (n + 1)).obj I) :=
  F.isZero_rightDerived_obj_injective_succ n I

/-- For Milne's first description, the right derived functors of `Hom(A, -)`,
`Ext⁰(A, B)` is `Hom(A, B)` as an abelian group.
Catalogue: nt-def-ext-groups. -/
theorem nonempty_rightDerived_preadditiveCoyoneda_zero (A B : C) :
    Nonempty (((preadditiveCoyoneda.obj (op A)).rightDerived 0).obj B ≅
      AddCommGrpCat.of (A ⟶ B)) :=
  ⟨(Functor.rightDerivedZeroIsoSelf _).app B⟩

/-- For Milne's first description, `Extⁿ⁺¹(A, I) = 0` for `I` injective.
Catalogue: nt-def-ext-groups. -/
theorem isZero_rightDerived_preadditiveCoyoneda_succ_injective (A I : C) [Injective I]
    (n : ℕ) : IsZero (((preadditiveCoyoneda.obj (op A)).rightDerived (n + 1)).obj I) :=
  Functor.isZero_rightDerived_obj_injective_succ _ n I

end Abelian

end CategoryTheory
