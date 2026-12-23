import Canon.AlgebraicGeometry.AbelianVariety.Basic
import Canon.AlgebraicGeometry.Stack.BunG.Coherent
import Canon.ClassicalLanglands.CoherentCohomology
import Canon.Lemmas.ClassicalLanglands.Coherent.FlatSections
import Canon.Lemmas.ClassicalLanglands.FlasqueModules
import Canon.Lemmas.ClassicalLanglands.SheafCohomology
import Canon.Lemmas.ClassicalLanglands.SkyscraperModules
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Int.Basic

/-!
# Tests for coherent cohomology over an affine base

Scalars act on sections through the structure map; on an affine scheme the sections of `M~` are
`M`; the cohomology modules agree with the classical right derived functors of global sections and
with Mathlib's cohomology `Sheaf.H` of the underlying sheaf of abelian groups, vanish in negative
degrees and on flasque sheaves, but not always in degree one, so that the derived sections are not
the underived ones; the structure sheaf is flat over `A` exactly when the morphism is flat.
-/

namespace AlgebraicGeometry.Scheme.Modules

universe w w' w'' u

open CategoryTheory Limits Opposite TopologicalSpace

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A)

/-- An element `a` of `A` acts on global sections through its image in `Γ(X, O_X)`. -/
theorem sectionsFunctor_smul (F : X.Modules) (a : A) (s : Γ(F, ⊤)) :
    (a • (show (sectionsFunctor f).obj F from s) : (sectionsFunctor f).obj F) =
      (show (sectionsFunctor f).obj F from ((ΓSpecIso A).inv ≫ f.appTop) a • s) :=
  rfl

/-- A morphism of sheaves acts on global sections by its component at the whole space. -/
theorem sectionsFunctor_map_apply {F G : X.Modules} (θ : F ⟶ G) (s : Γ(F, ⊤)) :
    (sectionsFunctor f).map θ s = θ.app ⊤ s :=
  rfl

/-- The global sections of `M~` over `Spec A` are the module `M`. -/
theorem nonempty_sectionsFunctor_tilde_iso (M : ModuleCat.{u} A) :
    Nonempty ((sectionsFunctor (𝟙 (Spec A))).obj (tilde M) ≅ M) :=
  ⟨moduleSpecΓFunctor.mapIso ((pushforwardId (Spec A)).app (tilde M)) ≪≫
    (tilde.toTildeΓNatIso.app M).symm⟩

section

variable [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- On a bounded below complex of flasque sheaves, `RΓ` is computed termwise. -/
theorem nonempty_derivedSections_iso_of_isFlasque (K : CochainComplex.Plus X.Modules)
    (hK : ∀ n, (K.obj.X n).IsFlasque) :
    Nonempty (((derivedSections f).obj (DerivedCategory.Plus.Q.obj K)).obj ≅
      DerivedCategory.Q.obj (((sectionsFunctor f).mapHomologicalComplex _).obj K.obj)) :=
  have := (isAcyclicClass_isFlasque f).isIso_rightDerivedFunctorPlusUnit_app K hK
  ⟨DerivedCategory.Plus.ι.mapIso (asIso ((sectionsFunctor f).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj K))).symm ≪≫
    (DerivedCategory.quotientCompQhIso (ModuleCat.{u} A)).app
      (((sectionsFunctor f).mapHomologicalComplex _).obj K.obj)⟩

/-- A single sheaf is isomorphic in the derived category to its injective resolution. -/
noncomputable def singleIsoResolution {F : X.Modules} (R : InjectiveResolution F) :
    DerivedCategory.Plus.Q.obj ⟨R.cochainComplex, 0, inferInstance⟩ ≅
      (DerivedCategory.Plus.singleFunctor X.Modules 0).obj F :=
  DerivedCategory.Plus.ι.preimageIso ((DerivedCategory.quotientCompQhIso _).app _ ≪≫
    (asIso (DerivedCategory.Q.map R.ι')).symm ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ X.Modules 0).app F).symm)

/-- `Hⁱ(X, F)` is computed by an injective resolution of `F`. -/
theorem nonempty_cohomology_iso_resolution {F : X.Modules} (R : InjectiveResolution F) (i : ℤ) :
    Nonempty (cohomologyModule f F i ≅
      (((sectionsFunctor f).mapHomologicalComplex _).obj R.cochainComplex).homology i) := by
  obtain ⟨e⟩ := nonempty_derivedSections_iso_of_isFlasque f ⟨R.cochainComplex, 0, inferInstance⟩
    (fun n ↦ isFlasque_of_injective _)
  exact ⟨(DerivedCategory.homologyFunctor _ i).mapIso
      ((DerivedCategory.Plus.ι.mapIso ((derivedSections f).mapIso (singleIsoResolution R).symm)) ≪≫
        e) ≪≫
    (DerivedCategory.homologyFunctorFactors _ i).app _⟩

/-- Extending a complex indexed by `ℕ` to `ℤ` commutes with applying an additive functor. -/
noncomputable def mapExtendIso {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] [HasZeroObject C] [HasZeroObject D] (G : C ⥤ D) [G.Additive]
    (K : CochainComplex C ℕ) :
    (G.mapHomologicalComplex _).obj (K.extend ComplexShape.embeddingUpNat) ≅
      ((G.mapHomologicalComplex _).obj K).extend ComplexShape.embeddingUpNat :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ match i with
      | Int.ofNat n => G.mapIso (K.extendXIso ComplexShape.embeddingUpNat (i := n) rfl) ≪≫
          (((G.mapHomologicalComplex _).obj K).extendXIso ComplexShape.embeddingUpNat
            (i := n) rfl).symm
      | Int.negSucc n => IsZero.iso
          (G.map_isZero (K.isZero_extend_X _ _ fun j ↦ by simp))
          (HomologicalComplex.isZero_extend_X _ _ _ fun j ↦ by simp))
    (fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      match i with
      | Int.ofNat n =>
        have hi : ComplexShape.embeddingUpNat.f n = Int.ofNat n := rfl
        have hj : ComplexShape.embeddingUpNat.f (n + 1) = Int.ofNat n + 1 := rfl
        change (G.map (K.extendXIso _ hi).hom ≫
            (((G.mapHomologicalComplex _).obj K).extendXIso _ hi).inv) ≫ _ =
          G.map _ ≫ (G.map (K.extendXIso _ hj).hom ≫
            (((G.mapHomologicalComplex _).obj K).extendXIso _ hj).inv)
        rw [HomologicalComplex.extend_d_eq _ _ hi hj, HomologicalComplex.extend_d_eq _ _ hi hj]
        simp only [Functor.map_comp, Category.assoc]
        erw [Category.assoc, Iso.inv_hom_id_assoc,
          ← G.map_comp_assoc (K.extendXIso _ hj).inv, Iso.inv_hom_id, G.map_id]
        erw [Category.id_comp]
        rfl
      | Int.negSucc n =>
        exact (G.map_isZero (K.isZero_extend_X _ _ fun j ↦ by simp)).eq_of_src _ _)

/-- `Hⁿ(X, F)` is the classical `n`th right derived functor of the global sections functor. -/
theorem nonempty_cohomology_iso_rightDerived (F : X.Modules) (n : ℕ) :
    Nonempty (cohomologyModule f F n ≅ ((sectionsFunctor f).rightDerived n).obj F) := by
  let R := injectiveResolution F
  obtain ⟨e⟩ := nonempty_cohomology_iso_resolution f R (n : ℤ)
  exact ⟨e ≪≫ (HomologicalComplex.homologyFunctor _ _ (n : ℤ)).mapIso
      (mapExtendIso (sectionsFunctor f) R.cocomplex) ≪≫
    ((((sectionsFunctor f).mapHomologicalComplex _).obj R.cocomplex).extendHomologyIso
      ComplexShape.embeddingUpNat (j := n) (by simp)) ≪≫
    (R.isoRightDerivedObj (sectionsFunctor f) n).symm⟩

/-- `Hⁿ(X, F)` is the classical `n`th derived functor of the sections over `X`, with scalars
restricted along the map from `A` to `Γ(X, O_X)`. -/
theorem nonempty_cohomologyModule_iso_restrictScalars
    (φ : A →+* X.ringCatSheaf.obj.obj (op ⊤)) (hφ : ∀ a, φ a = ((ΓSpecIso A).inv ≫ f.appTop) a)
    [(SheafOfModules.evaluation.{u} X.ringCatSheaf (op ⊤)).Additive]
    [EnoughInjectives (SheafOfModules.{u} X.ringCatSheaf)] (F : X.Modules) (n : ℕ) :
    Nonempty (cohomologyModule f F n ≅ (ModuleCat.restrictScalars.{u} φ).obj
      (((SheafOfModules.evaluation.{u} X.ringCatSheaf (op ⊤)).rightDerived n).obj F)) := by
  let G : X.Modules ⥤ ModuleCat.{u} (X.ringCatSheaf.obj.obj (op ⊤)) :=
    SheafOfModules.evaluation.{u} X.ringCatSheaf (op ⊤)
  let H := ModuleCat.restrictScalars.{u} φ
  have : G.Additive := ⟨fun {M N θ θ'} ↦ rfl⟩
  have : H.Additive := inferInstanceAs (ModuleCat.restrictScalars.{u} φ).Additive
  have : H.PreservesHomology := Functor.preservesHomology_of_map_exact H fun S hS ↦ by
    rw [ShortComplex.moduleCat_exact_iff] at hS ⊢
    exact hS
  let e : G ⋙ H ≅ sectionsFunctor f := NatIso.ofComponents
    (fun M ↦ (show (G ⋙ H).obj M ≃ₗ[A] (sectionsFunctor f).obj M from
      { toFun := fun s ↦ s
        invFun := fun s ↦ s
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun a s ↦ congrArg
          (fun r : Γ(X, ⊤) ↦ r • (show Γ(M, ⊤) from s)) (hφ a) }).toModuleIso)
    (fun θ ↦ rfl)
  obtain ⟨i⟩ := nonempty_cohomology_iso_rightDerived f F n
  let R := injectiveResolution F
  exact ⟨i ≪≫ R.isoRightDerivedObj (sectionsFunctor f) n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      ((NatIso.mapHomologicalComplex e.symm _).app R.cocomplex) ≪≫
    (((G.mapHomologicalComplex _).obj R.cocomplex).sc n).mapHomologyIso H ≪≫
    H.mapIso (R.isoRightDerivedObj G n).symm⟩

open ClassicalLanglands in
/-- As a group, `Hⁿ(X, F)` is Mathlib's cohomology `Sheaf.H` of the underlying sheaf of abelian
groups. -/
theorem nonempty_cohomologyModule_addEquiv
    [HasExt.{w''} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
    (F : X.Modules) (n : ℕ) :
    Nonempty (cohomologyModule f F n ≃+
      CategoryTheory.Sheaf.H ((SheafOfModules.toSheaf X.ringCatSheaf).obj F) n) := by
  let T : X.Modules ⥤ AbelianSheaf X := toAbSheaf
  have : T.Additive := toAbSheaf_additive
  have : T.PreservesHomology := (T.exact_tfae.out 0 2).1 fun _ hS => shortExact_map_toAbSheaf hS
  let I := injectiveResolution F
  let R := injectiveResolution (T.obj F)
  obtain ⟨e₁⟩ := nonempty_cohomology_iso_resolution f I n
  obtain ⟨e₄⟩ := R.nonempty_homology_addEquiv_ext ((abelianSections X).obj (op ⊤)) constantHomEquiv
    constantHomEquiv_map n
  let M : CochainComplex.Plus (AbelianSheaf X) :=
    ⟨(CochainComplex.singleFunctor _ 0).obj (T.obj F), 0, inferInstance⟩
  let I' := T.mapCochainComplexPlus.obj ⟨I.cochainComplex, 0, inferInstance⟩
  let R' : CochainComplex.Plus (AbelianSheaf X) := ⟨R.cochainComplex, 0, inferInstance⟩
  let e₀ := (HomologicalComplex.singleMapHomologicalComplex T (ComplexShape.up ℤ) 0).app F
  let f' : M ⟶ I' := ObjectProperty.homMk (e₀.inv ≫ (T.mapHomologicalComplex _).map I.ι')
  let g' : M ⟶ R' := ObjectProperty.homMk R.ι'
  have : QuasiIso f'.hom := by
    have h : QuasiIso ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι') := inferInstance
    exact (quasiIso_iff_comp_left e₀.inv _).2 h
  have : QuasiIso g'.hom := inferInstanceAs (QuasiIso R.ι')
  obtain ⟨e₃⟩ := (isAcyclicClass_abelianSections (X := X) (op ⊤)).nonempty_homology_iso f' g'
    (fun i => (isFlasque_of_injective (I.cochainComplex.X i)).isFlasque_toAbSheaf)
    (fun i => ClassicalLanglands.isFlasque_of_injective (R.cochainComplex.X i)) n
  let G := forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}
  let K := ((sectionsFunctor f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex
  let e₂ : G.obj (K.homology n) ≅ ((((abelianSections X).obj (op ⊤)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I'.obj).homology n :=
    ((K.sc n).mapHomologyIso G).symm
  exact ⟨(G.mapIso e₁ ≪≫ e₂ ≪≫ e₃).addCommGroupIsoToAddEquiv.trans e₄⟩

/-- Cohomology vanishes in negative degrees. -/
theorem isZero_cohomology_of_neg (F : X.Modules) (i : ℤ) (hi : i < 0) :
    IsZero (cohomologyModule f F i) := by
  obtain ⟨e⟩ := nonempty_cohomology_iso_resolution f (injectiveResolution F) i
  exact IsZero.of_iso (ShortComplex.isZero_homology_of_isZero_X₂ _ ((sectionsFunctor f).map_isZero
    ((injectiveResolution F).cochainComplex.isZero_of_isStrictlyGE 0 i hi))) e

/-- `H⁰(X, F)` is the module of global sections. -/
theorem nonempty_cohomology_zero_iso (F : X.Modules) :
    Nonempty (cohomologyModule f F 0 ≅ (sectionsFunctor f).obj F) := by
  obtain ⟨e⟩ := nonempty_cohomology_iso_rightDerived f F 0
  exact ⟨e ≪≫ (sectionsFunctor f).rightDerivedZeroIsoSelf.app F⟩

/-- The derived sections of a flasque sheaf placed in degree `n` are its global sections in
degree `n`. -/
theorem nonempty_derivedSections_single_iso (F : X.Modules) (hF : F.IsFlasque) (n : ℤ) :
    Nonempty (((derivedSections f).obj
        ((DerivedCategory.Plus.singleFunctor X.Modules n).obj F)).obj ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) n).obj ((sectionsFunctor f).obj F)) := by
  let K : CochainComplex.Plus X.Modules :=
    ⟨(CochainComplex.singleFunctor X.Modules n).obj F, n, inferInstance⟩
  obtain ⟨e⟩ := nonempty_derivedSections_iso_of_isFlasque f K fun m ↦ by
    by_cases hm : m = n
    · subst hm
      exact (isAcyclicClass_isFlasque f).of_iso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) m F).symm hF
    · exact (isAcyclicClass_isFlasque f).of_isZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n F m hm)
  let e' : DerivedCategory.Plus.Q.obj K ≅ (DerivedCategory.Plus.singleFunctor X.Modules n).obj F :=
    DerivedCategory.Plus.ι.preimageIso ((DerivedCategory.quotientCompQhIso _).app _ ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ X.Modules n).app F).symm)
  exact ⟨DerivedCategory.Plus.ι.mapIso ((derivedSections f).mapIso e'.symm) ≪≫ e ≪≫
    DerivedCategory.Q.mapIso
      ((HomologicalComplex.singleMapHomologicalComplex _ (ComplexShape.up ℤ) n).app F) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} A) n).app _).symm⟩

/-- For a flasque sheaf, `RΓ(X, F)` is the module of global sections in degree zero. -/
theorem nonempty_derivedSectionsObj_iso_of_isFlasque (F : X.Modules) (hF : F.IsFlasque) :
    Nonempty (derivedSectionsObj f F ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj ((sectionsFunctor f).obj F)) :=
  nonempty_derivedSections_single_iso f F hF 0

/-- Flasque sheaves have no higher cohomology. -/
theorem isZero_cohomology_of_isFlasque (F : X.Modules) (hF : F.IsFlasque) (i : ℤ) (hi : i ≠ 0) :
    IsZero (cohomologyModule f F i) := by
  obtain ⟨e⟩ := nonempty_derivedSectionsObj_iso_of_isFlasque f F hF
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ i).mapIso
    (e ≪≫ (DerivedCategory.singleFunctorIsoCompQ _ 0).app _) ≪≫
    (DerivedCategory.homologyFunctorFactors _ i).app _)
  exact ShortComplex.isZero_homology_of_isZero_X₂
    (((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj ((sectionsFunctor f).obj F)).sc i)
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ i hi)

/-- Injective sheaves have no higher cohomology. -/
theorem isZero_cohomology_of_injective (I : X.Modules) [Injective I] (i : ℤ) (hi : i ≠ 0) :
    IsZero (cohomologyModule f I i) :=
  isZero_cohomology_of_isFlasque f I (isFlasque_of_injective I) i hi

/-- On `Spec A` itself, `H⁰` of the sheaf `A~` is `A`; so it is nonzero if `A` is. -/
theorem not_isZero_cohomology_zero [Nontrivial A]
    [HasDerivedCategory.{w} (Spec A).Modules] :
    ¬ IsZero (cohomologyModule (𝟙 (Spec A)) (tilde (ModuleCat.of A A)) 0) := by
  obtain ⟨e⟩ := nonempty_cohomology_zero_iso (𝟙 (Spec A)) (tilde (ModuleCat.of A A))
  obtain ⟨e'⟩ := nonempty_sectionsFunctor_tilde_iso (ModuleCat.of A A)
  intro h
  have := ModuleCat.subsingleton_of_isZero (h.of_iso (e ≪≫ e').symm)
  exact not_subsingleton A this

/-- If `H¹` vanishes on the kernel of an epimorphism of sheaves, it is surjective on global
sections. -/
theorem surjective_app_top_of_isZero_cohomology_one {M N : X.Modules} (p : M ⟶ N) [Epi p]
    (h : IsZero (cohomologyModule f (kernel p) 1)) : Function.Surjective (p.app ⊤) := by
  obtain ⟨e⟩ := nonempty_cohomology_iso_rightDerived f (kernel p) 1
  exact surjective_map_of_isZero_rightDerived_one (sectionsFunctor f) p (h.of_iso e.symm)

end

/-- The stalks of `M~` are flat over `A` when `M` is flat. -/
theorem isFlatOver_tilde (M : ModuleCat.{u} A) [Module.Flat A M] :
    IsFlatOverSpec (𝟙 (Spec A)) (tilde M) := by
  intro (x : PrimeSpectrum.Top A)
  have : x.asIdeal.IsPrime := x.isPrime
  have hmod : stalkModuleOver (𝟙 (Spec A)) (tilde M) x =
      (inferInstance : Module A ((tilde M).presheaf.stalk x)) := by
    refine Module.ext' _ _ fun a m ↦ ?_
    rfl
  rw [hmod]
  have h : IsLocalizedModule x.asIdeal.primeCompl (tilde.toStalk M x).hom := inferInstance
  have : Module.Flat A (LocalizedModule x.asIdeal.primeCompl M) :=
    Module.Flat.of_linearEquiv ((IsLocalizedModule.isBaseChange x.asIdeal.primeCompl
      (Localization x.asIdeal.primeCompl)
      (LocalizedModule.mkLinearMap x.asIdeal.primeCompl M)).equiv.restrictScalars A).symm
  exact Module.Flat.of_linearEquiv
    (IsLocalizedModule.iso x.asIdeal.primeCompl (tilde.toStalk M x).hom).symm

/-- The stalk of the structure sheaf, as a sheaf of modules, is the local ring. -/
theorem exists_stalk_unit_equiv (x : X) :
    letI := stalkModuleOver f (SheafOfModules.unit X.ringCatSheaf) x
    letI := (toStalkHom f x).hom.toAlgebra
    Nonempty ((Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf : X.Modules)).stalk x
      ≃ₗ[A] X.presheaf.stalk x) := by
  let F : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let c : Cocone ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ F.presheaf) :=
    { pt := AddCommGrpCat.of (X.presheaf.stalk x)
      ι :=
        { app := fun U ↦ AddCommGrpCat.ofHom
            (AddMonoidHom.mk' (fun (a : Γ(X, U.unop.1)) ↦ X.presheaf.germ _ x U.unop.2 a)
              fun a b ↦ map_add _ _ _)
          naturality := fun U V i ↦ by
            ext (a : Γ(X, U.unop.1))
            exact TopCat.Presheaf.germ_res_apply' X.presheaf _ x V.unop.2 a } }
  let φ : F.presheaf.stalk x ⟶ AddCommGrpCat.of (X.presheaf.stalk x) := colimit.desc _ c
  have hφ (U : X.Opens) (hx : x ∈ U) (a : Γ(X, U)) :
      φ (TopCat.Presheaf.germ F.presheaf U x hx a) = X.presheaf.germ U x hx a := by
    exact ConcreteCategory.congr_hom (colimit.ι_desc c (op ⟨U, hx⟩)) a
  have hbij : Function.Bijective φ := by
    constructor
    · intro s t hst
      obtain ⟨U, hU, (a : Γ(X, U)), rfl⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf s
      obtain ⟨V, hV, (b : Γ(X, V)), rfl⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf t
      rw [hφ, hφ] at hst
      obtain ⟨W, hW, i, j, h⟩ := X.presheaf.germ_eq x hU hV a b hst
      exact TopCat.Presheaf.germ_ext F.presheaf W hW i j h
    · intro s
      obtain ⟨U, hU, a, rfl⟩ := X.presheaf.exists_germ_eq s
      exact ⟨_, hφ U hU a⟩
  let := stalkModuleOver f F x
  let := (toStalkHom f x).hom.toAlgebra
  let : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    presheafStalkModule (R := X.presheaf) F.val x
  refine ⟨LinearEquiv.ofBijective
    { toFun := φ
      map_add' := map_add φ.hom
      map_smul' := fun a s ↦ ?_ } hbij⟩
  obtain ⟨U, hU, (b : Γ(X, U)), rfl⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf s
  let r : Γ(X, ⊤) := f.appTop ((ΓSpecIso A).inv a)
  have hr : toStalkHom f x a = X.presheaf.germ U x hU (X.presheaf.map (homOfLE le_top).op r) :=
    (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE le_top) x hU r).symm
  change φ (toStalkHom f x a • TopCat.Presheaf.germ F.presheaf U x hU b) =
    toStalkHom f x a * φ (TopCat.Presheaf.germ F.presheaf U x hU b)
  rw [hr, hφ]
  erw [← PresheafOfModules.germ_smul (R := X.presheaf) F.val x U hU]
  exact (hφ U hU ((show Γ(X, U) from X.presheaf.map (homOfLE le_top).op r) * b)).trans
    (map_mul (X.presheaf.germ U x hU).hom _ b)

/-- The structure sheaf is flat over `A` exactly when the morphism to `Spec A` is flat. -/
theorem isFlatOver_unit_iff :
    IsFlatOverSpec f (SheafOfModules.unit X.ringCatSheaf) ↔ Flat f := by
  rw [Flat.iff_flat_stalkMap]
  refine forall_congr' fun x ↦ ?_
  obtain ⟨e⟩ := exists_stalk_unit_equiv f x
  let := stalkModuleOver f (SheafOfModules.unit X.ringCatSheaf) x
  let algA : Algebra A (X.presheaf.stalk x) := (toStalkHom f x).hom.toAlgebra
  let y : PrimeSpectrum A := f x
  let S := (Spec A).presheaf.stalk (f x)
  let algS : Algebra A S := ((ΓSpecIso A).inv ≫ (Spec A).presheaf.Γgerm (f x)).hom.toAlgebra
  have hloc : IsLocalization.AtPrime S y.asIdeal := StructureSheaf.IsLocalization.to_stalk A y
  let algX : Algebra S (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have : IsScalarTower A S (X.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change X.presheaf.Γgerm x (f.appTop ((ΓSpecIso A).inv a)) =
      f.stalkMap x ((Spec A).presheaf.germ ⊤ (f x) trivial ((ΓSpecIso A).inv a))
    erw [Scheme.Hom.germ_stalkMap_apply]
    rfl
  have h2 : Module.Flat A (X.presheaf.stalk x) ↔ (f.stalkMap x).hom.Flat :=
    (Module.flat_iff_of_isLocalization S y.asIdeal.primeCompl (X.presheaf.stalk x)).symm
  rw [← h2]
  exact Module.Flat.equiv_iff e

/-- A sheaf is flat over `A` exactly when each stalk `F_x` is flat over the local ring of `Spec A`
at the image of `x`. -/
theorem isFlatOverSpec_iff_flat_stalk_base (F : X.Modules) :
    IsFlatOverSpec f F ↔ ∀ x : X,
      letI : Module ↑(X.presheaf.stalk x) ↑(F.presheaf.stalk x) :=
        presheafStalkModule (R := X.presheaf) F.val x
      letI : Module ((Spec A).presheaf.stalk (f x)) (F.presheaf.stalk x) :=
        Module.compHom _ (f.stalkMap x).hom
      Module.Flat ((Spec A).presheaf.stalk (f x)) (F.presheaf.stalk x) := by
  refine forall_congr' fun x ↦ ?_
  let : Module ↑(X.presheaf.stalk x) ↑(F.presheaf.stalk x) :=
    presheafStalkModule (R := X.presheaf) F.val x
  let := stalkModuleOver f F x
  let y : PrimeSpectrum A := f x
  let S := (Spec A).presheaf.stalk (f x)
  let algS : Algebra A S := ((ΓSpecIso A).inv ≫ (Spec A).presheaf.Γgerm (f x)).hom.toAlgebra
  have hloc : IsLocalization.AtPrime S y.asIdeal := StructureSheaf.IsLocalization.to_stalk A y
  let modS : Module S (F.presheaf.stalk x) := Module.compHom _ (f.stalkMap x).hom
  have : IsScalarTower A S (F.presheaf.stalk x) := IsScalarTower.of_algebraMap_smul fun a m ↦ by
    change f.stalkMap x ((Spec A).presheaf.germ ⊤ (f x) trivial ((ΓSpecIso A).inv a)) • m =
      X.presheaf.Γgerm x (f.appTop ((ΓSpecIso A).inv a)) • m
    erw [Scheme.Hom.germ_stalkMap_apply]
    rfl
  exact (Module.flat_iff_of_isLocalization S y.asIdeal.primeCompl (F.presheaf.stalk x)).symm

/-- The structure sheaf of `Spec ℤ` is flat over `ℤ`. -/
theorem isFlatOver_unit_specInt :
    IsFlatOverSpec (𝟙 (Spec (.of ℤ))) (SheafOfModules.unit (Spec (.of ℤ)).ringCatSheaf) :=
  (isFlatOver_unit_iff _).2 inferInstance

/-- The closed subscheme `Spec (ℤ/2)` of `Spec ℤ` is not flat over `ℤ`. -/
theorem not_isFlatOver_zmod_two :
    ¬ IsFlatOverSpec (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2))))
      (SheafOfModules.unit (Spec (.of (ZMod 2))).ringCatSheaf) := by
  rw [isFlatOver_unit_iff, Flat.SpecMap_iff]
  intro h
  have : Module.Flat ℤ (ZMod 2) := by
    rw [← RingHom.flat_algebraMap_iff, algebraMap_int_eq]
    exact h
  have h2 : IsSMulRegular (ZMod 2) (algebraMap ℤ (ZMod 2) 2) :=
    IsSMulRegular.of_flat (IsSMulRegular.of_ne_zero (two_ne_zero : (2 : ℤ) ≠ 0))
  have h3 : (1 : ZMod 2) = 0 := h2 (show algebraMap ℤ (ZMod 2) 2 • (1 : ZMod 2) =
    algebraMap ℤ (ZMod 2) 2 • 0 by rw [algebraMap_int_eq]; decide)
  exact absurd h3 (by decide)

/-- Over a field, the cohomology modules are the cohomology spaces of a scheme over that field. -/
theorem nonempty_cohomologyModule_iso_cohomology {κ : Type u} [Field κ]
    (X : Over (Spec (CommRingCat.of κ)))
    [HasDerivedCategory.{w} X.left.Modules]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of κ))]
    [EnoughInjectives (SheafOfModules.{u} X.left.ringCatSheaf)] (L : X.left.Modules) (n : ℕ) :
    Nonempty (cohomologyModule X.hom L n ≅ Scheme.Modules.cohomology X n L) :=
  nonempty_cohomologyModule_iso_restrictScalars X.hom (Scheme.structureRingHom X) (fun _ ↦ rfl) L n

/-- Flatness of the sections on affine pairs of opens gives flatness of the stalks, for a
quasi-coherent sheaf. -/
theorem isFlatOverSpec_of_isFlatOver (M : X.Modules) [M.IsQuasicoherent] (h : M.IsFlatOver f) :
    IsFlatOverSpec f M := by
  refine isFlatOver_of_flat_sections (f := f) (M := M) fun x ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
    (X.isBasis_affineOpens).exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  refine ⟨U, hU, hx, ?_⟩
  have h' := h ⊤ U le_top (isAffineOpen_top _) hU
  let : Module Γ(Spec A, ⊤) Γ(M, U) := Module.compHom _ (f.appLE ⊤ U le_top).hom
  let := sectionsModuleOver f M U
  let : Algebra A Γ(Spec A, ⊤) := (ΓSpecIso A).inv.hom.toAlgebra
  have : IsScalarTower A Γ(Spec A, ⊤) Γ(M, U) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Flat A Γ(Spec A, ⊤) := Module.Flat.of_linearEquiv
    (AlgEquiv.ofBijective (Algebra.ofId A Γ(Spec A, ⊤))
      (ConcreteCategory.bijective_of_isIso (ΓSpecIso A).inv)).symm.toLinearEquiv
  exact Module.Flat.trans A Γ(Spec A, ⊤) Γ(M, U)

/-- The point `(2)` of `Spec ℤ`. -/
def pointTwo : Spec (.of ℤ) :=
  show PrimeSpectrum ℤ from
    ⟨Ideal.span {2}, (Ideal.span_singleton_prime (by norm_num)).2 (Nat.prime_iff_prime_int.1 Nat.prime_two)⟩

theorem isClosed_pointTwo : IsClosed ({pointTwo} : Set (Spec (.of ℤ))) := by
  refine (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 ?_
  exact PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.1 Nat.prime_two).irreducible

theorem not_surjective_germ :
    ¬ Function.Surjective ((Spec (.of ℤ)).presheaf.Γgerm pointTwo) := by
  intro hs
  let e := ΓSpecIso (CommRingCat.of ℤ)
  let x : PrimeSpectrum ℤ := pointTwo
  let L := (Spec (.of ℤ)).presheaf.stalk pointTwo
  let : Algebra ℤ L := (e.inv ≫ (Spec (.of ℤ)).presheaf.Γgerm pointTwo).hom.toAlgebra
  have hloc : IsLocalization.AtPrime L x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk ℤ x
  have h3 : (3 : ℤ) ∈ x.asIdeal.primeCompl := by
    show (3 : ℤ) ∉ Ideal.span {2}
    rw [Ideal.mem_span_singleton]
    decide
  obtain ⟨u, hu⟩ := IsLocalization.map_units L (⟨3, h3⟩ : x.asIdeal.primeCompl)
  obtain ⟨s, hs⟩ := hs (↑u⁻¹ : L)
  have hb : algebraMap ℤ L (e.hom s) = (↑u⁻¹ : L) := by
    change (Spec (.of ℤ)).presheaf.Γgerm pointTwo (e.inv (e.hom s)) = _
    rw [← ConcreteCategory.comp_apply e.hom e.inv, e.hom_inv_id]
    exact hs
  have h := IsLocalization.injective L x.asIdeal.primeCompl_le_nonZeroDivisors
    (show algebraMap ℤ L (3 * e.hom s) = algebraMap ℤ L 1 by
      rw [map_mul, map_one, hb, ← hu]
      exact u.mul_inv)
  change (3 : ℤ) * (e.hom s : ℤ) = 1 at h
  omega

/-- The global sections of `ℤ~` on `Spec ℤ` are not zero. -/
theorem not_isZero_sectionsFunctor_tilde_int :
    ¬ IsZero ((sectionsFunctor (A := CommRingCat.of ℤ) (𝟙 (Spec (.of ℤ)))).obj
      (tilde (ModuleCat.of (CommRingCat.of ℤ) ℤ))) := by
  intro h
  obtain ⟨e⟩ := nonempty_sectionsFunctor_tilde_iso (ModuleCat.of (CommRingCat.of ℤ) ℤ)
  exact not_subsingleton ℤ (ModuleCat.subsingleton_of_isZero (h.of_iso e.symm))

/-- An injective sheaf on `Spec ℤ` that contains `ℤ~` has no cohomology in degree `-1`. -/
theorem isZero_cohomologyModule_under_neg_one :
    letI := HasDerivedCategory.standard (Spec (CommRingCat.of ℤ)).Modules
    letI := HasDerivedCategory.standard (ModuleCat.{0} (CommRingCat.of ℤ))
    IsZero (cohomologyModule (A := CommRingCat.of ℤ) (𝟙 (Spec (.of ℤ)))
      (Injective.under (tilde (ModuleCat.of (CommRingCat.of ℤ) ℤ))) (-1)) := by
  let := HasDerivedCategory.standard (Spec (CommRingCat.of ℤ)).Modules
  let := HasDerivedCategory.standard (ModuleCat.{0} (CommRingCat.of ℤ))
  exact isZero_cohomology_of_injective _ _ _ (by decide)

/-- The functor `F ↦ Hⁱ(X, F)` has the cohomology modules as values. -/
theorem cohomologyFunctor_obj_eq {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A)
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)] (F : X.Modules)
    (i : ℤ) : (cohomologyFunctor f i).obj F = cohomologyModule f F i :=
  rfl

/-- The functor `H⁻¹` kills the injective sheaf containing `ℤ~`. -/
theorem isZero_cohomologyFunctor_under_neg_one :
    letI := HasDerivedCategory.standard (Spec (CommRingCat.of ℤ)).Modules
    letI := HasDerivedCategory.standard (ModuleCat.{0} (CommRingCat.of ℤ))
    IsZero ((cohomologyFunctor (A := CommRingCat.of ℤ) (𝟙 (Spec (.of ℤ))) (-1)).obj
      (Injective.under (tilde (ModuleCat.of (CommRingCat.of ℤ) ℤ)))) :=
  isZero_cohomologyModule_under_neg_one

/-- An injective sheaf on `Spec ℤ` that contains `ℤ~` has no cohomology in degree `1`. -/
theorem isZero_cohomologyModule_under_one :
    letI := HasDerivedCategory.standard (Spec (CommRingCat.of ℤ)).Modules
    letI := HasDerivedCategory.standard (ModuleCat.{0} (CommRingCat.of ℤ))
    IsZero (cohomologyModule (A := CommRingCat.of ℤ) (𝟙 (Spec (.of ℤ)))
      (Injective.under (tilde (ModuleCat.of (CommRingCat.of ℤ) ℤ))) 1) := by
  let := HasDerivedCategory.standard (Spec (CommRingCat.of ℤ)).Modules
  let := HasDerivedCategory.standard (ModuleCat.{0} (CommRingCat.of ℤ))
  exact isZero_cohomology_of_injective _ _ _ (by decide)

/-- The injective sheaf containing `ℤ~` has global sections that are not zero. -/
theorem not_isZero_sectionsFunctor_under :
    ¬ IsZero ((sectionsFunctor (A := CommRingCat.of ℤ) (𝟙 (Spec (.of ℤ)))).obj
      (Injective.under (tilde (ModuleCat.of (CommRingCat.of ℤ) ℤ)))) := by
  have : (moduleSpecΓFunctor (R := CommRingCat.of ℤ)).IsRightAdjoint :=
    (tilde.adjunction (R := CommRingCat.of ℤ)).isRightAdjoint
  have : PreservesFiniteLimits (sectionsFunctor (A := CommRingCat.of ℤ) (𝟙 (Spec (.of ℤ)))) := by
    unfold sectionsFunctor
    infer_instance
  exact fun h ↦ not_isZero_sectionsFunctor_tilde_int (IsZero.of_mono ((sectionsFunctor _).map
    (Injective.ι (tilde (ModuleCat.of (CommRingCat.of ℤ) ℤ)))) h)

/-- The injective sheaf containing `ℤ~`, placed in degree one, has derived sections in degree
one. -/
theorem not_isZero_homology_derivedSections_single_one :
    letI := HasDerivedCategory.standard (Spec (CommRingCat.of ℤ)).Modules
    letI := HasDerivedCategory.standard (ModuleCat.{0} (CommRingCat.of ℤ))
    ¬ IsZero ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} (CommRingCat.of ℤ)) 1).obj
      ((derivedSections (A := CommRingCat.of ℤ) (𝟙 (Spec (.of ℤ)))).obj
        ((DerivedCategory.Plus.singleFunctor (Spec (CommRingCat.of ℤ)).Modules 1).obj
          (Injective.under (tilde (ModuleCat.of (CommRingCat.of ℤ) ℤ)))))) := by
  let := HasDerivedCategory.standard (Spec (CommRingCat.of ℤ)).Modules
  let := HasDerivedCategory.standard (ModuleCat.{0} (CommRingCat.of ℤ))
  intro h
  obtain ⟨e⟩ := nonempty_derivedSections_single_iso (A := CommRingCat.of ℤ) (𝟙 (Spec (.of ℤ))) _
    (isFlasque_of_injective (Injective.under (tilde (ModuleCat.of (CommRingCat.of ℤ) ℤ)))) 1
  exact not_isZero_sectionsFunctor_under (h.of_iso
    (((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 1).app _).symm ≪≫
      (DerivedCategory.homologyFunctor _ 1).mapIso e.symm))

section

variable [HasDerivedCategory.{w} (Spec (.of ℤ)).Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{0} (CommRingCat.of ℤ))]

/-- First cohomology need not vanish, even over an affine scheme: on `Spec ℤ` it does not vanish
on the kernel of the evaluation of functions at the point `(2)`. -/
theorem not_isZero_cohomology_one :
    ¬ IsZero (cohomologyModule (𝟙 (Spec (.of ℤ))) (kernel (toSkyscraper pointTwo)) 1) := by
  intro h
  refine not_surjective_germ fun s ↦ ?_
  obtain ⟨a, ha⟩ := @surjective_app_top_of_isZero_cohomology_one _ _ _ _ _ _ _
    (toSkyscraper pointTwo) (epi_toSkyscraper _ isClosed_pointTwo) h (fun _ ↦ s)
  exact ⟨a, congr_fun ha ⟨trivial⟩⟩

/-- The functor `H¹` is not zero: it does not kill the kernel of the evaluation at `(2)`. So it is
not given by the underived sections. -/
theorem not_isZero_cohomologyFunctor_one :
    ¬ IsZero ((cohomologyFunctor (𝟙 (Spec (.of ℤ))) 1).obj (kernel (toSkyscraper pointTwo))) :=
  not_isZero_cohomology_one

end

/-- The derived sections are not the underived ones: on `Spec ℤ` there is a sheaf in degree zero
whose derived sections have cohomology in degree one. -/
theorem exists_not_isZero_homology_derivedSections :
    letI := HasDerivedCategory.standard (Spec (CommRingCat.of ℤ)).Modules
    letI := HasDerivedCategory.standard (ModuleCat.{0} (CommRingCat.of ℤ))
    ∃ F : (Spec (CommRingCat.of ℤ)).Modules,
      ¬ IsZero ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} (CommRingCat.of ℤ)) 1).obj
        ((derivedSections (A := CommRingCat.of ℤ) (𝟙 (Spec (.of ℤ)))).obj
          ((DerivedCategory.Plus.singleFunctor (Spec (CommRingCat.of ℤ)).Modules 0).obj F))) := by
  let := HasDerivedCategory.standard (Spec (CommRingCat.of ℤ)).Modules
  let := HasDerivedCategory.standard (ModuleCat.{0} (CommRingCat.of ℤ))
  exact ⟨_, not_isZero_cohomology_one⟩

/-- The derived sections of a sheaf on `Spec ℤ` need not be concentrated in degree zero. -/
theorem exists_not_isLE_derivedSectionsObj :
    letI := HasDerivedCategory.standard (Spec (CommRingCat.of ℤ)).Modules
    letI := HasDerivedCategory.standard (ModuleCat.{0} (CommRingCat.of ℤ))
    ∃ F : (Spec (CommRingCat.of ℤ)).Modules,
      ¬ (derivedSectionsObj (A := CommRingCat.of ℤ) (𝟙 (Spec (.of ℤ))) F).IsLE 0 := by
  let := HasDerivedCategory.standard (Spec (CommRingCat.of ℤ)).Modules
  let := HasDerivedCategory.standard (ModuleCat.{0} (CommRingCat.of ℤ))
  exact ⟨_, fun h ↦ not_isZero_cohomology_one
    (DerivedCategory.isZero_of_isLE (hX := h) _ 0 1 one_pos)⟩

end AlgebraicGeometry.Scheme.Modules
