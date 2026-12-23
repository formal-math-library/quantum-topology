import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.SingleHomology

/-!
# The augmentation of a functorial left resolution

A functorial left resolution in an abelian category augments naturally to the object it resolves,
and the augmentation is a quasi-isomorphism; so is its extension to a cochain complex in degrees
`≤ 0`.

## Main results

* `CategoryTheory.Abelian.LeftResolution.augmentation`,
  `CategoryTheory.Abelian.LeftResolution.quasiIso_augmentation_app`
* `CategoryTheory.Abelian.LeftResolution.extendAugmentation`,
  `CategoryTheory.Abelian.LeftResolution.quasiIso_extendAugmentation_app`
-/

noncomputable section

open CategoryTheory Limits

universe v u

namespace CategoryTheory.Abelian.LeftResolution

variable {A : Type u} [Category.{v} A] [Abelian A] (Λ : LeftResolution (𝟭 A))

lemma chainComplexMap_add [Λ.F.Additive] {X Y : A} (f g : X ⟶ Y) :
    Λ.chainComplexMap (f + g) = Λ.chainComplexMap f + Λ.chainComplexMap g := by
  ext n
  induction n with
  | zero => simp [Preadditive.comp_add, Preadditive.add_comp]
  | succ n hn =>
    obtain _ | n := n
    · change (Λ.chainComplexMap (f + g)).f 1 =
        (Λ.chainComplexMap f).f 1 + (Λ.chainComplexMap g).f 1
      simp only [chainComplexMap_f_1, ← Preadditive.comp_add, ← Preadditive.add_comp,
        ← Functor.map_add]
      congr 3
      rw [← cancel_mono (kernel.ι _)]
      simp [Preadditive.add_comp, Preadditive.comp_add]
    · simp only [chainComplexMap_f_succ_succ, HomologicalComplex.add_f_apply,
        ← Preadditive.comp_add, ← Preadditive.add_comp, ← Functor.map_add]
      congr 3
      rw [← cancel_mono (kernel.ι _)]
      simp [Preadditive.add_comp, Preadditive.comp_add, hn]

instance [Λ.F.Additive] : Λ.chainComplexFunctor.Additive where
  map_add {_ _ f g} := Λ.chainComplexMap_add f g

lemma d_1_0_π (X : A) :
    (Λ.chainComplex X).d 1 0 ≫ (Λ.chainComplexXZeroIso X).hom ≫ Λ.π.app X = 0 := by
  rw [show (Λ.chainComplex X).d 1 0 = _ from Λ.map_chainComplex_d_1_0 X]
  change ((Λ.chainComplexXOneIso X).hom ≫ Λ.π.app (kernel (Λ.π.app X)) ≫ kernel.ι _ ≫
    (Λ.chainComplexXZeroIso X).inv) ≫ _ = 0
  slice_lhs 4 5 => erw [Iso.inv_hom_id]
  erw [Category.id_comp, kernel.condition, comp_zero, comp_zero]

/-- The augmentation of the resolution of an object. -/
def augmentationApp (X : A) : Λ.chainComplex X ⟶ (ChainComplex.single₀ A).obj X :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨(Λ.chainComplexXZeroIso X).hom ≫ Λ.π.app X, Λ.d_1_0_π X⟩

lemma augmentationApp_f_zero (X : A) :
    (Λ.augmentationApp X).f 0 = (Λ.chainComplexXZeroIso X).hom ≫ Λ.π.app X :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- The natural augmentation of the resolution functor. -/
def augmentation : Λ.chainComplexFunctor ⟶ ChainComplex.single₀ A where
  app := Λ.augmentationApp
  naturality X Y f := by
    refine HomologicalComplex.to_single_hom_ext ?_
    change (Λ.chainComplexMap f).f 0 ≫ (Λ.augmentationApp Y).f 0 =
      (Λ.augmentationApp X).f 0 ≫ ((ChainComplex.single₀ A).map f).f 0
    rw [ChainComplex.single₀_map_f_zero, augmentationApp_f_zero, augmentationApp_f_zero,
      chainComplexMap_f_0]
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    exact (congrArg ((Λ.chainComplexXZeroIso X).hom ≫ ·) (Λ.π.naturality f)).trans
      (Category.assoc _ _ _).symm

/-- The augmentation of a resolution is a quasi-isomorphism. -/
theorem quasiIso_augmentation_app (X : A) : QuasiIso (Λ.augmentation.app X) := by
  refine ⟨fun n => ?_⟩
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ (by simp; rfl) rfl rfl]
    refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
      (show (ShortComplex.mk (Λ.π.app (kernel (Λ.π.app X)) ≫ kernel.ι (Λ.π.app X)) (Λ.π.app X)
        (by simp)).Exact ∧ Epi (Λ.π.app X) from ⟨?_, inferInstance⟩)
    · refine ShortComplex.isoMk (Λ.chainComplexXOneIso X) (Λ.chainComplexXZeroIso X) (Iso.refl _)
        ?_ ?_
      · change _ = (Λ.chainComplex X).d 1 0 ≫ (Λ.chainComplexXZeroIso X).hom
        rw [show (Λ.chainComplex X).d 1 0 = _ from Λ.map_chainComplex_d_1_0 X]
        simp
        rfl
      · change _ = (Λ.augmentationApp X).f 0 ≫ 𝟙 _
        rw [augmentationApp_f_zero]
        exact (Category.comp_id _).symm
    · rw [ShortComplex.exact_iff_epi_kernel_lift]
      convert! (inferInstance : Epi (Λ.π.app (kernel (Λ.π.app X))))
      rw [← cancel_mono (kernel.ι _), kernel.lift_ι]
  | succ n =>
    rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _)]
    have h := Λ.exactAt_map_chainComplex_succ X n
    exact HomologicalComplex.ExactAt.of_iso h
      ((Functor.mapHomologicalComplexIdIso A _).app (Λ.chainComplex X))

lemma embeddingDownNat_f_zero : ComplexShape.embeddingDownNat.f 0 = 0 := rfl

/-- An object in degree `0`, seen as a cochain complex in degrees `≤ 0`. -/
def singleExtendIso : ChainComplex.single₀ A ⋙ ComplexShape.embeddingDownNat.extendFunctor A ≅
    HomologicalComplex.single A (ComplexShape.up ℤ) 0 :=
  NatIso.ofComponents
    (fun X => HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat X 0 0 embeddingDownNat_f_zero)
    fun {X Y} f => by
      refine HomologicalComplex.to_single_hom_ext ?_
      change (HomologicalComplex.extendMap ((ChainComplex.single₀ A).map f)
          ComplexShape.embeddingDownNat).f 0 ≫ _ = _ ≫
        ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).map f).f 0
      rw [HomologicalComplex.single_map_f_self, HomologicalComplex.extendMap_f _ _ embeddingDownNat_f_zero,
        HomologicalComplex.extendSingleIso_hom_f, HomologicalComplex.extendSingleIso_hom_f,
        ChainComplex.single₀_map_f_zero]
      simp [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]
      erw [Iso.inv_hom_id_assoc]
      change _ ≫ f ≫ 𝟙 Y ≫ 𝟙 Y = _ ≫ 𝟙 X ≫ f ≫ 𝟙 Y
      simp only [Category.id_comp, Category.comp_id]

/-- The augmentation of the resolution seen as a cochain complex in degrees `≤ 0`. -/
def extendAugmentation :
    Λ.chainComplexFunctor ⋙ ComplexShape.embeddingDownNat.extendFunctor A ⟶
      HomologicalComplex.single A (ComplexShape.up ℤ) 0 :=
  Functor.whiskerRight Λ.augmentation _ ≫ singleExtendIso.hom

/-- The extended augmentation is a quasi-isomorphism. -/
theorem quasiIso_extendAugmentation_app (X : A) : QuasiIso (Λ.extendAugmentation.app X) := by
  have := Λ.quasiIso_augmentation_app X
  have : QuasiIso ((Functor.whiskerRight Λ.augmentation
      (ComplexShape.embeddingDownNat.extendFunctor A)).app X) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _).2 this
  have := (HomologicalComplex.mem_quasiIso_iff (singleExtendIso.hom.app X)).1
    ((HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).of_isIso _)
  rw [extendAugmentation, NatTrans.comp_app]
  infer_instance

end CategoryTheory.Abelian.LeftResolution
