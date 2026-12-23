import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.ClassicalLanglands.SixOperations.CechAcyclic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# Derived direct image by Čech complexes

For a module over a sheaf of rings on a scheme `X` that is quasi-coherent over `O_X`, the Čech
complex of a finite affine cover is quasi-isomorphic to the module, and the unit of the derived
direct image along a morphism between separated schemes is invertible on it: the derived direct
image is the direct image of the Čech complex.

## Main results

* `ClassicalLanglands.quasiIso_cechResolution`: the Čech resolution.
* `ClassicalLanglands.isIso_unit_pushforward_cech`: it computes derived direct image.
-/

universe w w' u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

noncomputable section

namespace ClassicalLanglands

section Resolution

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {κ : Type} [LinearOrder κ] [Fintype κ] (U : κ → Opens X) (M : SheafOfModules.{u} R)

/-- The Čech complex indexed by the integers, as a bounded below complex. -/
def cechPlus : CochainComplex.Plus (SheafOfModules.{u} R) :=
  ⟨(cech U M).extend ComplexShape.embeddingUpNat, 0, inferInstance⟩

/-- The Čech resolution, as a map of complexes indexed by the integers. -/
def cechResolution :
    (CochainComplex.singleFunctor (SheafOfModules.{u} R) 0).obj M ⟶ (cechPlus U M).obj :=
  (HomologicalComplex.extendSingleIso _ _ _ _ (by simp)).inv ≫
    (ComplexShape.embeddingUpNat.extendFunctor (SheafOfModules.{u} R)).map
      (((cech U M).fromSingle₀Equiv M).symm ⟨cechAug U M, cechAug_comp_d U M⟩)

variable {U}

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- For a cover the Čech resolution is a quasi-isomorphism. -/
theorem quasiIso_cechResolution (hU : ⨆ i, U i = ⊤) : QuasiIso (cechResolution U M) := by
  have : QuasiIso (((cech U M).fromSingle₀Equiv M).symm ⟨cechAug U M, cechAug_comp_d U M⟩) := by
    refine ⟨fun n ↦ ?_⟩
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
          ⟨cech_exact_augmentation M hU, mono_cechAug M hU⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by
            simp only [Iso.refl_hom]
            erw [Category.comp_id, Category.id_comp]
            exact (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _).symm)
          (by simp only [Iso.refl_hom]; erw [Category.comp_id, Category.id_comp]; rfl)
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
        exact cech_exact_succ M hU n
      · apply CochainComplex.exactAt_succ_single_obj
  have : QuasiIso ((ComplexShape.embeddingUpNat.extendFunctor (SheafOfModules.{u} R)).map
      (((cech U M).fromSingle₀Equiv M).symm ⟨cechAug U M, cechAug_comp_d U M⟩)) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _).2 this
  dsimp only [cechResolution]
  infer_instance

end Resolution

/-- Direct image of sheaves of modules is additive. -/
local instance pushforward_additive {X Y : TopCat.{u}} {f : X ⟶ Y}
    {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    (φ : R ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R') :
    (SheafOfModules.pushforward.{u} φ).Additive where
  map_add := rfl

variable {X Y : Scheme.{u}} {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (ι : X.ringCatSheaf ⟶ R') {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  [HasDerivedCategory.{w} (SheafOfModules.{u} R')] [HasDerivedCategory.{w'} (SheafOfModules.{u} R)]
  [EnoughInjectives (SheafOfModules.{u} R')]

/-- The unit of the derived direct image is invertible on the Čech complex of a module that is
quasi-coherent over `O_X`. -/
theorem isIso_unit_pushforward_cech [X.IsSeparated] [Y.IsSeparated] (g : X ⟶ Y)
    (φ : R ⟶ ((Opens.map g.base).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R')
    [PreservesFiniteLimits (SheafOfModules.pushforward.{u} φ)]
    {κ : Type} [LinearOrder κ] [Fintype κ] {U : κ → X.Opens} (haff : ∀ i, IsAffineOpen (U i))
    {M : SheafOfModules.{u} R'} (hM : ((toModules ι).obj M).IsQuasicoherent) :
    IsIso ((SheafOfModules.pushforward.{u} φ).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj (cechPlus U M))) := by
  refine (isAcyclicClass_pushforward_preimages ι g φ).isIso_rightDerivedFunctorPlusUnit_app _
    fun n ↦ ?_
  by_cases hn : ∃ k : ℕ, (k : ℤ) = n
  · obtain ⟨k, hk⟩ := hn
    exact (isAcyclicClass_pushforward_preimages ι g φ).of_iso
      ((cech U M).extendXIso ComplexShape.embeddingUpNat hk).symm
      (hasAcyclicPreimages_cech ι g haff hM k)
  · exact (isAcyclicClass_pushforward_preimages ι g φ).of_isZero
      ((cech U M).isZero_extend_X ComplexShape.embeddingUpNat n (fun k hk ↦ hn ⟨k, hk⟩))

end ClassicalLanglands
