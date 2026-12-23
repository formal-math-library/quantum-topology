import Canon.Lemmas.Homology.ProjectiveSplice
import Mathlib.Algebra.Homology.Double
import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Derived functors by resolutions with two terms

If `0 → X₁ → X₂ → X₃ → 0` is exact with projective `X₁` and `X₂`, the first left derived functor of
`F` takes `X₃` to the kernel of `F X₁ → F X₂` (`leftDerivedOneIso`), and the later ones take it to
zero (`isZero_leftDerived_add_two`). If instead `X₂` and `X₃` are injective, the first right derived
functor takes `X₁` to the cokernel of `F X₂ → F X₃` (`rightDerivedOneIso`), and the later ones take
it to zero (`isZero_rightDerived_add_two`).
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace ComplementaryLemmas.DirectImage

variable {C : Type*} [Category* C] [Abelian C] {C' : Type*} [Category* C'] [Abelian C']

/-- A short exact sequence whose first two terms are projective is a projective resolution of its
third term. -/
def twoTermResolution {S : ShortComplex C} (hS : S.ShortExact) [Projective S.X₁]
    [Projective S.X₂] : ProjectiveResolution S.X₃ :=
  have r : (ComplexShape.down ℕ).Rel 1 0 := rfl
  let K : ChainComplex C ℕ := double S.f r
  let e₁ : K.X 1 ≅ S.X₁ := doubleXIso₀ S.f r
  let e₀ : K.X 0 ≅ S.X₂ := doubleXIso₁ S.f r one_ne_zero
  have hd : K.d 1 0 = e₁.hom ≫ S.f ≫ e₀.inv := double_d S.f r one_ne_zero
  have hK (n : ℕ) : IsZero (K.X (n + 2)) := isZero_double_X S.f r _ (by omega) (by omega)
  have : Epi S.g := hS.epi_g
  have : Mono S.f := hS.mono_f
  have : ∀ n, Projective (K.X n) := fun n => by
    match n with
    | 0 => exact Projective.of_iso e₀.symm inferInstance
    | 1 => exact Projective.of_iso e₁.symm inferInstance
    | n + 2 => exact Projective.of_iso (hK n).isoZero.symm inferInstance
  have w : K.d 1 0 ≫ e₀.hom ≫ S.g = 0 := by simp [hd]
  have h : (ShortComplex.mk (K.d 1 0) (e₀.hom ≫ S.g) w).Exact := by
    refine (ShortComplex.exact_iff_of_iso (S₂ := S) ?_).2 hS.exact
    exact ShortComplex.isoMk e₁ e₀ (Iso.refl _) (by simp [hd]) (by simp)
  .ofExact K (e₀.hom ≫ S.g) w h fun n => by
    match n with
    | 0 =>
      rw [exactAt_iff' _ 2 1 0 (by simp) (by simp),
        ShortComplex.exact_iff_mono _ ((hK 0).eq_of_src _ _)]
      change Mono (K.d 1 0)
      rw [hd]
      infer_instance
    | n + 1 => exact ExactAt.of_isZero (hK n)

section projective

variable [HasProjectiveResolutions C] (F : C ⥤ C') [F.Additive]

/-- The first left derived functor on the third term of a short exact sequence with projective first
two terms. -/
def leftDerivedOneIso {S : ShortComplex C} (hS : S.ShortExact) [Projective S.X₁]
    [Projective S.X₂] : (F.leftDerived 1).obj S.X₃ ≅ kernel (F.map S.f) :=
  have r : (ComplexShape.down ℕ).Rel 1 0 := rfl
  let L : ChainComplex C' ℕ := (F.mapHomologicalComplex _).obj (double S.f r)
  let e₁ : L.X 1 ≅ F.obj S.X₁ := F.mapIso (doubleXIso₀ S.f r)
  let e₀ : L.X 0 ≅ F.obj S.X₂ := F.mapIso (doubleXIso₁ S.f r one_ne_zero)
  have hd : L.d 1 0 ≫ e₀.hom = e₁.hom ≫ F.map S.f := by
    change F.map ((double S.f r).d 1 0) ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp, double_d S.f r one_ne_zero]
    simp
  have hL : IsZero (L.X 2) := F.map_isZero (isZero_double_X S.f r _ (by omega) (by omega))
  (twoTermResolution hS).isoLeftDerivedObj F 1 ≪≫
    (L.isoHomologyπ 2 1 (by simp) (hL.eq_of_src _ _)).symm ≪≫
    (L.cyclesIsKernel 1 0 (by simp)).conePointUniqueUpToIso (kernelIsKernel (L.d 1 0)) ≪≫
    kernel.mapIso _ _ e₁ e₀ hd

theorem isZero_leftDerived_add_two {S : ShortComplex C} (hS : S.ShortExact) [Projective S.X₁]
    [Projective S.X₂] (n : ℕ) : IsZero ((F.leftDerived (n + 2)).obj S.X₃) :=
  have r : (ComplexShape.down ℕ).Rel 1 0 := rfl
  have hL : IsZero (((F.mapHomologicalComplex _).obj (double S.f r)).X (n + 2)) :=
    F.map_isZero (isZero_double_X S.f r _ (by omega) (by omega))
  (ExactAt.of_isZero hL).isZero_homology.of_iso ((twoTermResolution hS).isoLeftDerivedObj F (n + 2))

end projective

/-- A short exact sequence whose last two terms are injective is an injective resolution of its
first term. -/
def twoTermCoresolution {S : ShortComplex C} (hS : S.ShortExact) [Injective S.X₂]
    [Injective S.X₃] : InjectiveResolution S.X₁ :=
  have r : (ComplexShape.up ℕ).Rel 0 1 := rfl
  let K : CochainComplex C ℕ := double S.g r
  let e₀ : K.X 0 ≅ S.X₂ := doubleXIso₀ S.g r
  let e₁ : K.X 1 ≅ S.X₃ := doubleXIso₁ S.g r zero_ne_one
  have hd : K.d 0 1 = e₀.hom ≫ S.g ≫ e₁.inv := double_d S.g r zero_ne_one
  have hK (n : ℕ) : IsZero (K.X (n + 2)) := isZero_double_X S.g r _ (by omega) (by omega)
  have : Epi S.g := hS.epi_g
  have : Mono S.f := hS.mono_f
  have w : (S.f ≫ e₀.inv) ≫ K.d 0 1 = 0 := by simp [hd]
  have h : (ShortComplex.mk (S.f ≫ e₀.inv) (K.d 0 1) w).Exact := by
    refine (ShortComplex.exact_iff_of_iso (S₂ := S) ?_).2 hS.exact
    exact ShortComplex.isoMk (Iso.refl _) e₀ e₁ (by simp) (by simp [hd])
  { cocomplex := K
    injective := fun n => by
      match n with
      | 0 => exact Injective.of_iso e₀.symm inferInstance
      | 1 => exact Injective.of_iso e₁.symm inferInstance
      | n + 2 => exact Injective.of_iso (hK n).isoZero.symm inferInstance
    ι := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨S.f ≫ e₀.inv, w⟩
    quasiIso := ⟨fun n => by
      match n with
      | 0 =>
        rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
        · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2 ⟨h, by dsimp; infer_instance⟩
          exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            ((Category.id_comp _).trans ((Category.comp_id _).trans
              (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _)).symm)
            ((Category.id_comp _).trans (Category.comp_id _).symm)
        · rfl
        · rfl
        · exact K.shape 0 0 (by simp)
      | 1 =>
        rw [quasiIsoAt_iff_exactAt]
        · rw [exactAt_iff' _ 0 1 2 (by simp) (by simp),
            ShortComplex.exact_iff_epi _ ((hK 0).eq_of_tgt _ _)]
          change Epi (K.d 0 1)
          rw [hd]
          infer_instance
        · exact CochainComplex.exactAt_succ_single_obj _ _
      | n + 2 =>
        rw [quasiIsoAt_iff_exactAt]
        · exact ExactAt.of_isZero (hK n)
        · exact CochainComplex.exactAt_succ_single_obj _ _⟩ }

section injective

variable [HasInjectiveResolutions C] (F : C ⥤ C') [F.Additive]

/-- The first right derived functor on the first term of a short exact sequence with injective last
two terms. -/
def rightDerivedOneIso {S : ShortComplex C} (hS : S.ShortExact) [Injective S.X₂]
    [Injective S.X₃] : (F.rightDerived 1).obj S.X₁ ≅ cokernel (F.map S.g) :=
  have r : (ComplexShape.up ℕ).Rel 0 1 := rfl
  let L : CochainComplex C' ℕ := (F.mapHomologicalComplex _).obj (double S.g r)
  let e₀ : L.X 0 ≅ F.obj S.X₂ := F.mapIso (doubleXIso₀ S.g r)
  let e₁ : L.X 1 ≅ F.obj S.X₃ := F.mapIso (doubleXIso₁ S.g r zero_ne_one)
  have hd : L.d 0 1 ≫ e₁.hom = e₀.hom ≫ F.map S.g := by
    change F.map ((double S.g r).d 0 1) ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp, double_d S.g r zero_ne_one]
    simp
  have hL : IsZero (L.X 2) := F.map_isZero (isZero_double_X S.g r _ (by omega) (by omega))
  (twoTermCoresolution hS).isoRightDerivedObj F 1 ≪≫
    L.isoHomologyι 1 2 (by simp) (hL.eq_of_tgt _ _) ≪≫
    (L.opcyclesIsCokernel 0 1 (by simp)).coconePointUniqueUpToIso (cokernelIsCokernel (L.d 0 1)) ≪≫
    cokernel.mapIso _ _ e₀ e₁ hd

theorem isZero_rightDerived_add_two {S : ShortComplex C} (hS : S.ShortExact) [Injective S.X₂]
    [Injective S.X₃] (n : ℕ) : IsZero ((F.rightDerived (n + 2)).obj S.X₁) :=
  have r : (ComplexShape.up ℕ).Rel 0 1 := rfl
  have hL : IsZero (((F.mapHomologicalComplex _).obj (double S.g r)).X (n + 2)) :=
    F.map_isZero (isZero_double_X S.g r _ (by omega) (by omega))
  (ExactAt.of_isZero hL).isZero_homology.of_iso
    ((twoTermCoresolution hS).isoRightDerivedObj F (n + 2))

end injective

end ComplementaryLemmas.DirectImage
