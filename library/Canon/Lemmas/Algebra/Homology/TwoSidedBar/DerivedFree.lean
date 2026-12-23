/-
The derived tensor product of a free module with a bimodule.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Derived
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Free
import Canon.Lemmas.Algebra.Homology.TotalisationSingle
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# The derived tensor product of a free module with a bimodule

The derived tensor product with `K` sends the free module on `A` in degree zero to `K A` in degree
zero, naturally in `A`.  So for a cokernel of a monomorphism of free modules whose image under `K`
is zero the derived tensor product has the two values of `K` in degrees `-1` and `0`.

## Main results

* `CategoryTheory.Linear.RightModule.derivedFreeIso`, `derivedFreeIso_naturality`
* `CategoryTheory.Linear.RightModule.nonempty_homology_derived_cokernel`
-/

universe v w w'

open CategoryTheory Limits ComplexShape DerivedCategory Pretriangulated

noncomputable section

namespace CategoryTheory.Linear.RightModule

variable {k : Type v} [Field k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D] (K : PreBimodule k C D)
  [IsLinearBimodule K] [HasDerivedCategory.{w} (RightModule k C)]
  [HasDerivedCategory.{w'} (RightModule k D)]

/-- The derived tensor product with a bimodule. -/
abbrev derivedBar : DerivedCategory (RightModule k C) ⥤ DerivedCategory (RightModule k D) :=
  HomologicalComplex₂.derivedTotalisation (bar K) (isInvertedBy_totalisation_bar K)

/-- The derived tensor product of a module in degree zero is its bar complex. -/
def derivedSingleIso : singleFunctor (RightModule k C) 0 ⋙ derivedBar K ≅ bar K ⋙ Q :=
  Functor.isoWhiskerRight (singleFunctorIsoCompQ (RightModule k C) 0) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (HomologicalComplex₂.derivedTotalisationFactors (bar K)
      (isInvertedBy_totalisation_bar K)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (HomologicalComplex₂.totalisationOnSingleIso (bar K)) _

/-- The bar complex of a free module in the derived category. -/
def QBarFreeIso (A : C) :
    Q.obj ((bar K).obj (corep k A)) ≅
      (singleFunctor (RightModule k D) 0).obj (K.obj (Opposite.op A)) :=
  have : IsIso (Q.map (barFreeAugment K A)) :=
    (isIso_Q_map_iff_quasiIso (C := RightModule k D) (barFreeAugment K A)).2 inferInstance
  asIso (Q.map (barFreeAugment K A)) ≪≫
    ((singleFunctorIsoCompQ (RightModule k D) 0).app (K.obj (Opposite.op A))).symm

/-- **The derived tensor product of the free module on `A` is `K A`.** -/
def derivedFreeIso (A : C) :
    (derivedBar K).obj ((singleFunctor (RightModule k C) 0).obj (corep k A)) ≅
      (singleFunctor (RightModule k D) 0).obj (K.obj (Opposite.op A)) :=
  (derivedSingleIso K).app (corep k A) ≪≫ QBarFreeIso K A

theorem derivedFreeIso_naturality {A A' : C} (h : A ⟶ A') :
    (derivedBar K).map ((singleFunctor (RightModule k C) 0).map (corepMap k h)) ≫
        (derivedFreeIso K A).hom =
      (derivedFreeIso K A').hom ≫ (singleFunctor (RightModule k D) 0).map (K.map h.op) := by
  have h1 := (derivedSingleIso K).hom.naturality (corepMap k h)
  have h2 : Q.map ((bar K).map (corepMap k h)) ≫ (QBarFreeIso K A).hom =
      (QBarFreeIso K A').hom ≫ (singleFunctor (RightModule k D) 0).map (K.map h.op) := by
    show Q.map _ ≫ Q.map (barFreeAugment K A) ≫ 𝟙 _ = (Q.map (barFreeAugment K A') ≫ 𝟙 _) ≫ Q.map _
    rw [Category.comp_id, Category.comp_id]
    exact (Q.map_comp _ _).symm.trans ((congrArg Q.map (barFree_naturality K h)).trans
      (Q.map_comp _ _))
  exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2)))).trans (Category.assoc _ _ _).symm

variable {K}

/-- The image of a cokernel of free modules whose generators `K` does not connect: the two values
of `K` in degrees `-1` and `0`. -/
theorem nonempty_homology_derived_cokernel {A A' : C} (h : A ⟶ A') {N : RightModule k C}
    (g : corep k A ⟶ N) (w : corepMap k h ≫ g = 0)
    (hS : (ShortComplex.mk (corepMap k h) g w).ShortExact) (hK : K.map h.op = 0) :
    Nonempty ((homologyFunctor (RightModule k D) (-1)).obj
        ((derivedBar K).obj ((singleFunctor (RightModule k C) 0).obj N)) ≅
      K.obj (Opposite.op A')) ∧
    Nonempty ((homologyFunctor (RightModule k D) 0).obj
        ((derivedBar K).obj ((singleFunctor (RightModule k C) 0).obj N)) ≅
      K.obj (Opposite.op A)) := by
  let T := (derivedBar K).mapTriangle.obj hS.singleTriangle
  have hT : T ∈ distTriang _ :=
    (derivedBar K).map_distinguished _ hS.singleTriangle_distinguished
  have h1 : T.mor₁ = 0 := by
    show (derivedBar K).map ((singleFunctor (RightModule k C) 0).map (corepMap k h)) = 0
    rw [← cancel_mono (derivedFreeIso K A).hom, zero_comp, derivedFreeIso_naturality, hK,
      Functor.map_zero, comp_zero]
  let e₁ (n : ℤ) : (homologyFunctor _ n).obj T.obj₁ ≅
      (homologyFunctor _ n).obj ((singleFunctor _ 0).obj (K.obj (Opposite.op A'))) :=
    (homologyFunctor _ n).mapIso (derivedFreeIso K A')
  let e₂ (n : ℤ) : (homologyFunctor _ n).obj T.obj₂ ≅
      (homologyFunctor _ n).obj ((singleFunctor _ 0).obj (K.obj (Opposite.op A))) :=
    (homologyFunctor _ n).mapIso (derivedFreeIso K A)
  refine ⟨?_, ?_⟩
  · have h01 : (-1 : ℤ) + 1 = 0 := rfl
    have hz : IsZero ((homologyFunctor _ (-1)).obj T.obj₂) :=
      (isZero_of_isGE _ 0 (-1) (by omega)).of_iso (e₂ (-1))
    have hm : Mono (HomologySequence.δ T (-1) 0 h01) :=
      (HomologySequence.exact₃ T hT (-1) 0 h01).mono_g (hz.eq_of_src _ _)
    have he : Epi (HomologySequence.δ T (-1) 0 h01) :=
      (HomologySequence.exact₁ T hT (-1) 0 h01).epi_f (by simp [h1])
    exact ⟨@asIso _ _ _ _ (HomologySequence.δ T (-1) 0 h01)
      (@isIso_of_mono_of_epi _ _ _ _ _ _ hm he) ≪≫ e₁ 0 ≪≫
      (singleFunctorCompHomologyFunctorIso (RightModule k D) 0).app _⟩
  · have hz : IsZero ((homologyFunctor _ 1).obj T.obj₁) :=
      (isZero_of_isLE _ 0 1 (by omega)).of_iso (e₁ 1)
    have : Mono ((homologyFunctor _ 0).map T.mor₂) :=
      (HomologySequence.mono_homologyMap_mor₂_iff T hT 0).2 (by simp [h1])
    have : Epi ((homologyFunctor _ 0).map T.mor₂) :=
      (HomologySequence.epi_homologyMap_mor₂_iff T hT 0 1 (by omega)).2 (hz.eq_of_tgt _ _)
    have : IsIso ((homologyFunctor _ 0).map T.mor₂) := isIso_of_mono_of_epi _
    exact ⟨(asIso ((homologyFunctor _ 0).map T.mor₂)).symm ≪≫ e₂ 0 ≪≫
      (singleFunctorCompHomologyFunctorIso (RightModule k D) 0).app _⟩

/-- The derived tensor product of a free module has homology in degree zero only. -/
theorem isZero_homology_derived_free (A : C) {n : ℤ} (hn : n ≠ 0) :
    IsZero ((homologyFunctor (RightModule k D) n).obj
      ((derivedBar K).obj ((singleFunctor (RightModule k C) 0).obj (corep k A)))) := by
  refine IsZero.of_iso ?_ ((homologyFunctor _ n).mapIso (derivedFreeIso K A))
  rcases lt_or_gt_of_ne hn with hn | hn
  · exact isZero_of_isGE _ 0 n hn
  · exact isZero_of_isLE _ 0 n hn

end CategoryTheory.Linear.RightModule
