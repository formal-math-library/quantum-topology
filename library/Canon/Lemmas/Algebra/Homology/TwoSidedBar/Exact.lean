/-
Exactness of the two-sided bar construction.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar
import Canon.Lemmas.Algebra.Homology.AugmentedResolutionExact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic

/-!
# Exactness of the two-sided bar construction

Over a field the bar complex is exact in the module, degree by degree, and the powers of the free
cover resolve the module: at every object the resolution is contracted by `x ↦ x ⊗ 𝟙`.

## Main results

* `CategoryTheory.Linear.RightModule.exact_of_evaluation`
* `CategoryTheory.Linear.RightModule.exact_map_familySum`
* `CategoryTheory.Linear.RightModule.acyclic_freeResolution`
-/

universe v

open CategoryTheory Limits TensorProduct DirectSum ZeroObject

noncomputable section

namespace CategoryTheory.Linear.RightModule

variable {k : Type v} [CommRing k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]

variable (k) in
/-- The value at an object. -/
abbrev valueAt (A : C) : RightModule k C ⥤ ModuleCat.{v} k :=
  (IsLinearCopresheaf k C).ι ⋙ (evaluation C (ModuleCat.{v} k)).obj A

instance (A : C) : PreservesFiniteLimits (valueAt k A) :=
  have : PreservesFiniteLimits (IsLinearCopresheaf k C).ι := ⟨fun _ _ _ => inferInstance⟩
  comp_preservesFiniteLimits _ _

instance (A : C) : PreservesFiniteColimits (valueAt k A) :=
  have : PreservesFiniteColimits (IsLinearCopresheaf k C).ι := ⟨fun _ _ _ => inferInstance⟩
  comp_preservesFiniteColimits _ _

/-- A module all of whose values vanish is zero. -/
theorem isZero_of_valueAt {M : RightModule k C} (h : ∀ A, IsZero ((valueAt k A).obj M)) :
    IsZero M :=
  (IsZero.iff_id_eq_zero M).2 (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun A =>
    (h A).eq_of_src _ _)))

/-- Exactness is tested on the values. -/
theorem exact_of_evaluation {S : ShortComplex (RightModule k C)}
    (h : ∀ A, (S.map (valueAt k A)).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  exact isZero_of_valueAt fun A =>
    ((ShortComplex.exact_iff_isZero_homology _).1 (h A)).of_iso (S.mapHomologyIso (valueAt k A)).symm

section Resolution

variable (M : RightModule k C)

/-- The free resolution of a module, with the module in degree zero. -/
abbrev freeResolution : CochainComplex (RightModule k C) ℤ :=
  AugmentedResolution.cochain M 0 (freeCounit k C)

/-- The splitting of the free cover at an object. -/
def coverSection (N : RightModule k C) (A : C) :
    (valueAt k A).obj N ⟶ (valueAt k A).obj ((freeCover k C).obj N) :=
  ModuleCat.ofHom (incl (corep k) N A A ∘ₗ (TensorProduct.mk k _ (A ⟶ A)).flip (𝟙 A))

/-- The powers of the free cover resolve the module. -/
theorem acyclic_freeResolution : (freeResolution M).Acyclic := fun n => by
  refine (HomologicalComplex.exactAt_iff _ n).2 (exact_of_evaluation fun A => ?_)
  exact AugmentedResolution.exactAt_map_cochain_of_split M 0 (valueAt k A) (isZero_zero _)
    (freeCounit k C) (fun N => coverSection N A)
    (fun {N N'} φ => ModuleCat.hom_ext (LinearMap.ext fun x =>
      (familySum_map_app_incl (corep k) φ A A x (𝟙 A)).symm))
    (fun N => ModuleCat.hom_ext (LinearMap.ext fun x =>
      (freeCounit_app_incl N A A x (𝟙 A)).trans
        (ConcreteCategory.congr_hom (N.obj.map_id A) x))) n

end Resolution

section Field

variable {k : Type v} [Field k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]

/-- Over a field the sum of tensor products with given modules is exact. -/
theorem exact_map_familySum (K : C → RightModule k D) {S : ShortComplex (RightModule k C)}
    (hS : S.Exact) : (S.map (familySum K)).Exact := by
  classical
  refine exact_of_evaluation fun B => (ShortComplex.moduleCat_exact_iff_range_eq_ker _).2 ?_
  show LinearMap.range (DirectSum.lmap fun A => (S.f.hom.app A).hom.rTensor ((K A).obj.obj B)) =
    LinearMap.ker (DirectSum.lmap fun A => (S.g.hom.app A).hom.rTensor ((K A).obj.obj B))
  have h (A : C) : LinearMap.range ((S.f.hom.app A).hom.rTensor ((K A).obj.obj B)) =
      LinearMap.ker ((S.g.hom.app A).hom.rTensor ((K A).obj.obj B)) :=
    (LinearMap.exact_iff.1 (Module.Flat.rTensor_exact ((K A).obj.obj B)
      (LinearMap.exact_iff.2
        ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 (hS.map (valueAt k A))).symm))).symm
  rw [DirectSum.range_lmap, DirectSum.ker_lmap]
  simp only [h]

/-- Over a field the sum of tensor products keeps short exact sequences. -/
theorem shortExact_map_familySum (K : C → RightModule k D) {S : ShortComplex (RightModule k C)}
    (hS : S.ShortExact) : (S.map (familySum K)).ShortExact := by
  classical
  have := hS.mono_f
  have := hS.epi_g
  have hmono (B : D) : Mono ((valueAt k B).map ((familySum K).map S.f)) := by
    rw [ModuleCat.mono_iff_injective]
    exact (DirectSum.lmap_injective _).2 fun A => Module.Flat.rTensor_preserves_injective_linearMap
      (S.f.hom.app A).hom
      ((ModuleCat.mono_iff_injective _).1 (inferInstanceAs (Mono ((valueAt k A).map S.f))))
  have hepi (B : D) : Epi ((valueAt k B).map ((familySum K).map S.g)) := by
    rw [ModuleCat.epi_iff_surjective]
    exact (DirectSum.lmap_surjective _).2 fun A => LinearMap.rTensor_surjective _
      ((ModuleCat.epi_iff_surjective _).1 (inferInstanceAs (Epi ((valueAt k A).map S.g))))
  have hm : Mono ((familySum K).map S.f) := ⟨fun g h e => ObjectProperty.hom_ext _
    (NatTrans.ext (funext fun B => (cancel_mono ((valueAt k B).map ((familySum K).map S.f))).1
      (((valueAt k B).map_comp g _).symm.trans
        ((congrArg (valueAt k B).map e).trans ((valueAt k B).map_comp h _)))))⟩
  have he : Epi ((familySum K).map S.g) := ⟨fun g h e => ObjectProperty.hom_ext _
    (NatTrans.ext (funext fun B => (cancel_epi ((valueAt k B).map ((familySum K).map S.g))).1
      (((valueAt k B).map_comp _ g).symm.trans
        ((congrArg (valueAt k B).map e).trans ((valueAt k B).map_comp _ h)))))⟩
  exact ShortComplex.ShortExact.mk' (exact_map_familySum K hS.exact) hm he

end Field

end CategoryTheory.Linear.RightModule
