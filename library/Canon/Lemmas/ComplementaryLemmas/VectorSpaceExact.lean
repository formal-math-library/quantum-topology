import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# Additive functors on vector spaces are exact

Every linear map `f` of finite-dimensional vector spaces has a map `g` with `f g f = f`. So its
kernel and its cokernel split off, and every additive functor preserves them. The target need not
be abelian.

## Main results

* `ComplementaryLemmas.VectorSpaceExact.preservesFiniteLimits`: additive functors on finite-dimensional
  vector spaces preserve finite limits.
* `ComplementaryLemmas.VectorSpaceExact.preservesFiniteColimits`: they preserve finite colimits.
-/

open CategoryTheory Limits

universe w v u v' u'

noncomputable section

namespace ComplementaryLemmas.VectorSpaceExact

section Split

variable {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u'} [Category.{v'} D]
  [Preadditive D] (F : C ⥤ D) [F.Additive] {X Y : C} {f : X ⟶ Y} {g : Y ⟶ X}

/-- An additive functor preserves the kernel of a map `f` that has a map `g` with `f g f = f`. -/
theorem preservesKernel_of_comp (h : f ≫ g ≫ f = f) : PreservesLimit (parallelPair f 0) F where
  preserves {c} hc := by
    have hf : Fork.ι c ≫ f = 0 := KernelFork.condition c
    have hr : (𝟙 X - f ≫ g) ≫ f = 0 := by simp [h]
    obtain ⟨r, hrc⟩ := KernelFork.IsLimit.lift' hc _ hr
    have hcr : Fork.ι c ≫ r = 𝟙 _ := Fork.IsLimit.hom_ext hc (by
      rw [Category.assoc, hrc, Preadditive.comp_sub, reassoc_of% hf, zero_comp, sub_zero]
      simp)
    have hrc' : F.map r ≫ F.map (Fork.ι c) = 𝟙 _ - F.map f ≫ F.map g := by
      rw [← F.map_comp, hrc, F.map_sub, F.map_id, F.map_comp]
    have : Mono (F.map (Fork.ι c)) :=
      (SplitMono.mk (F.map r) (by rw [← F.map_comp, hcr, F.map_id])).mono
    exact ⟨(KernelFork.isLimitMapConeEquiv c F).symm (KernelFork.IsLimit.ofι' _
      (KernelFork.map_condition c F) fun k hk => ⟨k ≫ F.map r, by
        rw [Category.assoc, hrc', Preadditive.comp_sub, reassoc_of% hk]
        simp⟩)⟩

/-- An additive functor preserves the cokernel of a map `f` that has a map `g` with
`f g f = f`. -/
theorem preservesCokernel_of_comp (h : f ≫ g ≫ f = f) :
    PreservesColimit (parallelPair f 0) F where
  preserves {c} hc := by
    have hf : f ≫ Cofork.π c = 0 := CokernelCofork.condition c
    have hr : f ≫ (𝟙 Y - g ≫ f) = 0 := by simp [h]
    obtain ⟨r, hrc⟩ := CokernelCofork.IsColimit.desc' hc _ hr
    have hcr : r ≫ Cofork.π c = 𝟙 _ := Cofork.IsColimit.hom_ext hc (by
      rw [reassoc_of% hrc, Preadditive.sub_comp, Category.assoc, hf, comp_zero, sub_zero]
      simp)
    have hrc' : F.map (Cofork.π c) ≫ F.map r = 𝟙 _ - F.map g ≫ F.map f := by
      rw [← F.map_comp, hrc, F.map_sub, F.map_id, F.map_comp]
    have : Epi (F.map (Cofork.π c)) :=
      (SplitEpi.mk (F.map r) (by rw [← F.map_comp, hcr, F.map_id])).epi
    exact ⟨(CokernelCofork.isColimitMapCoconeEquiv c F).symm
      (CokernelCofork.IsColimit.ofπ' _ (CokernelCofork.map_condition c F) fun k hk =>
        ⟨F.map r ≫ k, by
        rw [reassoc_of% hrc', Preadditive.sub_comp, Category.assoc, hk]
        simp⟩)⟩

end Split

section Exact

variable {k : Type w} [Field k]

/-- Every linear map `f` of finite-dimensional spaces has a map `g` with `f g f = f`. -/
theorem exists_comp_comp {V W : FGModuleCat.{w} k} (f : V ⟶ W) : ∃ g : W ⟶ V, f ≫ g ≫ f = f := by
  obtain ⟨s, hs⟩ := f.hom.hom.rangeRestrict.exists_rightInverse_of_surjective
    f.hom.hom.range_rangeRestrict
  obtain ⟨g, hg⟩ := s.exists_extend
  refine ⟨FGModuleCat.ofHom g, ?_⟩
  ext v
  have h := congrArg Subtype.val (LinearMap.congr_fun hs (f.hom.hom.rangeRestrict v))
  have h' := LinearMap.congr_fun hg (f.hom.hom.rangeRestrict v)
  exact (congrArg f.hom.hom h').trans h

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D]
  (F : FGModuleCat.{w} k ⥤ D) [F.Additive]

/-- Additive functors on finite-dimensional vector spaces preserve finite limits. -/
theorem preservesFiniteLimits : PreservesFiniteLimits F :=
  have {X Y : FGModuleCat.{w} k} (f : X ⟶ Y) : PreservesLimit (parallelPair f 0) F :=
    preservesKernel_of_comp F (exists_comp_comp f).choose_spec
  F.preservesFiniteLimits_of_preservesKernels

/-- Additive functors on finite-dimensional vector spaces preserve finite colimits. -/
theorem preservesFiniteColimits : PreservesFiniteColimits F :=
  have {X Y : FGModuleCat.{w} k} (f : X ⟶ Y) : PreservesColimit (parallelPair f 0) F :=
    preservesCokernel_of_comp F (exists_comp_comp f).choose_spec
  F.preservesFiniteColimits_of_preservesCokernels

end Exact

end ComplementaryLemmas.VectorSpaceExact
