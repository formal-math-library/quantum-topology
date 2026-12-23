/-
Abelian categories recognised through a faithful functor that preserves kernels and cokernels.
-/
import Canon.Lemmas.TensorCat.FiniteLength
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages

/-!
# Categories with a faithful exact functor to an abelian category

A preadditive category with finite products, kernels and cokernels is abelian when some faithful
additive functor from it to an abelian category preserves kernels and cokernels and reflects
isomorphisms; and it is then locally finite as soon as the target is.

* `FieldTheoryResults.TVRT.exists_abelian_of_forget`: the category is abelian.
* `FieldTheoryResults.TVRT.hasFiniteLength_of_forget`: an object with an image of finite length has finite
  length.
* `FieldTheoryResults.TVRT.isLocallyFinite_of_forget`: the category is locally finite.
-/

namespace FieldTheoryResults.TVRT

open CategoryTheory CategoryTheory.Limits TensorCat

universe w v v' u u'

section Subobjects

variable {D : Type u} [Category.{v} D] {C : Type u'} [Category.{v'} C] (F : D ⥤ C)
  [F.ReflectsIsomorphisms]

/-- A functor that preserves monomorphisms and reflects isomorphisms maps the subobjects of an
object strictly monotonically to those of its image. -/
theorem exists_strictMono_subobject [F.PreservesMonomorphisms] (X : D) :
    ∃ φ : Subobject X → Subobject (F.obj X), StrictMono φ := by
  refine ⟨fun P => Subobject.mk (F.map P.arrow), fun P Q h => lt_of_le_of_ne ?_ fun e => h.ne ?_⟩
  · exact Subobject.mk_le_mk_of_comm (F.map (Subobject.ofLE P Q h.le))
      (by rw [← F.map_comp, Subobject.ofLE_arrow])
  · let i := Subobject.isoOfMkEqMk _ _ e
    have hi : i.hom = F.map (Subobject.ofLE P Q h.le) := by
      rw [← cancel_mono (F.map Q.arrow), ← F.map_comp, Subobject.ofLE_arrow]
      exact Subobject.ofMkLEMk_comp e.le
    have : IsIso (F.map (Subobject.ofLE P Q h.le)) := hi ▸ i.isIso_hom
    have : IsIso (Subobject.ofLE P Q h.le) := isIso_of_reflects_iso _ F
    exact Subobject.eq_of_comm (asIso (Subobject.ofLE P Q h.le)) (Subobject.ofLE_arrow _)

/-- Along a functor to an abelian category that preserves monomorphisms and reflects
isomorphisms, an object of an abelian category whose image has finite length has finite
length. -/
theorem hasFiniteLength_of_forget [Abelian D] [Abelian C] [F.PreservesMonomorphisms] {X : D}
    (h : HasFiniteLength (F.obj X)) : HasFiniteLength X := by
  rw [hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject] at h ⊢
  obtain ⟨φ, hφ⟩ := exists_strictMono_subobject F X
  have := h.1
  have := h.2
  exact ⟨ObjectProperty.is_of_prop _ hφ.wellFoundedLT,
    ObjectProperty.is_of_prop _ hφ.wellFoundedGT⟩

end Subobjects

section Forget

variable {D : Type u} [Category.{v} D] {C : Type u'} [Category.{v'} C] [Abelian C]
  [Preadditive D] (F : D ⥤ C) [F.Additive] [F.Faithful] [F.ReflectsIsomorphisms]
  [HasKernels D] [HasCokernels D] [HasFiniteProducts D]
  [∀ {X Y : D} (f : X ⟶ Y), PreservesLimit (parallelPair f 0) F]
  [∀ {X Y : D} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F]

include F in
omit [F.Faithful] in
/-- A preadditive category is abelian when a faithful functor to an abelian category preserves its
kernels and cokernels and reflects isomorphisms. -/
theorem exists_abelian_of_forget : ∃ a : Abelian D, a.toPreadditive = ‹Preadditive D› := by
  have : ∀ {X Y : D} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) := fun {X Y} f => by
    have : IsIso (F.map (Abelian.coimageImageComparison f)) :=
      ((MorphismProperty.isomorphisms C).arrow_mk_iso_iff
        (Abelian.PreservesCoimageImageComparison.iso F f)).2
        (inferInstance : IsIso (Abelian.coimageImageComparison (F.map f)))
    exact isIso_of_reflects_iso _ F
  exact ⟨Abelian.ofCoimageImageComparisonIsIso, rfl⟩

variable (k : Type w) [Field k] [Linear k D] [Linear k C] [F.Linear k]

include F in
/-- A linear category is locally finite when a faithful linear functor to a locally finite
category preserves its kernels and cokernels and reflects isomorphisms. -/
theorem isLocallyFinite_of_forget (hfin : ∀ A B : C, Module.Finite k (A ⟶ B))
    (hlen : ∀ A : C, HasFiniteLength A) : IsLocallyFinite k D where
  abelian := exists_abelian_of_forget F
  finite_hom X Y :=
    have := hfin (F.obj X) (F.obj Y)
    have : IsNoetherian k (F.obj X ⟶ F.obj Y) := isNoetherian_of_isNoetherianRing_of_finite k _
    Module.Finite.of_injective (F.mapLinearMap k : (X ⟶ Y) →ₗ[k] (F.obj X ⟶ F.obj Y))
      F.map_injective
  hasFiniteLength X := by
    obtain ⟨a, ha⟩ := exists_abelian_of_forget F
    subst ha
    have : F.PreservesMonomorphisms := ⟨fun f _ => Preadditive.mono_of_cancel_zero _ fun g hg => by
      obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (KernelFork.mapIsLimit _
        (kernelIsKernel f) F) g hg
      rw [← hl]
      simp [kernel.ι_of_mono]
      exact comp_zero⟩
    exact hasFiniteLength_of_forget F (hlen _)

end Forget

end FieldTheoryResults.TVRT
