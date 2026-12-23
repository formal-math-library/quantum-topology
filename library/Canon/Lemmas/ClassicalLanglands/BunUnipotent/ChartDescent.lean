import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalCospan
import Canon.Lemmas.DerivedGeometry.ReducedPoints.FiniteTypeSubalgebras
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Flat.Basic

/-!
# Points on a chart descend to subalgebras of finite type

For an affine group of finite type `K` and a chart `Spec R`, the points over `R ⊗ A` inject along
injective maps of `A`, and each of them comes from `R ⊗ S` for a subalgebra `S ⊆ A` of finite
type.

## Main results

* `BunUnipotent.chartPoints_map_injective`: injectivity.
* `BunUnipotent.exists_chartPoints_descend`: descent.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace BunUnipotent

open HopfAlgebra

variable {k : Type u} [Field k] (K : Type u) [CommRing K] [HopfAlgebra k K]
  (R : CommAlgCat.{u} k)

/-- Points on a chart inject along injective maps of algebras. -/
theorem chartPoints_map_injective {A B : CommAlgCat.{u} k} (f : A ⟶ B)
    (hf : Function.Injective f) :
    Function.Injective ((chartFunctor R ⋙ pointsFunctor k K).map f) := by
  have hinj : Function.Injective ((chartFunctor R).map f).hom :=
    Module.Flat.lTensor_preserves_injective_linearMap f.hom.toLinearMap hf
  intro x x' h
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => hinj ?_))
  exact DFunLike.congr_fun (congrArg (fun z : Points k K _ => z.1.ofConv) h) a

/-- Every point on a chart over `A` comes from all large enough subalgebras of finite type. -/
theorem exists_chartPoints_descend [Algebra.FiniteType k K] {A : CommAlgCat.{u} k}
    (x : (chartFunctor R ⋙ pointsFunctor k K).obj A) :
    ∃ S₀ : ReducedPoints.FGSubalgebra A, ∀ S : Subalgebra k A, S₀.1 ≤ S →
      ∃ x' : (chartFunctor R ⋙ pointsFunctor k K).obj (CommAlgCat.of k S),
        (chartFunctor R ⋙ pointsFunctor k K).map (CommAlgCat.ofHom S.val) x' = x := by
  classical
  obtain ⟨G, hG⟩ := (inferInstance : Algebra.FiniteType k K).out
  let f : K →ₐ[k] R ⊗[k] A := (show Points k K _ from x).1.ofConv
  obtain ⟨V, hV, hVs⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite
    (f '' (G : Set K)) (G.finite_toSet.image f)
  obtain ⟨W, hW⟩ := (Module.Finite.iff_fg.mp hV : V.FG)
  refine ⟨⟨Algebra.adjoin k (W : Set A), ⟨W, rfl⟩⟩, fun S hS => ?_⟩
  let q : R ⊗[k] S →ₐ[k] R ⊗[k] A :=
    Algebra.TensorProduct.map (AlgHom.id k R) S.val
  have hq : Function.Injective q :=
    Module.Flat.lTensor_preserves_injective_linearMap S.val.toLinearMap Subtype.val_injective
  have hVS : V ≤ Subalgebra.toSubmodule S := by
    rw [← hW]
    exact Submodule.span_le.mpr fun a ha => hS (Algebra.subset_adjoin ha)
  have hgen : ∀ g ∈ G, f g ∈ q.range := fun g hg => by
    obtain ⟨t, ht⟩ := hVs (Set.mem_image_of_mem f hg)
    refine ⟨LinearMap.lTensor R (Submodule.inclusion hVS) t, ?_⟩
    rw [← ht]
    change LinearMap.lTensor R S.val.toLinearMap (LinearMap.lTensor R _ t) = _
    rw [← LinearMap.lTensor_comp_apply]
    rfl
  have hrange : ∀ a, f a ∈ q.range := fun a => by
    have ha : a ∈ Algebra.adjoin k (G : Set K) := hG ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem g hg => exact hgen g hg
    | algebraMap r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  let f' : K →ₐ[k] R ⊗[k] S :=
    (AlgEquiv.ofInjective q hq).symm.toAlgHom.comp (f.codRestrict q.range hrange)
  refine ⟨Points.ofAlgHom k K f', Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => ?_))⟩
  change q (f' a) = f a
  exact congrArg Subtype.val ((AlgEquiv.ofInjective q hq).apply_symm_apply ⟨f a, hrange a⟩)

end BunUnipotent
