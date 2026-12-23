import Canon.ClassicalLanglands.AssociatedBundlePullback
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The associated bundle of a direct sum

The associated bundle functor is additive, so it sends a direct sum of representations to the
direct sum of the bundles, compatibly with the comparison maps.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace TensorProduct Opposite AlgebraicGeometry

namespace ClassicalLanglands.SquareRoot

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
variable {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π)

/-- The associated bundle functor is additive. -/
instance associatedBundleFunctor_additive : (associatedBundleFunctor f π α hα).Additive where
  map_add {V W φ ψ} := by
    refine Scheme.Modules.hom_ext _ _ fun U => AddCommGrpCat.ext fun s => Subtype.ext ?_
    exact LinearMap.congr_fun (LinearMap.lTensor_add _ _ _) _

variable {W V V' : FDComod.{u, u} k H} (p : W ⟶ V) (p' : W ⟶ V') (i : V ⟶ W) (i' : V' ⟶ W)
  (hip : i ≫ p = 𝟙 V) (hip' : i ≫ p' = 0) (hi'p : i' ≫ p = 0) (hi'p' : i' ≫ p' = 𝟙 V')
  (hsum : p ≫ i + p' ≫ i' = 𝟙 W)

/-- The bundle of a direct sum is the direct sum of the bundles. -/
@[simps]
def directSumIso : (associatedBundleFunctor f π α hα).obj W ≅
    (associatedBundleFunctor f π α hα).obj V ⊞ (associatedBundleFunctor f π α hα).obj V' where
  hom := biprod.lift ((associatedBundleFunctor f π α hα).map p)
    ((associatedBundleFunctor f π α hα).map p')
  inv := biprod.desc ((associatedBundleFunctor f π α hα).map i)
    ((associatedBundleFunctor f π α hα).map i')
  hom_inv_id := by
    refine biprod.lift_desc.trans ?_
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, hsum, CategoryTheory.Functor.map_id]
  inv_hom_id := by
    refine biprod.hom_ext' _ _ (biprod.hom_ext _ _ ?_ ?_) (biprod.hom_ext _ _ ?_ ?_) <;>
      simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst,
        biprod.lift_snd, Category.comp_id, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst,
        biprod.inr_snd, ← Functor.map_comp, hip, hip', hi'p, hi'p', CategoryTheory.Functor.map_id,
        Functor.map_zero]

variable {Y₁ P₁ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k)) (π₁ : P₁ ⟶ Y₁)
  (α₁ : pullback (π₁ ≫ f₁) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P₁)
  (hα₁ : α₁ ≫ π₁ = pullback.fst _ _ ≫ π₁)
  (g : Y₁ ⟶ Y) (hg : g ≫ f = f₁) (q : P₁ ⟶ P) (hq : q ≫ π = π₁ ≫ g)
  (hequiv : α₁ ≫ q = productMap f f₁ π π₁ g hg q hq ≫ α)

/-- The map `g^* V_P → V_{P₁}` adjoint to the comparison of associated bundles is natural in the
representation. -/
theorem comparison_adjoint_naturality {V W : FDComod.{u, u} k H} (φ : V ⟶ W) :
    (Scheme.Modules.pullback g).map ((associatedBundleFunctor f π α hα).map φ) ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
          (associatedBundlePullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq hequiv W) =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
          (associatedBundlePullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq hequiv V) ≫
        (associatedBundleFunctor f₁ π₁ α₁ hα₁).map φ := by
  refine ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv_naturality_left_symm _ _).symm
    |>.trans (Eq.trans (congrArg _ ?_)
      ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv_naturality_right_symm _ _))
  exact (associatedBundleComparison f f₁ π π₁ α hα α₁ hα₁ g hg q hq hequiv).naturality φ

end ClassicalLanglands.SquareRoot
