import Canon.DerivedGeometry.AffineMorphism
import Canon.DerivedGeometry.DerivedStack
import Canon.DerivedGeometry.FibreProductMap
import Canon.DerivedGeometry.IntegralTransforms
import Canon.DerivedGeometry.SimplicialMonoidalPullback
import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.InducedModuleMap
import Canon.FurtherTheorems.PerfectStacks.Kernels
import Canon.FurtherTheorems.PerfectStacks.Morphism

/-!
# Integral transforms along perfect morphisms

Over any commutative ring, kernels on the fibre product of a perfect morphism with any morphism of
derived stacks are the linear functors over sheaves on the base, which only needs to have affine
diagonal.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k]

/-- Integral kernels over a base with affine diagonal are linear functors.  Let `Y` be a derived
stack with affine diagonal.  For a perfect morphism `f : X ⟶ Y` and any morphism `g : X' ⟶ Y` of
derived stacks the integral transform exists and is an equivalence from sheaves on the derived
fibre product to the functors from sheaves on `X` to sheaves on `X'` that preserve colimits and are
linear over sheaves on `Y`.  It is natural in all three stacks.  For a map `v : X'' ⟶ X'` of
derived stacks over `Y`, following the functor of a kernel by pullback along `v` gives the functor
of the pulled back kernel.  For maps `u : X ⟶ X₂` and `w : Y ⟶ Y₂` that commute with `f` and a
perfect morphism `f₂ : X₂ ⟶ Y₂` to a derived stack with affine diagonal, restricting the linearity
of the functor of a kernel along pullback by `w` and composing it with pullback along `u` gives,
across the equivalence between the two replacements of `X'`, the functor of the pushed forward
kernel.

Catalogue: qt-thm-w-part-bfn-integral-transforms-1
Convention: natural: compatible up to natural equivalence in the kernel with maps over Y of X′ by pullback of kernels, with maps of the source factor and base by pushforward (any right adjoint of pullback), the other variances following by adjunction; X₂ may be any prestack; X′ enters through path replacements; small means u-small. -/
theorem qc_fibreProduct_linearFunctors_of_isPerfectMorphism {X Y X' : Prestack k}
    (hX : IsDerivedStack X.obj) (hY : IsDerivedStack Y.obj ∧ HasAffineDiagonal Y.proj)
    (hX' : IsDerivedStack X'.obj) (f : X ⟶ Y) (hf : IsPerfectMorphism f) (g : X' ⟶ Y) :
    (pathReplacement.incl g ≫ pathReplacement.proj g = g ∧
        InfinityCat.IsEquivalence (qcMonoidalPullback (pathReplacement.incl g))) ∧
      (∃ Φ : integralKernels f g ⟶ _, IntegralKernel.IsKernelTransform f g Φ) ∧
      ∀ Φ : integralKernels f g ⟶ _, IntegralKernel.IsKernelTransform f g Φ →
        InfinityCat.IsEquivalence Φ ∧
          (∀ (X'' : Prestack k) (g' : X'' ⟶ Y) (v : X'' ⟶ X') (h : v ≫ g = g'),
            IsDerivedStack X''.obj →
            ∀ Φ' : integralKernels f g' ⟶ _, IntegralKernel.IsKernelTransform f g' Φ' →
              ∃ S, IsInducedModuleMap _ _ _ _
                    (qcMonoidalPullback (fibreProduct.mapRight (𝟙 Y) v h)) S ∧
                  CommutesWithPostcomposition S
                    (IntegralKernel.kernelPullback (fibreProduct.mapRight f v h)) Φ Φ') ∧
          ∀ (X₂ Y₂ : Prestack k) (f₂ : X₂ ⟶ Y₂) (u : X ⟶ X₂) (w : Y ⟶ Y₂) (h : u ≫ f₂ = f ≫ w),
            IsDerivedStack Y₂.obj ∧ HasAffineDiagonal Y₂.proj → IsPerfectMorphism f₂ →
            let d : fibreProduct f g ⟶ fibreProduct f₂ (g ≫ w) :=
              IntegralKernel.fibreProductMap u (𝟙 X') w h (Category.id_comp _)
            let p : pathReplacement g ⟶ pathReplacement (g ≫ w) :=
              IntegralKernel.fibreProductMap w (𝟙 X') w
                ((Category.comp_id w).trans (Category.id_comp w).symm) (Category.id_comp _)
            InfinityCat.IsEquivalence (qcMonoidalPullback p) ∧
            ∀ Φ₂ : integralKernels f₂ (g ≫ w) ⟶ _,
              IntegralKernel.IsKernelTransform f₂ (g ≫ w) Φ₂ →
              ∃ G : integralKernels f g ⟶ integralKernels f₂ (g ≫ w), ∃ S R, ∃ Ψ :
                  integralKernels f g ⟶ (IntegralKernel.linearQC f₂ (pathReplacement.proj g ≫ w) :
                    SSet.{u + 1}), IntegralKernel.IsPushforward d G ∧
                  IsInducedModuleMap _ _ _ _ (qcMonoidalPullback u) S ∧
                  IsInducedModuleMap _ _ _ _ (qcMonoidalPullback p) R ∧
                  IntegralKernel.IsRestrictedFamily (S ≫ IntegralKernel.qcRestriction f w)
                    (IntegralKernel.qcRestriction (pathReplacement.proj g) w) Φ Ψ ∧
                  CommutesWithPostcomposition R (𝟙 _) (G ≫ Φ₂) Ψ := sorry

end FurtherTheorems.PerfectStacks
