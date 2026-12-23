import Canon.Lemmas.FurtherTheory.ExternalProduct.SheafPullback
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.KernelEquivalence
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.RestrictedPushforward
import Canon.FurtherTheorems.PerfectStacks.Statements

/-!
# Sheaves on a fibre product are functors: proof

* `FurtherTheorems.PerfectStacks.qc_fibreProduct_linearFunctors_of_isPerfectMorphism_proved`: for a
  perfect morphism `X ⟶ Y` and any `X' ⟶ Y`, integral transforms are an equivalence from sheaves on
  the fibre product to linear functors, natural in the three stacks.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open IntegralKernel FurtherTheorems.PerfectTransforms

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k]

/-- **Sheaves on a fibre product are functors**, proved.

Route: as in the source, the question is local in `X'`, and for an affine `X'` the fibre product is
a perfect stack, on which the dualisable sheaves compute the linear functors
(`FurtherTheorems.PerfectTransforms.isEquivalence_of_isPerfectQC`).  Departures: the source passes
between `X` and the fibre product by limits over the affines over `Y`, here conservativity does it
(`FurtherTheorems.PerfectTransforms.isEquivalence_of_isStronglyInitial`).  For general `X'` the source
writes both sides as limits; here the transform is restriction of linearity from `X` to `Y` followed
by pushforward, and it is inverted by the left adjoint of restriction, which is glued from the
affines (`FurtherTheorems.PerfectTransforms.HasStableUniversalArrows.glue` and
`FurtherTheorems.PerfectTransforms.isEquivalence_of_isUniversalArrow_pullback`).  Naturality in `X'` is
base change of direct images (`FurtherTheorems.PerfectTransforms.exists_commutesWithPostcomposition`).
Naturality in `X` and `Y` is the projection formula for the map of fibre products, together with
direct images along composites (`FurtherTheorems.PerfectTransforms.exists_restricted_pushforward`). -/
theorem qc_fibreProduct_linearFunctors_of_isPerfectMorphism_proved {X Y X' : Prestack k}
    (_ : IsDerivedStack X.obj) (hY : IsDerivedStack Y.obj ∧ HasAffineDiagonal Y.proj)
    (_ : IsDerivedStack X'.obj) (f : X ⟶ Y) (hf : IsPerfectMorphism f) (g : X' ⟶ Y) :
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
                  CommutesWithPostcomposition R (𝟙 _) (G ≫ Φ₂) Ψ := by
  refine ⟨⟨pathReplacement.incl_proj g, FurtherTheory.isEquivalence_associativeFunctor_incl g⟩,
    exists_isKernelTransform hf g, fun Φ hΦ => ⟨isEquivalence_of_isKernelTransform hf hY.2 hΦ,
      ?naturalInTarget, ?naturalInSourceAndBase⟩⟩
  case naturalInTarget =>
    intro X'' g' v h _ Φ' hΦ'
    exact exists_commutesWithPostcomposition hf v h hΦ hΦ'
  case naturalInSourceAndBase =>
    intro X₂ Y₂ f₂ u w h _ hf₂
    exact ⟨isEquivalence_qcMonoidalPullback_pathReplacementMap g w, fun Φ₂ hΦ₂ =>
      exists_restricted_pushforward hf hf₂ g u w h hΦ hΦ₂⟩

end FurtherTheorems.PerfectStacks
