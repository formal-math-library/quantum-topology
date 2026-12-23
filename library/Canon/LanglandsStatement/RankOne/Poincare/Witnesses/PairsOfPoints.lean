import Canon.ClassicalLanglands.Picard.Maps
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToPrestackProduct
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.FibreProduct

/-!
# Pairs of points of two schemes

The pairs of points of two schemes over the same algebras are the points of the product.

## Main results

* `DerivedGeometry.isPullback_pointsMap_prod`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry

open ClassicalLanglands AlgebraicGeometry
open ClassicalPrestack hiding pointsMap

variable {k : Type u} [CommRing k]

/-- **The pairs of points of two schemes over the same algebras are the points of the product.** -/
theorem isPullback_pointsMap_prod (W X : Over (Spec (CommRingCat.of k))) :
    let S := Scheme.schemePoints (CommRingCat.of k)
    IsPullback (ClassicalPrestack.pointsMap (ofFunctorMap (S.map (snd W X))))
      (ClassicalPrestack.pointsMap (ofFunctorMap (S.map (fst W X))))
      (schemePrestack X).pointsProjection (schemePrestack W).pointsProjection := by
  intro S
  let F := S.obj (𝟙_ (Over (Spec (CommRingCat.of k))))
  have hF : Function.Injective (CategoryOfElements.π F).obj := fun ⟨_, _⟩ ⟨_, _⟩ h => by
    cases h
    exact congrArg (Sigma.mk _) (toUnit_unique _ _)
  have hm : Mono (nerveMap (CategoryOfElements.π F) :
      (nerve F.Elements : SSet.{u + 1}) ⟶ nerve (CommAlgCat.{u} k)) := by
    have : ∀ d, Mono ((nerveMap (CategoryOfElements.π F)).app d) := fun d =>
      (mono_iff_injective _).2 fun σ τ h => by
        have hobj : ∀ i, σ.obj i = τ.obj i := fun i => hF (Functor.congr_obj h i)
        refine CategoryTheory.Functor.ext hobj fun i j f =>
          (CategoryOfElements.π F).map_injective ?_
        rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
        exact Functor.congr_hom h f
    exact NatTrans.mono_of_mono_app _
  have sq := InfinityCat.isPullback_nerveMap_elements (α := S.map (snd W X))
    (β := S.map (fst W X)) (γ := S.map (toUnit X)) (δ := S.map (toUnit W)) fun R =>
      (Types.isPullback_iff _ _ _ _).2 ⟨ConcreteCategory.hom_ext _ _ fun _ => toUnit_unique _ _,
        fun _ _ h => CartesianMonoidalCategory.hom_ext _ _ h.2 h.1,
        fun x w _ => ⟨lift w x, lift_snd w x, lift_fst w x⟩⟩
  exact IsPullback.of_isLimit (PullbackCone.isLimitOfCompMono _ _
    (nerveMap (CategoryOfElements.π F)) _ sq.isLimit)

end DerivedGeometry

end
