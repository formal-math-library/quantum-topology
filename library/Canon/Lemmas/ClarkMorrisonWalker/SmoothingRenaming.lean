/-
Renamed smoothings are isomorphic objects.
-/
import Canon.Lemmas.ClarkMorrisonWalker.SplitSlide
import Canon.Lemmas.ClarkMorrisonWalker.SurfaceTransport

/-!
# Renaming a smoothing

Smoothings with corresponding circles, marks and intervals are isomorphic objects of the
disoriented cobordism category, by the product carried along the correspondence.

## Main results

* `ClarkMorrisonWalker.DisCob.smoothingIso`.
-/

noncomputable section

namespace ClarkMorrisonWalker

open CategoryTheory Sum

variable {R : Type} [CommRing R] {ω : Rˣ} {S S' : DisorientedSmoothing}

/-- The product carried at both ends along one renaming is the product. -/
theorem DisorientedSurface.product_carry_self (σ : SmoothingIso S S') :
    ((DisorientedSurface.product S).carry σ σ).IsHomeomorphic (DisorientedSurface.product S') := by
  refine ⟨σ.mark, σ.circle.sumCongr (σ.source.prodCongr (Equiv.refl Bool)), ?_, ?_, ?_,
    fun _ => rfl⟩
  · rintro (m | m) <;> exact σ.mark.apply_symm_apply m
  · rintro (c | c | ⟨s | t, b⟩)
    exacts [congrArg inl (σ.circle.apply_symm_apply c), congrArg inl (σ.circle.apply_symm_apply c),
      rfl, congrArg inr ((Equiv.eq_symm_apply _).2 ((σ.interval_source _ _).trans
        (congrArg (Prod.map σ.sink id) (S.interval.apply_symm_apply (t, b)))))]
  · rintro (c | y) <;> rfl

/-- The isomorphism of objects of a renaming of smoothings. -/
def DisCob.smoothingIso (σ : SmoothingIso S S') : (DisCob.of S : DisCob R ω) ≅ DisCob.of S' where
  hom := DisCob.ofSurface ((DisorientedSurface.product S).carry (.refl S) σ)
  inv := DisCob.ofSurface ((DisorientedSurface.product S).carry σ (.refl S))
  hom_inv_id :=
    (SplitSlide.ofSurface_comp ((DisorientedSurface.carry_comp_carry _ _ _ _ _).trans
      (((DisorientedSurface.isHomeomorphic_product_comp _).carry _ _).trans
        (DisorientedSurface.carry_refl _)))).trans DisCob.ofSurface_product
  inv_hom_id :=
    (SplitSlide.ofSurface_comp ((DisorientedSurface.carry_comp_carry _ _ _ _ _).trans
      (((DisorientedSurface.isHomeomorphic_product_comp _).carry _ _).trans
        (DisorientedSurface.product_carry_self σ)))).trans DisCob.ofSurface_product

end ClarkMorrisonWalker

end
