import Canon.AlgebraicGeometry.Spectral.AffineLine.TensorPowers
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.ElementsPullback
import Canon.Lemmas.SatakeTheory.IndCompletion.TwistedArrowNerve

/-!
# Maps out of the powers of an object of a category

For a functor `N` from the opposite of the finite pointed sets to a category `𝒞`, the functor
`(B, ⟨n⟩) ↦ Map(N⟨n⟩, B)` is the nerve of a category of elements.

## Main results

* `ComplementaryLemmas.isPullback_mapsFrom_nerve`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial SSet Opposite MonoidalCategory CartesianMonoidalCategory

namespace ComplementaryLemmas

variable {𝒞 : Type u} [SmallCategory 𝒞] (N : (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ ⥤ 𝒞)

/-- The functor `(B, ⟨n⟩) ↦ (N⟨n⟩, B)`. -/
def sourceTarget : 𝒞 × AsSmall.{u} FinBasedSet.Skel ⥤ 𝒞ᵒᵖ × 𝒞 :=
  Functor.prod' (CategoryTheory.Prod.snd _ _ ⋙ N.rightOp) (CategoryTheory.Prod.fst _ _)

/-- The nerve of the opposite of a category times the category. -/
def nerveSourceTarget (𝒞 : Type u) [SmallCategory 𝒞] :
    nerve (𝒞ᵒᵖ × 𝒞) ≅ (nerve 𝒞).op ⊗ nerve 𝒞 :=
  InfinityCat.nerveProdIso 𝒞ᵒᵖ 𝒞 ≪≫ (nerveOppositeIso 𝒞 ⊗ᵢ Iso.refl _)

theorem twistedChains_comp_nerveSourceTarget :
    SatakeTheory.twistedChains 𝒞 ≫ nerveMap (CategoryOfElements.π (Functor.hom 𝒞)) ≫
      (nerveSourceTarget 𝒞).hom = twistedDiagonal (nerve 𝒞) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · exact NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun s =>
      SatakeTheory.twistedChains_fst s)
  · exact NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun s =>
      SatakeTheory.twistedChains_snd s)

theorem isPullback_mapsFrom_nerve :
    IsPullback (nerveMap (Functor.Elements.precomp (sourceTarget N) (Functor.hom 𝒞)) ≫
        @inv _ _ _ _ _ (SatakeTheory.isIso_twistedChains 𝒞))
      (nerveMap (CategoryOfElements.π (sourceTarget N ⋙ Functor.hom 𝒞)) ≫
        (InfinityCat.nerveProdIso 𝒞 (AsSmall.{u} FinBasedSet.Skel)).hom)
      (twistedDiagonal (nerve 𝒞))
      (lift (snd (nerve 𝒞) (nerve (AsSmall.{u} FinBasedSet.Skel)) ≫ nerveReverse _ ≫
        opFunctor.map (nerveMap N)) (fst _ _)) := by
  have := SatakeTheory.isIso_twistedChains 𝒞
  refine IsPullback.of_iso (InfinityCat.isPullback_nerveMap_elements_precomp (sourceTarget N)
    (Functor.hom 𝒞)) (Iso.refl _) (asIso (SatakeTheory.twistedChains 𝒞)).symm
    (InfinityCat.nerveProdIso 𝒞 (AsSmall.{u} FinBasedSet.Skel)) (nerveSourceTarget 𝒞) ?_ ?_ ?_ ?_
  · simp
  · simp
  · rw [← twistedChains_comp_nerveSourceTarget]
    simp
  · rfl

end ComplementaryLemmas

end
