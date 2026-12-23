import Canon.AlgebraicGeometry.DModule.Crystal
import Canon.Lemmas.ComplementaryLemmas.UpperShriek.FunctorBaseChange

/-!
# The exceptional inverse images of quasi-finite maps exist

Germs of linear maps give a system of exceptional inverse images in the sense of
`CommRingCat.UpperShriek`.
-/

noncomputable section

universe u

open CategoryTheory

namespace ComplementaryLemmas

theorem coextendScalarsComp_hom_app_apply {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (M : ModuleCat.{u} A) (φ : (ModuleCat.coextendScalars (f ≫ g).hom).obj M) (c : C) (b : B) :
    ModuleCat.CoextendScalars.equiv f.hom M (ModuleCat.CoextendScalars.equiv g.hom _
      (((CommRingCat.coextendScalarsComp f g).hom.app M).hom φ) c) b =
        ModuleCat.CoextendScalars.equiv _ M φ (g.hom b * c : C) := by
  rw [CommRingCat.coextendScalarsComp]
  simp only [conjugateIsoEquiv_apply_hom, conjugateEquiv_apply_app]
  change ModuleCat.CoextendScalars.equiv _ M φ (1 * g.hom b * c : C) = _
  rw [one_mul]

/-- The exceptional inverse images by germs of linear maps. -/
def upperShriek : CommRingCat.UpperShriek.{u} where
  functor f hq ht := UpperShriek.functor f hq ht
  compIso f g hq ht hq' ht' := UpperShriek.compIso f g hq ht hq' ht'
  compIso_assoc f g h hq ht hq' ht' hq'' ht'' :=
    UpperShriek.compIso_assoc f g h hq ht hq' ht' hq'' ht''
  finiteIso f hq ht hf := UpperShriek.finiteIso f hq ht hf
  etaleIso f hq ht he := UpperShriek.etaleIso f hq ht he
  compIso_finite f g hq ht hq' ht' hf hg :=
    UpperShriek.compIso_finite f g hq ht hq' ht' hf hg _ (coextendScalarsComp_hom_app_apply f g)
  compIso_etale f g hq ht hq' ht' hf hg := UpperShriek.compIso_etale f g hq ht hq' ht' hf hg
  compIso_baseChange h hq ht hqu htu hqu' htu' hq' ht' hf hu hu' hf' M φ b :=
    UpperShriek.compIso_baseChange h hq ht hqu htu hqu' htu' hq' ht' hf hu hu' hf' M φ b

end ComplementaryLemmas
