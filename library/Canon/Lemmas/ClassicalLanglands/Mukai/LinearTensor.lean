import Canon.Lemmas.ClassicalLanglands.DerivedFamily
import Canon.Lemmas.FurtherTheory.LinearFunctors.Action
import Canon.Lemmas.LanglandsTheory.Family.RestrictionPieces

/-!
# Functors linear over a base commute with tensor products

A functor `Φ : D(X) ⟶ D(Y)` that is linear over `D(B)`, for `a : X ⟶ B` and `b : Y ⟶ B`, takes the
tensor product of `La^* c` and `x` to that of `Lb^* c` and `Φ x`.

## Main results

* `AlgebraicGeometry.Scheme.IsBaseLinear.areNaturallyEquivalent_tensor`
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
open FurtherTheory.ModuleAlong (fibreSource isEquivalence_fibreSource_zero exists_isActionFunctor
  areNaturallyEquivalent_action)

namespace AlgebraicGeometry.Scheme

/-- An exchange of a functor with two actions that are tensor products, on abstract quasicategories
`D` and `D'` with underlying module categories `M` and `M'`. -/
theorem areNaturallyEquivalent_of_actions {A₀ B D₀ D D₀' D' M M' : SSet.{u}} [Quasicategory A₀]
    [Quasicategory D] [Quasicategory D'] {jB : A₀ ≅ B} {jX : D₀ ≅ D} {jY : D₀' ≅ D'}
    {a₀ : A₀ ⟶ D₀} {b₀ : A₀ ⟶ D₀'} {s : M ⟶ D₀} {s' : M' ⟶ D₀'} {t : A₀ ⊗ M ⟶ M}
    {t' : A₀ ⊗ M' ⟶ M'} {G : M ⟶ M'} {T : D ⊗ D ⟶ D} {T' : D' ⊗ D' ⟶ D'} {Φ : D ⟶ D'}
    {a : B ⟶ D} {b : B ⟶ D'} (h₁ : AreNaturallyEquivalent (t ≫ G) ((𝟙 A₀ ⊗ₘ G) ≫ t'))
    (h₂ : AreNaturallyEquivalent (t ≫ s) ((a₀ ⊗ₘ s) ≫ (jX.hom ⊗ₘ jX.hom) ≫ T ≫ jX.inv))
    (h₂' : AreNaturallyEquivalent (t' ≫ s') ((b₀ ⊗ₘ s') ≫ (jY.hom ⊗ₘ jY.hom) ≫ T' ≫ jY.inv))
    (h₃ : AreNaturallyEquivalent (jB.inv ≫ a₀ ≫ jX.hom) a)
    (h₃' : AreNaturallyEquivalent (jB.inv ≫ b₀ ≫ jY.hom) b)
    (hG : AreNaturallyEquivalent (G ≫ s' ≫ jY.hom) ((s ≫ jX.hom) ≫ Φ))
    (hs : InfinityCat.IsEquivalence (s ≫ jX.hom)) :
    AreNaturallyEquivalent ((a ⊗ₘ 𝟙 D) ≫ T ≫ Φ) ((b ⊗ₘ Φ) ≫ T') := by
  have := quasicategory_of_iso jB
  have e₁ := (AreNaturallyEquivalent.tensorHom (h₃.comp_left jB.hom).symm
    (areNaturallyEquivalent_refl (s ≫ jX.hom))).comp_right (T ≫ Φ)
  have e₂ := (h₂.comp_right (jX.hom ≫ Φ)).symm
  have e₃ := (hG.comp_left t).symm
  have e₄ := h₁.comp_right (s' ≫ jY.hom)
  have e₅ := (h₂'.comp_right jY.hom).comp_left (𝟙 A₀ ⊗ₘ G)
  have e₆ := (AreNaturallyEquivalent.tensorHom (h₃'.comp_left jB.hom) hG).comp_right T'
  refine (LanglandsTheory.isEquivalence_tensorHom (isEquivalence_of_isIso jB.hom) hs).cancel_left ?_
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp] at e₁ e₂ e₃ e₄ e₅ e₆ ⊢
  exact e₁.trans (e₂.trans (e₃.trans (e₄.trans (e₅.trans e₆))))

variable {S : Scheme.{u}} [S.IsSeparated] [CompactSpace S] {E : SSet.{u + 1}}
  {q : E ⟶ operatorBase (quasicompactSeparated S)}
  {B X Y : (quasicompactSeparated S).FullSubcategory}

/-- **A functor linear over a base commutes with tensoring by inverse images from the base.** -/
theorem IsBaseLinear.areNaturallyEquivalent_tensor {a : X ⟶ B} {b : Y ⟶ B}
    {Φ : (derivedQCoh q X : SSet.{u + 1}) ⟶ derivedQCoh q Y} (hΦ : IsBaseLinear q a b Φ)
    {A : (derivedQCoh q B : SSet.{u + 1}) ⟶ derivedQCoh q X} (hA : IsDerivedPullback q a A)
    {A' : (derivedQCoh q B : SSet.{u + 1}) ⟶ derivedQCoh q Y} (hA' : IsDerivedPullback q b A')
    {T : (derivedQCoh q X : SSet.{u + 1}) ⊗ (derivedQCoh q X : SSet.{u + 1}) ⟶ derivedQCoh q X}
    (hT : IsDerivedTensor q X T)
    {T' : (derivedQCoh q Y : SSet.{u + 1}) ⊗ (derivedQCoh q Y : SSet.{u + 1}) ⟶ derivedQCoh q Y}
    (hT' : IsDerivedTensor q Y T') :
    AreNaturallyEquivalent ((A ⊗ₘ 𝟙 _) ≫ T ≫ Φ) ((A' ⊗ₘ Φ) ≫ T') := by
  obtain ⟨Fa, Fb, ha, hb, G, hG, U, V, hU, hV, eU, eV, hGΦ⟩ := hΦ
  have h := isDerivedQCohFamily_qcohFamily S
  have hq := h.isCoCartesianFibration
  have hm := h.isDeltaMonoidal
  obtain ⟨jB, hB⟩ := exists_deltaUnderlyingIso (qcohFamily S) B
  obtain ⟨jX, hX⟩ := exists_deltaUnderlyingIso (qcohFamily S) X
  obtain ⟨jY, hY⟩ := exists_deltaUnderlyingIso (qcohFamily S) Y
  have ma := ha.isMonoidalFunctor hq
  have mb := hb.isMonoidalFunctor hq
  obtain rfl : U = fibreSource ha.1 0 ≫ jX.hom :=
    (cancel_mono (familyValue (qcohFamily S) X).ι).1 (eU.trans (fibreSource_comp_ι ha.1 hX).symm)
  obtain rfl : V = fibreSource hb.1 0 ≫ jY.hom :=
    (cancel_mono (familyValue (qcohFamily S) Y).ι).1 (eV.trans (fibreSource_comp_ι hb.1 hY).symm)
  have lX := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor (hm B) (hm X) ma
  have lY := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor (hm B) (hm Y) mb
  obtain ⟨t, ht⟩ := exists_isActionFunctor lX
  obtain ⟨t', ht'⟩ := exists_isActionFunctor lY
  have := quasicategory_of_iso jB.symm
  exact areNaturallyEquivalent_of_actions
    (FurtherTheory.areNaturallyEquivalent_of_isLinearFunctor lX lY hG ht ht')
    (areNaturallyEquivalent_action (hm B) ma ht
      ((isDerivedTensor_iff.1 hT).isMonoidalProduct hq hX (hm X)))
    (areNaturallyEquivalent_action (hm B) mb ht'
      ((isDerivedTensor_iff.1 hT').isMonoidalProduct hq hY (hm Y)))
    ((ha.isDerivedPullback hB hX).areNaturallyEquivalent hq rfl hA)
    ((hb.isDerivedPullback hB hY).areNaturallyEquivalent hq rfl hA') hGΦ hU

end AlgebraicGeometry.Scheme
