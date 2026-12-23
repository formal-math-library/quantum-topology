/-
Factorizing pairs and factorizable BP Hopf algebras on the end of a ribbon category.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.Existence
import Canon.Lemmas.Checks.KerlerLyubashenko.Proofs.TradeAxiom
import Canon.Lemmas.TensorCat.LyubashenkoEndHopf

/-!
# Factorizing pairs are the integrals of factorizable BP Hopf algebras

The end of a ribbon category has the product, coproduct, antipode and ribbon morphism of a
Bobtcheva–Piergallini Hopf algebra.  An integral form and an integral element make it a factorizable
one exactly when they are a factorizing pair.

## Main result

* `CategoryTheory.RibbonCategory.LyubashenkoEnd.isFactorizingPair_iff_exists_bpHopfObj`
-/

universe w v u

open CategoryTheory MonoidalCategory Kirby HandlebodyCat

namespace CategoryTheory.RibbonCategory.LyubashenkoEnd

/-- **A factorizing pair is the pair of integrals of a factorizable BP Hopf algebra** on the end
`E` whose product, unit, coproduct, counit, antipode and ribbon morphism are those of `E`. -/
theorem isFactorizingPair_iff_exists_bpHopfObj (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFiniteTensorCategory k C] [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C]
    {E : LyubashenkoEnd C} {l : E.obj ⟶ 𝟙_ C} {L : 𝟙_ C ⟶ E.obj} :
    E.IsFactorizingPair l L ↔ ∃ K : BPHopfObj E.obj,
      K.HasStructureMaps E.mul E.one E.comul E.counit E.antipode E.ribbon.hom l L ∧
        K.IsFactorizable := by
  refine ⟨fun h => ?_, fun ⟨K, ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈⟩, hK⟩ => ?_⟩
  · have hl := E.isTwoSidedIntegral_iff_comul.2 h.comul_integral
    have hL := (isTwoSidedCointegral_iff_antipode hl h.cointegral_mul h.cointegral_integral).2
      h.cointegral_antipode
    obtain ⟨J, _, -, -, -, e, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
      exists_kerlerLyubashenko_of_isTwoSidedIntegral k hl hL h.cointegral_integral
    obtain ⟨H, hH, -⟩ := exists_bpHopfObj_one_proved
    obtain ⟨K, hK, -⟩ := BPHopfObj.exists_hasStructureMaps_of_iso J hH e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    refine ⟨K, hK, ?_⟩
    obtain ⟨-, k₂, k₃, -, -, k₆, k₇, k₈⟩ := hK
    have hr : K.ribbon = E.ribbon := Iso.ext k₆
    have hw := K.copairing_eq
    simp only [k₂, k₃, hr] at hw
    simpa only [BPHopfObj.IsFactorizable, hw, k₇, k₈, Category.assoc] using h.copairing_integral
  · have hr : K.ribbon = E.ribbon := Iso.ext k₆
    have hw := K.copairing_eq
    simp only [k₂, k₃, hr] at hw
    exact ⟨by simpa only [k₂, k₃, k₇] using K.comul_integral,
      by simpa only [k₁, k₄, k₈] using K.cointegral_mul,
      by simpa only [k₇, k₈] using K.cointegral_integral,
      by simpa only [k₅, k₈] using K.cointegral_antipode,
      by simpa only [k₅, k₇] using K.antipode_integral,
      by simpa only [BPHopfObj.IsFactorizable, hw, k₇, k₈, Category.assoc] using hK⟩

end CategoryTheory.RibbonCategory.LyubashenkoEnd
