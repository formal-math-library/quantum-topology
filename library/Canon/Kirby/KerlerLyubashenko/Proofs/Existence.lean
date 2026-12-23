/-
The Kerler–Lyubashenko functor of a normalised pair of the end.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.ContractionData
import Canon.Kirby.KerlerLyubashenko.Proofs.HandlebodyOps
import Canon.Kirby.KerlerLyubashenko.Proofs.ValueCoproduct
import Canon.Kirby.KerlerLyubashenko.Proofs.ValueHandles
import Canon.Kirby.KerlerLyubashenko.Proofs.ValueProduct
import Canon.Kirby.KerlerLyubashenko.Proofs.ValueRuleData

/-!
# Existence of the functor of a pair

A two-sided integral and a two-sided cointegral of the end with value one give a braided monoidal
functor on 4-dimensional 2-handlebodies taking the object `1` to the end and its structure
morphisms to those of the end.

## Main results

* `Kirby.exists_kerlerLyubashenko_of_isTwoSidedIntegral`: the functor.
-/

universe w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Kirby

open KL in
/-- The functor of a normalised integral and cointegral of the end. -/
theorem exists_kerlerLyubashenko_of_isTwoSidedIntegral
    (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFiniteTensorCategory k C] [BraidedCategory C] [RightRigidCategory C]
    [RibbonCategory C] {E : RibbonCategory.LyubashenkoEnd C} {l : E.obj ⟶ 𝟙_ C}
    {L : 𝟙_ C ⟶ E.obj} (hl : E.IsTwoSidedIntegral l) (hL : E.IsTwoSidedCointegral L)
    (hLl : L ≫ l = 𝟙 (𝟙_ C)) :
    ∃ (J : HandlebodyCat ⥤ C) (_ : J.Braided), IsKerlerLyubashenko J E l L := by
  let _ := otherRibbonCategory C
  obtain ⟨F, j, α, h, φ, e, hj, habs, hrev, hφ, hh, hturn, hLπ, h8, h9⟩ :=
    exists_contractionData k E hl hL hLl
  have R : ValueRule j α h := valueRule_of_data hj habs hrev hφ hh hturn
  have hleg : ∀ (X : C) {Z : C} (f : F ⟶ Z), legU j X ≫ f =
      (Canon.RibbonCategory.twist X).hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ j X ≫ f := fun X Z f
          => by
    simp [legU, legIso]
  have h8' := fun X Y => (hleg X (e.inv ≫ E.π Y)).trans (h8 X Y)
  have h9' := fun X => (hleg X (e.inv ≫ l)).trans (h9 X)
  have hψ := actOn_eq_hom hj e h8' R
  exact (isAssembly_handleVal R hrev).exists_kerlerLyubashenko e hl hL hLl
    { mul := handleVal_ofDiagram R (isValue_mul hj e R hψ h8')
      unit := handleVal_ofDiagram R (R.isValue_idDiagram_comp (isValue_unit hj e hψ))
      comul := handleVal_ofDiagram R (R.isValue_idDiagram_comp (isValue_comul hj e hψ h8'))
      counit := handleVal_ofDiagram R (R.isValue_idDiagram_comp (isValue_counit hj e h8'))
      antipode := handleVal_ofDiagram R
        (R.isValue_idDiagram_comp (isValue_antipode hj e hrev h8' L hLπ hturn))
      ribbon := handleVal_ofDiagram R
        (R.isValue_idDiagram_comp (isValue_ribbon hj e hψ fun _ => rfl))
      integral := handleVal_ofDiagram R (R.isValue_idDiagram_comp (isValue_integral hj e l h9'))
      cointegral := handleVal_ofDiagram R
        (R.isValue_idDiagram_comp (isValue_cointegral hj e hψ L hLπ hturn)) }

end Kirby
