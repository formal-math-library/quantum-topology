/-
Good monoidal infinity-categories have good relative tensor products.
-/
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.SiftedDelta
import Canon.InfinityCat.GoodMonoidal
import Canon.InfinityCat.RelativeTensor
import Canon.Lemmas.FoundationalLemmas.GoodTypes.PreservesEquivalent
import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.JointPreservation
import Canon.Lemmas.InfinityCat.MonoidalTensorExists

/-!
# Relative tensor products in good monoidal infinity-categories

A monoidal infinity-category is good in the sense of Lurie when it has the colimits of the small
sifted shapes and its tensor product preserves them. This is the usual condition under which
bimodules have relative tensor products. It implies the condition of Haugseng, which asks for the
colimits of two-sided bar constructions alone.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace Checks.GoodRelativeTensor

/-- Tensoring with two functors is the tensor product applied to this pair of functors. -/
theorem areNaturallyEquivalent_lift_comp {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
      (deltaUnderlying 1 p : SSet.{u})} (hT : IsMonoidalProduct p T)
    {A B G : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p}
    (hG : IsBinaryTensor p A B G) : AreNaturallyEquivalent G (lift A B ≫ T) := by
  obtain ⟨hp, F₀, F₁, D, E, h₀, h₁, hD, hη, -, hT⟩ := hT
  obtain ⟨F, M, L, hF, hM, rfl, hA, hB⟩ := hG
  have hc := hp.isCoCartesianFibration
  have := hc.1
  have e₀ := (((h₀.areNaturallyEquivalent hc rfl (hF 0)).comp_left L).trans hA).prod_lift
    (((h₁.areNaturallyEquivalent hc rfl (hF 1)).comp_left L).trans hB)
  have e₁ := (hη.comp_left L).comp_right D
  have e₂ := e₀.comp_right (E ≫ D)
  have e₃ := hT.comp_left (lift A B)
  have e₄ := (hM.areNaturallyEquivalent hc rfl hD).comp_left L
  simp only [Category.assoc, Category.comp_id] at e₁
  rw [← comp_lift, Category.assoc] at e₂
  exact e₄.trans (e₁.trans (e₂.trans e₃))

/-- **Good monoidal infinity-categories.** If a monoidal infinity-category has the colimits of the
small sifted shapes and its tensor product preserves them, then it has good relative tensor
products. -/
theorem hasGoodRelativeTensorProducts_of_isGoodMonoidal {C : SSet.{u + 1}}
    {p : C ⟶ NDelta.{u + 1} 1} (hp : IsGoodMonoidal p) : HasGoodRelativeTensorProducts p := by
  have := hp.1.isCoCartesianFibration.1
  have hs := isSifted_nDelta.{u} 1
  obtain ⟨hc, hT⟩ := hp.2 _ (small_nDelta 1) hs
  obtain ⟨T, hT'⟩ := hp.1.exists_isMonoidalProduct
  have h := (FoundationalLemmas.preservesColimitsOfShape_tensor_iff_of_isSifted hs hc hc hc T).1
    (hT T hT')
  refine ⟨hp.1, fun A d G _ _ _ _ => ⟨hc d, fun c x y S _ hcol hS => ?_⟩⟩
  rcases hS with hS | hS
  · exact (FoundationalLemmas.GoodTypes.preservesColimitsOfShape_iff_of_areNaturallyEquivalent
      (areNaturallyEquivalent_lift_comp hT' hS)).2 (h.1 y) c x hcol
  · exact (FoundationalLemmas.GoodTypes.preservesColimitsOfShape_iff_of_areNaturallyEquivalent
      (areNaturallyEquivalent_lift_comp hT' hS)).2 (h.2 y) c x hcol

end Checks.GoodRelativeTensor
