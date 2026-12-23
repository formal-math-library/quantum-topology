import Canon.Lemmas.DGGPR.Bichrome.Deformed

/-!
# Values of bichrome graphs in space

A value of a closed bichrome graph comes from a cut graph that closes up to a deformation of it. So
its labelled graphs are deformations of closed cut graphs too, and deformable graphs have the same
values.

## Main results

* `Supplements.Bichrome.exists_isPresentedBy_of_isGraphValueAt`: the labelled graphs.
* `Supplements.Bichrome.isGraphValueAt_of_isDeformableTo`: **deformable bichrome graphs have the
  same values**.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR
open Lyubashenko (bottomRow bottomLegs powPoint)

universe w v u

noncomputable section

namespace Supplements.Bichrome

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {V : C} {x : k}
  {G G' : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}

/-- **Deformable bichrome graphs have the same values.** -/
theorem isGraphValueAt_of_isDeformableTo (h : IsGraphValueAt k θ hF Λ t G V x)
    (hG : G.IsDeformableTo G') : IsGraphValueAt k θ hF Λ t G' V x := by
  obtain ⟨ht, hΛ, hb, n, T, hV, Z, f, ⟨D, hD, hDG⟩, h⟩ := h
  obtain ⟨m, W, hW⟩ := exists_areCycles G
  exact ⟨ht, hΛ, (exists_isLabelled_of_isDeformableTo hb hG hW).1, n, T, hV, Z, f,
    ⟨D, hD, hDG.trans hG⟩, h⟩

/-- **The labelled graphs of a bichrome graph with a value** are deformations of closed cut graphs,
with one morphism `f` for all labels. -/
theorem exists_isPresentedBy_of_isGraphValueAt (h : IsGraphValueAt k θ hF Λ t G V x) :
    ∃ (n : ℕ) (Z : Fin n → Set (ℝ × ℝ × ℝ)) (hV : isProjective C V)
      (T : ∀ X : Fin n → C, RibbonDiagramB C (bottomRow n X V) (.of (V, true)))
      (f : BraidRep.tensorPow F n ⊗ V ⟶ V),
      AreCycles G.figure Z ∧
      (∀ X, ∃ G' : Diagram (Boundary.empty : Boundary C) Boundary.empty,
        IsLabelled G.figure Z X G'.figure ∧ G'.IsPresentedBy (platTrace (T X))) ∧
      (∀ X, bottomLegs i n X V ≫ f = RibbonDiagramB.eval θ (T X)) ∧
      t ⟨V, hV⟩ ((λ_ V).inv ≫ (powPoint Λ n ▷ V) ≫ f) = x := by
  obtain ⟨-, -, hG, n, T, hV, Z, f, ⟨D, hD, hDG⟩, hZ, hT, hx⟩ := h
  choose T' hT' hf using hT
  obtain ⟨m, W, hW⟩ := exists_areCycles G
  obtain ⟨-, Z', hZ', hl⟩ := exists_isLabelled_of_isDeformableTo
    (exists_isLabelled_of_isDeformableTo hG hDG.symm hW).1 hDG (hD ▸ hZ)
  refine ⟨n, Z', hV, T', f, hZ', fun X => ?_, hf, hx⟩
  obtain ⟨E, hE⟩ := RibbonDiagramB.isDrawn (platTrace (T' X))
  obtain ⟨G', hG', hEG⟩ := hl X E (hE ▸ hD ▸ hT' X)
  exact ⟨G', hG', E, hE, hEG⟩

end Supplements.Bichrome

end
