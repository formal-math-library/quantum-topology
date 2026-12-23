import Canon.Lemmas.DGGPR.Bichrome.DeformedFamilies

/-!
# Values of bichrome graphs from graphs with families as colours

The colours of a closed ribbon graph `E` may be families, which give the colours of a bichrome graph
`G` and, for all labels of its red cycles, those of the graph with these labels. A cut graph with the
same property that presents `E` gives a value of `G`.

## Main results

* `Supplements.Bichrome.isGraphValueAt_of_isPresentedBy`
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR DGGPR.BichromeColour
open LatticeConjectures.Skein (IsStrictOnObjects figure_mapColours mapSpaceFigure)
open Lyubashenko (bottomRow bottomLegs powPoint IsNonzeroIntegral)

universe w v u v' u'

noncomputable section

namespace Supplements.Bichrome

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  {K : Type u'} [Category.{v'} K] [MonoidalCategory K] [RightRigidCategory K]

/-- **A value of a bichrome graph** `G` from a graph `E` that gives `G` and all its labelled graphs:
`E` is presented by `P`, and cut graphs close up to what `P` gives in this way. -/
theorem isGraphValueAt_of_isPresentedBy (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hΛ : IsNonzeroIntegral hF Λ) {S : K ⥤ BichromeColour C} (hS : IsStrictOnObjects S) {n : ℕ}
    {R : (Fin n → C) → K ⥤ C} (hR : ∀ X, IsStrictOnObjects (R X))
    {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}
    (hG : IsBichrome i G) {Z : Fin n → Set (ℝ × ℝ × ℝ)} (hZ : AreCycles G.figure Z)
    {E : Diagram (Boundary.empty : Boundary K) Boundary.empty}
    (hE : G.figure = mapSpaceFigure S E.figure)
    (hX : ∀ X, IsLabelled G.figure Z X (mapSpaceFigure (R X) E.figure))
    {P : RibbonDiagramB K FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hP : E.IsPresentedBy P) {V : C} (hV : isProjective C V)
    {T : RibbonDiagramB (BichromeColour C) (bottomRow n (fun _ => red C) (blue V))
      (.of (blue V, true))} (hT : (platTrace T).figure = mapSpaceFigure S P.figure)
    {T' : ∀ X : Fin n → C, RibbonDiagramB C (bottomRow n X V) (.of (V, true))}
    (hT' : ∀ X, (platTrace (T' X)).figure = mapSpaceFigure (R X) P.figure)
    {f : BraidRep.tensorPow F n ⊗ V ⟶ V}
    (hf : ∀ X, bottomLegs i n X V ≫ f = RibbonDiagramB.eval θ (T' X)) :
    IsGraphValueAt k θ hF Λ t G V (t ⟨V, hV⟩ ((λ_ V).inv ≫ (powPoint Λ n ▷ V) ≫ f)) := by
  obtain ⟨D, hD, hDE⟩ := hP
  have hR' : ∀ X (E : Diagram (Boundary.empty : Boundary K) Boundary.empty),
      (mapClosed (hR X) E).figure = mapSpaceFigure (R X) E.figure := fun X E =>
    figure_mapColours _ _ _ E
  have hG' : G.figure = (mapClosed hS E).figure := hE.trans (figure_mapColours _ _ _ _).symm
  have hD' : (mapClosed hS D).figure = (platTrace T).figure :=
    (figure_mapColours _ _ _ _).trans ((congrArg (mapSpaceFigure S) hD).trans hT.symm)
  obtain ⟨-, Z', hZ', hX'⟩ := exists_isLabelled_mapColours hS hR (Relation.EqvGen.symm _ _ hDE)
    ⟨isBichrome_of_figure_eq hG' hG, Z, hG' ▸ hZ, fun X => hR' X E ▸ hG' ▸ hX X⟩
  refine ⟨ht, hΛ, hG, n, T, hV, Z', f, ⟨mapClosed hS D, hD', ?_⟩, hD' ▸ hZ',
    fun X => ⟨T' X, ?_, hf X⟩, rfl⟩
  · exact (FurtherNotions.KirbyPlug.isDeformableTo_mapColours hS _ _ hDE).trans
      (Diagram.isDeformableTo_of_figure_eq hG'.symm)
  · rw [← hD', hT', ← hD, ← hR']
    exact hX' X

end Supplements.Bichrome

end
