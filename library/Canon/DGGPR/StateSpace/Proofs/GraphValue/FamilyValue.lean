import Canon.DGGPR.StateSpace.Proofs.RedToBlue.Relabel
import Canon.Lemmas.DGGPR.Bichrome.FamilyValue
import Canon.Lemmas.DGGPR.Bichrome.PlatFigure

/-!
# Values of bichrome graphs from cut graphs of families

A bichrome graph and its labelled graphs come from one closed graph, whose colours are families of
`N` labels. A cut graph of families that presents it gives a value of the bichrome graph.

## Main results

* `Supplements.isGraphValueAt_of_families`
-/

open CategoryTheory MonoidalCategory RibbonGraphB DGGPR
open Lyubashenko (bottomRow bottomLegs powPoint IsNonzeroIntegral)
open LatticeConjectures.Skein (mapSpaceFigure)

universe w v u

noncomputable section

namespace Supplements

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}

/-- **A value of a bichrome graph** from a closed graph of families and a cut graph `T` of families
that presents it: at the labels `s Y` the closed graph is the bichrome graph with the label `Y` on
all red cycles, and at the labels `r x` it has the labels `x`. -/
theorem isGraphValueAt_of_families (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hΛ : IsNonzeroIntegral hF Λ)
    {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}
    (hG : IsBichrome i G) {n N : ℕ} {Z : Fin n → Set (ℝ × ℝ × ℝ)} (hZ : AreCycles G.figure Z)
    {E : Diagram (Boundary.empty : Boundary (LabelColour (Fin N) C)) Boundary.empty}
    {s : C → Fin N → C} (hE : G.figure = mapSpaceFigure (relabel s) E.figure)
    {r : (Fin n → C) → Fin N → C} (hr : ∀ x, IsLabelled G.figure Z x
      (mapSpaceFigure ((evaluation (Discrete (Fin N → C)) C).obj ⟨r x⟩) E.figure))
    {V : C} (hV : isProjective C V) {X : Fin n → LabelColour (Fin N) C}
    (hX : ∀ j, (relabel s).obj (X j) = BichromeColour.red C) (hXr : ∀ x j, (X j).obj ⟨r x⟩ = x j)
    {T : RibbonDiagramB (LabelColour (Fin N) C) (bottomRow n X (LabelColour.blue V))
      (.of (LabelColour.blue V, true))} (hT : E.IsPresentedBy (platTrace T))
    {T' : ∀ x : Fin n → C, RibbonDiagramB C (bottomRow n x V) (.of (V, true))}
    (hT' : ∀ x, (T' x).figure =
      mapSpaceFigure ((evaluation (Discrete (Fin N → C)) C).obj ⟨r x⟩) T.figure)
    {f : BraidRep.tensorPow F n ⊗ V ⟶ V}
    (hf : ∀ x, bottomLegs i n x V ≫ f = RibbonDiagramB.eval θ (T' x)) :
    IsGraphValueAt k θ hF Λ t G V (t ⟨V, hV⟩ ((λ_ V).inv ≫ (powPoint Λ n ▷ V) ≫ f)) := by
  obtain ⟨T₀, hT₀⟩ := exists_cutGraph_figure_eq (isStrictOnObjects_relabel s)
    (X := fun _ => BichromeColour.red C) (V := BichromeColour.blue V) (fun j => (hX j).symm) rfl T
  exact Bichrome.isGraphValueAt_of_isPresentedBy ht hΛ (isStrictOnObjects_relabel s)
    (R := fun x => (evaluation (Discrete (Fin N → C)) C).obj ⟨r x⟩)
    (fun x => AreCycles.isStrictOnObjects_evaluation (r x)) hG hZ hE hr hT hV (T := T₀)
    (figure_platTrace (φ := (relabel s).obj) (ψ := (relabel s).mapArrow.obj) (X' := X)
      (V' := LabelColour.blue V) (fun j => (hX j).symm) rfl hT₀)
    (fun x => figure_platTrace (φ := ((evaluation (Discrete (Fin N → C)) C).obj ⟨r x⟩).obj)
      (ψ := ((evaluation (Discrete (Fin N → C)) C).obj ⟨r x⟩).mapArrow.obj) (X' := X)
      (V' := LabelColour.blue V) (fun j => (hXr x j).symm) rfl (hT' x)) hf

end Supplements

end
