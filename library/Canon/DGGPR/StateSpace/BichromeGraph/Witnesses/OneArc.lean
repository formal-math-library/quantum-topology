import Canon.Lemmas.DGGPR.Bichrome.OneCycle
import Canon.Lemmas.RibbonDiagram.DrawnParts
import Canon.Lemmas.RibbonGraph.Deformation

/-!
# Values of bichrome graphs with one red cycle

A graph with one pair of red ends beside a blue strand gives a closed bichrome graph with one red
cycle. Its value is read off the Reshetikhin–Turaev values of the graph for all labels.

## Main results

* `Supplements.isPathConnected_platTrace`: the red arc is connected.
* `Supplements.recolour_platTrace`: the closed graph with other colours.
* `Supplements.isGraphValueAt_of_hangs`: the value.
-/

open CategoryTheory DGGPR MonoidalCategory RibbonDiagramB RibbonGraphB Set

universe w v' u' v u

noncomputable section

namespace Supplements

section Colours

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- When all points of the colour `R` are joined to the bottom, the little arc makes them one
cycle. -/
theorem isPathConnected_platTrace {R V : C} (hV : V ≠ R)
    {T : RibbonDiagramB C (Lyubashenko.bottomRow 1 (fun _ => R) V) (.of (V, true))}
    (hT : Hangs R ∅ false T) : IsPathConnected (shade R ∅ (platTrace T).figure) := by
  have hv : ∀ b, R ∉ endColours (.of (V, b)) := fun b => notMem_of hV
  refine isPathConnected_comp_right (shade_cup_eq_empty hV) (isPathConnected_comp
    (isPathConnected_tensor_left (isPathConnected_comp (isPathConnected_comp
      (isPathConnected_comp_right ?_ (isPathConnected_tensor_left isPathConnected_nestedCup
        (shade_id_eq_empty (hv true)))) hT) (hangs_twist _ _)) (shade_id_eq_empty (hv false)))
      ((hangs_crossing _ _ _).comp (hangs_cap V)))
  exact (hangs_struct _ false).shade_eq_empty (face_eq_empty (hv true) _)

/-- The closed graph with other colours. -/
theorem recolour_platTrace {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C']
    [RightRigidCategory C'] (φ : C' → C) (ψ : Arrow C' → Arrow C) {R V : C'}
    {T : RibbonDiagramB C (Lyubashenko.bottomRow 1 (fun _ => φ R) (φ V)) (.of (φ V, true))}
    {T' : RibbonDiagramB C' (Lyubashenko.bottomRow 1 (fun _ => R) V) (.of (V, true))}
    (h : T.figure = recolour φ ψ T'.figure) :
    (platTrace T).figure = recolour φ ψ (platTrace T').figure :=
  recolour_comp (recolour_cup φ ψ V) (recolour_comp (recolour_tensor (recolour_comp
    (recolour_comp (recolour_comp (recolour_struct φ ψ (X := .of (V, true))
      (Y := .tensor .unit (.of (V, true))) (λ_ (FreeMonoidalCategory.of (φ V, true))).inv (λ_ _).inv)
        (recolour_tensor (recolour_nestedCup φ ψ R) (recolour_id φ ψ (.of (V, true))))) h)
          (recolour_twist φ ψ (.of (V, true)))) (recolour_id φ ψ (.of (V, false))))
            (recolour_comp (recolour_crossing φ ψ (.of (V, true)) (.of (V, false)))
              (recolour_cap φ ψ V)))

end Colours

section Value

open BichromeColour

variable {C : Type u} [Category.{v} C] [Nontrivial C] [MonoidalCategory C] [RigidCategory C]
  [Preadditive C] [BraidedCategory C] (k : Type w) [Field k] [Linear k C]

/-- **The value of a bichrome graph with one red cycle**: the graph `T` with one pair of red ends
closes up to `G`, and its Reshetikhin–Turaev values for the labels `Y` are `f ∘ (i_Y ⊗ V)`. -/
theorem isGraphValueAt_of_hangs {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hΛ : Lyubashenko.IsNonzeroIntegral hF Λ) {V : C} (hV : isProjective C V)
    {T : RibbonDiagramB (BichromeColour C) (Lyubashenko.bottomRow 1 (fun _ => red C) (blue V))
      (.of (blue V, true))} (hT : Hangs (red C) ∅ false T)
    {T' : ∀ Y : C, RibbonDiagramB C (Lyubashenko.bottomRow 1 (fun _ => Y) V) (.of (V, true))}
    (hT' : ∀ Y, (T' Y).figure = recolour (fun c : BichromeColour C => c.obj ⟨Y⟩)
      (fun f => Arrow.mk (f.hom.app ⟨Y⟩)) T.figure)
    {D G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}
    (hD : D.figure = (platTrace T).figure) (hB : IsBichrome i D) (hG : IsBichrome i G)
    (h : D.IsDeformableTo G) {f : F ⊗ V ⟶ V}
    (hf : ∀ Y, (TensorCat.toRightCoendLeg i Y ▷ V) ≫ f = RibbonDiagramB.eval θ (T' Y)) :
    IsGraphValueAt k θ hF Λ t G V (t ⟨V, hV⟩ ((λ_ V).inv ≫ Λ ▷ V ≫ f)) := by
  refine ⟨ht, hΛ, hG, 1, T, hV, fun _ => redPart D.figure, (ρ_ F).hom ▷ V ≫ f, ⟨D, hD, h⟩,
    hD ▸ areCycles_redPart (isPathConnected_redPart ?_).isConnected,
    fun X => ⟨T' (X 0), ?_, ?_⟩, ?_⟩
  · rw [hD]
    exact isPathConnected_platTrace (red_ne_blue V).symm hT
  · obtain ⟨Y, rfl⟩ : ∃ Y, X = fun _ => Y :=
      ⟨X 0, funext fun j => congrArg X (Subsingleton.elim j 0)⟩
    obtain ⟨D', hD'⟩ : ∃ D' : Diagram (Boundary.empty : Boundary C) Boundary.empty,
        D'.figure = (platTrace (T' Y)).figure := (platTrace (T' Y)).isDrawn
    refine hD' ▸ hD ▸ isLabelled_redPart hB Y ?_
    rw [hD', hD]
    exact recolour_platTrace (fun c : BichromeColour C => c.obj ⟨Y⟩)
      (fun f => Arrow.mk (f.hom.app ⟨Y⟩)) (R := red C) (V := blue V) (hT' Y)
  · refine Eq.trans ?_ (hf (X 0))
    have h : ∀ {A : C} (a : A ⟶ F), ((a ⊗ₘ (λ_ V).inv) ≫ (α_ F (𝟙_ C) V).inv) ≫
        (ρ_ F).hom ▷ V ≫ f = a ▷ V ≫ f := fun a => by simp [MonoidalCategory.tensorHom_def]
    exact h _
  · refine congrArg (t ⟨V, hV⟩) ?_
    show (λ_ V).inv ≫ ((λ_ (𝟙_ C)).inv ≫ (Λ ⊗ₘ 𝟙 (𝟙_ C))) ▷ V ≫ (ρ_ F).hom ▷ V ≫ f = _
    rw [← comp_whiskerRight_assoc]
    simp

end Value

end Supplements

end
