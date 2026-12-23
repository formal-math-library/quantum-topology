/-
Cut values at the Kirby colour and the categorical trace.
-/
import Canon.Lemmas.RibbonDiagram.DeformationMoves
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.TensorCat.PremodularFamily
import Canon.Lyubashenko.RenormalizedInvariant

/-!
# Cut values at the Kirby colour

When the element of the coend is a combination of coevaluations and the linear forms are the
categorical traces, the number of a cut of a framed link with a graph is the same combination of
the Reshetikhin–Turaev values of the graphs with coloured components.

## Main definitions

* `DefectTQFT.RT.kirbyPoint`: a combination of the legs at the coevaluations.

## Main results

* `DefectTQFT.RT.eval_eq_of_isPresentedBy`: recoloured presentations have one value.
* `DefectTQFT.RT.cutValue_eq_kirbySum`: a cut value is the weighted sum over the colours.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe w v u

namespace DefectTQFT.RT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Presented

variable [RightRigidCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Recolourings of one diagram by the same colours are deformable into each other, so the
expressions that present them have one Reshetikhin–Turaev value. -/
theorem eval_eq_of_isPresentedBy (hθ : TensorCat.IsRibbon θ) {n : ℕ}
    {G G₁ G₂ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty}
    {κ : Fin n → Fin G.graph.ribbons} {X : Fin n → C}
    (h₁ : G.IsRecolouring κ X G₁) (h₂ : G.IsRecolouring κ X G₂)
    {E₁ E₂ : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hE₁ : G₁.IsPresentedBy E₁) (hE₂ : G₂.IsPresentedBy E₂) :
    RibbonDiagramB.eval θ E₁ = RibbonDiagramB.eval θ E₂ := by
  obtain ⟨D₁, hD₁, hd₁⟩ := hE₁
  obtain ⟨D₂, hD₂, hd₂⟩ := hE₂
  refine RibbonDiagramB.eval_eq_of_isotopic hθ
    (RibbonDiagramB.isotopicB_of_isDeformableTo hθ hD₁ hD₂ ?_)
  exact hd₁.trans ((RibbonGraphB.Diagram.isDeformableTo_of_figure_eq
    (Prod.ext (h₁.2.trans h₂.2.symm) (h₁.1.trans h₂.1.symm))).trans hd₂.symm)

end Presented

variable [RigidCategory C] [BraidedCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  (θ : 𝟭 C ≅ 𝟭 C) {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) {ι : Type*} [Fintype ι]

/-- The morphism of a little arc of colour `X`, directed down and up. -/
def arcMorphism (X : C) : 𝟙_ C ⟶ (Xᘁ : C) ⊗ X :=
  RibbonDiagramB.eval θ (RibbonDiagramB.nestedCup (FreeMonoidalCategory.of ((X, false) : C × Bool)))

/-- The combination with weights `d a` of the little arcs of the colours `S a` followed by the
legs of the coend. -/
def kirbyPoint (S : ι → C) (d : ι → k) : 𝟙_ C ⟶ F :=
  ∑ a, d a • (arcMorphism θ (S a) ≫ TensorCat.toRightCoendLeg i (S a))

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The morphism of the bottom arcs, on the colour of the strand. -/
def arcsMorphism (n : ℕ) (X : Fin n → C) (V : C) :
    V ⟶ RibbonDiagramB.obj (Lyubashenko.bottomRow n X V) :=
  RibbonDiagramB.eval θ (Lyubashenko.bottomArcs n X V)

/-- The power of `kirbyPoint` beside a strand is the combination of the bottom arcs followed by
the legs of the bottom row. -/
theorem powPoint_kirbyPoint (S : ι → C) (d : ι → k) (V : C) : ∀ n : ℕ,
    (λ_ V).inv ≫ Lyubashenko.powPoint (kirbyPoint θ i S d) n ▷ V =
      ∑ col : Fin n → ι, (∏ j, d (col j)) •
        (arcsMorphism θ n (fun j => S (col j)) V ≫
          Lyubashenko.bottomLegs i n (fun j => S (col j)) V)
  | 0 => by
    rw [Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
    show (λ_ V).inv ≫ 𝟙 (𝟙_ C) ▷ V = 𝟙 V ≫ (λ_ V).inv
    simp
  | n + 1 => by
    have h : ∀ {A B : C} (a : 𝟙_ C ⟶ A) (b : 𝟙_ C ⟶ B),
        (λ_ V).inv ≫ ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b)) ▷ V =
          (λ_ V).inv ≫ (a ⊗ₘ ((λ_ V).inv ≫ b ▷ V)) ≫ (α_ A B V).inv := fun a b => by
      monoidal
    refine Eq.trans (h _ _) ?_
    rw [powPoint_kirbyPoint S d V n,
      ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) => ι), Fintype.sum_prod_type]
    simp only [kirbyPoint, sum_tensor, tensor_sum, Preadditive.comp_sum, Preadditive.sum_comp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun col _ => ?_
    rw [Fin.prod_univ_succ]
    have hsm : ∀ {A B A' B' : C} (r r' : k) (f : A ⟶ B) (g : A' ⟶ B'),
        (r • f) ⊗ₘ (r' • g) = (r * r') • (f ⊗ₘ g) := fun r r' f g => by
      rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
        MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, hsm, Linear.smul_comp,
      Linear.comp_smul]
    congr 1
    rw [← tensorHom_comp_tensorHom]
    simp only [Category.assoc]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rfl

variable {θ i}

/-- **A cut value is the weighted sum over the colours of the Reshetikhin–Turaev values**, for a
combination of little arcs and the categorical trace. -/
theorem cutValue_eq_kirbySum (hθ : TensorCat.IsRibbon θ)
    (h1 : Function.Bijective (algebraMap k (End (𝟙_ C)))) {hF : TensorCat.IsDualCoend (𝟭 C) F i}
    {S : ι → C} {d : ι → k}
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ∀ P f, t P f = TensorCat.endScalar k (TensorCat.ribbonTrace θ f))
    {G : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty} {n : ℕ} {κ : Fin n → Fin G.graph.ribbons} {V : C} {x : k}
    (hx : Lyubashenko.IsCutValueAt k θ hF (kirbyPoint θ i S d) t G κ V x)
    {E : (Fin n → ι) → RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hE : ∀ col, ∃ G', G.IsRecolouring κ (fun j => S (col j)) G' ∧ G'.IsPresentedBy (E col))
    {c : (Fin n → ι) → k} (hc : ∀ col, RibbonDiagramB.eval θ (E col) = c col • 𝟙 (𝟙_ C)) :
    x = ∑ col, (∏ j, d (col j)) * c col := by
  obtain ⟨-, -, hV, T, f, hT, hf, rfl⟩ := hx
  rw [← Category.assoc, powPoint_kirbyPoint, Preadditive.sum_comp, map_sum]
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [Linear.smul_comp, map_smul, smul_eq_mul, Category.assoc, hf, ht]
  congr 1
  obtain ⟨G₁, h₁, hE₁⟩ := hT fun j => S (col j)
  obtain ⟨G₂, h₂, hE₂⟩ := hE col
  have key := eval_eq_of_isPresentedBy hθ h₁ h₂ hE₁ hE₂
  rw [hc col, RibbonDiagramB.eval_closure] at key
  have htr : TensorCat.ribbonTrace θ
      (RibbonDiagramB.eval θ ((Lyubashenko.bottomArcs n (fun j => S (col j)) V).comp
        (T fun j => S (col j)))) = c col • 𝟙 (𝟙_ C) := by
    rw [TensorCat.ribbonTrace_eq_braiding_comp_evaluation]
    exact key
  exact (congrArg (TensorCat.endScalar k) htr).trans
    (TensorCat.endScalar_smul_id k (fun h => absurd
      (h1.1 (by rw [map_one, map_zero]; exact h)) one_ne_zero) _)

end DefectTQFT.RT
