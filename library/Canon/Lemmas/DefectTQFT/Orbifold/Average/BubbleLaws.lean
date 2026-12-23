/-
The loop of the line around the vertices of a special orbifold datum.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Loop
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleAverage
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Laws

/-!
# Two lines between two vertices

Looping the second of two lines between `α` and `ᾱ` frees the first one from what happens
between the vertices: the law of the bent vertices in the form the averaging of morphisms needs.

* `DefectTQFT.SpecialOrbifoldDatum.bubbleWeight_eq`: the weight of a bubble on a line.
* `DefectTQFT.SpecialOrbifoldDatum.around_contraction`: a loop around bent contracted actions.
* `DefectTQFT.SpecialOrbifoldDatum.loopPair_alpha`: the law.
* `DefectTQFT.SpecialOrbifoldDatum.loopPair_vertex`: the same for the weighted vertices.
-/

universe w v u

noncomputable section

namespace DefectTQFT.SpecialOrbifoldDatum

open CategoryTheory MonoidalCategory MonObj ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The weight of a bubble: `ψ⁻²` on the left and `ψ²` on both sheets. -/
theorem bubbleWeight_eq :
    D.bubbleWeight = D.weightLeftInv ≫ D.weightAt 0 ≫ D.weightAt 1 := by
  have hc : (D.sheetWeight 0).hom ≫ (D.sheetWeight 1).hom =
      (D.sheetWeight 1).hom ≫ (D.sheetWeight 0).hom :=
    actRightBy_naturality (D.actAt_sheetWeight 1 0) _
  simp only [bubbleWeight, sheetsWeight, weightLeftInv, weightAt, SpecialOrbifoldDatum.leftWeight,
    SpecialOrbifoldDatum.sheetWeight, Category.assoc] at hc ⊢
  rw [reassoc_of% hc, hc, reassoc_of% hc, reassoc_of% hc]

/-- Two elements on the left of a line commute with an element on a sheet. -/
theorem actLeftBy_actAtBy_comm (i : Fin 2) (f g : D.A ⟶ D.A) :
    actLeftBy D.bimodule.actLeft f ≫ actRightBy (D.actAt i) g =
      actRightBy (D.actAt i) g ≫ actLeftBy D.bimodule.actLeft f :=
  (actRightBy_naturality (actLeftBy_actRight (D.actLeft_actAt i) f) g).symm

/-- The square of the left weight is linear on the left. -/
theorem actLeft_weightLeft : D.A ◁ D.weightLeft ≫ D.bimodule.actLeft =
    D.bimodule.actLeft ≫ D.weightLeft := by
  rw [weightLeft_eq]
  exact whiskerLeft_actLeftBy D.bimodule.mul_actLeft
    (D.isCentralEnd_psi.comp D.isCentralEnd_psi).mul_left
    (D.isCentralEnd_psi.comp D.isCentralEnd_psi).mul_right

/-- So is its inverse. -/
theorem actLeft_weightLeftInv : D.A ◁ D.weightLeftInv ≫ D.bimodule.actLeft =
    D.bimodule.actLeft ≫ D.weightLeftInv := by
  rw [weightLeftInv_eq]
  exact whiskerLeft_actLeftBy D.bimodule.mul_actLeft
    (D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv).mul_left
    (D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv).mul_right

/-- The weight of a sheet is linear on the left. -/
theorem actLeft_weightAt (i : Fin 2) : D.A ◁ D.weightAt i ≫ D.bimodule.actLeft =
    D.bimodule.actLeft ≫ D.weightAt i := by
  rw [weightAt_eq]
  exact actRightBy_actLeft (D.actLeft_actAt i) _

/-- The weight of a bubble is linear on the left. -/
theorem actLeft_bubbleWeight : D.A ◁ D.bubbleWeight ≫ D.bimodule.actLeft =
    D.bimodule.actLeft ≫ D.bubbleWeight := by
  simp only [bubbleWeight_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [D.actLeft_weightAt, reassoc_of% D.actLeft_weightAt, reassoc_of% D.actLeft_weightLeftInv]

/-- The left inverse weight commutes with the weight of a sheet. -/
theorem weightLeftInv_sheetWeight (i : Fin 2) :
    D.weightLeftInv ≫ (D.sheetWeight i).hom = (D.sheetWeight i).hom ≫ D.weightLeftInv := by
  rw [weightLeftInv_eq]
  exact D.actLeftBy_actAtBy_comm i _ _

/-- The weights of two sheets commute. -/
theorem sheetWeight_comm (i j : Fin 2) : (D.sheetWeight i).hom ≫ (D.sheetWeight j).hom =
    (D.sheetWeight j).hom ≫ (D.sheetWeight i).hom :=
  (actRightBy_naturality (D.actAt_sheetWeight j i) _)

/-- The square of the weight of a sheet. -/
theorem weightAt_eq_sheetWeight (i : Fin 2) :
    D.weightAt i = (D.sheetWeight i).hom ≫ (D.sheetWeight i).hom := rfl

/-- The inverse square of the weight of a sheet. -/
theorem weightAtInv_eq_sheetWeight (i : Fin 2) :
    D.weightAtInv i = (D.sheetWeight i).inv ≫ (D.sheetWeight i).inv := rfl

/-- The weight of a sheet left of the other weights of a bubble. -/
theorem sheetWeight_bubble : (D.sheetWeight 1).hom ≫ D.weightLeftInv ≫ D.weightAt 0 ≫
    (D.sheetWeight 1).hom = D.bubbleWeight := by
  simp only [bubbleWeight_eq, weightAt_eq_sheetWeight, Category.assoc]
  rw [← reassoc_of% D.weightLeftInv_sheetWeight 1, reassoc_of% D.sheetWeight_comm 1 0,
    reassoc_of% D.sheetWeight_comm 1 0]

/-- The weights of a bubble with the first sheet on both sides. -/
theorem sheetWeight_zero_bubble : (D.sheetWeight 0).hom ≫ D.weightLeftInv ≫ D.weightAt 1 ≫
    (D.sheetWeight 0).hom = D.bubbleWeight := by
  simp only [bubbleWeight_eq, weightAt_eq_sheetWeight, Category.assoc]
  rw [← reassoc_of% D.weightLeftInv_sheetWeight 0, D.sheetWeight_comm 1 0,
    reassoc_of% D.sheetWeight_comm 1 0]

/-- `α` equalises the actions on the middle region of its source. -/
theorem alpha_isBalanced : IsBalancedPairing (D.actAt 1) D.bimodule.actLeft D.alpha := by
  have e : contraction (D.actAt 1) D.bimodule.actLeft ≫ D.alpha = D.alpha := D.contraction_alpha
  rw [← e]
  exact (contraction_isBalanced (D.actAt_mul 1) D.bimodule.mul_actLeft).comp _

/-- `ᾱ` equalises the actions on the middle region of its source. -/
theorem alphaBar_isBalanced : IsBalancedPairing (D.actAt 0) D.bimodule.actLeft D.alphaBar := by
  have e : contraction (D.actAt 0) D.bimodule.actLeft ≫ D.alphaBar = D.alphaBar :=
    D.contraction_alphaBar
  rw [← e]
  exact (contraction_isBalanced (D.actAt_mul 0) D.bimodule.mul_actLeft).comp _

/-- The weight of a bubble below `α` on its second line. -/
theorem bubbleWeight_alpha : D.T ◁ D.bubbleWeight ≫ D.alpha =
    D.weightAtInv 1 ▷ D.T ≫ D.alpha ≫ D.T ◁ D.weightAt 1 ≫ D.weightAt 1 ▷ D.T := by
  have h2 : D.T ◁ D.weightAt 0 ≫ D.alpha = D.alpha ≫ D.T ◁ D.weightAt 1 := by
    simp only [weightAt_eq_sheetWeight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [D.alpha_sheetWeight_second, reassoc_of% D.alpha_sheetWeight_second]
  have h3 : D.T ◁ D.weightAt 1 ≫ D.alpha = D.alpha ≫ D.weightAt 1 ▷ D.T := by
    simp only [weightAt_eq_sheetWeight, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
      Category.assoc]
    rw [D.alpha_sheetWeight_third, reassoc_of% D.alpha_sheetWeight_third]
  simp only [bubbleWeight_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h3, reassoc_of% h2, weightLeftInv_eq, ← reassoc_of% D.alpha_isBalanced.actRightBy_eq,
    ← weightAtInv_eq]

/-- The weight of a bubble below `ᾱ` on its second line. -/
theorem bubbleWeight_alphaBar : D.T ◁ D.bubbleWeight ≫ D.alphaBar =
    D.weightAtInv 0 ▷ D.T ≫ D.T ◁ D.weightAt 1 ≫ D.alphaBar ≫ D.weightAt 0 ▷ D.T := by
  have h2 : D.T ◁ D.weightAt 0 ≫ D.alphaBar = D.alphaBar ≫ D.weightAt 0 ▷ D.T := by
    have h := actRightBy_naturality D.alphaBar_right_first.symm (D.psi.hom ≫ D.psi.hom)
    rw [actRightBy_actSecondRight, actRightBy_actFirstRight] at h
    rw [weightAt_eq]
    exact h
  have hc : D.weightAt 0 ≫ D.weightAt 1 = D.weightAt 1 ≫ D.weightAt 0 := by
    simp only [weightAt_eq_sheetWeight, Category.assoc]
    rw [reassoc_of% D.sheetWeight_comm 0 1, D.sheetWeight_comm 0 1,
      reassoc_of% D.sheetWeight_comm 0 1, reassoc_of% D.sheetWeight_comm 0 1]
  simp only [bubbleWeight_eq]
  rw [hc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h2, ← MonoidalCategory.whiskerLeft_comp_assoc, weightLeftInv_eq, weightAt_eq,
    D.actLeftBy_actAtBy_comm, MonoidalCategory.whiskerLeft_comp_assoc,
    ← reassoc_of% D.alphaBar_isBalanced.actRightBy_eq, ← whisker_exchange_assoc]
  rw [← weightAt_eq, ← weightAtInv_eq]

section Around

variable {M N : C} {P : BimoduleStructure D.A D.A M} {K : M ⊗ D.T ⟶ N ⊗ D.T}

/-- A loop around bent contracted actions frees the loop, when the loop is balanced. -/
theorem around_contraction
    (hK : IsBalancedPairing P.actRight D.bimodule.actLeft K) :
    around θ K (contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft) =
      contraction P.actRight D.bimodule.actLeft ≫ loop θ K ▷ D.T := by
  simp only [around, contraction, MonoidalCategory.tensorHom_def]
  unfold IsBalancedPairing at hK
  calc
    _ = 𝟙 _ ⊗≫ M ◁ η_ D.T (D.Tᘁ : C) ▷ D.T ⊗≫
        (K ▷ ((D.Tᘁ : C) ⊗ D.T) ≫
          (N ⊗ D.T) ◁ ((D.Tᘁ : C) ◁ ((λ_ D.T).inv ≫ (η[D.A] ≫ Δ[D.A]) ▷ D.T) ⊗≫
            dualActLeft D.bimodule.actLeft ▷ (D.A ⊗ D.T) ≫
              (D.Tᘁ : C) ◁ D.bimodule.actLeft)) ⊗≫
        N ◁ evaluationTwisted θ D.T ▷ D.T ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (η_ D.T (D.Tᘁ : C) ▷ D.T ≫
          (D.T ⊗ (D.Tᘁ : C)) ◁ ((λ_ D.T).inv ≫ (η[D.A] ≫ Δ[D.A]) ▷ D.T)) ⊗≫
        (M ⊗ D.T) ◁ (dualActLeft D.bimodule.actLeft ▷ (D.A ⊗ D.T)) ⊗≫
        ((M ⊗ D.T) ◁ ((D.Tᘁ : C) ◁ D.bimodule.actLeft) ≫ K ▷ ((D.Tᘁ : C) ⊗ D.T)) ⊗≫
        N ◁ evaluationTwisted θ D.T ▷ D.T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ ((λ_ D.T).inv ≫ (η[D.A] ≫ Δ[D.A]) ▷ D.T) ⊗≫
        M ◁ ((η_ D.T (D.Tᘁ : C) ▷ D.A ≫ (α_ D.T (D.Tᘁ : C) D.A).hom ≫
          D.T ◁ dualActLeft D.bimodule.actLeft) ▷ (D.A ⊗ D.T)) ⊗≫
        ((M ⊗ D.T) ◁ ((D.Tᘁ : C) ◁ D.bimodule.actLeft) ≫ K ▷ ((D.Tᘁ : C) ⊗ D.T)) ⊗≫
        N ◁ evaluationTwisted θ D.T ▷ D.T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (η_ D.T (D.Tᘁ : C))]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ ((λ_ D.T).inv ≫ (η[D.A] ≫ Δ[D.A]) ▷ D.T) ⊗≫
        (M ⊗ D.A) ◁ (η_ D.T (D.Tᘁ : C) ▷ (D.A ⊗ D.T)) ⊗≫
        ((α_ M D.A D.T).hom ≫ M ◁ D.bimodule.actLeft ≫ K) ▷ (D.Tᘁ : C) ▷ (D.A ⊗ D.T) ⊗≫
        N ◁ ((D.T ⊗ (D.Tᘁ : C)) ◁ D.bimodule.actLeft ≫ evaluationTwisted θ D.T ▷ D.T) ⊗≫
          𝟙 _ := by
      rw [whisker_exchange, coevaluation_dualActLeft]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ ((λ_ D.T).inv ≫ (η[D.A] ≫ Δ[D.A]) ▷ D.T) ⊗≫
        ((M ⊗ D.A) ◁ (η_ D.T (D.Tᘁ : C) ▷ (D.A ⊗ D.T)) ≫
          P.actRight ▷ ((D.T ⊗ (D.Tᘁ : C)) ⊗ (D.A ⊗ D.T))) ⊗≫
        K ▷ (D.Tᘁ : C) ▷ (D.A ⊗ D.T) ⊗≫
        N ◁ evaluationTwisted θ D.T ▷ (D.A ⊗ D.T) ⊗≫ N ◁ D.bimodule.actLeft := by
      rw [whisker_exchange (evaluationTwisted θ D.T), ← hK]
      monoidal
    _ = 𝟙 _ ⊗≫ M ◁ ((λ_ D.T).inv ≫ (η[D.A] ≫ Δ[D.A]) ▷ D.T) ⊗≫ P.actRight ▷ (D.A ⊗ D.T) ⊗≫
        (loop θ K ▷ (D.A ⊗ D.T) ≫ N ◁ D.bimodule.actLeft) := by
      rw [whisker_exchange]; simp only [loop]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The loop on the second line between `α` and `ᾱ` frees the first line. -/
theorem loopPair_alpha (hK : IsBalancedPairing P.actRight D.bimodule.actLeft K) :
    loopPair θ (M ◁ D.alpha ≫ (α_ M D.T D.T).inv ≫ K ▷ D.T ≫ (α_ N D.T D.T).hom ≫
        N ◁ (D.T ◁ D.weightAt 1 ≫ D.alphaBar)) =
      contraction P.actRight D.bimodule.actLeft ≫ loop θ K ▷ D.T ≫ N ◁ D.weightLeftInv := by
  rw [loopPair_eq_around θ D.isRibbon]
  have e : bentLeftTop D.alpha ≫ D.weightAt 1 ▷ (D.Tᘁ : C) ≫ bentLeftBottom θ D.alphaBar =
      (D.Tᘁ : C) ◁ D.weightLeftInv ≫
        contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft :=
    D.bent_alpha_alphaBar
  rw [e, whiskerLeft_comp_contraction D D.actLeft_weightLeftInv,
    ← reassoc_of% D.around_contraction hK]
  simp only [around]
  calc
    _ = 𝟙 _ ⊗≫ M ◁ η_ D.T (D.Tᘁ : C) ▷ D.T ⊗≫ K ▷ ((D.Tᘁ : C) ⊗ D.T) ⊗≫
        N ◁ (D.T ◁ contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft) ⊗≫
        N ◁ ((D.T ⊗ (D.Tᘁ : C)) ◁ D.weightLeftInv ≫ evaluationTwisted θ D.T ▷ D.T) ⊗≫
          𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ M ◁ η_ D.T (D.Tᘁ : C) ▷ D.T ⊗≫ K ▷ ((D.Tᘁ : C) ⊗ D.T) ⊗≫
        N ◁ (D.T ◁ contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft) ⊗≫
        N ◁ (evaluationTwisted θ D.T ▷ D.T ≫ 𝟙_ C ◁ D.weightLeftInv) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (evaluationTwisted θ D.T)]
    _ = _ := by monoidal

/-- A morphism balanced below stays so after weights on the line. -/
theorem balanced_weights (hK : contraction P.actRight D.bimodule.actLeft ≫ K = K)
    {a : D.T ⟶ D.T} (ha : D.A ◁ a ≫ D.bimodule.actLeft = D.bimodule.actLeft ≫ a)
    {Z : C} (g : N ⊗ D.T ⟶ Z) :
    IsBalancedPairing P.actRight D.bimodule.actLeft (M ◁ a ≫ K ≫ g) := by
  rw [← hK, Category.assoc, reassoc_of% whiskerLeft_comp_contraction D ha]
  exact (contraction_isBalanced P.actRight_mul D.bimodule.mul_actLeft).comp _

/-- The loop on the second line, weighted as a bubble, between the weighted vertices. -/
theorem loopPair_vertex (hK : contraction P.actRight D.bimodule.actLeft ≫ K = K) :
    loopPair θ (M ◁ (D.T ◁ D.bubbleWeight ≫ D.vertex) ≫ (α_ M D.T D.T).inv ≫ K ▷ D.T ≫
        (α_ N D.T D.T).hom ≫ N ◁ D.vertexBar) =
      contraction P.actRight D.bimodule.actLeft ≫ loop θ (M ◁ D.bubbleWeight ≫ K) ▷ D.T := by
  let s := (D.sheetWeight 0).hom
  let u := (D.sheetWeight 1).hom
  have hv : D.T ◁ D.bubbleWeight ≫ D.vertex = (D.sheetWeight 1).inv ▷ D.T ≫ D.alpha ≫
      D.T ◁ D.weightAt 1 ≫ (D.weightAt 1 ≫ s) ▷ D.T := by
    simp only [vertex, s]
    rw [whisker_exchange_assoc, reassoc_of% D.bubbleWeight_alpha]
    simp [weightAtInv_eq_sheetWeight]
  have hb := D.balanced_weights hK (a := D.weightAt 1 ≫ s)
    (by simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, s]
        rw [D.actLeft_sheetWeight, reassoc_of% D.actLeft_weightAt]) (N ◁ s)
  have e : M ◁ (D.T ◁ D.bubbleWeight ≫ D.vertex) ≫ (α_ M D.T D.T).inv ≫ K ▷ D.T ≫
        (α_ N D.T D.T).hom ≫ N ◁ D.vertexBar =
      M ◁ ((D.sheetWeight 1).inv ▷ D.T) ≫ (M ◁ D.alpha ≫ (α_ M D.T D.T).inv ≫
        (M ◁ (D.weightAt 1 ≫ s) ≫ K ≫ N ◁ s) ▷ D.T ≫ (α_ N D.T D.T).hom ≫
          N ◁ (D.T ◁ D.weightAt 1 ≫ D.alphaBar)) ≫ N ◁ (u ▷ D.T) := by
    rw [hv]
    calc
      _ = M ◁ ((D.sheetWeight 1).inv ▷ D.T) ⊗≫ M ◁ D.alpha ⊗≫
          ((M ⊗ D.T) ◁ D.weightAt 1 ≫ (M ◁ (D.weightAt 1 ≫ s) ≫ K ≫ N ◁ s) ▷ D.T) ⊗≫
            N ◁ (D.alphaBar ≫ u ▷ D.T) := by
        simp only [vertexBar, s, u]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  rw [e, whiskerLeft_loopPair, loopPair_whiskerLeft, D.loopPair_alpha hb]
  simp only [Category.assoc]
  rw [reassoc_of% whiskerLeft_comp_contraction D
    (show D.A ◁ (D.sheetWeight 1).inv ≫ D.bimodule.actLeft =
      D.bimodule.actLeft ≫ (D.sheetWeight 1).inv from actRightBy_actLeft (D.actLeft_actAt 1) _),
    whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp,
    show (D.sheetWeight 1).inv ≫ D.weightLeftInv ≫ u = D.weightLeftInv by
      simp only [u]; rw [D.weightLeftInv_sheetWeight]; simp,
    ← whisker_exchange, weightLeftInv_eq,
    ← reassoc_of% contraction_actRightBy P.actRight_mul D.bimodule.mul_actLeft
      (D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv),
    ← comp_whiskerRight, ← loop_whiskerRight_comp]
  congr 2
  have hb' : IsBalancedPairing P.actRight D.bimodule.actLeft (M ◁ (D.weightAt 1 ≫ s) ≫ K ≫ N ◁ s) := hb
  rw [hb'.actRightBy_eq, ← weightLeftInv_eq, ← Category.assoc (M ◁ D.weightLeftInv),
    ← MonoidalCategory.whiskerLeft_comp, ← Category.assoc _ K,
    ← loop_whiskerLeft_comm, ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [s, D.sheetWeight_zero_bubble]

end Around

end DefectTQFT.SpecialOrbifoldDatum

end
