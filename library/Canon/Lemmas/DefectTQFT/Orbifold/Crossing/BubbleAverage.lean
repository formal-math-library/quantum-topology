/-
A crossing that passes the vertex is its own average beside the line.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleLoop
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BendActions
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Laws
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Renormalised

/-!
# Averaging over a bubble

A map `F : M ⊗ T ⟶ N ⊗ T` that passes the vertex and the weights and is balanced is, up to the
contraction, its loop with the bubble weights, beside the line.  This is the step that makes
the bubble braiding a crossing which does not see `T`, and it shows that tensoring with `T` over
`A` is faithful on such maps.

* `DefectTQFT.SpecialOrbifoldDatum.average`: `φ²` times the weighted loop.
* `DefectTQFT.SpecialOrbifoldDatum.contraction_average`: the theorem.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A central element acting from the left after the action. -/
theorem actLeft_comp_actLeftBy {A M : C} [MonObj A] {l : A ⊗ M ⟶ M}
    (mul_l : μ[A] ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l) {g : A ⟶ A}
    (hr : μ[A] ≫ g = g ▷ A ≫ μ[A]) : l ≫ actLeftBy l g = g ▷ M ≫ l := by
  calc
    _ = 𝟙 (A ⊗ M) ⊗≫ (𝟙_ C ◁ l ≫ (η[A] ≫ g) ▷ M) ≫ l := by
      unfold actLeftBy; monoidal
    _ = 𝟙 (A ⊗ M) ⊗≫ (η[A] ▷ A ≫ g ▷ A) ▷ M ⊗≫ ((α_ A A M).hom ≫ A ◁ l ≫ l) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 (A ⊗ M) ⊗≫ ((η[A] ▷ A ≫ g ▷ A ≫ μ[A]) ▷ M ≫ l) := by
      rw [← mul_l]; monoidal
    _ = _ := by rw [← hr, MonObj.one_mul_assoc]; monoidal

/-- The mate of the action of an element is its dual action. -/
theorem rightAdjointMate_actLeftBy [RightRigidCategory C] {A X : C} [MonObj A] (l : A ⊗ X ⟶ X)
    (g : A ⟶ A) : (actLeftBy l g)ᘁ = actRightBy (dualActLeft l) g := by
  simp only [rightAdjointMate, actLeftBy, actRightBy, dualActLeft]
  calc
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ ((𝟙_ C) ◁ η_ X (Xᘁ : C) ≫ (η[A] ≫ g) ▷ (X ⊗ (Xᘁ : C))) ⊗≫
        (Xᘁ : C) ◁ l ▷ (Xᘁ : C) ⊗≫ ε_ X (Xᘁ : C) ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The dual of a left action is an action from the right. -/
theorem dualActLeft_mul [RightRigidCategory C] {A X : C} [MonObj A] {l : A ⊗ X ⟶ X}
    (mul_l : μ[A] ▷ X ≫ l = (α_ A A X).hom ≫ A ◁ l ≫ l) :
    (Xᘁ : C) ◁ μ[A] ≫ dualActLeft l =
      (α_ (Xᘁ : C) A A).inv ≫ dualActLeft l ▷ A ≫ dualActLeft l := by
  have h := dualActLeft_evaluation l
  symm
  conv_lhs => enter [2, 2]; unfold dualActLeft
  calc
    _ = 𝟙 _ ⊗≫ (dualActLeft l ▷ (A ⊗ 𝟙_ C) ≫ (Xᘁ : C) ◁ (A ◁ η_ X (Xᘁ : C))) ⊗≫
        (Xᘁ : C) ◁ l ▷ (Xᘁ : C) ⊗≫ ε_ X (Xᘁ : C) ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ⊗ A) ◁ (A ◁ η_ X (Xᘁ : C)) ⊗≫
        (dualActLeft l ▷ ((A ⊗ X) ⊗ (Xᘁ : C)) ≫ (Xᘁ : C) ◁ (l ▷ (Xᘁ : C))) ⊗≫
          ε_ X (Xᘁ : C) ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ⊗ A) ◁ (A ◁ η_ X (Xᘁ : C)) ⊗≫ ((Xᘁ : C) ⊗ A) ◁ (l ▷ (Xᘁ : C)) ⊗≫
        (dualActLeft l ▷ X ≫ ε_ X (Xᘁ : C)) ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ⊗ A) ◁ (A ◁ η_ X (Xᘁ : C)) ⊗≫
        (Xᘁ : C) ◁ ((α_ A A X).hom ≫ A ◁ l ≫ l) ▷ (Xᘁ : C) ⊗≫
          ε_ X (Xᘁ : C) ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ ((A ⊗ A) ◁ η_ X (Xᘁ : C) ≫ μ[A] ▷ (X ⊗ (Xᘁ : C))) ⊗≫
        (Xᘁ : C) ◁ l ▷ (Xᘁ : C) ⊗≫ ε_ X (Xᘁ : C) ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← mul_l]; monoidal
    _ = _ := by rw [whisker_exchange]; unfold dualActLeft; monoidal

variable [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum

variable (D : SpecialOrbifoldDatum k θ)

/-- The weights of the two sheets on a bubble, each squared. -/
def sheetsWeight : D.T ⟶ D.T :=
  (D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom ≫ (D.sheetWeight 0).hom ≫ (D.sheetWeight 0).hom

/-- The weights on a bubble: those of the sheets against those of the left region. -/
def bubbleWeight : D.T ⟶ D.T :=
  D.leftWeight.inv ≫ D.leftWeight.inv ≫ D.sheetsWeight

/-- A loop of two contracted lines with the bubble weights is a scalar. -/
theorem loop_contraction :
    loop θ (contraction (D.actAt 1) D.bimodule.actLeft ≫ D.T ◁ D.bubbleWeight) =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • 𝟙 D.T := by
  have hW : D.A ◁ D.sheetsWeight ≫ D.bimodule.actLeft =
      D.bimodule.actLeft ≫ D.sheetsWeight := by
    simp only [sheetsWeight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [D.actLeft_sheetWeight, reassoc_of% D.actLeft_sheetWeight 0,
      reassoc_of% D.actLeft_sheetWeight 1, reassoc_of% D.actLeft_sheetWeight 1]
  have hq : D.bimodule.actLeft ≫ D.leftWeight.inv =
      D.psi.inv ▷ D.T ≫ D.bimodule.actLeft :=
    actLeft_comp_actLeftBy D.bimodule.mul_actLeft psi_inv_mul_right
  have hb : (ρ_ D.A).inv ≫ D.A ◁ η_ D.T (D.Tᘁ : C) ≫ (α_ D.A D.T (D.Tᘁ : C)).inv ≫
      (D.bimodule.actLeft ≫ D.bubbleWeight) ▷ (D.Tᘁ : C) ≫ evaluationTwisted θ D.T =
        ((D.phi ^ (-2 : ℤ) : kˣ) : k) • ε[D.A] := by
    have hb0 : (ρ_ D.A).inv ≫ D.A ◁ (η_ D.T (D.Tᘁ : C) ≫ D.sheetsWeight ▷ (D.Tᘁ : C)) ≫
        (α_ D.A D.T (D.Tᘁ : C)).inv ≫ D.bimodule.actLeft ▷ (D.Tᘁ : C) ≫
          evaluationTwisted θ D.T =
        ((D.phi ^ (-2 : ℤ) : kˣ) : k) • (D.psi.hom ≫ D.psi.hom ≫ ε[D.A]) := D.bubble_fst_snd
    calc
      _ = 𝟙 _ ⊗≫ ((D.A ◁ η_ D.T (D.Tᘁ : C)) ≫
            (D.psi.inv ≫ D.psi.inv) ▷ (D.T ⊗ (D.Tᘁ : C))) ⊗≫
          (D.bimodule.actLeft ≫ D.sheetsWeight) ▷ (D.Tᘁ : C) ⊗≫
            evaluationTwisted θ D.T := by
        simp only [bubbleWeight]
        rw [reassoc_of% hq, reassoc_of% hq]
        monoidal
      _ = (D.psi.inv ≫ D.psi.inv) ≫ ((ρ_ D.A).inv ≫
            D.A ◁ (η_ D.T (D.Tᘁ : C) ≫ D.sheetsWeight ▷ (D.Tᘁ : C)) ≫
            (α_ D.A D.T (D.Tᘁ : C)).inv ≫ D.bimodule.actLeft ▷ (D.Tᘁ : C) ≫
              evaluationTwisted θ D.T) := by
        rw [← hW, whisker_exchange]; monoidal
      _ = _ := by rw [hb0]; simp
  rw [contraction_eq]
  calc
    _ = ((ρ_ D.T).inv ≫ D.T ◁ (η[D.A] ≫ Δ[D.A]) ≫ (α_ D.T D.A D.A).inv ≫ D.actAt 1 ▷ D.A) ≫
        loop θ ((α_ D.T D.A D.T).hom ≫ D.T ◁ (D.bimodule.actLeft ≫ D.bubbleWeight)) := by
      rw [← loop_whiskerRight_comp]
      simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    _ = ((ρ_ D.T).inv ≫ D.T ◁ (η[D.A] ≫ Δ[D.A]) ≫ (α_ D.T D.A D.A).inv ≫ D.actAt 1 ▷ D.A) ≫
        D.T ◁ ((ρ_ D.A).inv ≫ D.A ◁ η_ D.T (D.Tᘁ : C) ≫ (α_ D.A D.T (D.Tᘁ : C)).inv ≫
          (D.bimodule.actLeft ≫ D.bubbleWeight) ▷ (D.Tᘁ : C) ≫ evaluationTwisted θ D.T) ≫
          (ρ_ D.T).hom := by
      simp only [loop]; monoidal
    _ = ((D.phi ^ (-2 : ℤ) : kˣ) : k) • (𝟙 D.T ⊗≫ D.T ◁ (η[D.A] ≫ Δ[D.A]) ⊗≫
        (D.actAt 1 ▷ D.A ≫ D.T ◁ ε[D.A]) ⊗≫ 𝟙 D.T) := by
      rw [hb]
      simp only [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp]
      congr 1
      monoidal
    _ = ((D.phi ^ (-2 : ℤ) : kˣ) : k) • (𝟙 D.T ⊗≫
        D.T ◁ (η[D.A] ≫ Δ[D.A] ≫ D.A ◁ ε[D.A]) ⊗≫ D.actAt 1) := by
      congr 1
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [ComonObj.comul_counit]
      congr 1
      calc
        _ = 𝟙 D.T ⊗≫ (D.T ◁ η[D.A] ≫ D.actAt 1) := by monoidal
        _ = _ := by rw [D.actAt_one]; monoidal

variable {M N : C}

/-- `φ²` times the loop with the bubble weights. -/
def average (F : M ⊗ D.T ⟶ N ⊗ D.T) : M ⟶ N :=
  ((D.phi ^ 2 : kˣ) : k) • loop θ (F ≫ N ◁ D.bubbleWeight)

/-- The loop beside a line with the bubble weights, as a loop of the second of two lines. -/
theorem contraction_loop {r : M ⊗ D.A ⟶ M} (F : M ⊗ D.T ⟶ N ⊗ D.T)
    (hF : IsBalancedPairing r D.bimodule.actLeft F) :
    contraction r D.bimodule.actLeft ≫ loop θ (F ≫ N ◁ D.bubbleWeight) ▷ D.T =
      loop θ ((α_ M D.T D.T).hom ≫ M ◁ D.alpha ≫ (α_ M D.T D.T).inv ≫
        (F ≫ N ◁ D.sheetsWeight) ▷ D.T ≫ (α_ N D.T D.T).hom ≫
          N ◁ (D.T ◁ ((D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom)) ≫
            N ◁ D.alphaBar ≫ (α_ N D.T D.T).inv) := by
  let T' : C := (D.Tᘁ : C)
  let l := D.bimodule.actLeft
  let e : 𝟙_ C ⟶ D.A ⊗ D.A := η[D.A] ≫ Δ[D.A]
  let q := D.leftWeight.inv ≫ D.leftWeight.inv
  let F₀ := F ≫ N ◁ D.sheetsWeight
  have hF₀ : IsBalancedPairing r l F₀ := hF.comp _
  have hWF : loop θ (F ≫ N ◁ D.bubbleWeight) = loop θ (M ◁ q ≫ F₀) := by
    have hc : D.sheetsWeight ≫ D.leftWeight.inv = D.leftWeight.inv ≫ D.sheetsWeight := by
      have hc' (i : Fin 2) : (D.sheetWeight i).hom ≫ D.leftWeight.hom =
          D.leftWeight.hom ≫ (D.sheetWeight i).hom := (D.leftWeight_sheetWeight i).symm
      rw [← cancel_mono D.leftWeight.hom, ← cancel_epi D.leftWeight.hom]
      simp only [sheetsWeight, Category.assoc, hc', reassoc_of% hc']
      simp
    rw [loop_whiskerLeft_comm]
    simp only [F₀, q, bubbleWeight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
    simp only [← MonoidalCategory.whiskerLeft_comp]
    simp only [reassoc_of% hc, hc]
  have hmate : (qᘁ) ▷ D.T ≫ contraction (dualActLeft l) l =
      (D.Tᘁ : C) ◁ q ≫ contraction (dualActLeft l) l := by
    have hb := contraction_balanced (dualActLeft_mul D.bimodule.mul_actLeft)
      D.bimodule.mul_actLeft
    simp only [q, SpecialOrbifoldDatum.leftWeight,
      actLeftBy_comp D.bimodule.mul_actLeft _ psi_inv_mul_right, rightAdjointMate_actLeftBy]
    exact actRightBy_whiskerRight_comp hb _
  have hlin : (qᘁ) ▷ D.T ≫ contraction (dualActLeft l) l =
      contraction (dualActLeft l) l ≫ (qᘁ) ▷ D.T := by
    have hc := D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv
    simp only [q, SpecialOrbifoldDatum.leftWeight,
      actLeftBy_comp D.bimodule.mul_actLeft _ psi_inv_mul_right, rightAdjointMate_actLeftBy]
    exact whiskerRight_comp_contraction D
      (whiskerRight_actRightBy (dualActLeft_mul D.bimodule.mul_actLeft) hc.mul_left hc.mul_right)
  have hC : bentLeftTop D.alpha ≫
      ((D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom) ▷ T' ≫ bentLeftBottom θ D.alphaBar =
        T' ◁ q ≫ contraction (dualActLeft l) l := D.bent_alpha_alphaBar
  have hbent := loop_bent D.isRibbon F₀ D.alpha D.alphaBar
    ((D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom)
  rw [hC, ← hmate] at hbent
  rw [← hbent, hWF]
  calc
    _ = 𝟙 _ ⊗≫ M ◁ (e ▷ D.T) ⊗≫ r ▷ (D.A ⊗ D.T) ⊗≫
        M ◁ ((𝟙_ C) ◁ l ≫ (η_ D.T T' ≫ q ▷ T') ▷ D.T) ⊗≫
          F₀ ▷ (T' ⊗ D.T) ⊗≫ N ◁ evaluationTwisted θ D.T ▷ D.T ⊗≫ 𝟙 _ := by
      simp only [contraction, loop, MonoidalCategory.tensorHom_def, e, l, T']; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (e ▷ D.T) ⊗≫ (r ▷ (D.A ⊗ D.T) ≫
        M ◁ ((λ_ _).inv ≫ (η_ D.T T' ≫ q ▷ T') ▷ (D.A ⊗ D.T))) ⊗≫ (M ⊗ D.T) ◁ (T' ◁ l) ⊗≫
          F₀ ▷ (T' ⊗ D.T) ⊗≫ N ◁ evaluationTwisted θ D.T ▷ D.T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (e ▷ D.T) ⊗≫ M ◁ (D.A ◁ (η_ D.T T' ≫ q ▷ T') ▷ (D.A ⊗ D.T)) ⊗≫
        r ▷ (D.T ⊗ (T' ⊗ (D.A ⊗ D.T))) ⊗≫ ((M ⊗ D.T) ◁ (T' ◁ l) ≫ F₀ ▷ (T' ⊗ D.T)) ⊗≫
          N ◁ evaluationTwisted θ D.T ▷ D.T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (e ▷ D.T) ⊗≫ M ◁ (D.A ◁ (η_ D.T T' ≫ q ▷ T') ▷ (D.A ⊗ D.T)) ⊗≫
        (r ▷ D.T ≫ F₀) ▷ (T' ⊗ (D.A ⊗ D.T)) ⊗≫ (N ⊗ D.T) ◁ (T' ◁ l) ⊗≫
          N ◁ evaluationTwisted θ D.T ▷ D.T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (e ▷ D.T) ⊗≫
        M ◁ (D.A ◁ (η_ D.T T' ≫ D.T ◁ (qᘁ)) ⊗≫ l ▷ T') ▷ (D.A ⊗ D.T) ⊗≫
          (F₀ ▷ (T' ⊗ (D.A ⊗ D.T)) ≫ (N ⊗ D.T) ◁ (T' ◁ l)) ⊗≫
          N ◁ evaluationTwisted θ D.T ▷ D.T ⊗≫ 𝟙 _ := by
      rw [show r ▷ D.T ≫ F₀ = (α_ M D.A D.T).hom ≫ M ◁ l ≫ F₀ from hF₀,
        coevaluation_comp_rightAdjointMate]
      monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (e ▷ D.T) ⊗≫
        M ◁ (D.A ◁ η_ D.T T' ⊗≫ ((D.A ⊗ D.T) ◁ (qᘁ) ≫ l ▷ T')) ▷ (D.A ⊗ D.T) ⊗≫
          (M ⊗ D.T) ◁ (T' ◁ l) ⊗≫ F₀ ▷ (T' ⊗ D.T) ⊗≫
          N ◁ evaluationTwisted θ D.T ▷ D.T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (e ▷ D.T) ⊗≫
        M ◁ ((λ_ D.A).hom ≫ (ρ_ D.A).inv ≫ D.A ◁ η_ D.T T' ≫ (α_ D.A D.T T').inv ≫ l ▷ T') ▷
          (D.A ⊗ D.T) ⊗≫ (M ⊗ D.T) ◁ ((qᘁ) ▷ (D.A ⊗ D.T) ≫ T' ◁ l) ⊗≫ F₀ ▷ (T' ⊗ D.T) ⊗≫
          N ◁ evaluationTwisted θ D.T ▷ D.T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (((𝟙_ C) ◁ e ≫ η_ D.T T' ▷ (D.A ⊗ D.A)) ▷ D.T) ⊗≫
        (M ⊗ D.T) ◁ (dualActLeft l ▷ (D.A ⊗ D.T) ⊗≫ (T' ◁ l ≫ (qᘁ) ▷ D.T)) ⊗≫
          F₀ ▷ (T' ⊗ D.T) ⊗≫
          N ◁ evaluationTwisted θ D.T ▷ D.T ⊗≫ 𝟙 _ := by
      rw [← coevaluation_dualActLeft, ← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ η_ D.T T' ▷ D.T ⊗≫
        ((M ⊗ D.T) ◁ (contraction (dualActLeft l) l ≫ (qᘁ) ▷ D.T) ≫ F₀ ▷ (T' ⊗ D.T)) ⊗≫
          N ◁ evaluationTwisted θ D.T ▷ D.T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange (g := e)]
      simp only [contraction, MonoidalCategory.tensorHom_def, e]
      monoidal
    _ = _ := by
      rw [whisker_exchange, ← hlin]
      monoidal

/-- A balanced map that passes the weights of the sheets and the vertex is the contraction with its
average beside the line. -/
theorem contraction_average {r : M ⊗ D.A ⟶ M} (F : M ⊗ D.T ⟶ N ⊗ D.T)
    (hF : IsBalancedPairing r D.bimodule.actLeft F)
    (hs : ∀ i, M ◁ (D.sheetWeight i).hom ≫ F = F ≫ N ◁ (D.sheetWeight i).hom)
    (hV : F ▷ D.T ≫ (α_ N D.T D.T).hom ≫ N ◁ D.vertex =
      (α_ M D.T D.T).hom ≫ M ◁ D.vertex ≫ (α_ M D.T D.T).inv ≫ F ▷ D.T ≫
        (α_ N D.T D.T).hom) :
    contraction r D.bimodule.actLeft ≫ D.average F ▷ D.T = F := by
  let C₁ := contraction (D.actAt 1) D.bimodule.actLeft
  let u := (D.sheetWeight 1).hom
  let s := (D.sheetWeight 0).hom
  let p := D.leftWeight.hom
  let G := (α_ M D.T D.T).hom ≫ M ◁ (D.alpha ≫ s ▷ D.T) ≫ (α_ M D.T D.T).inv ≫ F ▷ D.T ≫
    (α_ N D.T D.T).hom ≫ N ◁ (s ▷ D.T ≫ D.alphaBar) ≫ (α_ N D.T D.T).inv
  have key : loop θ (F ▷ D.T ≫ (α_ N D.T D.T).hom ≫ N ◁ (C₁ ≫ D.T ◁ D.bubbleWeight) ≫
      (α_ N D.T D.T).inv) = ((D.phi ^ (-2 : ℤ) : kˣ) : k) • F := by
    rw [loop_whiskerRight_comp, loop_whiskerLeft, D.loop_contraction,
      MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.comp_smul,
      Category.comp_id]
  have hin : D.vertex = D.T ◁ p ≫ D.alpha ≫ s ▷ D.T := by
    have h : u ▷ D.T ≫ D.alpha = D.T ◁ p ≫ D.alpha := D.sheetWeight_comp 1 D.contraction_alpha
    simp only [vertex, u, s] at h ⊢
    rw [reassoc_of% h]
  have hout : D.vertexBar = s ▷ D.T ≫ D.alphaBar ≫ D.T ◁ p := by
    have hc : C₁ ≫ C₁ = C₁ := contraction_comp D.comul_mul (D.actAt_one 1) (D.actAt_mul 1)
      (D.contraction_actAt_balanced 1 D.bimodule.mul_actLeft)
    have h : C₁ ≫ u ▷ D.T = C₁ ≫ D.T ◁ p := by
      simp only [C₁, u, p]
      rw [← whiskerRight_comp_contraction D (D.actAt_sheetWeight 1 1),
        ← whiskerLeft_comp_contraction D D.actLeft_leftWeight]
      exact D.sheetWeight_comp 1 hc
    have hb : D.alphaBar ≫ C₁ = D.alphaBar := D.alphaBar_contraction
    simp only [vertexBar, u, s, p] at h ⊢
    rw [← hb, Category.assoc, Category.assoc, h]
  have hW : p ≫ D.bubbleWeight ≫ p = D.sheetsWeight := by
    have hc (i : Fin 2) : (D.sheetWeight i).hom ≫ p = p ≫ (D.sheetWeight i).hom :=
      (D.leftWeight_sheetWeight i).symm
    simp only [bubbleWeight, sheetsWeight, Category.assoc, hc, reassoc_of% hc]
    simp [p]
  have e1 : loop θ (F ▷ D.T ≫ (α_ N D.T D.T).hom ≫ N ◁ (C₁ ≫ D.T ◁ D.bubbleWeight) ≫
      (α_ N D.T D.T).inv) = loop θ ((M ⊗ D.T) ◁ D.sheetsWeight ≫ G) := by
    calc
      _ = loop θ ((M ⊗ D.T) ◁ p ≫ G ≫ (N ⊗ D.T) ◁ (p ≫ D.bubbleWeight)) := by
        congr 1
        simp only [C₁]
        rw [← D.vertex_vertexBar, Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc,
          reassoc_of% hV, hin, hout]
        simp only [G]
        monoidal
      _ = loop θ (G ≫ (N ⊗ D.T) ◁ D.sheetsWeight) := by
        rw [loop_whiskerLeft_comm, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
        simp only [G, Category.assoc, hW]
      _ = _ := (loop_whiskerLeft_comm θ _ _).symm
  have e2 : (M ⊗ D.T) ◁ D.sheetsWeight ≫ G =
      (α_ M D.T D.T).hom ≫ M ◁ D.alpha ≫ (α_ M D.T D.T).inv ≫
        (F ≫ N ◁ D.sheetsWeight) ▷ D.T ≫ (α_ N D.T D.T).hom ≫
          N ◁ (D.T ◁ (u ≫ u)) ≫ N ◁ D.alphaBar ≫ (α_ N D.T D.T).inv := by
    have h1 : D.T ◁ u ≫ D.alpha = D.alpha ≫ u ▷ D.T := D.alpha_sheetWeight_third
    have h2 : D.T ◁ s ≫ D.alpha = D.alpha ≫ D.T ◁ u := D.alpha_sheetWeight_second
    have hα : D.T ◁ D.sheetsWeight ≫ D.alpha =
        D.alpha ≫ u ▷ D.T ≫ u ▷ D.T ≫ D.T ◁ (u ≫ u) := by
      simp only [sheetsWeight, MonoidalCategory.whiskerLeft_comp, Category.assoc, u, s] at h1 h2 ⊢
      rw [h2, reassoc_of% h2, reassoc_of% h1, reassoc_of% h1]
    have hF' : (M ◁ (u ≫ u ≫ s)) ≫ F = F ≫ N ◁ (u ≫ u ≫ s) := by
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, u, s]
      rw [hs 0, reassoc_of% hs 1, reassoc_of% hs 1]
    calc
      _ = 𝟙 _ ⊗≫ M ◁ (D.T ◁ D.sheetsWeight ≫ D.alpha) ⊗≫ M ◁ (s ▷ D.T) ⊗≫ F ▷ D.T ⊗≫
          N ◁ (s ▷ D.T) ⊗≫ N ◁ D.alphaBar ⊗≫ 𝟙 _ := by
        simp only [G]; monoidal
      _ = 𝟙 _ ⊗≫ M ◁ D.alpha ⊗≫ M ◁ (u ▷ D.T ≫ u ▷ D.T) ⊗≫
          M ◁ (D.T ◁ (u ≫ u) ≫ s ▷ D.T) ⊗≫ F ▷ D.T ⊗≫
          N ◁ (s ▷ D.T) ⊗≫ N ◁ D.alphaBar ⊗≫ 𝟙 _ := by
        rw [hα]; monoidal
      _ = 𝟙 _ ⊗≫ M ◁ D.alpha ⊗≫ (M ◁ (u ≫ u ≫ s)) ▷ D.T ⊗≫
          ((M ⊗ D.T) ◁ (u ≫ u) ≫ F ▷ D.T) ⊗≫
          N ◁ (s ▷ D.T) ⊗≫ N ◁ D.alphaBar ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ M ◁ D.alpha ⊗≫ ((M ◁ (u ≫ u ≫ s)) ≫ F) ▷ D.T ⊗≫
          N ◁ (D.T ◁ (u ≫ u) ≫ s ▷ D.T) ⊗≫ N ◁ D.alphaBar ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by
        rw [hF', whisker_exchange]
        simp only [sheetsWeight, u, s]
        monoidal
  simp only [average, MonoidalLinear.smul_whiskerRight, Linear.comp_smul]
  rw [D.contraction_loop F hF, ← e2, ← e1, key, smul_smul, ← Units.val_mul,
    show D.phi ^ 2 * D.phi ^ (-2 : ℤ) = 1 by simp [zpow_neg], Units.val_one, one_smul]

end SpecialOrbifoldDatum

end DefectTQFT
