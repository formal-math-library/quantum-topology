/-
The move that exchanges the tetrahedra around the edge `01`.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Moves.Bends
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Moves.OneFour

/-!
# The move of the pattern `{0, 1}`

Of five vertices `0 < 1 < 2 < 3 < 4` the three tetrahedra around the edge `01` are `0123`, `0134`
of one sign and `0124` of the other; the two about the triangle `234` are `0234` and `1234`.  The
first two of the three are turned into the two and the third, which the bent inverse law removes.

## Main results

* `FieldTheoryResults.Orbifold.alphaBar_zeroOne`: the first two of the three.
* `FieldTheoryResults.Orbifold.alpha_zeroOne`: the identity.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- Two vertices back are one, a crossing, another one back and a vertex, with `ψ²` on the edge
`24` between the first and the last. -/
theorem alphaBar_zeroOne :
    D.T ◁ D.alphaBar ≫ (α_ D.T D.T D.T).inv ≫ D.alphaBar ▷ D.T ≫ (α_ D.T D.T D.T).hom =
      (α_ D.T D.T D.T).inv ≫ D.alphaBar ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫
        D.T ◁ (D.weightLeft ▷ D.T ≫ (β_ D.T D.T).hom) ≫ (α_ D.T D.T D.T).inv ≫
          D.alphaBar ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ D.alpha := by
  let a := (α_ D.T D.T D.T).hom
  let a' := (α_ D.T D.T D.T).inv
  let l := D.bimodule.actLeft
  let w := D.weightLeft
  let q := D.weightLeftInv
  have hbar : D.alphaBar ≫ contraction (D.actAt 1) l = D.alphaBar := D.alphaBar_contraction
  have hC0bar : contraction (D.actAt 0) l ≫ D.alphaBar = D.alphaBar := D.contraction_alphaBar
  have hslide : contraction (D.actAt 1) l ▷ D.T ≫ a ≫ D.T ◁ D.alpha =
      a ≫ D.T ◁ D.alpha ≫ a' ≫ contraction (D.actAt 1) l ▷ D.T ≫ a :=
    contraction_whiskerLeft_crossing (isCrossing_alpha D)
  have hslide' : contraction (D.actAt 0) l ▷ D.T ≫ a ≫ D.T ◁ D.alphaBar =
      a ≫ D.T ◁ D.alphaBar ≫ a' ≫ contraction (D.actAt 0) l ▷ D.T ≫ a := by
    have hl : l ▷ D.T ≫ D.alphaBar =
        (α_ D.A D.T D.T).hom ≫ D.A ◁ D.alphaBar ≫ actFirstLeft l D.T := by
      rw [← D.alphaBar_left]; simp [l, actFirstLeft]
    rw [DefectTQFT.whiskerLeft_contraction (D.actAt 0) (l' := actFirstLeft l D.T) hl,
      contraction_actFirstLeft]
  have hout : D.weightAt 1 ▷ D.T ≫ D.alpha ≫ D.T ◁ w ≫ D.alphaBar =
      contraction (D.actAt 1) l := by
    have e : D.alpha ≫ D.T ◁ w ≫ D.alphaBar = contraction (D.actAt 1) l ≫ D.T ◁ q :=
      D.alpha_alphaBar
    have e' : D.weightAt 1 ▷ D.T ≫ contraction (D.actAt 1) l =
        contraction (D.actAt 1) l ≫ D.T ◁ w := by
      rw [weightAt_eq, (contraction_isBalanced (D.actAt_mul 1) D.bimodule.mul_actLeft).actRightBy_eq,
        ← weightLeft_eq, whiskerLeft_comp_contraction D D.actLeft_weightLeft]
    rw [e, reassoc_of% e', ← MonoidalCategory.whiskerLeft_comp, weightLeft_weightLeftInv,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have hin : D.alphaBar ≫ D.T ◁ w ≫ D.alpha = contraction (D.actAt 0) l ≫ D.T ◁ q :=
    D.alphaBar_alpha
  have hq : q ▷ D.T ≫ D.alphaBar = D.alphaBar ≫ q ▷ D.T := by
    simp only [q, weightLeftInv_eq]
    exact alphaBar_edge_ad D _
  have hqw : q ≫ w = 𝟙 D.T := D.weightLeftInv_weightLeft
  have h := congrArg (fun z => (a' ≫ D.alphaBar ▷ D.T ≫ a ≫ D.T ◁ (w ▷ D.T ≫ (β_ D.T D.T).hom)) ≫
    z ≫ a' ≫ (D.T ◁ w ≫ D.alphaBar) ▷ D.T ≫ a) (alpha_oneFour_opposite D)
  symm
  calc
    _ = a' ≫ D.alphaBar ▷ D.T ≫ a ≫ D.T ◁ (w ▷ D.T ≫ (β_ D.T D.T).hom) ≫ a' ≫
        (D.alphaBar ≫ contraction (D.actAt 1) l) ▷ D.T ≫ a ≫ D.T ◁ D.alpha := by
      rw [hbar]
    _ = a' ≫ D.alphaBar ▷ D.T ≫ a ≫ D.T ◁ (w ▷ D.T ≫ (β_ D.T D.T).hom) ≫ a' ≫
        D.alphaBar ▷ D.T ≫ a ≫ D.T ◁ D.alpha ≫ a' ≫
          (D.weightAt 1 ▷ D.T ≫ D.alpha ≫ D.T ◁ w ≫ D.alphaBar) ▷ D.T ≫ a := by
      rw [hout, comp_whiskerRight_assoc, hslide]
    _ = a' ≫ (D.alphaBar ≫ D.T ◁ w ≫ D.alpha) ▷ D.T ≫ a ≫ D.T ◁ D.alphaBar ≫ a' ≫
        (D.T ◁ w ≫ D.alphaBar) ▷ D.T ≫ a := by
      simp only [a, a', MonoidalCategory.whiskerLeft_comp, Category.assoc,
        whiskerLeft_hom_inv_assoc] at h ⊢
      simpa using h
    _ = a' ≫ contraction (D.actAt 0) l ▷ D.T ≫ a ≫ D.T ◁ D.alphaBar ≫ a' ≫
        ((D.T ◁ (q ≫ w)) ≫ D.alphaBar) ▷ D.T ≫ a := by
      rw [hin]
      simp only [a, a', comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        associator_naturality_middle_assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, hq]
      simp
    _ = _ := by
      rw [hqw, MonoidalCategory.whiskerLeft_id, Category.id_comp, reassoc_of% hslide']
      simp only [a, a', Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
      rw [← comp_whiskerRight_assoc, hC0bar]

/-- The contraction of a line with the turned second line, pushed onto the line behind the turn. -/
theorem coevaluation_contraction {i : Fin 2} {Z : C} {h : D.T ⊗ D.T ⟶ Z}
    (hh : IsBalancedPairing (D.actAt i) D.bimodule.actLeft h) :
    (𝟙 (D.T ⊗ D.T) ⊗≫ D.T ◁ TensorCat.coevaluationTwisted θ D.T ▷ D.T ⊗≫
        contraction (D.actAt i) (dualActRight θ (D.actAt i)) ▷ (D.T ⊗ D.T) ⊗≫
          (D.T ⊗ (D.Tᘁ : C)) ◁ h) =
      contraction (D.actAt i) D.bimodule.actLeft ≫
        (𝟙 (D.T ⊗ D.T) ⊗≫ D.T ◁ TensorCat.coevaluationTwisted θ D.T ▷ D.T ⊗≫
          (D.T ⊗ (D.Tᘁ : C)) ◁ h) := by
  let T' : C := (D.Tᘁ : C)
  let c := TensorCat.coevaluationTwisted θ D.T
  let r := D.actAt i
  let l := D.bimodule.actLeft
  let x : D.T ⟶ D.T ⊗ D.A :=
    (ρ_ D.T).inv ≫ D.T ◁ (η[D.A] ≫ Δ[D.A]) ≫ (α_ D.T D.A D.A).inv ≫ r ▷ D.A
  have hd : D.A ◁ c ≫ (α_ D.A T' D.T).inv ≫ dualActRight θ r ▷ D.T =
      (ρ_ D.A).hom ≫ (λ_ D.A).inv ≫ c ▷ D.A ≫ (α_ T' D.T D.A).hom ≫ T' ◁ r :=
    coevaluationTwisted_dualActRight D.isRibbon r
  have hb : r ▷ D.T ≫ h = (α_ D.T D.A D.T).hom ≫ D.T ◁ l ≫ h := hh
  rw [contraction_eq, contraction_eq]
  calc
    _ = 𝟙 _ ⊗≫ (D.T ◁ c ≫ x ▷ (T' ⊗ D.T)) ▷ D.T ⊗≫
        D.T ◁ (dualActRight θ r ▷ (D.T ⊗ D.T)) ⊗≫ (D.T ⊗ T') ◁ h := by
      simp only [c, x, r, T']; monoidal
    _ = 𝟙 _ ⊗≫ x ▷ D.T ⊗≫
        D.T ◁ (D.A ◁ c ≫ (α_ D.A T' D.T).inv ≫ dualActRight θ r ▷ D.T) ▷ D.T ⊗≫
          (D.T ⊗ T') ◁ h := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ x ▷ D.T ⊗≫ D.T ◁ c ▷ (D.A ⊗ D.T) ⊗≫
          (D.T ⊗ T') ◁ (r ▷ D.T ≫ h) := by
      rw [hd]; monoidal
    _ = 𝟙 _ ⊗≫ x ▷ D.T ⊗≫
        D.T ◁ (c ▷ (D.A ⊗ D.T) ≫ (T' ⊗ D.T) ◁ l) ⊗≫ (D.T ⊗ T') ◁ h := by
      rw [hb]; monoidal
    _ = _ := by
      rw [← whisker_exchange]; simp only [c, x, r, l, T']; monoidal

/-- **The move `{0, 1}`**: `ᾱ`, `ᾱ`, `α` around the edge `01`, with `ψ²` there, are `ᾱ` and
`α`. -/
theorem alpha_zeroOne :
    let T := D.T
    let T' : C := (D.Tᘁ : C)
    (𝟙 (T ⊗ (T ⊗ T')) ⊗≫
        (T ⊗ T) ◁ (η_ T T' ≫ D.weightAt 0 ▷ T') ▷ T' ⊗≫
        T ◁ D.alphaBar ▷ (T' ⊗ T') ⊗≫
        (T ⊗ T) ◁ (β_ T T').hom ▷ T' ⊗≫
        ((T ⊗ T) ⊗ T') ◁ evaluationTwisted θ T ⊗≫
        D.alphaBar ▷ T' ⊗≫
        T ◁ (β_ T T').hom ⊗≫
        T ◁ η_ T T' ▷ (T' ⊗ T) ⊗≫
        D.alpha ▷ (T' ⊗ (T' ⊗ T)) ⊗≫
        T ◁ (β_ T' T).inv ▷ (T' ⊗ T) ⊗≫
        (T ⊗ T') ◁ evaluationTwisted θ T ▷ T ⊗≫
        𝟙 (T ⊗ (T' ⊗ T))) =
      (𝟙 (T ⊗ (T ⊗ T')) ⊗≫
        D.alphaBar ▷ T' ⊗≫
        T ◁ TensorCat.coevaluationTwisted θ T ▷ (T ⊗ T') ⊗≫
        (T ⊗ T') ◁ D.alpha ▷ T' ⊗≫
        ((T ⊗ T') ⊗ T) ◁ evaluationTwisted θ T ⊗≫
        𝟙 (T ⊗ (T' ⊗ T))) := by
  intro T T'
  let ev := evaluationTwisted θ T
  let c := TensorCat.coevaluationTwisted θ T
  let l := D.bimodule.actLeft
  let w := D.weightLeft
  let w0 := D.weightAt 0
  let q1 := D.weightAtInv 1
  let hη := η_ T T' ≫ w0 ▷ T'
  let cap := crossedCap θ D.alpha
  let Cd := contraction (D.actAt 1) (dualActRight θ (D.actAt 1))
  have hpre := alphaBar_zeroOne D
  have hu : D.alpha ▷ T' ≫ (α_ T T T').hom ≫ T ◁ (β_ T T').hom ≫ (α_ T T' T).inv ≫
      (β_ T T').hom ▷ T ≫ (α_ T' T T).hom =
      (α_ T T T').hom ≫ T ◁ (β_ T T').hom ≫ (α_ T T' T).inv ≫
      (β_ T T').hom ▷ T ≫ (α_ T' T T).hom ≫ T' ◁ D.alpha := by
    have e := BraidedCategory.braiding_naturality_left D.alpha T'
    simp only [BraidedCategory.braiding_tensor_left_hom, Category.assoc] at e
    exact e
  have hpass : T ◁ hη ≫ (α_ T T T').inv ≫ (β_ T T).hom ▷ T' ≫ (α_ T T T').hom ≫
      T ◁ (β_ T T').hom = (ρ_ T).hom ≫ (λ_ T).inv ≫ hη ▷ T ≫ (α_ T T' T).hom :=
    whiskerLeft_braiding_pair hη T
  have hab : T ◁ w0 ≫ D.alphaBar = D.alphaBar ≫ w0 ▷ T := by
    simp only [w0, weightAt_eq]
    exact alphaBar_edge_ab D _
  have hcup : (ρ_ T).inv ≫ T ◁ η_ T T' ≫ (α_ T T T').inv ≫ D.alphaBar ▷ T' ≫
      (α_ T T T').hom ≫ T ◁ (β_ T T').hom =
      (ρ_ T).inv ≫ T ◁ c ≫ (α_ T T' T).inv ≫ crossedCup θ D.alphaBar ▷ T ≫
        (α_ T T' T).hom :=
    (coevaluation_crossedCup D.isRibbon D.alphaBar).symm
  have hlaw : crossedCup θ D.alphaBar ≫ w0 ▷ T' ≫ cap = q1 ▷ T' ≫ Cd :=
    D.crossed_alphaBar_alpha
  have hbal : D.alphaBar ≫ T ◁ w ≫ q1 ▷ T ≫ contraction (D.actAt 1) l = D.alphaBar := by
    have e : q1 ▷ T ≫ contraction (D.actAt 1) l =
        T ◁ D.weightLeftInv ≫ contraction (D.actAt 1) l := by
      simp only [q1, weightAtInv_eq]
      rw [(contraction_isBalanced (D.actAt_mul 1) D.bimodule.mul_actLeft).actRightBy_eq,
        ← weightLeftInv_eq]
    rw [e, ← MonoidalCategory.whiskerLeft_comp_assoc, weightLeft_weightLeftInv,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact D.alphaBar_contraction
  let g : (T ⊗ T') ⊗ T' ⟶ T' :=
    𝟙 ((T ⊗ T') ⊗ T') ⊗≫ (β_ T T').hom ▷ T' ⊗≫ T' ◁ ev ≫ (ρ_ T').hom
  calc
    _ = 𝟙 _ ⊗≫ (T ⊗ T) ◁ hη ▷ T' ⊗≫ T ◁ D.alphaBar ▷ (T' ⊗ T') ⊗≫
        ((T ⊗ T) ◁ g ≫ D.alphaBar ▷ T') ⊗≫
        T ◁ (β_ T T').hom ⊗≫ cap ▷ T ⊗≫ 𝟙 (T ⊗ (T' ⊗ T)) := by
      simp only [hη, w0, g, ev, cap, crossedCap]; monoidal
    _ = 𝟙 _ ⊗≫ (T ⊗ T) ◁ hη ▷ T' ⊗≫
        (T ◁ D.alphaBar ≫ (α_ T T T).inv ≫ D.alphaBar ▷ T ≫ (α_ T T T).hom) ▷ (T' ⊗ T') ⊗≫
        (T ⊗ T) ◁ (β_ T T').hom ▷ T' ⊗≫
          T ◁ ((T ⊗ T') ◁ ev ≫ (β_ T T').hom ▷ 𝟙_ C) ⊗≫
        cap ▷ T ⊗≫ 𝟙 (T ⊗ (T' ⊗ T)) := by
      rw [whisker_exchange]; simp only [g]; monoidal
    _ = 𝟙 _ ⊗≫ ((T ⊗ T) ◁ hη ≫ D.alphaBar ▷ (T ⊗ T')) ▷ T' ⊗≫
        T ◁ (w ▷ T ≫ (β_ T T).hom) ▷ (T' ⊗ T') ⊗≫ D.alphaBar ▷ (T ⊗ (T' ⊗ T')) ⊗≫
        T ◁ (D.alpha ▷ T' ≫ (α_ T T T').hom ≫ T ◁ (β_ T T').hom ≫ (α_ T T' T).inv ≫
          (β_ T T').hom ▷ T ≫ (α_ T' T T).hom) ▷ T' ⊗≫
        ((T ⊗ T') ⊗ T) ◁ ev ⊗≫ cap ▷ T ⊗≫ 𝟙 (T ⊗ (T' ⊗ T)) := by
      rw [hpre, whisker_exchange (g := ev)]; simp only [w, T]; monoidal
    _ = 𝟙 _ ⊗≫ D.alphaBar ▷ T' ⊗≫ T ◁ (T ◁ hη ≫ w ▷ (T ⊗ T')) ▷ T' ⊗≫
        T ◁ ((β_ T T).hom ▷ T') ▷ T' ⊗≫
        (D.alphaBar ▷ (T ⊗ T') ≫ (T ⊗ T) ◁ (β_ T T').hom) ▷ T' ⊗≫
        T ◁ ((β_ T T').hom ▷ T) ▷ T' ⊗≫
        ((T ⊗ T') ◁ (D.alpha ▷ T' ⊗≫ T ◁ ev ≫ (ρ_ T).hom) ≫ cap ▷ T) ⊗≫
          𝟙 (T ⊗ (T' ⊗ T)) := by
      rw [whisker_exchange, hu]; monoidal
    _ = 𝟙 _ ⊗≫ D.alphaBar ▷ T' ⊗≫ T ◁ (w ▷ 𝟙_ C) ▷ T' ⊗≫
        T ◁ (T ◁ hη ≫ (α_ T T T').inv ≫ (β_ T T).hom ▷ T' ≫ (α_ T T T').hom ≫
          T ◁ (β_ T T').hom) ▷ T' ⊗≫
        D.alphaBar ▷ ((T' ⊗ T) ⊗ T') ⊗≫
        T ◁ ((β_ T T').hom ▷ T) ▷ T' ⊗≫
        cap ▷ ((T ⊗ T) ⊗ T') ⊗≫ (T ⊗ T') ◁ (D.alpha ▷ T' ⊗≫ T ◁ ev ≫ (ρ_ T).hom) ⊗≫
          𝟙 (T ⊗ (T' ⊗ T)) := by
      rw [← whisker_exchange (f := D.alphaBar), whisker_exchange (f := cap),
        whisker_exchange (f := w)]
      monoidal
    _ = 𝟙 _ ⊗≫ D.alphaBar ▷ T' ⊗≫ T ◁ w ▷ T' ⊗≫
        ((ρ_ T).inv ≫ T ◁ η_ T T') ▷ (T ⊗ T') ⊗≫
        (T ◁ w0 ≫ D.alphaBar) ▷ (T' ⊗ (T ⊗ T')) ⊗≫
        T ◁ ((β_ T T').hom ▷ T) ▷ T' ⊗≫
        cap ▷ ((T ⊗ T) ⊗ T') ⊗≫ (T ⊗ T') ◁ (D.alpha ▷ T' ⊗≫ T ◁ ev ≫ (ρ_ T).hom) ⊗≫
          𝟙 (T ⊗ (T' ⊗ T)) := by
      rw [hpass]; simp only [hη]; monoidal
    _ = 𝟙 _ ⊗≫ D.alphaBar ▷ T' ⊗≫ T ◁ w ▷ T' ⊗≫
        ((ρ_ T).inv ≫ T ◁ η_ T T' ≫ (α_ T T T').inv ≫ D.alphaBar ▷ T') ▷ (T ⊗ T') ⊗≫
        (w0 ▷ (T ⊗ T') ≫ T ◁ (β_ T T').hom) ▷ (T ⊗ T') ⊗≫
        cap ▷ ((T ⊗ T) ⊗ T') ⊗≫ (T ⊗ T') ◁ (D.alpha ▷ T' ⊗≫ T ◁ ev ≫ (ρ_ T).hom) ⊗≫
          𝟙 (T ⊗ (T' ⊗ T)) := by
      rw [hab]; monoidal
    _ = 𝟙 _ ⊗≫ D.alphaBar ▷ T' ⊗≫ T ◁ w ▷ T' ⊗≫
        ((ρ_ T).inv ≫ T ◁ η_ T T' ≫ (α_ T T T').inv ≫ D.alphaBar ▷ T' ≫ (α_ T T T').hom ≫
          T ◁ (β_ T T').hom) ▷ (T ⊗ T') ⊗≫
        (w0 ▷ T' ≫ cap) ▷ ((T ⊗ T) ⊗ T') ⊗≫
          (T ⊗ T') ◁ (D.alpha ▷ T' ⊗≫ T ◁ ev ≫ (ρ_ T).hom) ⊗≫
          𝟙 (T ⊗ (T' ⊗ T)) := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ D.alphaBar ▷ T' ⊗≫ T ◁ w ▷ T' ⊗≫ T ◁ c ▷ (T ⊗ T') ⊗≫
        (crossedCup θ D.alphaBar ≫ w0 ▷ T' ≫ cap) ▷ ((T ⊗ T) ⊗ T') ⊗≫
          (T ⊗ T') ◁ (D.alpha ▷ T' ⊗≫ T ◁ ev ≫ (ρ_ T).hom) ⊗≫
          𝟙 (T ⊗ (T' ⊗ T)) := by
      rw [hcup]; monoidal
    _ = 𝟙 _ ⊗≫ D.alphaBar ▷ T' ⊗≫ T ◁ w ▷ T' ⊗≫
        (T ◁ c ≫ q1 ▷ (T' ⊗ T)) ▷ (T ⊗ T') ⊗≫
        (Cd ▷ (T ⊗ T) ⊗≫ (T ⊗ T') ◁ D.alpha) ▷ T' ⊗≫
          ((T ⊗ T') ⊗ T) ◁ ev ⊗≫ 𝟙 (T ⊗ (T' ⊗ T)) := by
      rw [hlaw]; monoidal
    _ = 𝟙 _ ⊗≫ (D.alphaBar ≫ T ◁ w ≫ q1 ▷ T) ▷ T' ⊗≫
        (𝟙 (T ⊗ T) ⊗≫ T ◁ c ▷ T ⊗≫ Cd ▷ (T ⊗ T) ⊗≫ (T ⊗ T') ◁ D.alpha) ▷ T' ⊗≫
          ((T ⊗ T') ⊗ T) ◁ ev ⊗≫ 𝟙 (T ⊗ (T' ⊗ T)) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (D.alphaBar ≫ T ◁ w ≫ q1 ▷ T ≫ contraction (D.actAt 1) l) ▷ T' ⊗≫
        (𝟙 (T ⊗ T) ⊗≫ T ◁ c ▷ T ⊗≫ (T ⊗ T') ◁ D.alpha) ▷ T' ⊗≫
          ((T ⊗ T') ⊗ T) ◁ ev ⊗≫ 𝟙 (T ⊗ (T' ⊗ T)) := by
      rw [coevaluation_contraction D D.alpha_isBalanced]; monoidal
    _ = _ := by rw [hbal]; simp only [c, ev]; monoidal

end FieldTheoryResults.Orbifold

end
