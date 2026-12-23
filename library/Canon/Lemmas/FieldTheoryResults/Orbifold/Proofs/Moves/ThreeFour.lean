/-
The move that exchanges the tetrahedra around the edge `34`.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Moves.ZeroOneOpposite

/-!
# The move of the pattern `{3, 4}`

Of five vertices `0 < 1 < 2 < 3 < 4` the three tetrahedra around the edge `34` are `0234` of one
sign and `0134`, `1234` of the other; the two about the triangle `012` are `0123` and `0124`.
The last two of the three are turned into three, of which the first is `0123`, and a bent inverse
law removes the tetrahedron `0234`.

## Main results

* `FieldTheoryResults.Orbifold.alphaBar_threeFour_pair`: the last two of the three.
* `FieldTheoryResults.Orbifold.crossedCup_evaluation`: a bent vertex before the evaluation.
* `FieldTheoryResults.Orbifold.alpha_threeFour`: the identity.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- Two vertices back are a vertex, one back, a crossing and another one back, with `ψ²` on the
edge `02` between the first and the last. -/
theorem alphaBar_threeFour_pair :
    D.alphaBar ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ D.alphaBar =
      (α_ D.T D.T D.T).hom ≫ D.T ◁ (D.alpha ≫ D.T ◁ D.weightLeft) ≫ (α_ D.T D.T D.T).inv ≫
        D.alphaBar ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ (β_ D.T D.T).hom ≫
          (α_ D.T D.T D.T).inv ≫ D.alphaBar ▷ D.T ≫ (α_ D.T D.T D.T).hom := by
  let a := (α_ D.T D.T D.T).hom
  let a' := (α_ D.T D.T D.T).inv
  let l := D.bimodule.actLeft
  let w := D.weightLeft
  let C1 := contraction (D.actAt 1) l
  have hbar : D.alphaBar ≫ C1 = D.alphaBar := D.alphaBar_contraction
  have hslide : C1 ▷ D.T ≫ a ≫ D.T ◁ D.alphaBar =
      a ≫ D.T ◁ D.alphaBar ≫ a' ≫ C1 ▷ D.T ≫ a := by
    have hl : l ▷ D.T ≫ D.alphaBar =
        (α_ D.A D.T D.T).hom ≫ D.A ◁ D.alphaBar ≫ actFirstLeft l D.T := by
      rw [← D.alphaBar_left]; simp [l, actFirstLeft]
    rw [DefectTQFT.whiskerLeft_contraction (D.actAt 1) (l' := actFirstLeft l D.T) hl,
      contraction_actFirstLeft]
  have hout : D.weightAt 1 ▷ D.T ≫ D.alpha ≫ D.T ◁ w ≫ D.alphaBar = C1 := by
    have e : D.alpha ≫ D.T ◁ w ≫ D.alphaBar = C1 ≫ D.T ◁ D.weightLeftInv := D.alpha_alphaBar
    have e' : D.weightAt 1 ▷ D.T ≫ C1 = C1 ≫ D.T ◁ w := by
      simp only [C1, l, w]
      rw [weightAt_eq, (contraction_isBalanced (D.actAt_mul 1) D.bimodule.mul_actLeft).actRightBy_eq,
        ← weightLeft_eq, whiskerLeft_comp_contraction D D.actLeft_weightLeft]
    rw [e, reassoc_of% e', ← MonoidalCategory.whiskerLeft_comp, weightLeft_weightLeftInv,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have h := congrArg (fun z => a ≫ z ≫ a' ≫ (D.T ◁ w ≫ D.alphaBar) ▷ D.T ≫ a) (alpha_oneFour D)
  calc
    _ = D.alphaBar ▷ D.T ≫ C1 ▷ D.T ≫ a ≫ D.T ◁ D.alphaBar := by
      rw [← comp_whiskerRight_assoc, hbar]
    _ = D.alphaBar ▷ D.T ≫ a ≫ D.T ◁ D.alphaBar ≫ a' ≫
        (D.weightAt 1 ▷ D.T ≫ D.alpha ≫ D.T ◁ w ≫ D.alphaBar) ▷ D.T ≫ a := by
      rw [hslide, hout]
    _ = a ≫ D.T ◁ D.alpha ≫ a' ≫ D.alphaBar ▷ D.T ≫ a ≫ D.T ◁ (β_ D.T D.T).hom ≫ a' ≫
        (D.T ◁ w ≫ D.alphaBar) ▷ D.T ≫ a := by
      simp only [a, a'] at h ⊢
      simpa using h
    _ = 𝟙 _ ⊗≫ D.T ◁ D.alpha ⊗≫ D.alphaBar ▷ D.T ⊗≫
        D.T ◁ (D.T ◁ w ≫ (β_ D.T D.T).hom) ⊗≫ D.alphaBar ▷ D.T ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_right]; simp only [a, a']; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ D.alpha ⊗≫ ((D.T ⊗ D.T) ◁ w ≫ D.alphaBar ▷ D.T) ⊗≫
        D.T ◁ (β_ D.T D.T).hom ⊗≫ D.alphaBar ▷ D.T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by monoidal

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A vertex back with its second input bent, before the evaluation of its second output. -/
theorem crossedCup_evaluation {T : C} (f : T ⊗ T ⟶ T ⊗ T) :
    (𝟙 ((T ⊗ (Tᘁ : C)) ⊗ T) ⊗≫ crossedCup θ f ▷ T ⊗≫ T ◁ ε_ T (Tᘁ : C) ⊗≫ 𝟙 T) =
      (𝟙 ((T ⊗ (Tᘁ : C)) ⊗ T) ⊗≫ T ◁ (β_ (Tᘁ : C) T).hom ⊗≫ f ▷ (Tᘁ : C) ⊗≫
        T ◁ evaluationTwisted θ T ⊗≫ 𝟙 T) := by
  let T' : C := (Tᘁ : C)
  let ev := evaluationTwisted θ T
  have h : (β_ T' T').inv ▷ T ≫ (α_ T' T' T).hom ≫ T' ◁ ε_ T T' ≫ (ρ_ T').hom =
      (α_ T' T' T).hom ≫ T' ◁ (β_ T' T).hom ≫ (α_ T' T T').inv ≫ ε_ T T' ▷ T' ≫
        (λ_ T').hom := by
    have h := BraidedCategory.braiding_naturality_right_assoc T' (ε_ T T') (λ_ T').hom
    rw [braiding_tensorUnit_right, braiding_tensor_right_hom] at h
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    rw [h]; simp [T']
  calc
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ (T' ⊗ T) ⊗≫ (T ⊗ T) ◁ (β_ T' T').inv ▷ T ⊗≫
        f ▷ (T' ⊗ (T' ⊗ T)) ⊗≫ T ◁ (ev ▷ (T' ⊗ T) ≫ 𝟙_ C ◁ ε_ T T') ⊗≫ 𝟙 T := by
      simp only [crossedCup, ev, T']; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ (T' ⊗ T) ⊗≫ (T ⊗ T) ◁ (β_ T' T').inv ▷ T ⊗≫
        (f ▷ (T' ⊗ (T' ⊗ T)) ≫ (T ⊗ T) ◁ (T' ◁ ε_ T T')) ⊗≫ T ◁ ev ⊗≫ 𝟙 T := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ (T' ⊗ T) ⊗≫
        (T ⊗ T) ◁ ((β_ T' T').inv ▷ T ≫ (α_ T' T' T).hom ≫ T' ◁ ε_ T T' ≫ (ρ_ T').hom) ⊗≫
          f ▷ T' ⊗≫ T ◁ ev ⊗≫ 𝟙 T := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (η_ T T' ▷ (T' ⊗ T) ≫ (T ⊗ T') ◁ (β_ T' T).hom) ⊗≫
        T ◁ (T ◁ ε_ T T') ▷ T' ⊗≫ f ▷ T' ⊗≫ T ◁ ev ⊗≫ 𝟙 T := by
      rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (β_ T' T).hom ⊗≫
        T ◁ (η_ T T' ▷ T ≫ (α_ T T' T).hom ≫ T ◁ ε_ T T') ▷ T' ⊗≫ f ▷ T' ⊗≫ T ◁ ev ⊗≫ 𝟙 T := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation]; simp only [ev, T']; monoidal

/-- **The move `{3, 4}`**: `α`, `ᾱ`, `ᾱ` around the edge `34`, with `ψ²` there, are `α` and
`ᾱ`. -/
theorem alpha_threeFour :
    let T := D.T
    let T' : C := (D.Tᘁ : C)
    (𝟙 (T ⊗ (T' ⊗ T)) ⊗≫
        T ◁ (η_ T T' ≫ D.weightAt 1 ▷ T') ▷ (T' ⊗ T) ⊗≫
        D.alpha ▷ (T' ⊗ (T' ⊗ T)) ⊗≫
        T ◁ (β_ T' T).inv ▷ (T' ⊗ T) ⊗≫
        (T ⊗ T') ◁ evaluationTwisted θ T ▷ T ⊗≫
        T ◁ (β_ T' T).hom ⊗≫
        D.alphaBar ▷ T' ⊗≫
        (T ⊗ T) ◁ η_ T T' ▷ T' ⊗≫
        T ◁ D.alphaBar ▷ (T' ⊗ T') ⊗≫
        (T ⊗ T) ◁ (β_ T T').hom ▷ T' ⊗≫
        ((T ⊗ T) ⊗ T') ◁ evaluationTwisted θ T ⊗≫
        𝟙 (T ⊗ (T ⊗ T'))) =
      (𝟙 (T ⊗ (T' ⊗ T)) ⊗≫
        (T ⊗ (T' ⊗ T)) ◁ η_ T T' ⊗≫
        (T ⊗ T') ◁ D.alpha ▷ T' ⊗≫
        T ◁ ε_ T T' ▷ (T ⊗ T') ⊗≫
        D.alphaBar ▷ T' ⊗≫
        𝟙 (T ⊗ (T ⊗ T'))) := by
  intro T T'
  let ev := evaluationTwisted θ T
  let l := D.bimodule.actLeft
  let w := D.weightLeft
  let q := D.weightLeftInv
  let w1 := D.weightAt 1
  let q0 := D.weightAtInv 0
  let cup := crossedCup θ D.alphaBar
  let B := crossedCap θ D.alpha ≫ w1 ▷ T'
  let Cd := contraction (D.actAt 0) (dualActRight θ (D.actAt 0))
  let C0 := contraction (D.actAt 0) l
  let K := D.alpha ≫ T ◁ w
  have hcd : T ◁ w1 ≫ D.alpha = D.alpha ≫ w1 ▷ T := by
    simp only [w1, weightAt_eq]
    exact alpha_edge_cd D _
  have hB : (𝟙 (T ⊗ (𝟙_ C ⊗ T')) ⊗≫ T ◁ (η_ T T' ≫ w1 ▷ T') ▷ T' ⊗≫
      D.alpha ▷ (T' ⊗ T') ⊗≫ T ◁ (β_ T' T).inv ▷ T' ⊗≫ (T ⊗ T') ◁ ev ⊗≫ 𝟙 (T ⊗ T')) =
      𝟙 _ ⊗≫ B := by
    calc
      _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫ (T ◁ w1 ≫ D.alpha) ▷ (T' ⊗ T') ⊗≫
          T ◁ (β_ T' T).inv ▷ T' ⊗≫ (T ⊗ T') ◁ ev ⊗≫ 𝟙 (T ⊗ T') := by monoidal
      _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫ D.alpha ▷ (T' ⊗ T') ⊗≫
          (w1 ▷ ((T ⊗ T') ⊗ T') ≫ T ◁ ((β_ T' T).inv ▷ T' ⊗≫ T' ◁ ev ⊗≫ 𝟙 T')) ⊗≫
          𝟙 (T ⊗ T') := by
        rw [hcd]; monoidal
      _ = _ := by rw [← whisker_exchange]; simp only [B, crossedCap, ev, T']; monoidal
  have hev : (β_ T T').hom ▷ T' ≫ (α_ T' T T').hom ≫ T' ◁ ev ≫ (ρ_ T').hom =
      (α_ T T' T').hom ≫ T ◁ (β_ T' T').inv ≫ (α_ T T' T').inv ≫ ev ▷ T' ≫ (λ_ T').hom := by
    have h := BraidedCategory.braiding_naturality_left_assoc ev T' (ρ_ T').hom
    rw [braiding_tensorUnit_left, braiding_tensor_left_hom] at h
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    rw [h]; simp [T']; rfl
  have hturn : (λ_ T').inv ≫ η_ T T' ▷ T' ≫ (α_ T T' T').hom ≫ T ◁ (β_ T' T').inv =
      (ρ_ T').inv ≫ T' ◁ η_ T T' ≫ (α_ T' T T').inv ≫ (β_ T' T).hom ▷ T' ≫
        (α_ T T' T').hom := by
    have h := congrArg (fun z => (ρ_ T').inv ≫ z ≫ T ◁ (β_ T' T').inv)
      (whiskerLeft_braiding_pair (η_ T T') T')
    simp [T', T] at h ⊢
    exact h.symm
  have hK : T' ◁ K ≫ (α_ T' T T).inv ≫ (β_ T' T).hom ▷ T ≫ (α_ T T' T).hom ≫
      T ◁ (β_ T' T).hom = (α_ T' T T).inv ≫ (β_ T' T).hom ▷ T ≫ (α_ T T' T).hom ≫
        T ◁ (β_ T' T).hom ≫ (α_ T T T').inv ≫ K ▷ T' ≫ (α_ T T T').hom := by
    have h := BraidedCategory.braiding_naturality_right_assoc T' K (α_ T T T').hom
    rw [braiding_tensor_right_hom] at h
    simpa using h
  have hev' : T ◁ (β_ T' T).hom ≫ (α_ T T T').inv ≫ (β_ T T).hom ▷ T' ≫ (α_ T T T').hom ≫
      T ◁ ev ≫ (ρ_ T).hom = (α_ T T' T).inv ≫ ev ▷ T ≫ (λ_ T).hom := by
    have h := BraidedCategory.braiding_naturality_left_assoc ev T (ρ_ T).hom
    rw [braiding_tensorUnit_left, braiding_tensor_left_hom] at h
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    rw [h]; simp [T']; rfl
  have hlaw : B ≫ cup = q0 ▷ T' ≫ Cd := by
    simp only [B, Category.assoc]
    exact D.crossed_alpha_alphaBar
  have hq : q0 ▷ T ≫ D.alphaBar = T ◁ q ≫ D.alphaBar := by
    simp only [q0, q, weightAtInv_eq, weightLeftInv_eq]
    exact alphaBar_edge_ac D _
  have hbar : D.alpha ≫ T ◁ w ≫ C0 ≫ T ◁ q = D.alpha := by
    simp only [C0, l, w, q, T]
    rw [reassoc_of% whiskerLeft_comp_contraction D D.actLeft_weightLeft,
      ← MonoidalCategory.whiskerLeft_comp, weightLeft_weightLeftInv,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
    exact D.alpha_contraction
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 (T ⊗ (𝟙_ C ⊗ T')) ⊗≫ T ◁ (η_ T T' ≫ w1 ▷ T') ▷ T' ⊗≫
          D.alpha ▷ (T' ⊗ T') ⊗≫ T ◁ (β_ T' T).inv ▷ T' ⊗≫ (T ⊗ T') ◁ ev ⊗≫ 𝟙 (T ⊗ T')) ▷ T ⊗≫
        T ◁ (β_ T' T).hom ⊗≫ D.alphaBar ▷ T' ⊗≫
        (T ⊗ T) ◁ η_ T T' ▷ T' ⊗≫ T ◁ D.alphaBar ▷ (T' ⊗ T') ⊗≫
          (T ⊗ T) ◁ ((β_ T T').hom ▷ T' ≫ (α_ T' T T').hom ≫ T' ◁ ev ≫ (ρ_ T').hom) ⊗≫ 𝟙 _ := by
      simp only [w1, ev]; monoidal
    _ = 𝟙 _ ⊗≫ B ▷ T ⊗≫ T ◁ (β_ T' T).hom ⊗≫ D.alphaBar ▷ T' ⊗≫
        (T ⊗ T) ◁ η_ T T' ▷ T' ⊗≫
        T ◁ (D.alphaBar ▷ (T' ⊗ T') ≫ (T ⊗ T) ◁ (β_ T' T').inv) ⊗≫
          (T ⊗ T) ◁ ev ▷ T' ⊗≫ 𝟙 _ := by
      rw [hB, hev]; monoidal
    _ = 𝟙 _ ⊗≫ B ▷ T ⊗≫ T ◁ (β_ T' T).hom ⊗≫ D.alphaBar ▷ T' ⊗≫
        (T ⊗ T) ◁ ((λ_ T').inv ≫ η_ T T' ▷ T' ≫ (α_ T T' T').hom ≫ T ◁ (β_ T' T').inv) ⊗≫
        T ◁ D.alphaBar ▷ (T' ⊗ T') ⊗≫ (T ⊗ T) ◁ ev ▷ T' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (f := D.alphaBar)]; monoidal
    _ = 𝟙 _ ⊗≫ B ▷ T ⊗≫ T ◁ (β_ T' T).hom ⊗≫
        ((D.alphaBar ▷ T') ▷ 𝟙_ C ≫ ((T ⊗ T) ⊗ T') ◁ η_ T T') ⊗≫
        (T ⊗ T) ◁ (β_ T' T).hom ▷ T' ⊗≫
        T ◁ D.alphaBar ▷ (T' ⊗ T') ⊗≫ (T ⊗ T) ◁ ev ▷ T' ⊗≫ 𝟙 _ := by
      rw [hturn]; monoidal
    _ = 𝟙 _ ⊗≫ B ▷ T ⊗≫ ((T ◁ (β_ T' T).hom) ▷ 𝟙_ C ≫ (T ⊗ (T ⊗ T')) ◁ η_ T T') ⊗≫
        (D.alphaBar ▷ (T' ⊗ T) ≫ (T ⊗ T) ◁ (β_ T' T).hom) ▷ T' ⊗≫
        T ◁ D.alphaBar ▷ (T' ⊗ T') ⊗≫ (T ⊗ T) ◁ ev ▷ T' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (f := D.alphaBar ▷ T')]; monoidal
    _ = 𝟙 _ ⊗≫ B ▷ T ⊗≫ (T ⊗ (T' ⊗ T)) ◁ η_ T T' ⊗≫
        T ◁ ((β_ T' T).hom ▷ T ≫ (α_ T T' T).hom ≫ T ◁ (β_ T' T).hom) ▷ T' ⊗≫
        (D.alphaBar ▷ T ≫ (α_ T T T).hom ≫ T ◁ D.alphaBar) ▷ (T' ⊗ T') ⊗≫
          (T ⊗ T) ◁ ev ▷ T' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ B ▷ T ⊗≫ (T ⊗ (T' ⊗ T)) ◁ η_ T T' ⊗≫
        T ◁ ((α_ T' T T).inv ≫ (β_ T' T).hom ▷ T ≫ (α_ T T' T).hom ≫ T ◁ (β_ T' T).hom ≫
          (α_ T T T').inv ≫ K ▷ T' ≫ (α_ T T T').hom) ▷ T' ⊗≫
        D.alphaBar ▷ (T ⊗ (T' ⊗ T')) ⊗≫ T ◁ (β_ T T).hom ▷ (T' ⊗ T') ⊗≫
          (D.alphaBar ▷ (T ⊗ T') ≫ (T ⊗ T) ◁ ev) ▷ T' ⊗≫ 𝟙 _ := by
      rw [alphaBar_threeFour_pair]; simp only [K, w, T]; monoidal
    _ = 𝟙 _ ⊗≫ B ▷ T ⊗≫ (T ⊗ (T' ⊗ T)) ◁ η_ T T' ⊗≫ (T ⊗ T') ◁ K ▷ T' ⊗≫
        T ◁ (β_ T' T).hom ▷ T ▷ T' ⊗≫
        ((T ⊗ T) ◁ (β_ T' T).hom ≫ D.alphaBar ▷ (T ⊗ T')) ▷ T' ⊗≫
        T ◁ ((β_ T T).hom ▷ T' ≫ (α_ T T T').hom ≫ T ◁ ev ≫ (ρ_ T).hom) ▷ T' ⊗≫
          D.alphaBar ▷ T' ⊗≫ 𝟙 _ := by
      rw [← hK, ← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ B ▷ T ⊗≫ (T ⊗ (T' ⊗ T)) ◁ η_ T T' ⊗≫ (T ⊗ T') ◁ K ▷ T' ⊗≫
        T ◁ (β_ T' T).hom ▷ T ▷ T' ⊗≫ D.alphaBar ▷ (T' ⊗ T) ▷ T' ⊗≫
        T ◁ (T ◁ (β_ T' T).hom ≫ (α_ T T T').inv ≫ (β_ T T).hom ▷ T' ≫ (α_ T T T').hom ≫
          T ◁ ev ≫ (ρ_ T).hom) ▷ T' ⊗≫
          D.alphaBar ▷ T' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ B ▷ T ⊗≫ (T ⊗ (T' ⊗ T)) ◁ η_ T T' ⊗≫ (T ⊗ T') ◁ K ▷ T' ⊗≫
        (𝟙 ((T ⊗ T') ⊗ T) ⊗≫ T ◁ (β_ T' T).hom ⊗≫ D.alphaBar ▷ T' ⊗≫ T ◁ ev ⊗≫ 𝟙 T) ▷
            (T ⊗ T') ⊗≫
          D.alphaBar ▷ T' ⊗≫ 𝟙 _ := by
      rw [hev']; monoidal
    _ = 𝟙 _ ⊗≫ (B ▷ (T ⊗ 𝟙_ C) ≫
          (T ⊗ T') ◁ (T ◁ η_ T T' ≫ (α_ T T T').inv ≫ K ▷ T')) ⊗≫
        cup ▷ (T ⊗ T) ▷ T' ⊗≫ T ◁ ε_ T T' ▷ (T ⊗ T') ⊗≫ D.alphaBar ▷ T' ⊗≫ 𝟙 _ := by
      simp only [ev, T']
      rw [← crossedCup_evaluation]; simp only [cup]; monoidal
    _ = 𝟙 _ ⊗≫ (T ⊗ T') ◁ (T ◁ η_ T T' ≫ (α_ T T T').inv ≫ K ▷ T') ⊗≫
        (B ≫ cup) ▷ (T ⊗ T) ▷ T' ⊗≫ T ◁ ε_ T T' ▷ (T ⊗ T') ⊗≫ D.alphaBar ▷ T' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (T ⊗ T') ◁ (T ◁ η_ T T' ≫ (α_ T T T').inv ≫ K ▷ T') ⊗≫
        q0 ▷ ((T' ⊗ (T ⊗ T)) ⊗ T') ⊗≫
        (𝟙 ((T ⊗ T') ⊗ (T ⊗ T)) ⊗≫ Cd ▷ (T ⊗ T) ⊗≫ T ◁ ε_ T T' ▷ T ⊗≫ D.alphaBar) ▷ T' ⊗≫
          𝟙 _ := by
      rw [hlaw]; monoidal
    _ = 𝟙 _ ⊗≫ (T ⊗ (T' ⊗ T)) ◁ η_ T T' ⊗≫ (T ⊗ T') ◁ K ▷ T' ⊗≫
        (q0 ▷ (T' ⊗ (T ⊗ T)) ≫ T ◁ (T' ◁ C0 ⊗≫ ε_ T T' ▷ T ⊗≫ 𝟙 T)) ▷ T' ⊗≫
          D.alphaBar ▷ T' ⊗≫ 𝟙 _ := by
      simp only [Cd, C0, l, T, T']
      rw [contraction_evaluation D D.alphaBar_isBalanced]; monoidal
    _ = 𝟙 _ ⊗≫ (T ⊗ (T' ⊗ T)) ◁ η_ T T' ⊗≫ (T ⊗ T') ◁ (K ≫ C0) ▷ T' ⊗≫
        T ◁ ε_ T T' ▷ (T ⊗ T') ⊗≫ (q0 ▷ T ≫ D.alphaBar) ▷ T' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (T ⊗ (T' ⊗ T)) ◁ η_ T T' ⊗≫ (T ⊗ T') ◁ (K ≫ C0) ▷ T' ⊗≫
        T ◁ (ε_ T T' ▷ T ≫ 𝟙_ C ◁ q) ▷ T' ⊗≫ D.alphaBar ▷ T' ⊗≫ 𝟙 _ := by
      rw [hq]; monoidal
    _ = 𝟙 _ ⊗≫ (T ⊗ (T' ⊗ T)) ◁ η_ T T' ⊗≫
        (T ⊗ T') ◁ (D.alpha ≫ T ◁ w ≫ C0 ≫ T ◁ q) ▷ T' ⊗≫
        T ◁ ε_ T T' ▷ (T ⊗ T') ⊗≫ D.alphaBar ▷ T' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; simp only [K]; monoidal
    _ = _ := by rw [hbar]

end FieldTheoryResults.Orbifold

end
