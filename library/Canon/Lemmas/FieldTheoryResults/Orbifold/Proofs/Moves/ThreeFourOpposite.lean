/-
The move around the edge `34` with the other signs.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Moves.ThreeFour

/-!
# The move of the pattern `{3, 4}` with the other signs

The tetrahedra `1234`, `0134` now come first and `0234` follows them.  The first two are turned
into three, of which the last is `0123`, and a bent inverse law removes the tetrahedron `0234`.

## Main results

* `FieldTheoryResults.Orbifold.alpha_threeFour_pair`: the first two of the three.
* `FieldTheoryResults.Orbifold.coevaluation_crossedCap`: a bent vertex after a turn.
* `FieldTheoryResults.Orbifold.alpha_threeFour_opposite`: the identity.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- Two vertices are a vertex, a crossing back, another vertex and one back, with `ψ²` on the
edge `02` before the last. -/
theorem alpha_threeFour_pair :
    D.T ◁ D.alpha ≫ (α_ D.T D.T D.T).inv ≫ D.alpha ▷ D.T ≫ (α_ D.T D.T D.T).hom =
      (α_ D.T D.T D.T).inv ≫ D.alpha ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ (β_ D.T D.T).inv ≫
        (α_ D.T D.T D.T).inv ≫ D.alpha ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫
          D.T ◁ (D.T ◁ D.weightLeft ≫ D.alphaBar) := by
  let a := (α_ D.T D.T D.T).hom
  let a' := (α_ D.T D.T D.T).inv
  let l := D.bimodule.actLeft
  let w := D.weightLeft
  let q := D.weightLeftInv
  let C1 := contraction (D.actAt 1) l
  have hpent : D.alpha ▷ D.T ≫ a ≫ D.T ◁ (β_ D.T D.T).inv ≫ a' ≫ D.alpha ▷ D.T =
      a ≫ D.T ◁ D.alpha ≫ a' ≫ (D.alpha ⊗ₘ w) ≫ a ≫ D.T ◁ D.alpha ≫ a' := D.pentagon
  have hout : D.alpha ≫ D.T ◁ w ≫ D.alphaBar = C1 ≫ D.T ◁ q := D.alpha_alphaBar
  have hC0 : a ≫ D.T ◁ contraction (D.actAt 0) l ≫ a' ≫ D.alpha ▷ D.T ≫ a =
      D.alpha ▷ D.T ≫ a ≫ D.T ◁ C1 :=
    whiskerRight_contraction_sheet (isCrossing_alpha D)
  have hC0a : D.alpha ≫ contraction (D.actAt 0) l = D.alpha := D.alpha_contraction
  have hwC : D.T ◁ w ≫ C1 = C1 ≫ D.T ◁ w := whiskerLeft_comp_contraction D D.actLeft_weightLeft
  symm
  calc
    _ = a' ≫ (D.alpha ▷ D.T ≫ a ≫ D.T ◁ (β_ D.T D.T).inv ≫ a' ≫ D.alpha ▷ D.T) ≫ a ≫
        D.T ◁ (D.T ◁ w ≫ D.alphaBar) := by
      simp only [a, a', w, Category.assoc]
    _ = D.T ◁ D.alpha ≫ a' ≫ (D.alpha ⊗ₘ w) ≫ a ≫
        D.T ◁ (D.alpha ≫ D.T ◁ w ≫ D.alphaBar) := by
      rw [hpent]; simp [a, a']
    _ = D.T ◁ D.alpha ≫ a' ≫ D.alpha ▷ D.T ≫ a ≫ D.T ◁ ((D.T ◁ w ≫ C1) ≫ D.T ◁ q) := by
      rw [hout, MonoidalCategory.tensorHom_def]; simp [a]
    _ = D.T ◁ D.alpha ≫ a' ≫ D.alpha ▷ D.T ≫ a ≫ D.T ◁ C1 := by
      rw [hwC, Category.assoc, ← MonoidalCategory.whiskerLeft_comp D.T w q,
        weightLeft_weightLeftInv, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    _ = _ := by
      rw [← hC0]
      simp only [a', Iso.inv_hom_id_assoc, a]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, hC0a]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A vertex with its second input bent, after a turn of its second output. -/
theorem coevaluation_crossedCap (hθ : TensorCat.IsRibbon θ) {T : C} (f : T ⊗ T ⟶ T ⊗ T) :
    (ρ_ T).inv ≫ T ◁ TensorCat.coevaluationTwisted θ T ≫ (α_ T (Tᘁ : C) T).inv ≫
        crossedCap θ f ▷ T ≫ (α_ T (Tᘁ : C) T).hom =
      (ρ_ T).inv ≫ T ◁ η_ T (Tᘁ : C) ≫ (α_ T T (Tᘁ : C)).inv ≫ f ▷ (Tᘁ : C) ≫
        (α_ T T (Tᘁ : C)).hom ≫ T ◁ (β_ (Tᘁ : C) T).inv := by
  let T' : C := (Tᘁ : C)
  let c := TensorCat.coevaluationTwisted θ T
  let ev := evaluationTwisted θ T
  calc
    _ = 𝟙 _ ⊗≫ T ◁ (𝟙_ C ◁ c ≫ η_ T T' ▷ (T' ⊗ T)) ⊗≫ f ▷ ((T' ⊗ T') ⊗ T) ⊗≫
        T ◁ (β_ T' T).inv ▷ T' ▷ T ⊗≫ (T ⊗ T') ◁ ev ▷ T ⊗≫ 𝟙 _ := by
      simp only [crossedCap, c, ev, T']; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ⊗≫ (((T ⊗ T) ⊗ T') ◁ c ≫ (f ▷ T') ▷ (T' ⊗ T)) ⊗≫
        T ◁ (β_ T' T).inv ▷ T' ▷ T ⊗≫ (T ⊗ T') ◁ ev ▷ T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ⊗≫ f ▷ T' ⊗≫
        T ◁ ((T ⊗ T') ◁ c ≫ (β_ T' T).inv ▷ (T' ⊗ T)) ⊗≫
          (T ⊗ T') ◁ ev ▷ T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ⊗≫ f ▷ T' ⊗≫ T ◁ (β_ T' T).inv ⊗≫
        (T ⊗ T') ◁ (T ◁ c ≫ (α_ T T' T).inv ≫ ev ▷ T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [twisted_zigzag hθ]; monoidal

/-- **The move `{3, 4}`** with the other signs: `α`, `α`, `ᾱ` around the edge `34`, with `ψ²`
there, are `α` and `ᾱ`. -/
theorem alpha_threeFour_opposite :
    let T := D.T
    let T' : C := (D.Tᘁ : C)
    (𝟙 (T ⊗ (T ⊗ T')) ⊗≫
        ((T ⊗ T) ⊗ T') ◁ (η_ T T' ≫ D.weightAt 1 ▷ T') ⊗≫
        (T ⊗ T) ◁ (β_ T T').inv ▷ T' ⊗≫
        T ◁ D.alpha ▷ (T' ⊗ T') ⊗≫
        (T ⊗ T) ◁ evaluationTwisted θ T ▷ T' ⊗≫
        D.alpha ▷ T' ⊗≫
        T ◁ (β_ T' T).inv ⊗≫
        (T ⊗ T') ◁ η_ T T' ▷ T ⊗≫
        T ◁ (β_ T' T).hom ▷ (T' ⊗ T) ⊗≫
        D.alphaBar ▷ (T' ⊗ (T' ⊗ T)) ⊗≫
        T ◁ evaluationTwisted θ T ▷ (T' ⊗ T) ⊗≫
        𝟙 (T ⊗ (T' ⊗ T))) =
      (𝟙 (T ⊗ (T ⊗ T')) ⊗≫
        D.alpha ▷ T' ⊗≫
        T ◁ TensorCat.coevaluationTwisted θ T ▷ (T ⊗ T') ⊗≫
        (T ⊗ T') ◁ D.alphaBar ▷ T' ⊗≫
        (T ⊗ (T' ⊗ T)) ◁ evaluationTwisted θ T ⊗≫
        𝟙 (T ⊗ (T' ⊗ T))) := by
  intro T T'
  let ev := evaluationTwisted θ T
  let c := TensorCat.coevaluationTwisted θ T
  let l := D.bimodule.actLeft
  let w := D.weightLeft
  let q := D.weightLeftInv
  let w1 := D.weightAt 1
  let q0 := D.weightAtInv 0
  let hη := η_ T T' ≫ w1 ▷ T'
  let cup := crossedCup θ D.alphaBar
  let B := crossedCap θ D.alpha ≫ w1 ▷ T'
  let Cd := contraction (D.actAt 0) (dualActRight θ (D.actAt 0))
  let C0 := contraction (D.actAt 0) l
  let K := T ◁ w ≫ D.alphaBar
  have hcd : T ◁ w1 ≫ D.alpha = D.alpha ≫ w1 ▷ T := by
    simp only [w1, weightAt_eq]
    exact alpha_edge_cd D _
  have hcupB : (𝟙 ((T ⊗ T') ⊗ 𝟙_ C) ⊗≫ (T ⊗ T') ◁ η_ T T' ⊗≫ T ◁ (β_ T' T).hom ▷ T' ⊗≫
      D.alphaBar ▷ (T' ⊗ T') ⊗≫ T ◁ ev ▷ T' ⊗≫ 𝟙 (T ⊗ T')) = 𝟙 _ ⊗≫ cup := by
    have h : T' ◁ η_ T T' ≫ (α_ T' T T').inv ≫ (β_ T' T).hom ▷ T' ≫ (α_ T T' T').hom =
        (ρ_ T').hom ≫ (λ_ T').inv ≫ η_ T T' ▷ T' ≫ (α_ T T' T').hom ≫
          T ◁ (β_ T' T').inv := by
      rw [← reassoc_of% whiskerLeft_braiding_pair (η_ T T') T',
        ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id]
      simp [T, T']
    calc
      _ = 𝟙 _ ⊗≫ T ◁ (T' ◁ η_ T T' ≫ (α_ T' T T').inv ≫ (β_ T' T).hom ▷ T' ≫
            (α_ T T' T').hom) ⊗≫
          D.alphaBar ▷ (T' ⊗ T') ⊗≫ T ◁ ev ▷ T' ⊗≫ 𝟙 (T ⊗ T') := by monoidal
      _ = _ := by rw [h]; simp only [cup, crossedCup, ev, T']; monoidal
  have hfront : (ρ_ T).inv ≫ T ◁ hη ≫ (α_ T T T').inv ≫ D.alpha ▷ T' ≫ (α_ T T T').hom ≫
      T ◁ (β_ T' T).inv = (ρ_ T).inv ≫ T ◁ c ≫ (α_ T T' T).inv ≫ B ▷ T ≫ (α_ T T' T).hom := by
    have h := congrArg (fun z => z ≫ w1 ▷ (T' ⊗ T))
      (coevaluation_crossedCap D.isRibbon D.alpha)
    calc
      _ = (ρ_ T).inv ≫ T ◁ η_ T T' ≫ (α_ T T T').inv ≫ (T ◁ w1 ≫ D.alpha) ▷ T' ≫
          (α_ T T T').hom ≫ T ◁ (β_ T' T).inv := by
        simp only [hη]; monoidal
      _ = (ρ_ T).inv ≫ T ◁ η_ T T' ≫ (α_ T T T').inv ≫ D.alpha ▷ T' ≫ (α_ T T T').hom ≫
          (w1 ▷ (T ⊗ T') ≫ T ◁ (β_ T' T).inv) := by
        rw [hcd]; monoidal
      _ = ((ρ_ T).inv ≫ T ◁ η_ T T' ≫ (α_ T T T').inv ≫ D.alpha ▷ T' ≫ (α_ T T T').hom ≫
          T ◁ (β_ T' T).inv) ≫ w1 ▷ (T' ⊗ T) := by
        rw [← whisker_exchange]; simp only [Category.assoc]; rfl
      _ = _ := by
        simp only [T, T'] at h ⊢
        rw [← h]; simp only [B, c, T, T', comp_whiskerRight, Category.assoc]; monoidal
  have hturn : T' ◁ hη ≫ (α_ T' T T').inv ≫ (β_ T T').inv ▷ T' ≫ (α_ T T' T').hom =
      (ρ_ T').hom ≫ (λ_ T').inv ≫ hη ▷ T' ≫ (α_ T T' T').hom ≫ T ◁ (β_ T' T').hom := by
    rw [← reassoc_of% whiskerLeft_braiding_inv_pair hη T', ← MonoidalCategory.whiskerLeft_comp,
      Iso.inv_hom_id]
    simp [T, T']
  have hev : T ◁ (β_ T' T').hom ≫ (α_ T T' T').inv ≫ ev ▷ T' ≫ (λ_ T').hom =
      (α_ T T' T').inv ≫ (β_ T' T).inv ▷ T' ≫ (α_ T' T T').hom ≫ T' ◁ ev ≫ (ρ_ T').hom := by
    have h := BraidedCategory.braiding_naturality_right_assoc T' ev (λ_ T').hom
    rw [braiding_tensorUnit_right, braiding_tensor_right_hom] at h
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    rw [h]; simp [T']; rfl
  have hK : (α_ T T T').inv ≫ K ▷ T' ≫ (α_ T T T').hom ≫ T ◁ (β_ T' T).inv ≫
      (α_ T T' T).inv ≫ (β_ T' T).inv ▷ T ≫ (α_ T' T T).hom =
      T ◁ (β_ T' T).inv ≫ (α_ T T' T).inv ≫ (β_ T' T).inv ▷ T ≫ (α_ T' T T).hom ≫ T' ◁ K := by
    have h := BraidedCategory.braiding_inv_naturality_left K T'
    rw [braiding_tensor_right_inv] at h
    have h' := congrArg (fun z => (α_ T T T').inv ≫ z) h
    simpa using h'
  have hpass : T ◁ hη ≫ (α_ T T T').inv ≫ (β_ T T).inv ▷ T' ≫ (α_ T T T').hom ≫
      T ◁ (β_ T' T).inv = (ρ_ T).hom ≫ (λ_ T).inv ≫ hη ▷ T ≫ (α_ T T' T).hom :=
    whiskerLeft_braiding_inv_pair hη T
  have hlaw : B ≫ cup = q0 ▷ T' ≫ Cd := by
    simp only [B, Category.assoc]
    exact D.crossed_alpha_alphaBar
  have hbal : D.alpha ≫ T ◁ w ≫ q0 ▷ T ≫ C0 = D.alpha := by
    have e : q0 ▷ T ≫ C0 = T ◁ q ≫ C0 := by
      simp only [q0, q, C0, l, weightAtInv_eq, weightLeftInv_eq]
      exact (contraction_isBalanced (D.actAt_mul 0) D.bimodule.mul_actLeft).actRightBy_eq _
    rw [e, ← MonoidalCategory.whiskerLeft_comp_assoc, weightLeft_weightLeftInv,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact D.alpha_contraction
  calc
    _ = 𝟙 _ ⊗≫ (T ⊗ T) ◁ (T' ◁ hη ≫ (α_ T' T T').inv ≫ (β_ T T').inv ▷ T' ≫
          (α_ T T' T').hom) ⊗≫
        T ◁ D.alpha ▷ (T' ⊗ T') ⊗≫ (T ⊗ T) ◁ ev ▷ T' ⊗≫ D.alpha ▷ T' ⊗≫
        T ◁ (β_ T' T).inv ⊗≫
        (𝟙 ((T ⊗ T') ⊗ 𝟙_ C) ⊗≫ (T ⊗ T') ◁ η_ T T' ⊗≫ T ◁ (β_ T' T).hom ▷ T' ⊗≫
          D.alphaBar ▷ (T' ⊗ T') ⊗≫ T ◁ ev ▷ T' ⊗≫ 𝟙 (T ⊗ T')) ▷ T ⊗≫ 𝟙 _ := by
      simp only [hη, w1, ev]; monoidal
    _ = 𝟙 _ ⊗≫ (T ⊗ T) ◁ hη ▷ T' ⊗≫
        T ◁ ((T ⊗ T) ◁ (β_ T' T').hom ≫ D.alpha ▷ (T' ⊗ T')) ⊗≫
        ((T ⊗ T) ◁ (ev ▷ T') ≫ D.alpha ▷ (𝟙_ C ⊗ T')) ⊗≫
        T ◁ (β_ T' T).inv ⊗≫ cup ▷ T ⊗≫ 𝟙 _ := by
      rw [hturn, hcupB]; monoidal
    _ = 𝟙 _ ⊗≫ (T ⊗ T) ◁ hη ▷ T' ⊗≫
        T ◁ D.alpha ▷ (T' ⊗ T') ⊗≫
        (((T ⊗ T) ⊗ T) ◁ (β_ T' T').hom ≫ (D.alpha ▷ T) ▷ (T' ⊗ T')) ⊗≫
        (T ⊗ T) ◁ ev ▷ T' ⊗≫ T ◁ (β_ T' T).inv ⊗≫ cup ▷ T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange (f := D.alpha)]; monoidal
    _ = 𝟙 _ ⊗≫ (T ⊗ T) ◁ hη ▷ T' ⊗≫
        (T ◁ D.alpha ≫ (α_ T T T).inv ≫ D.alpha ▷ T ≫ (α_ T T T).hom) ▷ (T' ⊗ T') ⊗≫
        (T ⊗ T) ◁ (T ◁ (β_ T' T').hom ≫ (α_ T T' T').inv ≫ ev ▷ T' ≫ (λ_ T').hom) ⊗≫
        T ◁ (β_ T' T).inv ⊗≫ cup ▷ T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((T ⊗ T) ◁ hη ≫ D.alpha ▷ (T ⊗ T')) ▷ T' ⊗≫
        T ◁ (β_ T T).inv ▷ (T' ⊗ T') ⊗≫ D.alpha ▷ ((T ⊗ T') ⊗ T') ⊗≫
        T ◁ ((α_ T T T').inv ≫ K ▷ T' ≫ (α_ T T T').hom ≫ T ◁ (β_ T' T).inv ≫
          (α_ T T' T).inv) ▷ T' ⊗≫
        T ◁ ((T ⊗ T') ◁ ev ≫ (β_ T' T).inv ▷ 𝟙_ C) ⊗≫
        cup ▷ T ⊗≫ 𝟙 _ := by
      rw [alpha_threeFour_pair, hev]; simp only [K, w, T]; monoidal
    _ = 𝟙 _ ⊗≫ D.alpha ▷ T' ⊗≫ (T ⊗ T) ◁ hη ▷ T' ⊗≫
        T ◁ (β_ T T).inv ▷ (T' ⊗ T') ⊗≫ D.alpha ▷ ((T ⊗ T') ⊗ T') ⊗≫
        T ◁ ((α_ T T T').inv ≫ K ▷ T' ≫ (α_ T T T').hom ≫ T ◁ (β_ T' T).inv ≫
          (α_ T T' T).inv ≫ (β_ T' T).inv ▷ T ≫ (α_ T' T T).hom) ▷ T' ⊗≫
        (((T ⊗ T') ⊗ T) ◁ ev ≫ (cup ▷ T) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange (g := ev)]; monoidal
    _ = 𝟙 _ ⊗≫ D.alpha ▷ T' ⊗≫ (T ⊗ T) ◁ hη ▷ T' ⊗≫
        T ◁ (β_ T T).inv ▷ (T' ⊗ T') ⊗≫
        (D.alpha ▷ (T ⊗ T') ≫ (T ⊗ T) ◁ (β_ T' T).inv) ▷ T' ⊗≫
        T ◁ (β_ T' T).inv ▷ T ▷ T' ⊗≫
        (((T ⊗ T') ◁ K ≫ cup ▷ (T ⊗ T)) ▷ T') ⊗≫
        ((T ⊗ T') ⊗ T) ◁ ev ⊗≫ 𝟙 _ := by
      rw [hK, whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ D.alpha ▷ T' ⊗≫
        T ◁ (T ◁ hη ≫ (α_ T T T').inv ≫ (β_ T T).inv ▷ T' ≫ (α_ T T T').hom ≫
          T ◁ (β_ T' T).inv) ▷ T' ⊗≫
        D.alpha ▷ (T' ⊗ T) ▷ T' ⊗≫
        T ◁ (β_ T' T).inv ▷ T ▷ T' ⊗≫
        cup ▷ (T ⊗ T) ▷ T' ⊗≫ (T ⊗ T') ◁ K ▷ T' ⊗≫
        ((T ⊗ T') ⊗ T) ◁ ev ⊗≫ 𝟙 _ := by
      rw [whisker_exchange (f := cup), ← whisker_exchange (f := D.alpha)]; monoidal
    _ = 𝟙 _ ⊗≫ D.alpha ▷ T' ⊗≫
        ((ρ_ T).inv ≫ T ◁ hη ≫ (α_ T T T').inv ≫ D.alpha ▷ T' ≫ (α_ T T T').hom ≫
          T ◁ (β_ T' T).inv) ▷ (T ⊗ T') ⊗≫
        cup ▷ (T ⊗ T) ▷ T' ⊗≫ (T ⊗ T') ◁ K ▷ T' ⊗≫
        ((T ⊗ T') ⊗ T) ◁ ev ⊗≫ 𝟙 _ := by
      rw [hpass]; monoidal
    _ = 𝟙 _ ⊗≫ D.alpha ▷ T' ⊗≫ T ◁ c ▷ (T ⊗ T') ⊗≫
        (B ≫ cup) ▷ (T ⊗ T) ▷ T' ⊗≫ (T ⊗ T') ◁ K ▷ T' ⊗≫
        ((T ⊗ T') ⊗ T) ◁ ev ⊗≫ 𝟙 _ := by
      rw [hfront]; monoidal
    _ = 𝟙 _ ⊗≫ D.alpha ▷ T' ⊗≫ (T ◁ c ≫ q0 ▷ (T' ⊗ T)) ▷ (T ⊗ T') ⊗≫
        (Cd ▷ (T ⊗ T) ⊗≫ (T ⊗ T') ◁ K) ▷ T' ⊗≫
        ((T ⊗ T') ⊗ T) ◁ ev ⊗≫ 𝟙 _ := by
      rw [hlaw]; monoidal
    _ = 𝟙 _ ⊗≫ (D.alpha ≫ q0 ▷ T) ▷ T' ⊗≫
        (T ◁ c ▷ T ⊗≫ (Cd ▷ (T ⊗ T) ≫ (T ⊗ T') ◁ (T ◁ w)) ⊗≫
          (T ⊗ T') ◁ D.alphaBar) ▷ T' ⊗≫
        ((T ⊗ T') ⊗ T) ◁ ev ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; simp only [K]; monoidal
    _ = 𝟙 _ ⊗≫ (D.alpha ≫ q0 ▷ T) ▷ T' ⊗≫
        (T ◁ (c ▷ T ≫ (T' ⊗ T) ◁ w) ⊗≫ Cd ▷ (T ⊗ T) ⊗≫
          (T ⊗ T') ◁ D.alphaBar) ▷ T' ⊗≫
        ((T ⊗ T') ⊗ T) ◁ ev ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (D.alpha ≫ q0 ▷ T ≫ T ◁ w) ▷ T' ⊗≫
        (𝟙 (T ⊗ T) ⊗≫ T ◁ c ▷ T ⊗≫ Cd ▷ (T ⊗ T) ⊗≫ (T ⊗ T') ◁ D.alphaBar) ▷ T' ⊗≫
        ((T ⊗ T') ⊗ T) ◁ ev ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (D.alpha ≫ T ◁ w ≫ q0 ▷ T ≫ C0) ▷ T' ⊗≫
        T ◁ c ▷ (T ⊗ T') ⊗≫ (T ⊗ T') ◁ D.alphaBar ▷ T' ⊗≫
        ((T ⊗ T') ⊗ T) ◁ ev ⊗≫ 𝟙 _ := by
      simp only [Cd, C0, c, l, T, T']
      rw [coevaluation_contraction D D.alphaBar_isBalanced, ← whisker_exchange]
      monoidal
    _ = _ := by rw [hbal]; simp only [c, ev]; monoidal

end FieldTheoryResults.Orbifold

end
