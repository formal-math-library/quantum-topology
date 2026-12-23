/-
The move around the edge `01` with the other signs.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BendCoaction
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Moves.ZeroOne
import Canon.Lemmas.TensorCat.FRS.SymmetricPairing

/-!
# The move of the pattern `{0, 1}` with the other signs

The tetrahedron `0124` now comes first and `0134`, `0123` follow it.  The last two are turned into
three, of which the first is `1234`, and the bent inverse law removes the tetrahedron `0124`.

## Main results

* `FieldTheoryResults.Orbifold.alpha_zeroOne_pair`: the last two of the three.
* `FieldTheoryResults.Orbifold.crossedCap_evaluation`: a bent vertex before the evaluation.
* `FieldTheoryResults.Orbifold.contraction_evaluation`: a contraction beside the evaluation.
* `FieldTheoryResults.Orbifold.alpha_zeroOne_opposite`: the identity.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- Two vertices are one back, a vertex, a crossing back and another vertex, with `ψ²` on the
edge `13` between the first and the last. -/
theorem alpha_zeroOne_pair :
    D.alpha ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ D.alpha =
      (α_ D.T D.T D.T).hom ≫ D.T ◁ (D.alphaBar ≫ D.T ◁ D.weightLeft) ≫ (α_ D.T D.T D.T).inv ≫
        D.alpha ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ (β_ D.T D.T).inv ≫
          (α_ D.T D.T D.T).inv ≫ D.alpha ▷ D.T ≫ (α_ D.T D.T D.T).hom := by
  let a := (α_ D.T D.T D.T).hom
  let a' := (α_ D.T D.T D.T).inv
  let l := D.bimodule.actLeft
  let w := D.weightLeft
  let q := D.weightLeftInv
  have hpent : D.alpha ▷ D.T ≫ a ≫ D.T ◁ (β_ D.T D.T).inv ≫ a' ≫ D.alpha ▷ D.T =
      a ≫ D.T ◁ D.alpha ≫ a' ≫ (D.alpha ⊗ₘ w) ≫ a ≫ D.T ◁ D.alpha ≫ a' := D.pentagon
  have hin : D.alphaBar ≫ D.T ◁ w ≫ D.alpha = contraction (D.actAt 0) l ≫ D.T ◁ q :=
    D.alphaBar_alpha
  have hC0 : a ≫ D.T ◁ contraction (D.actAt 0) l ≫ a' ≫ D.alpha ▷ D.T ≫ a =
      D.alpha ▷ D.T ≫ a ≫ D.T ◁ contraction (D.actAt 1) l :=
    whiskerRight_contraction_sheet (isCrossing_alpha D)
  have hC1 : contraction (D.actAt 1) l ≫ D.alpha = D.alpha := D.contraction_alpha
  have hqw : q ≫ w = 𝟙 D.T := D.weightLeftInv_weightLeft
  symm
  calc
    _ = a ≫ D.T ◁ (D.alphaBar ≫ D.T ◁ w) ≫ a' ≫
        (D.alpha ▷ D.T ≫ a ≫ D.T ◁ (β_ D.T D.T).inv ≫ a' ≫ D.alpha ▷ D.T) ≫ a := by
      simp only [a, a', w, Category.assoc]
    _ = a ≫ D.T ◁ (D.alphaBar ≫ D.T ◁ w ≫ D.alpha) ≫ a' ≫ (D.alpha ⊗ₘ w) ≫ a ≫
        D.T ◁ D.alpha := by
      rw [hpent]; simp [a, a']
    _ = a ≫ D.T ◁ contraction (D.actAt 0) l ≫ a' ≫
        ((D.T ⊗ D.T) ◁ q ≫ D.alpha ▷ D.T) ≫ (D.T ⊗ D.T) ◁ w ≫ a ≫ D.T ◁ D.alpha := by
      rw [hin, MonoidalCategory.tensorHom_def]; simp [a, a']
    _ = (a ≫ D.T ◁ contraction (D.actAt 0) l ≫ a' ≫ D.alpha ▷ D.T ≫ a) ≫
        D.T ◁ (D.T ◁ (q ≫ w) ≫ D.alpha) := by
      rw [whisker_exchange]; simp [a, a']
    _ = _ := by
      rw [hC0, hqw, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hC1, a]

/-- The contraction of a line with the turned second line, pushed onto the lines before the
turn. -/
theorem contraction_evaluation {i : Fin 2} {Z : C} {h : D.T ⊗ D.T ⟶ Z}
    (hh : IsBalancedPairing (D.actAt i) D.bimodule.actLeft h) :
    (𝟙 ((D.T ⊗ (D.Tᘁ : C)) ⊗ (D.T ⊗ D.T)) ⊗≫
        contraction (D.actAt i) (dualActRight θ (D.actAt i)) ▷ (D.T ⊗ D.T) ⊗≫
          D.T ◁ ε_ D.T (D.Tᘁ : C) ▷ D.T ⊗≫ h) =
      (D.T ⊗ (D.Tᘁ : C)) ◁ contraction (D.actAt i) D.bimodule.actLeft ⊗≫
        D.T ◁ ε_ D.T (D.Tᘁ : C) ▷ D.T ⊗≫ h := by
  let T' : C := (D.Tᘁ : C)
  let r := D.actAt i
  let l := D.bimodule.actLeft
  let e : 𝟙_ C ⟶ D.A ⊗ D.A := η[D.A] ≫ Δ[D.A]
  let t : D.A ⟶ D.A := θ.hom.app D.A
  let P := T' ⊗ D.T
  let G : P ⊗ D.A ⟶ 𝟙_ C := (α_ T' D.T D.A).hom ≫ T' ◁ r ≫ ε_ D.T T'
  have he : e ≫ D.A ◁ t ≫ (β_ D.A D.A).hom = e := by
    dsimp only [t, Functor.id_obj]
    rw [braiding_naturality_right]
    exact (D.isRibbon.copairing_braiding_twist (form_symm D.isRibbon D.symmetric)
      (by
        rw [Iso.eq_comp_inv, ← cancel_epi (λ_ D.A).inv, Iso.inv_hom_id]
        simpa only [Category.assoc, e] using copairing_form_right (A := D.A))
      (by simpa only [Category.assoc, e] using copairing_form_left (A := D.A))).2
  have hd : dualActRight θ r ▷ D.T ≫ ε_ D.T T' =
      (α_ D.A T' D.T).hom ≫ t ▷ P ≫ (β_ D.A P).hom ≫ G :=
    dualActRight_evaluation D.isRibbon r
  have hb : r ▷ D.T ≫ h = (α_ D.T D.A D.T).hom ≫ D.T ◁ l ≫ h := hh
  have hG : D.A ◁ G = (α_ D.A P D.A).inv ≫ (β_ D.A P).hom ▷ D.A ≫ (α_ P D.A D.A).hom ≫
      P ◁ (β_ D.A D.A).hom ≫ (α_ P D.A D.A).inv ≫ G ▷ D.A ≫ (λ_ D.A).hom ≫ (ρ_ D.A).inv := by
    have h' := braiding_naturality_right_assoc D.A G ((λ_ D.A).hom ≫ (ρ_ D.A).inv)
    rw [braiding_tensorUnit_right, braiding_tensor_right_hom] at h'
    simpa using h'
  have hP : P ◁ e ≫ (α_ P D.A D.A).inv =
      (ρ_ P).hom ≫ (λ_ P).inv ≫ (e ≫ D.A ◁ t) ▷ P ≫ (α_ D.A D.A P).hom ≫
        D.A ◁ (β_ D.A P).hom ≫ (α_ D.A P D.A).inv ≫ (β_ D.A P).hom ▷ D.A ≫
          (α_ P D.A D.A).hom ≫ P ◁ (β_ D.A D.A).hom ≫ (α_ P D.A D.A).inv := by
    have h' : e ▷ P ≫ (D.A ◁ t) ▷ P ≫ (β_ (D.A ⊗ D.A) P).hom ≫ P ◁ (β_ D.A D.A).hom =
        (λ_ P).hom ≫ (ρ_ P).inv ≫ P ◁ (e ≫ D.A ◁ t ≫ (β_ D.A D.A).hom) := by
      rw [← comp_whiskerRight_assoc, braiding_naturality_left_assoc, braiding_tensorUnit_left,
        ← MonoidalCategory.whiskerLeft_comp]
      simp only [Category.assoc]
    rw [he, braiding_tensor_left_hom] at h'
    have h'' := congrArg (fun z => (ρ_ P).hom ≫ (λ_ P).inv ≫ z ≫ (α_ P D.A D.A).inv) h'
    simp only [Category.assoc] at h''
    simpa [T', P] using h''.symm
  rw [contraction_eq, contraction_eq]
  calc
    _ = 𝟙 _ ⊗≫ D.T ◁ e ▷ ((T' ⊗ D.T) ⊗ D.T) ⊗≫
        (r ▷ ((D.A ⊗ T') ⊗ D.T) ≫ D.T ◁ (dualActRight θ r ▷ D.T ≫ ε_ D.T T')) ▷ D.T ⊗≫
          h := by
      simp only [e, r, T']; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ e ▷ ((T' ⊗ D.T) ⊗ D.T) ⊗≫
        (D.T ⊗ D.A) ◁ (dualActRight θ r ▷ D.T ≫ ε_ D.T T') ▷ D.T ⊗≫
          (r ▷ D.T ≫ h) := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ e ▷ (P ⊗ D.T) ⊗≫ D.T ◁ D.A ◁ (t ▷ P ≫ (β_ D.A P).hom) ▷ D.T ⊗≫
        D.T ◁ (D.A ◁ G) ▷ D.T ⊗≫ D.T ◁ l ⊗≫ h := by
      rw [hd, hb]; simp only [P]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ ((ρ_ P).hom ≫ (λ_ P).inv ≫ (e ≫ D.A ◁ t) ▷ P ≫ (α_ D.A D.A P).hom ≫
        D.A ◁ (β_ D.A P).hom ≫ (α_ D.A P D.A).inv ≫ (β_ D.A P).hom ▷ D.A ≫
          (α_ P D.A D.A).hom ≫ P ◁ (β_ D.A D.A).hom ≫ (α_ P D.A D.A).inv) ▷ D.T ⊗≫
        D.T ◁ G ▷ (D.A ⊗ D.T) ⊗≫ D.T ◁ l ⊗≫ h := by
      rw [hG]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ (P ◁ e) ▷ D.T ⊗≫
        D.T ◁ (G ▷ (D.A ⊗ D.T) ≫ 𝟙_ C ◁ l) ⊗≫ h := by
      rw [← hP]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ (P ◁ e) ▷ D.T ⊗≫ D.T ◁ T' ◁ ((D.T ⊗ D.A) ◁ l ≫ r ▷ D.T) ⊗≫
        D.T ◁ ε_ D.T T' ▷ D.T ⊗≫ h := by
      rw [← whisker_exchange]; simp only [G, P]; monoidal
    _ = _ := by rw [whisker_exchange]; simp only [P, e, r, l, T']; monoidal

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A vertex with its second input bent, before the evaluation of its second output. -/
theorem crossedCap_evaluation {T : C} (f : T ⊗ T ⟶ T ⊗ T) :
    (𝟙 ((T ⊗ (Tᘁ : C)) ⊗ T) ⊗≫ crossedCap θ f ▷ T ⊗≫ T ◁ ε_ T (Tᘁ : C) ⊗≫ 𝟙 T) =
      (𝟙 ((T ⊗ (Tᘁ : C)) ⊗ T) ⊗≫ T ◁ (β_ T (Tᘁ : C)).inv ⊗≫ f ▷ (Tᘁ : C) ⊗≫
        T ◁ evaluationTwisted θ T ⊗≫ 𝟙 T) := by
  let T' : C := (Tᘁ : C)
  let ev := evaluationTwisted θ T
  have h1 : (β_ T' T).inv ▷ T' ≫ (α_ T' T T').hom ≫ T' ◁ ev ≫ (ρ_ T').hom =
      (α_ T T' T').hom ≫ T ◁ (β_ T' T').hom ≫ (α_ T T' T').inv ≫ ev ▷ T' ≫ (λ_ T').hom := by
    have h := BraidedCategory.braiding_naturality_right_assoc T' ev (λ_ T').hom
    rw [braiding_tensorUnit_right, braiding_tensor_right_hom] at h
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    rw [h]; simp [T']
  have h2 : (β_ T' T').hom ▷ T ≫ (α_ T' T' T).hom ≫ T' ◁ ε_ T T' ≫ (ρ_ T').hom =
      (α_ T' T' T).hom ≫ T' ◁ (β_ T T').inv ≫ (α_ T' T T').inv ≫ ε_ T T' ▷ T' ≫
        (λ_ T').hom := by
    have h := BraidedCategory.braiding_naturality_left_assoc (ε_ T T') T' (ρ_ T').hom
    rw [braiding_tensorUnit_left, braiding_tensor_left_hom] at h
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    rw [h]; simp [T']
  calc
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ (T' ⊗ T) ⊗≫ f ▷ (T' ⊗ (T' ⊗ T)) ⊗≫
        T ◁ ((β_ T' T).inv ▷ T' ≫ (α_ T' T T').hom ≫ T' ◁ ev ≫ (ρ_ T').hom) ▷ T ⊗≫
          T ◁ ε_ T T' ⊗≫ 𝟙 T := by
      simp only [crossedCap, ev, T']; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ (T' ⊗ T) ⊗≫ f ▷ (T' ⊗ (T' ⊗ T)) ⊗≫
        (T ⊗ T) ◁ (β_ T' T').hom ▷ T ⊗≫
          T ◁ (ev ▷ (T' ⊗ T) ≫ 𝟙_ C ◁ ε_ T T') ⊗≫ 𝟙 T := by
      rw [h1]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ (T' ⊗ T) ⊗≫ f ▷ (T' ⊗ (T' ⊗ T)) ⊗≫
        (T ⊗ T) ◁ ((β_ T' T').hom ▷ T ≫ (α_ T' T' T).hom ≫ T' ◁ ε_ T T' ≫ (ρ_ T').hom) ⊗≫
          T ◁ ev ⊗≫ 𝟙 T := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ (T' ⊗ T) ⊗≫
        (f ▷ (T' ⊗ (T' ⊗ T)) ≫ (T ⊗ T) ◁ (T' ◁ (β_ T T').inv)) ⊗≫
          (T ⊗ T) ◁ ε_ T T' ▷ T' ⊗≫ T ◁ ev ⊗≫ 𝟙 T := by
      rw [h2]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (η_ T T' ▷ (T' ⊗ T) ≫ (T ⊗ T') ◁ (β_ T T').inv) ⊗≫
        (f ▷ ((T' ⊗ T) ⊗ T') ≫ (T ⊗ T) ◁ ε_ T T' ▷ T') ⊗≫ T ◁ ev ⊗≫ 𝟙 T := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (β_ T T').inv ⊗≫
        T ◁ (η_ T T' ▷ T ≫ (α_ T T' T).hom ≫ T ◁ ε_ T T') ▷ T' ⊗≫ f ▷ T' ⊗≫ T ◁ ev ⊗≫ 𝟙 T := by
      rw [← whisker_exchange, ← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation]; simp only [ev, T']; monoidal

/-- **The move `{0, 1}`** with the other signs: `ᾱ`, `α`, `α` around the edge `01`, with `ψ²`
there, are `ᾱ` and `α`. -/
theorem alpha_zeroOne_opposite :
    let T := D.T
    let T' : C := (D.Tᘁ : C)
    (𝟙 (T ⊗ (T' ⊗ T)) ⊗≫
        (T ⊗ T') ◁ (η_ T T' ≫ D.weightAt 0 ▷ T') ▷ T ⊗≫
        T ◁ (β_ T' T).hom ▷ (T' ⊗ T) ⊗≫
        D.alphaBar ▷ (T' ⊗ (T' ⊗ T)) ⊗≫
        T ◁ evaluationTwisted θ T ▷ (T' ⊗ T) ⊗≫
        T ◁ (β_ T T').inv ⊗≫
        D.alpha ▷ T' ⊗≫
        ((T ⊗ T) ⊗ T') ◁ η_ T T' ⊗≫
        (T ⊗ T) ◁ (β_ T T').inv ▷ T' ⊗≫
        T ◁ D.alpha ▷ (T' ⊗ T') ⊗≫
        (T ⊗ T) ◁ evaluationTwisted θ T ▷ T' ⊗≫
        𝟙 (T ⊗ (T ⊗ T'))) =
      (𝟙 (T ⊗ (T' ⊗ T)) ⊗≫
        (T ⊗ (T' ⊗ T)) ◁ η_ T T' ⊗≫
        (T ⊗ T') ◁ D.alphaBar ▷ T' ⊗≫
        T ◁ ε_ T T' ▷ (T ⊗ T') ⊗≫
        D.alpha ▷ T' ⊗≫
        𝟙 (T ⊗ (T ⊗ T'))) := by
  intro T T'
  let ev := evaluationTwisted θ T
  let l := D.bimodule.actLeft
  let w := D.weightLeft
  let q := D.weightLeftInv
  let w0 := D.weightAt 0
  let q1 := D.weightAtInv 1
  let hη := η_ T T' ≫ w0 ▷ T'
  let cap := crossedCap θ D.alpha
  let B := crossedCup θ D.alphaBar ≫ w0 ▷ T'
  let Cd := contraction (D.actAt 1) (dualActRight θ (D.actAt 1))
  let C1 := contraction (D.actAt 1) l
  let K := D.alphaBar ≫ T ◁ w
  have hpass : T' ◁ hη ≫ (α_ T' T T').inv ≫ (β_ T' T).hom ▷ T' ≫ (α_ T T' T').hom =
      (ρ_ T').hom ≫ (λ_ T').inv ≫ hη ▷ T' ≫ (α_ T T' T').hom ≫ T ◁ (β_ T' T').inv := by
    rw [← reassoc_of% whiskerLeft_braiding_pair hη T', ← MonoidalCategory.whiskerLeft_comp,
      Iso.hom_inv_id]
    simp [T, T']
  have hab : T ◁ w0 ≫ D.alphaBar = D.alphaBar ≫ w0 ▷ T := by
    simp only [w0, weightAt_eq]
    exact alphaBar_edge_ab D _
  have hB : (𝟙 ((T ⊗ T') ⊗ 𝟙_ C) ⊗≫ (T ⊗ T') ◁ hη ⊗≫ T ◁ (β_ T' T).hom ▷ T' ⊗≫
      D.alphaBar ▷ (T' ⊗ T') ⊗≫ T ◁ ev ▷ T' ⊗≫ 𝟙 (T ⊗ T')) = 𝟙 _ ⊗≫ B := by
    calc
      _ = 𝟙 _ ⊗≫ T ◁ (T' ◁ hη ≫ (α_ T' T T').inv ≫ (β_ T' T).hom ▷ T' ≫ (α_ T T' T').hom) ⊗≫
          D.alphaBar ▷ (T' ⊗ T') ⊗≫ T ◁ ev ▷ T' ⊗≫ 𝟙 (T ⊗ T') := by monoidal
      _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫
          ((T ◁ w0) ▷ (T' ⊗ T') ≫ (T ⊗ T) ◁ (β_ T' T').inv) ⊗≫
          D.alphaBar ▷ (T' ⊗ T') ⊗≫ T ◁ ev ▷ T' ⊗≫ 𝟙 (T ⊗ T') := by
        rw [hpass]; simp only [hη]; monoidal
      _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫ (T ⊗ T) ◁ (β_ T' T').inv ⊗≫
          (T ◁ w0 ≫ D.alphaBar) ▷ (T' ⊗ T') ⊗≫ T ◁ ev ▷ T' ⊗≫ 𝟙 (T ⊗ T') := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫ (T ⊗ T) ◁ (β_ T' T').inv ⊗≫
          D.alphaBar ▷ (T' ⊗ T') ⊗≫ (w0 ▷ ((T ⊗ T') ⊗ T') ≫ T ◁ ev ▷ T') ⊗≫ 𝟙 (T ⊗ T') := by
        rw [hab]; monoidal
      _ = _ := by rw [← whisker_exchange]; simp only [B, crossedCup, ev, T']; monoidal
  have hK : T' ◁ K ≫ (α_ T' T T).inv ≫ (β_ T T').inv ▷ T ≫ (α_ T T' T).hom ≫
      T ◁ (β_ T T').inv = (α_ T' T T).inv ≫ (β_ T T').inv ▷ T ≫ (α_ T T' T).hom ≫
        T ◁ (β_ T T').inv ≫ (α_ T T T').inv ≫ K ▷ T' ≫ (α_ T T T').hom := by
    have h := BraidedCategory.braiding_inv_naturality_right_assoc T' K (α_ T T T').hom
    rw [braiding_tensor_left_inv] at h
    simpa using h
  have hev : T ◁ (β_ T T').inv ≫ (α_ T T T').inv ≫ (β_ T T).inv ▷ T' ≫ (α_ T T T').hom ≫
      T ◁ ev ≫ (ρ_ T).hom = (α_ T T' T).inv ≫ ev ▷ T ≫ (λ_ T).hom := by
    have h := BraidedCategory.braiding_naturality_right_assoc T ev (λ_ T).hom
    rw [braiding_tensorUnit_right, braiding_tensor_right_hom] at h
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    rw [h]; simp [T']; rfl
  have hlaw : B ≫ cap = q1 ▷ T' ≫ Cd := by
    simp only [B, Category.assoc]
    exact D.crossed_alphaBar_alpha
  have hq : q1 ▷ T ≫ D.alpha = T ◁ q ≫ D.alpha := by
    simp only [q1, q, weightAtInv_eq, weightLeftInv_eq]
    exact D.alpha_isBalanced.actRightBy_eq _
  have hbar : D.alphaBar ≫ T ◁ w ≫ C1 ≫ T ◁ q = D.alphaBar := by
    simp only [C1, l, w, q, T]
    rw [reassoc_of% whiskerLeft_comp_contraction D D.actLeft_weightLeft,
      ← MonoidalCategory.whiskerLeft_comp, weightLeft_weightLeftInv,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
    exact D.alphaBar_contraction
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 ((T ⊗ T') ⊗ 𝟙_ C) ⊗≫ (T ⊗ T') ◁ hη ⊗≫ T ◁ (β_ T' T).hom ▷ T' ⊗≫
          D.alphaBar ▷ (T' ⊗ T') ⊗≫ T ◁ ev ▷ T' ⊗≫ 𝟙 (T ⊗ T')) ▷ T ⊗≫
        T ◁ (β_ T T').inv ⊗≫ ((D.alpha ▷ T') ▷ 𝟙_ C ≫ ((T ⊗ T) ⊗ T') ◁ η_ T T') ⊗≫
        (T ⊗ T) ◁ (β_ T T').inv ▷ T' ⊗≫
          T ◁ D.alpha ▷ (T' ⊗ T') ⊗≫ (T ⊗ T) ◁ ev ▷ T' ⊗≫ 𝟙 _ := by
      simp only [hη, w0, ev]; monoidal
    _ = 𝟙 _ ⊗≫ B ▷ T ⊗≫
        ((T ◁ (β_ T T').inv) ▷ 𝟙_ C ≫ (T ⊗ (T ⊗ T')) ◁ η_ T T') ⊗≫
        (D.alpha ▷ (T' ⊗ T) ≫ (T ⊗ T) ◁ (β_ T T').inv) ▷ T' ⊗≫
          T ◁ D.alpha ▷ (T' ⊗ T') ⊗≫ (T ⊗ T) ◁ ev ▷ T' ⊗≫ 𝟙 _ := by
      rw [hB, ← whisker_exchange (f := D.alpha ▷ T')]; monoidal
    _ = 𝟙 _ ⊗≫ B ▷ T ⊗≫ (T ⊗ (T' ⊗ T)) ◁ η_ T T' ⊗≫
        T ◁ ((β_ T T').inv ▷ T ≫ (α_ T T' T).hom ≫ T ◁ (β_ T T').inv) ▷ T' ⊗≫
        (D.alpha ▷ T ≫ (α_ T T T).hom ≫ T ◁ D.alpha) ▷ (T' ⊗ T') ⊗≫
          (T ⊗ T) ◁ ev ▷ T' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ B ▷ T ⊗≫ (T ⊗ (T' ⊗ T)) ◁ η_ T T' ⊗≫
        T ◁ ((α_ T' T T).inv ≫ (β_ T T').inv ▷ T ≫ (α_ T T' T).hom ≫ T ◁ (β_ T T').inv ≫
          (α_ T T T').inv ≫ K ▷ T' ≫ (α_ T T T').hom) ▷ T' ⊗≫
        D.alpha ▷ (T ⊗ (T' ⊗ T')) ⊗≫ T ◁ (β_ T T).inv ▷ (T' ⊗ T') ⊗≫
          (D.alpha ▷ (T ⊗ T') ≫ (T ⊗ T) ◁ ev) ▷ T' ⊗≫ 𝟙 _ := by
      rw [alpha_zeroOne_pair]; simp only [K, w, T]; monoidal
    _ = 𝟙 _ ⊗≫ B ▷ T ⊗≫ (T ⊗ (T' ⊗ T)) ◁ η_ T T' ⊗≫ (T ⊗ T') ◁ K ▷ T' ⊗≫
        T ◁ (β_ T T').inv ▷ T ▷ T' ⊗≫
        ((T ⊗ T) ◁ (β_ T T').inv ≫ D.alpha ▷ (T ⊗ T')) ▷ T' ⊗≫
        T ◁ ((β_ T T).inv ▷ T' ≫ (α_ T T T').hom ≫ T ◁ ev ≫ (ρ_ T).hom) ▷ T' ⊗≫
          D.alpha ▷ T' ⊗≫ 𝟙 _ := by
      rw [← hK, ← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ B ▷ T ⊗≫ (T ⊗ (T' ⊗ T)) ◁ η_ T T' ⊗≫ (T ⊗ T') ◁ K ▷ T' ⊗≫
        T ◁ (β_ T T').inv ▷ T ▷ T' ⊗≫ D.alpha ▷ (T' ⊗ T) ▷ T' ⊗≫
        T ◁ (T ◁ (β_ T T').inv ≫ (α_ T T T').inv ≫ (β_ T T).inv ▷ T' ≫ (α_ T T T').hom ≫
          T ◁ ev ≫ (ρ_ T).hom) ▷ T' ⊗≫
          D.alpha ▷ T' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ B ▷ T ⊗≫ (T ⊗ (T' ⊗ T)) ◁ η_ T T' ⊗≫ (T ⊗ T') ◁ K ▷ T' ⊗≫
        (𝟙 ((T ⊗ T') ⊗ T) ⊗≫ T ◁ (β_ T T').inv ⊗≫ D.alpha ▷ T' ⊗≫ T ◁ ev ⊗≫ 𝟙 T) ▷ (T ⊗ T') ⊗≫
          D.alpha ▷ T' ⊗≫ 𝟙 _ := by
      rw [hev]; monoidal
    _ = 𝟙 _ ⊗≫ (B ▷ (T ⊗ 𝟙_ C) ≫
          (T ⊗ T') ◁ (T ◁ η_ T T' ≫ (α_ T T T').inv ≫ K ▷ T')) ⊗≫
        cap ▷ (T ⊗ T) ▷ T' ⊗≫ T ◁ ε_ T T' ▷ (T ⊗ T') ⊗≫ D.alpha ▷ T' ⊗≫ 𝟙 _ := by
      simp only [ev, T']
      rw [← crossedCap_evaluation]; simp only [cap]; monoidal
    _ = 𝟙 _ ⊗≫ (T ⊗ T') ◁ (T ◁ η_ T T' ≫ (α_ T T T').inv ≫ K ▷ T') ⊗≫
        (B ≫ cap) ▷ (T ⊗ T) ▷ T' ⊗≫ T ◁ ε_ T T' ▷ (T ⊗ T') ⊗≫ D.alpha ▷ T' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (T ⊗ T') ◁ (T ◁ η_ T T' ≫ (α_ T T T').inv ≫ K ▷ T') ⊗≫
        q1 ▷ ((T' ⊗ (T ⊗ T)) ⊗ T') ⊗≫
        (𝟙 ((T ⊗ T') ⊗ (T ⊗ T)) ⊗≫ Cd ▷ (T ⊗ T) ⊗≫ T ◁ ε_ T T' ▷ T ⊗≫ D.alpha) ▷ T' ⊗≫
          𝟙 _ := by
      rw [hlaw]; monoidal
    _ = 𝟙 _ ⊗≫ (T ⊗ (T' ⊗ T)) ◁ η_ T T' ⊗≫ (T ⊗ T') ◁ K ▷ T' ⊗≫
        (q1 ▷ (T' ⊗ (T ⊗ T)) ≫ T ◁ (T' ◁ C1 ⊗≫ ε_ T T' ▷ T ⊗≫ 𝟙 T)) ▷ T' ⊗≫
          D.alpha ▷ T' ⊗≫ 𝟙 _ := by
      simp only [Cd, C1, l, T, T']
      rw [contraction_evaluation D D.alpha_isBalanced]; monoidal
    _ = 𝟙 _ ⊗≫ (T ⊗ (T' ⊗ T)) ◁ η_ T T' ⊗≫ (T ⊗ T') ◁ (K ≫ C1) ▷ T' ⊗≫
        T ◁ ε_ T T' ▷ (T ⊗ T') ⊗≫ (q1 ▷ T ≫ D.alpha) ▷ T' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (T ⊗ (T' ⊗ T)) ◁ η_ T T' ⊗≫ (T ⊗ T') ◁ (K ≫ C1) ▷ T' ⊗≫
        T ◁ (ε_ T T' ▷ T ≫ 𝟙_ C ◁ q) ▷ T' ⊗≫ D.alpha ▷ T' ⊗≫ 𝟙 _ := by
      rw [hq]; monoidal
    _ = 𝟙 _ ⊗≫ (T ⊗ (T' ⊗ T)) ◁ η_ T T' ⊗≫
        (T ⊗ T') ◁ (D.alphaBar ≫ T ◁ w ≫ C1 ≫ T ◁ q) ▷ T' ⊗≫
        T ◁ ε_ T T' ▷ (T ⊗ T') ⊗≫ D.alpha ▷ T' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; simp only [K]; monoidal
    _ = _ := by rw [hbar]

end FieldTheoryResults.Orbifold

end
