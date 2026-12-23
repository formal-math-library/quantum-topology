import Canon.CategoryTheory.Monoidal.Fusion.GeneralizedFSIndicator

universe v u

namespace CategoryTheory

open MonoidalCategory PivotalCategory

namespace GFSIndicator

section HalfBraiding

/-- The half-braiding of an object of `Center C` runs `X.1 ⊗ U ⟶ U ⊗ X.1`, the
direction of the source's `σ_X(U)`. -/
example {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : Center C) (U : C) :
    X.1 ⊗ U ⟶ U ⊗ X.1 :=
  (X.2.β U).hom

end HalfBraiding

section Powers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- `V^{-2} = ᘁV ⊗ (ᘁV ⊗ 𝟙_ C)` (the negative clause and the recursion both bite). -/
theorem powZ_neg_two (V : C) : powZ V (-2) = (ᘁV) ⊗ ((ᘁV) ⊗ 𝟙_ C) := rfl

/-- `V^2 = V ⊗ (V ⊗ 𝟙_ C)` (no strict unit: the recursion ends in `𝟙_ C`). -/
theorem powZ_two (V : C) : powZ V 2 = V ⊗ (V ⊗ 𝟙_ C) := rfl

/-- `V^0 = 𝟙_ C`. -/
theorem powZ_zero (V : C) : powZ V 0 = 𝟙_ C := rfl

end Powers

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C]

/-- The first zig-zag identity of the derived pair of `V` with `ᘁV`. -/
theorem pairing_evaluation_coevaluation (V : C) :
    (pairing V).coevaluation' ▷ V ≫ (α_ V (ᘁV) V).hom ≫ V ◁ (pairing V).evaluation' =
      (λ_ V).hom ≫ (ρ_ V).inv :=
  (pairing V).evaluation_coevaluation'

/-- The second zig-zag identity of the derived pair of `V` with `ᘁV`. -/
theorem pairing_coevaluation_evaluation (V : C) :
    (ᘁV) ◁ (pairing V).coevaluation' ≫ (α_ (ᘁV) V (ᘁV)).inv ≫ (pairing V).evaluation' ▷ (ᘁV) =
      (ρ_ (ᘁV)).hom ≫ (λ_ (ᘁV)).inv :=
  (pairing V).coevaluation_evaluation'

/-- The zig-zag identity of `ev_m` and `db_m` (`t_m` cancels); fails if `ev_m` or `db_m`
alone is scaled by `c ≠ 1` or replaced by `0`. -/
theorem db_ev_zigzag (V : C) (m : ℤ) :
    (db V m ▷ powZ V m) ≫ (α_ _ _ _).hom ≫ (powZ V m ◁ ev V m) = (λ_ _).hom ≫ (ρ_ _).inv := by
  simp only [db, ev, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight,
    Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, Category.id_comp]
  exact (pairing (powZ V m)).evaluation_coevaluation'

/-- For `0 ≤ m * l`, `J_{m,l}(V)` is the first printed expression. -/
theorem J_of_nonneg (V : C) (m l : ℤ) (h : 0 ≤ m * l) :
    J V m l = powZ V (-l) ◁ (jSame V m l h).hom ≫ (α_ _ _ _).inv ≫ ev V l ▷ powZ V m ≫
      (λ_ _).hom := by
  rw [J, dif_pos h]

/-- For `m * l < 0`, `J_{m,l}(V)` is the second printed expression. -/
theorem J_of_neg (V : C) (m l : ℤ) (h : ¬ 0 ≤ m * l) :
    J V m l = (α_ _ _ _).inv ≫ (jOpp V m l h).hom ▷ powZ V l ≫ (α_ _ _ _).hom ≫
      powZ V m ◁ ev V l ≫ (ρ_ _).hom := by
  rw [J, dif_neg h]

end Pivotal

section Linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C] (k : Type*) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- `E^{(m,l)}_{X,V}(f) = J_{m,l}(V) ∘ (V^{-l} ⊗ f ⊗ V^l) ∘ D_{X,l}`. -/
theorem E_apply (X : Center C) (V : C) (m l : ℤ) (f : X.1 ⟶ powZ V m) :
    E k X V m l f = D X V l ≫ (powZ V (-l) ◁ (f ▷ powZ V l)) ≫ J V m l := rfl

end Linear

end GFSIndicator

end CategoryTheory

namespace CategoryTheory

open MonoidalCategory PivotalCategory

namespace GFSIndicator

section Duals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C]

/-- Mathlib's `ᘁf` (the mate through `(ᘁA, A)`) is the right mate of `f` through the derived
pairings `pairing A`, `pairing B`: the print's `f^∨` for its `ev`, `db`. -/
theorem dual_eq {A B : C} (f : A ⟶ B) :
    leftAdjointMate f = @rightAdjointMate C _ _ A B (@HasRightDual.mk C _ _ A (ᘁA) (pairing A))
      (@HasRightDual.mk C _ _ B (ᘁB) (pairing B)) f := by
  have e1 := @rightAdjointMate_comp_evaluation C _ _ A B
    (@HasRightDual.mk C _ _ A (ᘁA) (pairing A)) (@HasRightDual.mk C _ _ B (ᘁB) (pairing B)) f
  have e2 : (ᘁf) ▷ A ≫ ((ᘁA) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA)) (ᘁA)) =
      (ᘁB) ◁ f ≫ ((ᘁB) ◁ (pivot B).hom ≫ ε_ (ᘁ(ᘁB)) (ᘁB)) := by
    rw [← whiskerLeft_comp_assoc, pivot_naturality, whiskerLeft_comp_assoc,
      leftAdjointMate_comp_evaluation, whisker_exchange_assoc]
  have k := @tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ A (ᘁB)
    (@HasRightDual.mk C _ _ A (ᘁA) (pairing A))
  have h : (ᘁf) ≫ (λ_ _).inv = (@rightAdjointMate C _ _ A B
      (@HasRightDual.mk C _ _ A (ᘁA) (pairing A)) (@HasRightDual.mk C _ _ B (ᘁB) (pairing B)) f)
      ≫ (λ_ _).inv :=
    (k (ᘁf)).symm.trans ((congrArg _ (e2.trans e1.symm)).trans (k _))
  exact (cancel_mono _).1 h

/-- `dualIso i` is the print's `i^∨` for the derived pairings: the composite
`ρ⁻¹, ᘁB ⊗ db_A, ᘁB ⊗ i ⊗ ᘁA, α⁻¹, ev_B ⊗ ᘁA, λ`. -/
theorem dualIso_hom {A B : C} (i : A ≅ B) :
    (dualIso i).hom = (ρ_ _).inv ≫ (ᘁB : C) ◁ (pairing A).coevaluation' ≫
      (ᘁB : C) ◁ (i.hom ▷ (ᘁA : C)) ≫ (α_ _ _ _).inv ≫ (pairing B).evaluation' ▷ (ᘁA : C) ≫
      (λ_ _).hom :=
  dual_eq i.hom

/-- `ξ = (leftDualTensorIso X Y).inv` carries the derived evaluation of `X ⊗ Y` to the nested
evaluations of `X` and `Y`: the print's `ξ` for `ev` (from `pivot_tensor`). -/
theorem xi_ev (X Y : C) :
    (leftDualTensorIso X Y).inv ▷ (X ⊗ Y) ≫ (pairing (X ⊗ Y)).evaluation' =
      (α_ _ _ _).hom ≫ (ᘁY : C) ◁ ((α_ _ _ _).inv ≫ (pairing X).evaluation' ▷ Y ≫ (λ_ Y).hom) ≫
        (pairing Y).evaluation' := by
  have hp : ∀ V : C, (pairing V).evaluation' = (ᘁV : C) ◁ (pivot V).hom ≫ ε_ (ᘁ(ᘁV)) (ᘁV) :=
    fun _ => rfl
  have h1 : ∀ {W : C} (g : W ⟶ ᘁ((ᘁY : C) ⊗ (ᘁX : C))),
      (leftDualTensorIso X Y).inv ▷ W ≫ (ᘁ(X ⊗ Y) : C) ◁ (g ≫ ᘁ(leftDualTensorIso X Y).hom) ≫
        ε_ (ᘁ(ᘁ(X ⊗ Y))) (ᘁ(X ⊗ Y)) =
      ((ᘁY : C) ⊗ (ᘁX : C)) ◁ g ≫ ε_ (ᘁ((ᘁY : C) ⊗ (ᘁX : C))) ((ᘁY : C) ⊗ (ᘁX : C)) := by
    intro W g
    rw [whiskerLeft_comp_assoc, leftAdjointMate_comp_evaluation, whisker_exchange_assoc,
      ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  have e : ((ᘁY : C) ⊗ (ᘁX : C)) ◁ (leftDualTensorIso (ᘁY : C) (ᘁX : C)).inv ≫
      ε_ (ᘁ((ᘁY : C) ⊗ (ᘁX : C))) ((ᘁY : C) ⊗ (ᘁX : C)) =
      ε_ ((ᘁ(ᘁX) : C) ⊗ (ᘁ(ᘁY) : C)) ((ᘁY : C) ⊗ (ᘁX : C)) := by
    have e0 := @leftAdjointMate_comp_evaluation C _ _ ((ᘁY : C) ⊗ (ᘁX : C))
      ((ᘁY : C) ⊗ (ᘁX : C)) (HasLeftDual.mk (ᘁ((ᘁY : C) ⊗ (ᘁX : C))))
      (HasLeftDual.mk ((ᘁ(ᘁX) : C) ⊗ (ᘁ(ᘁY) : C))) (𝟙 _)
    rw [id_whiskerRight, Category.id_comp] at e0
    exact e0
  have h2 : ∀ {W : C} (g : W ⟶ (ᘁ(ᘁX) : C) ⊗ (ᘁ(ᘁY) : C)),
      (leftDualTensorIso X Y).inv ▷ W ≫ (ᘁ(X ⊗ Y) : C) ◁
        (g ≫ (leftDualTensorIso (ᘁY : C) (ᘁX : C)).inv ≫ ᘁ(leftDualTensorIso X Y).hom) ≫
        ε_ (ᘁ(ᘁ(X ⊗ Y))) (ᘁ(X ⊗ Y)) =
      ((ᘁY : C) ⊗ (ᘁX : C)) ◁ g ≫ ε_ ((ᘁ(ᘁX) : C) ⊗ (ᘁ(ᘁY) : C)) ((ᘁY : C) ⊗ (ᘁX : C)) := by
    intro W g
    have h1g := h1 (g ≫ (leftDualTensorIso (ᘁY : C) (ᘁX : C)).inv)
    rw [Category.assoc] at h1g
    rw [h1g, whiskerLeft_comp_assoc, e]
  have hl0 : ε_ (ᘁ(ᘁX)) (ᘁX) ▷ Y ≫ (λ_ Y).hom ≫ (pivot Y).hom =
      ((ᘁX : C) ⊗ (ᘁ(ᘁX) : C)) ◁ (pivot Y).hom ≫ ε_ (ᘁ(ᘁX)) (ᘁX) ▷ (ᘁ(ᘁY) : C) ≫
        (λ_ _).hom := by
    rw [← leftUnitor_naturality, ← whisker_exchange_assoc]
  have hl : (ᘁY : C) ◁ (ε_ (ᘁ(ᘁX)) (ᘁX) ▷ Y) ≫ (ᘁY : C) ◁ (λ_ Y).hom ≫
      (ᘁY : C) ◁ (pivot Y).hom ≫ ε_ (ᘁ(ᘁY)) (ᘁY) =
      (ᘁY : C) ◁ (((ᘁX : C) ⊗ (ᘁ(ᘁX) : C)) ◁ (pivot Y).hom) ≫
        (ᘁY : C) ◁ (ε_ (ᘁ(ᘁX)) (ᘁX) ▷ (ᘁ(ᘁY) : C)) ≫ (ᘁY : C) ◁ (λ_ _).hom ≫
        ε_ (ᘁ(ᘁY)) (ᘁY) := by
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc, hl0]
    simp only [whiskerLeft_comp, Category.assoc]
  simp only [hp]
  rw [pivot_tensor, h2, ExactPairing.tensor_evaluation]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [hl, tensorHom_def]
  monoidal

end Duals

end GFSIndicator

end CategoryTheory
