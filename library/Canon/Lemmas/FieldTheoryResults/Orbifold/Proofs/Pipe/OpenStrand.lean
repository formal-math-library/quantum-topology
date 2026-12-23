/-
Maps into an object with a dual strand on its right, with that strand bent down.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.DualStrand

/-!
# A dual strand bent down

A map `X ⟶ W ⊗ Tᘁ` is a map `X ⊗ T ⟶ W`.  It respects the left actions, or the right ones, just
when that map is linear on the left, or balanced; it absorbs a contraction with the dual action
only if that map carries the sheet to the action of `W`; and it commutes with a pair of
crossings just when that map satisfies the crossing with the transposed one moved below it.

## Main results

* `FieldTheoryResults.Orbifold.open_left_iff`, `FieldTheoryResults.Orbifold.open_right_iff`: the linearity.
* `FieldTheoryResults.Orbifold.open_sheet`: the sheet.
* `FieldTheoryResults.Orbifold.open_cross_iff`: the crossing.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A T X W : C} {h : X ⟶ W ⊗ (Tᘁ : C)} {b : X ⊗ T ⟶ W}

/-- The map with the dual strand bent down, written out. -/
theorem open_apply (h : X ⟶ W ⊗ (Tᘁ : C)) :
    (tensorRightHomEquiv X T (Tᘁ : C) W).symm h =
      h ▷ T ≫ (α_ W (Tᘁ : C) T).hom ≫ W ◁ ε_ T (Tᘁ : C) ≫ (ρ_ W).hom := rfl

/-- The left actions are respected just when the bent map is linear on the left. -/
theorem open_left_iff {lX : A ⊗ X ⟶ X} {lW : A ⊗ W ⟶ W}
    (hb : (tensorRightHomEquiv X T (Tᘁ : C) W).symm h = b) :
    A ◁ h ≫ actFirstLeft lW (Tᘁ : C) = lX ≫ h ↔
      actFirstLeft lX T ≫ b = A ◁ b ≫ lW := by
  have e₁ : (tensorRightHomEquiv (A ⊗ X) T (Tᘁ : C) W).symm (lX ≫ h) = lX ▷ T ≫ b := by
    rw [tensorRightHomEquiv_symm_naturality, hb]
  have e₂ : (tensorRightHomEquiv (A ⊗ X) T (Tᘁ : C) W).symm
      (A ◁ h ≫ actFirstLeft lW (Tᘁ : C)) = (α_ A X T).hom ≫ A ◁ b ≫ lW := by
    rw [← hb, open_apply, open_apply, actFirstLeft]
    calc
      _ = 𝟙 _ ⊗≫ A ◁ h ▷ T ⊗≫ (lW ▷ ((Tᘁ : C) ⊗ T) ≫ W ◁ ε_ T (Tᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  constructor
  · intro e
    rw [actFirstLeft, Category.assoc, ← e₁, ← e, e₂, Iso.inv_hom_id_assoc]
  · intro e
    refine (tensorRightHomEquiv (A ⊗ X) T (Tᘁ : C) W).symm.injective ?_
    rw [e₁, e₂, ← e, actFirstLeft, Category.assoc, Iso.hom_inv_id_assoc]

/-- The right actions are respected just when the bent map is balanced. -/
theorem open_right_iff {rX : X ⊗ A ⟶ X} {lT : A ⊗ T ⟶ T}
    (hb : (tensorRightHomEquiv X T (Tᘁ : C) W).symm h = b) :
    h ▷ A ≫ actSecondRight (dualActLeft lT) W = rX ≫ h ↔
      IsBalancedPairing rX lT b := by
  have e₁ : (tensorRightHomEquiv (X ⊗ A) T (Tᘁ : C) W).symm (rX ≫ h) = rX ▷ T ≫ b := by
    rw [tensorRightHomEquiv_symm_naturality, hb]
  have e₂ : (tensorRightHomEquiv (X ⊗ A) T (Tᘁ : C) W).symm
      (h ▷ A ≫ actSecondRight (dualActLeft lT) W) = (α_ X A T).hom ≫ X ◁ lT ≫ b := by
    rw [← hb, open_apply, open_apply, actSecondRight]
    calc
      _ = 𝟙 _ ⊗≫ h ▷ (A ⊗ T) ⊗≫ W ◁ (dualActLeft lT ▷ T ≫ ε_ T (Tᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (h ▷ (A ⊗ T) ≫ (W ⊗ (Tᘁ : C)) ◁ lT) ⊗≫ W ◁ ε_ T (Tᘁ : C) ⊗≫ 𝟙 _ := by
        rw [dualActLeft_evaluation]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  unfold IsBalancedPairing
  constructor
  · intro e
    rw [← e₁, ← e, e₂]
  · intro e
    refine (tensorRightHomEquiv (X ⊗ A) T (Tᘁ : C) W).symm.injective ?_
    rw [e₁, e₂, e]

/-- A map and a crossing of the two strands, the dual one bent down. -/
theorem open_cross_iff {t : W ⊗ T ⟶ T ⊗ W} {u : T ⊗ T ⟶ T ⊗ T} {σ : X ⊗ T ⟶ T ⊗ X}
    (hb : (tensorRightHomEquiv X T (Tᘁ : C) W).symm h = b) :
    h ▷ T ≫ crossPair t (transpose T (Tᘁ : C) u) = σ ≫ T ◁ h ↔
      (α_ X T T).hom ≫ X ◁ u ≫ (α_ X T T).inv ≫ b ▷ T ≫ t =
        σ ▷ T ≫ (α_ T X T).hom ≫ T ◁ b := by
  let e := tensorRightHomEquiv (X ⊗ T) T (Tᘁ : C) (T ⊗ W)
  have e₁ : e.symm ((h ▷ T ≫ crossPair t (transpose T (Tᘁ : C) u)) ≫ (α_ T W (Tᘁ : C)).inv) =
      (α_ X T T).hom ≫ X ◁ u ≫ (α_ X T T).inv ≫ b ▷ T ≫ t := by
    rw [← hb]
    simp only [e, open_apply, crossPair]
    calc
      _ = 𝟙 _ ⊗≫ h ▷ (T ⊗ T) ⊗≫ W ◁ (transpose T (Tᘁ : C) u ▷ T) ⊗≫
          (t ▷ ((Tᘁ : C) ⊗ T) ≫ (T ⊗ W) ◁ ε_ T (Tᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ h ▷ (T ⊗ T) ⊗≫
          W ◁ (transpose T (Tᘁ : C) u ▷ T ≫ (α_ T (Tᘁ : C) T).hom ≫ T ◁ ε_ T (Tᘁ : C)) ⊗≫
            t ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (h ▷ (T ⊗ T) ≫ (W ⊗ (Tᘁ : C)) ◁ u) ⊗≫ W ◁ ε_ T (Tᘁ : C) ▷ T ⊗≫
            t ⊗≫ 𝟙 _ := by rw [transpose_evaluation]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  have e₂ : e.symm ((σ ≫ T ◁ h) ≫ (α_ T W (Tᘁ : C)).inv) =
      σ ▷ T ≫ (α_ T X T).hom ≫ T ◁ b := by
    rw [← hb]
    simp only [e, open_apply]
    monoidal
  constructor
  · intro q
    rw [← e₁, ← e₂, q]
  · intro q
    rw [← cancel_mono (α_ T W (Tᘁ : C)).inv]
    refine e.symm.injective ?_
    rw [e₁, e₂, q]

section Sheet

variable [BraidedCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (D : SpecialOrbifoldDatum k θ) {X W : C} {h : X ⟶ W ⊗ (D.Tᘁ : C)} {b : X ⊗ D.T ⟶ W}

/-- A map that absorbs the contraction of an action with a dual sheet carries the sheet to that
action. -/
theorem open_sheet {a : D.T ⊗ D.A ⟶ D.T} {r : W ⊗ D.A ⟶ W}
    (mul_a : D.T ◁ μ[D.A] ≫ a = (α_ D.T D.A D.A).inv ≫ a ▷ D.A ≫ a)
    (mul_r : W ◁ μ[D.A] ≫ r = (α_ W D.A D.A).inv ≫ r ▷ D.A ≫ r)
    (hb : (tensorRightHomEquiv X D.T (D.Tᘁ : C) W).symm h = b)
    (hh : h ≫ contraction r (dualActRight θ a) = h) :
    actSecondRight a X ≫ b = b ▷ D.A ≫ r := by
  have eb : b = X ◁ coRight a ≫ (α_ X D.T D.A).inv ≫ b ▷ D.A ≫ r := by
    conv_lhs => rw [← hb, ← hh]
    rw [open_apply, ← coLeft_contraction, ← bendOutput_coRight D.isRibbon D.symmetric, ← hb,
      open_apply]
    calc
      _ = 𝟙 _ ⊗≫ h ▷ D.T ⊗≫ W ◁ bendOutput (coRight a) ▷ D.T ⊗≫
          (r ▷ ((D.Tᘁ : C) ⊗ D.T) ≫ W ◁ ε_ D.T (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ h ▷ D.T ⊗≫
          W ◁ (bendOutput (coRight a) ▷ D.T ≫ (α_ D.A (D.Tᘁ : C) D.T).hom ≫
            D.A ◁ ε_ D.T (D.Tᘁ : C)) ⊗≫ r ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (h ▷ D.T ≫ (W ⊗ (D.Tᘁ : C)) ◁ coRight a) ⊗≫
          W ◁ ε_ D.T (D.Tᘁ : C) ▷ D.A ⊗≫ r := by
        rw [bendOutput_evaluation]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  rw [eb, actSecondRight]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (a ≫ coRight a) ⊗≫ b ▷ D.A ≫ r := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ coRight a ▷ D.A ⊗≫ (X ⊗ D.T) ◁ μ[D.A] ≫ b ▷ D.A ≫ r := by
      rw [act_coRight mul_a, ← coRight_contraction]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ coRight a ▷ D.A ⊗≫ b ▷ (D.A ⊗ D.A) ≫ W ◁ μ[D.A] ≫ r := by
      rw [whisker_exchange_assoc]
    _ = _ := by rw [mul_r]; monoidal

end Sheet

end FieldTheoryResults.Orbifold

end
