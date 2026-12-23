/-
A sheet of a line with the weights of a bubble is cancelled by closing the line.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.CornerClose
import Canon.Lemmas.DefectTQFT.Orbifold.Trace.Adjoint

/-!
# Cancelling a line beside a module

The left loop of `T` around the contraction of one sheet with a left module is, with the weights
of a bubble, a multiple of the weight on the module.  So maps of modules beside a contracted
line with the weights of a corner are equal when they are so beside it.

## Main results

* `FieldTheoryResults.Orbifold.loopLeft_sheet`: the loop.
* `FieldTheoryResults.Orbifold.eq_of_sheet_contraction`: the cancellation.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  {M N : C} {l : D.A ⊗ M ⟶ M}

/-- A contracted sheet closed with the weights of a bubble weighs the module. -/
theorem loopLeft_sheet (i : Fin 2) (l : D.A ⊗ M ⟶ M) :
    loopLeft θ ((D.weightAt i.rev ≫ D.weightLeft) ▷ M ≫ contraction (D.actAt i) l) =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • actLeftBy l (D.psi.hom ≫ D.psi.hom) := by
  let w := D.weightAt i.rev ≫ D.weightLeft
  have hw : w ▷ D.A ≫ D.actAt i = D.actAt i ≫ w := by
    simp only [w, weightAt_eq_sheetWeight, comp_whiskerRight, Category.assoc]
    rw [show D.weightLeft = D.leftWeight.hom ≫ D.leftWeight.hom from rfl, comp_whiskerRight,
      Category.assoc, D.actAt_leftWeight, reassoc_of% D.actAt_leftWeight,
      reassoc_of% D.actAt_sheetWeight, reassoc_of% D.actAt_sheetWeight]
  have hg : IsCentralEnd (D.psi.hom ≫ D.psi.hom) := D.isCentralEnd_psi.comp D.isCentralEnd_psi
  have he : TensorCat.coevaluationTwisted θ D.T ≫ (D.Tᘁ : C) ◁ (w ≫ coRight (D.actAt i)) ≫
      (α_ (D.Tᘁ : C) D.T D.A).inv ≫ ε_ D.T (D.Tᘁ : C) ▷ D.A ≫ (λ_ D.A).hom =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • (η[D.A] ≫ D.psi.hom ≫ D.psi.hom) := by
    rw [← CrossingObject.copairing_counit hg, ← Linear.comp_smul, ← Linear.smul_comp,
      ← MonoidalLinear.smul_whiskerRight, ← CrossingObject.coevaluation_bubble D i]
    unfold coRight
    generalize η[D.A] ≫ Δ[D.A] = c
    generalize TensorCat.coevaluationTwisted θ D.T = v
    calc
      _ = 𝟙 _ ⊗≫ v ⊗≫ (D.Tᘁ : C) ◁ (w ▷ 𝟙_ C ≫ D.T ◁ c) ⊗≫
          (D.Tᘁ : C) ◁ D.actAt i ▷ D.A ⊗≫ ε_ D.T (D.Tᘁ : C) ▷ D.A ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (v ▷ 𝟙_ C ≫ ((D.Tᘁ : C) ⊗ D.T) ◁ c) ⊗≫
          (D.Tᘁ : C) ◁ (w ▷ D.A ≫ D.actAt i) ▷ D.A ⊗≫ ε_ D.T (D.Tᘁ : C) ▷ D.A ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  rw [contraction_eq]
  unfold loopLeft
  calc
    _ = 𝟙 _ ⊗≫ (TensorCat.coevaluationTwisted θ D.T ≫
          (D.Tᘁ : C) ◁ (w ≫ coRight (D.actAt i)) ≫ (α_ (D.Tᘁ : C) D.T D.A).inv) ▷ M ⊗≫
        (((D.Tᘁ : C) ⊗ D.T) ◁ l ≫ ε_ D.T (D.Tᘁ : C) ▷ M) ⊗≫ 𝟙 _ := by
      simp only [w, coRight]; monoidal
    _ = 𝟙 _ ⊗≫ (TensorCat.coevaluationTwisted θ D.T ≫
          (D.Tᘁ : C) ◁ (w ≫ coRight (D.actAt i)) ≫ (α_ (D.Tᘁ : C) D.T D.A).inv ≫
            ε_ D.T (D.Tᘁ : C) ▷ D.A ≫ (λ_ D.A).hom) ▷ M ≫ l := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [he, MonoidalLinear.smul_whiskerRight]
      simp [actLeftBy, monoidalComp]

/-- Maps of a module are equal when they are so beside a contracted line with corner weights. -/
theorem eq_of_sheet_contraction (i : Fin 2) (one_l : η[D.A] ▷ M ≫ l = (λ_ M).hom)
    (mul_l : μ[D.A] ▷ M ≫ l = (α_ D.A D.A M).hom ≫ D.A ◁ l ≫ l) {f g : M ⟶ N}
    (h : contraction (D.actAt i) l ≫ cornerWeight D i.rev ▷ M ≫ D.T ◁ f =
      contraction (D.actAt i) l ≫ cornerWeight D i.rev ▷ M ≫ D.T ◁ g) : f = g := by
  have hgi : IsCentralEnd (D.psi.inv ≫ D.psi.inv) :=
    D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv
  have hl : D.weightLeft ▷ M ≫ contraction (D.actAt i) l =
      contraction (D.actAt i) l ≫ D.weightLeft ▷ M := by
    refine whiskerRight_comp_contraction D ?_
    rw [show D.weightLeft = D.leftWeight.hom ≫ D.leftWeight.hom from rfl, comp_whiskerRight,
      Category.assoc, D.actAt_leftWeight, reassoc_of% D.actAt_leftWeight]
  have ha : D.weightAt i.rev ▷ M ≫ contraction (D.actAt i) l =
      contraction (D.actAt i) l ≫ D.weightAt i.rev ▷ M := by
    refine whiskerRight_comp_contraction D ?_
    rw [weightAt_eq_sheetWeight, comp_whiskerRight, Category.assoc, D.actAt_sheetWeight,
      reassoc_of% D.actAt_sheetWeight]
  have hi : D.weightAtInv i ▷ M ≫ contraction (D.actAt i) l =
      contraction (D.actAt i) l ≫ D.weightAtInv i ▷ M := by
    rw [weightAtInv_eq]
    exact whiskerRight_comp_contraction D
      (whiskerRight_actRightBy (D.actAt_mul i) hgi.mul_left hgi.mul_right)
  have key : ∀ f : M ⟶ N,
      loopLeft θ (D.weightLeft ▷ M ≫ contraction (D.actAt i) l ≫ cornerWeight D i.rev ▷ M ≫
        D.T ◁ f) = ((D.phi ^ (-2 : ℤ) : kˣ) : k) • f := by
    intro f
    have e : D.weightLeft ▷ M ≫ contraction (D.actAt i) l ≫ cornerWeight D i.rev ▷ M =
        ((D.weightAt i.rev ≫ D.weightLeft) ▷ M ≫ contraction (D.actAt i) l) ≫
          D.T ◁ actLeftBy l (D.psi.inv ≫ D.psi.inv) := by
      have c : D.weightLeft ≫ D.weightAt i.rev = D.weightAt i.rev ≫ D.weightLeft := by
        rw [weightLeft_eq, weightAt_eq]; exact D.actLeftBy_actAtBy_comm _ _ _
      simp only [cornerWeight, Fin.rev_rev, comp_whiskerRight, Category.assoc]
      rw [← reassoc_of% ha, ← comp_whiskerRight_assoc, c, comp_whiskerRight_assoc, weightAtInv_eq,
        contraction_actRightBy (D.actAt_mul i) mul_l hgi]
    rw [reassoc_of% e, ← MonoidalCategory.whiskerLeft_comp, ← Category.assoc,
      loopLeft_comp_whiskerLeft, loopLeft_sheet, Linear.smul_comp, ← Category.assoc,
      actLeftBy_comp mul_l _ hgi.mul_right, psi_sq_psi_inv_sq, actLeftBy_id one_l,
      Category.id_comp]
  have e := congrArg (fun z => loopLeft θ (D.weightLeft ▷ M ≫ z)) h
  simp only [key] at e
  have e' := congrArg (fun z => ((D.phi ^ (2 : ℤ) : kˣ) : k) • z) e
  simpa [smul_smul, ← Units.val_mul, ← zpow_add] using e'

end FieldTheoryResults.Orbifold

end
