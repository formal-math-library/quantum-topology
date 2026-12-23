/-
Tests for the R-matrix of the central Hopf monad.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.RMatrix
import Canon.Lemmas.CategoryTheory.CentralMonad.GroupAlgebraExample
import Canon.Lemmas.CategoryTheory.CentralMonad.OfCentralizerRMatrix
import Canon.Lemmas.CategoryTheory.CentralMonad.RMatrix

/-!
# Tests for the R-matrix

* It is natural, has the unit of the monad as value at the unit object and takes the tensor
  product in either argument to the composite of R-matrices.
* Followed by two actions it is the braiding of the centre; for the group of order two this is
  not the inverse of the opposite braiding, and the R-matrix is not the tensor square of the unit.
* For the regular representation with the flip as half-braiding it gives one flip, not two.
* For arbitrary modules it gives an invertible linear map, it is the only natural family that
  gives the braiding of the centre, and the mirror formula on the other duals gives the inverse
  of the braiding in the other order.
-/

noncomputable section

namespace CategoryTheory.RMatrixSanity

open MonoidalCategory Limits Opposite CentralMonad

universe v u

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
variable {Z : Centralizer C} (s : Z.Structure)

/-- At a unit object in the first argument the R-matrix is the unit of the monad. -/
theorem rMatrix_unit_left (X : C) :
    s.rMatrix (𝟙_ C) X ≫ Z.functor.obj X ◁ s.ε ≫ (ρ_ (Z.functor.obj X)).hom =
      (λ_ X).hom ≫ s.η.app X := by
  change s.rMatrix _ X ≫ (Z.cowedge X).pt ◁ s.ε ≫ _ = _ ≫ s.η.app X
  rw [s.rMatrix_eq, s.ε_eq, s.η_app]
  change ((Z.conjCoend (𝟙_ C)).u X ≫ (Z.conjCoend X).ι ▷ (Z.conjCoend (𝟙_ C)).T) ≫
    (Z.conjCoend X).T ◁ comulUnit Z.conjCoend ≫ (ρ_ (Z.conjCoend X).T).hom =
      (λ_ X).hom ≫ (Z.conjCoend X).ι
  rw [Category.assoc, ← whisker_exchange_assoc, ← Category.assoc, u_comulUnit]
  simp

/-- The R-matrix is natural, with the arguments exchanged. -/
theorem rMatrix_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ s.rMatrix X' Y' =
      s.rMatrix X Y ≫ (Z.functor.map g ⊗ₘ Z.functor.map f) := by
  change _ = _ ≫ (Z.map g ⊗ₘ Z.map f)
  rw [s.rMatrix_eq, s.rMatrix_eq, Centralizer.map_eq, Centralizer.map_eq]
  exact CentralMonad.rMatrix_naturality Z.conjCoend f g

/-- The value at a tensor product in the first argument. -/
theorem rMatrix_tensor_left (X Y W : C) :
    s.rMatrix (X ⊗ Y) W ≫ Z.functor.obj W ◁ s.δ X Y =
      (α_ X Y W).hom ≫ X ◁ s.rMatrix Y W ≫ (α_ X (Z.functor.obj W) (Z.functor.obj Y)).inv ≫
        s.rMatrix X (Z.functor.obj W) ▷ Z.functor.obj Y ≫
          (s.μ.app W ▷ Z.functor.obj X) ▷ Z.functor.obj Y ≫
            (α_ (Z.functor.obj W) (Z.functor.obj X) (Z.functor.obj Y)).hom := by
  change s.rMatrix _ W ≫ (Z.cowedge W).pt ◁ s.δ X Y = _ ≫ X ◁ s.rMatrix Y W ≫ _ ≫
    s.rMatrix X (Z.cowedge W).pt ▷ _ ≫ (s.μ.app W ▷ _) ▷ _ ≫ _
  rw [s.rMatrix_eq, s.rMatrix_eq, s.rMatrix_eq, s.δ_eq, s.μ_app]
  have h := CentralMonad.rMatrix_tensor_left Z.conjCoend X Y W
  rw [tensorHom_id] at h
  exact h

/-- The value at a tensor product in the second argument. -/
theorem rMatrix_tensor_right (X Y W : C) :
    s.rMatrix X (Y ⊗ W) ≫ s.δ Y W ▷ Z.functor.obj X =
      (α_ X Y W).inv ≫ s.rMatrix X Y ▷ W ≫ (α_ (Z.functor.obj Y) (Z.functor.obj X) W).hom ≫
        Z.functor.obj Y ◁ s.rMatrix (Z.functor.obj X) W ≫
          Z.functor.obj Y ◁ Z.functor.obj W ◁ s.μ.app X ≫
            (α_ (Z.functor.obj Y) (Z.functor.obj W) (Z.functor.obj X)).inv := by
  change s.rMatrix X _ ≫ s.δ Y W ▷ (Z.cowedge X).pt = _ ≫ s.rMatrix X Y ▷ W ≫ _ ≫
    (Z.cowedge Y).pt ◁ s.rMatrix (Z.cowedge X).pt W ≫
      (Z.cowedge Y).pt ◁ (Z.cowedge W).pt ◁ s.μ.app X ≫ _
  rw [s.rMatrix_eq, s.rMatrix_eq, s.rMatrix_eq, s.δ_eq, s.μ_app]
  exact CentralMonad.rMatrix_tensor_right Z.conjCoend X Y W

/-- The R-matrix followed by the two actions is the braiding of the centre. -/
theorem rMatrix_centerAction (M N : Center C) :
    s.rMatrix M.1 N.1 ≫ (Z.centerAction N ⊗ₘ Z.centerAction M) = (M.2.β N.1).hom := by
  unfold Centralizer.Structure.rMatrix
  simp only [monoidalComp, Category.assoc, tensorHom_comp_tensorHom, Z.ι_centerAction]
  erw [show s.η.app N.1 ≫ Z.centerAction N = 𝟙 _ by
    rw [s.η_app, Z.centerAction_eq]
    exact ι_actionOfBraiding _ N.2]
  change 𝟙 _ ≫ _ ≫ _ ≫ _ ≫ (𝟙 N.1 ⊗ₘ _) = _
  rw [id_tensorHom]
  calc _ = 𝟙 _ ⊗≫ (η_ N.1 (N.1ᘁ : C) ▷ (M.1 ⊗ N.1) ≫ (N.1 ⊗ (N.1ᘁ : C)) ◁ (M.2.β N.1).hom) ⊗≫
        N.1 ◁ (ε_ N.1 (N.1ᘁ : C) ▷ M.1) ⊗≫ 𝟙 _ := by
        monoidal
    _ = (M.2.β N.1).hom ⊗≫ (η_ N.1 (N.1ᘁ : C) ▷ N.1 ⊗≫ N.1 ◁ ε_ N.1 (N.1ᘁ : C)) ▷ M.1 ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [show η_ N.1 (N.1ᘁ : C) ▷ N.1 ⊗≫ N.1 ◁ ε_ N.1 (N.1ᘁ : C) = ⊗𝟙.hom from
          ExactPairing.evaluation_coevaluation'' N.1 (N.1ᘁ : C)]
        monoidal

/-- At a unit object in the second argument the R-matrix is the unit of the monad. -/
theorem rMatrix_unit_right (X : C) :
    s.rMatrix X (𝟙_ C) ≫ s.ε ▷ Z.functor.obj X ≫ (λ_ (Z.functor.obj X)).hom =
      (ρ_ X).hom ≫ s.η.app X := by
  change s.rMatrix X _ ≫ s.ε ▷ (Z.cowedge X).pt ≫ _ = _ ≫ s.η.app X
  rw [s.rMatrix_eq, s.ε_eq, s.η_app]
  change ((Z.conjCoend X).u (𝟙_ C) ≫ (Z.conjCoend (𝟙_ C)).ι ▷ (Z.conjCoend X).T) ≫
    comulUnit Z.conjCoend ▷ (Z.conjCoend X).T ≫ (λ_ (Z.conjCoend X).T).hom =
      (ρ_ X).hom ≫ (Z.conjCoend X).ι
  rw [Category.assoc, ← comp_whiskerRight_assoc, ι_comulUnit, id_whiskerRight, Category.id_comp]
  simp [ConjCoend.ι]

/-- The R-matrix intertwines the comultiplication and its opposite. -/
theorem rMatrix_comm (X Y : C) :
    Z.map (s.rMatrix X Y) ≫ s.δ (Z.cowedge Y).pt (Z.cowedge X).pt ≫ (s.μ.app Y ⊗ₘ s.μ.app X) =
      s.δ X Y ≫ s.rMatrix (Z.cowedge X).pt (Z.cowedge Y).pt ≫ (s.μ.app Y ⊗ₘ s.μ.app X) := by
  rw [s.rMatrix_eq, s.rMatrix_eq, s.δ_eq, s.δ_eq, s.μ_app, s.μ_app, Centralizer.map_eq]
  exact rMatrix_comul Z.conjCoend X Y

/-- Followed by the actions `x`, `y` of any two modules on `X`, `Y` the R-matrix is an
isomorphism, and it is linear: a braiding of the modules. -/
theorem rMatrix_modules {X Y : C} (x : (Z.cowedge X).pt ⟶ X) (y : (Z.cowedge Y).pt ⟶ Y)
    (hx₁ : s.η.app X ≫ x = 𝟙 X) (hx₂ : s.μ.app X ≫ x = Z.map x ≫ x)
    (hy₁ : s.η.app Y ≫ y = 𝟙 Y) (hy₂ : s.μ.app Y ≫ y = Z.map y ≫ y) :
    IsIso (s.rMatrix X Y ≫ (y ⊗ₘ x)) ∧
      Z.map (s.rMatrix X Y ≫ (y ⊗ₘ x)) ≫ s.δ Y X ≫ (y ⊗ₘ x) =
        (s.δ X Y ≫ (x ⊗ₘ y)) ≫ s.rMatrix X Y ≫ (y ⊗ₘ x) := by
  rw [s.η_app] at hx₁ hy₁
  rw [s.μ_app, Centralizer.map_eq] at hx₂ hy₂
  rw [s.rMatrix_eq, s.δ_eq, s.δ_eq, Centralizer.map_eq]
  exact ⟨isIso_rMatrix_action Z.conjCoend x y hx₁ hx₂.symm hy₁,
    rMatrix_action_linear Z.conjCoend x y hx₂.symm hy₂.symm⟩

/-- The R-matrix is the only natural family that becomes the braiding of the centre when followed
by the actions of half-braidings. -/
theorem rMatrix_unique (R' : ∀ X Y : C, X ⊗ Y ⟶ (Z.cowedge Y).pt ⊗ (Z.cowedge X).pt)
    (natural : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (f ⊗ₘ g) ≫ R' X' Y' = R' X Y ≫ (Z.map g ⊗ₘ Z.map f))
    (braiding : ∀ M N : Center C,
      R' M.1 N.1 ≫ (Z.centerAction N ⊗ₘ Z.centerAction M) = (M.2.β N.1).hom)
    (X Y : C) : R' X Y = s.rMatrix X Y := by
  let free (V : C) : Center C :=
    ⟨(Z.cowedge V).pt, halfBraidingOfAction Z.conjCoend (s.μ.app V)
      (by rw [← s.η_app]; exact s.η_μ V)
      (by rw [← Centralizer.map_eq, ← s.μ_app]; exact s.μ_assoc V)⟩
  have hfree (V : C) : Z.centerAction (free V) = s.μ.app V :=
    (Z.centerAction_eq (free V)).trans (actionOfBraiding_eq Z.conjCoend fun _ => rfl)
  have key (F : ∀ X Y : C, X ⊗ Y ⟶ (Z.cowedge Y).pt ⊗ (Z.cowedge X).pt)
      (hn : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
        (f ⊗ₘ g) ≫ F X' Y' = F X Y ≫ (Z.map g ⊗ₘ Z.map f)) :
      F X Y = MonoidalCategoryStruct.tensorHom (X₁ := X) (X₂ := Y) (s.η.app X) (s.η.app Y) ≫
        F (Z.cowedge X).pt (Z.cowedge Y).pt ≫ (s.μ.app Y ⊗ₘ s.μ.app X) := by
    rw [reassoc_of% (hn (X := X) (Y := Y) (s.η.app X) (s.η.app Y)), tensorHom_comp_tensorHom]
    refine (Category.comp_id _).symm.trans (congrArg (F X Y ≫ ·) ?_)
    exact ((congrArg₂ (· ⊗ₘ ·) (s.map_η_μ Y) (s.map_η_μ X)).trans (id_tensorHom_id _ _)).symm
  have h := braiding (free X) (free Y)
  have h' := rMatrix_centerAction s (free X) (free Y)
  rw [hfree, hfree] at h h'
  rw [key R' natural, key s.rMatrix fun f g => rMatrix_natural s f g]
  exact congrArg _ (h.trans h'.symm)

end Rigid

section RightHand

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C]
variable {Z : Centralizer C} (s : Z.Structure)

/-- The comparison of `X` with the dual of its other dual takes one evaluation to the other. -/
theorem rightDualIso_evaluation (X : C) :
    (rightDualIso (inferInstanceAs (ExactPairing (ᘁX) X))
        (RightRigidCategory.rightDual (ᘁX)).exact).hom ▷ (ᘁX) ≫ ε_ (ᘁX) (RightRigidCategory.rightDual (ᘁX)).rightDual = ε_ (ᘁX) X := by
  refine (@rightAdjointMate_comp_evaluation C _ _ (ᘁX) (ᘁX) (RightRigidCategory.rightDual _)
    ⟨X⟩ (𝟙 _)).trans ?_
  simp [ExactPairing.evaluation]

/-- The right-hand version of the R-matrix, built on the other dual of the first argument: followed
by the actions it is inverse to the braiding in the other order, hence to the R-matrix followed
by the actions in that order. -/
theorem rMatrix_rightHand (M N : Center C)
    (hβ : (N.2.β (𝟙_ C)).hom = (ρ_ N.1).hom ≫ (λ_ N.1).inv) :
    ((ρ_ (M.1 ⊗ N.1)).inv ≫ (M.1 ⊗ N.1) ◁ η_ (ᘁ(M.1) : C) M.1 ≫
      ((rightDualIso (HasLeftDual.exact (Y := M.1))
        (RightRigidCategory.rightDual (ᘁ(M.1) : C)).exact).hom ▷ N.1) ▷ ((ᘁ(M.1) : C) ⊗ M.1) ≫
        (α_ _ _ _).inv ≫ (Z.ι N.1 (ᘁ(M.1) : C) ⊗ₘ s.η.app M.1)) ≫
          (Z.centerAction N ⊗ₘ Z.centerAction M) ≫ (N.2.β M.1).hom = 𝟙 _ := by
  have hη : s.η.app M.1 ≫ Z.centerAction M = 𝟙 M.1 := by
    rw [s.η_app, Z.centerAction_eq]
    exact ι_actionOfBraiding _ M.2
  simp only [Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, Z.ι_centerAction, hη, tensorHom_id]
  calc _ = 𝟙 _ ⊗≫ (M.1 ⊗ N.1) ◁ η_ (ᘁ(M.1) : C) M.1 ⊗≫
        ((rightDualIso (HasLeftDual.exact (Y := M.1))
            (RightRigidCategory.rightDual (ᘁ(M.1) : C)).exact).hom ▷ ((N.1 ⊗ (ᘁ(M.1) : C)) ⊗ M.1) ≫
          ((RightRigidCategory.rightDual (ᘁ(M.1) : C)).rightDual : C) ◁ ((N.2.β (ᘁ(M.1) : C)).hom ▷ M.1)) ⊗≫
          ε_ (ᘁ(M.1) : C) (RightRigidCategory.rightDual (ᘁ(M.1) : C)).rightDual ▷ (N.1 ⊗ M.1) ⊗≫ (N.2.β M.1).hom := by
        monoidal
    _ = 𝟙 _ ⊗≫ (M.1 ⊗ N.1) ◁ η_ (ᘁ(M.1) : C) M.1 ⊗≫
        M.1 ◁ ((N.2.β (ᘁ(M.1) : C)).hom ▷ M.1) ⊗≫
          (((rightDualIso (HasLeftDual.exact (Y := M.1))
            (RightRigidCategory.rightDual (ᘁ(M.1) : C)).exact).hom ▷ (ᘁ(M.1) : C) ≫
              ε_ (ᘁ(M.1) : C) (RightRigidCategory.rightDual (ᘁ(M.1) : C)).rightDual) ▷ (N.1 ⊗ M.1)) ⊗≫ (N.2.β M.1).hom := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (M.1 ⊗ N.1) ◁ η_ (ᘁ(M.1) : C) M.1 ⊗≫
        M.1 ◁ ((N.2.β (ᘁ(M.1) : C)).hom ▷ M.1) ⊗≫
          (ε_ (ᘁ(M.1) : C) M.1 ▷ (N.1 ⊗ M.1) ≫ 𝟙_ C ◁ (N.2.β M.1).hom) ⊗≫ 𝟙 _ := by
        rw [rightDualIso_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ M.1 ◁ (N.1 ◁ η_ (ᘁ(M.1) : C) M.1 ≫ (N.2.β ((ᘁ(M.1) : C) ⊗ M.1)).hom) ⊗≫
          ε_ (ᘁ(M.1) : C) M.1 ▷ (M.1 ⊗ N.1) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, HalfBraiding.monoidal]; monoidal
    _ = 𝟙 _ ⊗≫ (M.1 ◁ η_ (ᘁ(M.1) : C) M.1 ⊗≫ ε_ (ᘁ(M.1) : C) M.1 ▷ M.1) ▷ N.1 ⊗≫ 𝟙 _ := by
        rw [HalfBraiding.naturality, hβ]; monoidal
    _ = _ := by
        rw [show M.1 ◁ η_ (ᘁ(M.1) : C) M.1 ⊗≫ ε_ (ᘁ(M.1) : C) M.1 ▷ M.1 = ⊗𝟙.hom from
          ExactPairing.coevaluation_evaluation'' (ᘁ(M.1) : C) M.1]
        monoidal

end RightHand

section GroupAlgebra

open Hopf GroupAlgebraExample

open scoped TensorProduct

attribute [local instance] rigid

/-- With the sign half-braiding on the unit and the flip on the regular representation, the
R-matrix followed by the actions does not invert the braiding in the other order. -/
theorem rMatrix_signUnit_regularSwap (s : sample.Structure) :
    s.rMatrix signUnit.1 regularSwap.1 ≫
        (sample.centerAction regularSwap ⊗ₘ sample.centerAction signUnit) ≫
          (regularSwap.2.β signUnit.1).hom ≠ 𝟙 _ := by
  intro h
  rw [← Category.assoc, rMatrix_centerAction s signUnit regularSwap] at h
  refine signIso_regular_ne ?_
  have h1 := congrArg (fun f => (λ_ regular).inv ≫ f ≫ (λ_ regular).hom) h
  have key : ∀ (c : ℚ) (v : regular.unmop.V), v ⊗ₜ[ℚ] c = (c • v) ⊗ₜ[ℚ] (1 : ℚ) := fun c v => by
    rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  have e : (GroupAlgebraExample.flip regular (𝟙_ R)).hom =
      (ρ_ regular).hom ≫ (λ_ regular).inv :=
    Quiver.Hom.unmop_inj (FDRep.hom_ext (TensorProduct.ext' fun x y => key x y))
  simp only [signUnit, regularSwap, e, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.id_comp,
    Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id] at h1 ⊢
  exact h1

/-- The R-matrix carries the half-braiding of its first argument: at the unit object with the
generator, followed by the actions, it is not the trivial exchange. -/
theorem rMatrix_signUnit (s : sample.Structure) :
    s.rMatrix signUnit.1 regularSwap.1 ≫
        (sample.centerAction regularSwap ⊗ₘ sample.centerAction signUnit) ≠
      (λ_ regularSwap.1).hom ≫ (ρ_ regularSwap.1).inv := fun h => by
  rw [rMatrix_centerAction] at h
  change (λ_ _).hom ≫ (signIso regular.unmop).mop.hom ≫ (ρ_ _).inv =
    (λ_ _).hom ≫ (ρ_ _).inv at h
  refine signIso_regular_ne ?_
  simpa [cancel_epi, cancel_mono_id] using h

/-- On the regular representation with the flip as half-braiding the R-matrix followed by the
actions is the flip: one braiding, not the double braiding. -/
theorem rMatrix_regularSwap (s : sample.Structure) :
    s.rMatrix regularSwap.1 regularSwap.1 ≫
        (sample.centerAction regularSwap ⊗ₘ sample.centerAction regularSwap) =
      (GroupAlgebraExample.flip regular regular).hom :=
  rMatrix_centerAction s regularSwap regularSwap

/-- The R-matrix is not the tensor square of the unit: it has the universal leg in one factor. -/
theorem exists_rMatrix_ne_units :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : MonoidalCategory C) (_ : RightRigidCategory C)
      (Z : Centralizer C) (s : Z.Structure) (X : C),
      s.rMatrix X X ≠
        MonoidalCategoryStruct.tensorHom (X₁ := X) (X₂ := X) (s.η.app X) (s.η.app X) := by
  refine ⟨R, inferInstance, inferInstance, rigid.toRightRigidCategory, sample,
    sample.centralStructure, regularSwap.1, fun h => ?_⟩
  have hr := rMatrix_centerAction sample.centralStructure regularSwap regularSwap
  rw [h] at hr
  have h1 : sample.centralStructure.η.app regularSwap.1 ≫ sample.centerAction regularSwap =
      𝟙 _ := by
    rw [sample.centralStructure.η_app, sample.centerAction_eq]
    exact ι_actionOfBraiding _ regularSwap.2
  erw [tensorHom_comp_tensorHom, h1, id_tensorHom_id] at hr
  let e := FDRep.regCoordEquiv ℚ H
  have h2 := congrArg (fun f : regularSwap.1 ⊗ regularSwap.1 ⟶ regularSwap.1 ⊗ regularSwap.1 =>
    FDRep.underlyingMap f.unmop (e 1 ⊗ₜ[ℚ] e gen)) hr
  change e 1 ⊗ₜ[ℚ] e gen = e gen ⊗ₜ[ℚ] e 1 at h2
  have h3 := congrArg (fun t => TensorProduct.lid ℚ ℚ (TensorProduct.map
    ((Finsupp.lapply 1).comp ((MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap.comp
      e.symm.toLinearMap))
    ((Finsupp.lapply (Multiplicative.ofAdd (1 : ZMod 2))).comp
      ((MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap.comp e.symm.toLinearMap)) t)) h2
  simp [gen, e, MonoidAlgebra.one_def] at h3

end GroupAlgebra

end CategoryTheory.RMatrixSanity

end
