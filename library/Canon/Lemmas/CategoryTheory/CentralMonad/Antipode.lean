/-
The antipodes of the central monad given by conjugation coends.
-/
import Canon.Lemmas.CategoryTheory.CentralMonad.Free
import Canon.TensorCat.DrinfeldCenter.Rigid

/-!
# The antipodes of the central monad

In a rigid category the free central object on `X` has duals in the centre, over the duals of
`T X`. Their actions, followed by the transpose of the inclusion `X ⟶ T X`, are the antipodes
`T ((T X)ᘁ) ⟶ Xᘁ` and `T (ᘁ(T X)) ⟶ ᘁX` of the central monad. The axioms come from the actions
of duals being compatible with evaluations and coevaluations.

* `CentralMonad.rightDualAction`, `CentralMonad.leftDualAction`: the actions on the two duals.
* `CentralMonad.antipode`, with `antipode_naturality`, `antipode_evaluation` and
  `antipode_coevaluation`; `CentralMonad.antipode'`, with the same three laws, on the other side.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v u

namespace CategoryTheory

namespace CentralMonad

open ConjCoend

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  (K : ∀ V : C, ConjCoend V)

/-- A central object as an object of the library's Drinfeld centre, where duals are declared. -/
def toDrinfeldCenter (Y : Center C) : DrinfeldCenter C :=
  Y

/-- The right dual of a central object, as a central object. -/
noncomputable abbrev centerRightDual (Y : Center C) : Center C :=
  ((toDrinfeldCenter Y)ᘁ : DrinfeldCenter C)

/-- The left dual of a central object, as a central object. -/
noncomputable abbrev centerLeftDual (Y : Center C) : Center C :=
  (ᘁ(toDrinfeldCenter Y) : DrinfeldCenter C)

/-- The action on the right dual of a central object. -/
noncomputable def rightDualAction (Y : Center C) : (K (Y.1ᘁ : C)).T ⟶ (Y.1ᘁ : C) :=
  (counit K (centerRightDual Y)).f

/-- The action on the left dual of a central object. -/
noncomputable def leftDualAction (Y : Center C) : (K (ᘁY.1 : C)).T ⟶ (ᘁY.1 : C) :=
  (counit K (centerLeftDual Y)).f

/-- The counit at a tensor product of central objects, on the underlying objects. -/
theorem counit_tensor_f (X Y : Center C) :
    (counit K (X ⊗ Y)).f = comul K X.1 Y.1 ≫ ((counit K X).f ⊗ₘ (counit K Y).f) :=
  (congrArg Center.Hom.f (freeTensor_counit K X Y)).symm

/-- A morphism of the centre commutes with the counits, on the underlying objects. -/
theorem map_counit_f {X Y : Center C} (φ : X ⟶ Y) :
    map K φ.f ≫ (counit K Y).f = (counit K X).f ≫ φ.f :=
  congrArg Center.Hom.f (freeMap_counit K φ)

/-- The action on the right dual is compatible with the evaluation. -/
theorem rightDualAction_evaluation (Y : Center C) :
    map K (ε_ Y.1 (Y.1ᘁ : C)) ≫ comulUnit K =
      comul K (Y.1ᘁ : C) Y.1 ≫ (rightDualAction K Y ⊗ₘ (counit K Y).f) ≫ ε_ Y.1 (Y.1ᘁ : C) := by
  have h := map_counit_f K (X := centerRightDual Y ⊗ Y) (Y := 𝟙_ (Center C))
    (ε_ (toDrinfeldCenter Y) ((toDrinfeldCenter Y)ᘁ))
  rw [counit_tensor_f] at h
  exact h.trans (Category.assoc _ _ _)

/-- The action on the right dual is compatible with the coevaluation. -/
theorem rightDualAction_coevaluation (Y : Center C) :
    map K (η_ Y.1 (Y.1ᘁ : C)) ≫ comul K Y.1 (Y.1ᘁ : C) ≫
        ((counit K Y).f ⊗ₘ rightDualAction K Y) =
      comulUnit K ≫ η_ Y.1 (Y.1ᘁ : C) := by
  have h := map_counit_f K (X := 𝟙_ (Center C)) (Y := Y ⊗ centerRightDual Y)
    (η_ (toDrinfeldCenter Y) ((toDrinfeldCenter Y)ᘁ))
  rw [counit_tensor_f] at h
  exact h

/-- The action on the left dual is compatible with the evaluation. -/
theorem leftDualAction_evaluation (Y : Center C) :
    map K (ε_ (ᘁY.1 : C) Y.1) ≫ comulUnit K =
      comul K Y.1 (ᘁY.1 : C) ≫ ((counit K Y).f ⊗ₘ leftDualAction K Y) ≫ ε_ (ᘁY.1 : C) Y.1 := by
  have h := map_counit_f K (X := Y ⊗ centerLeftDual Y) (Y := 𝟙_ (Center C))
    (ε_ (ᘁ(toDrinfeldCenter Y)) (toDrinfeldCenter Y))
  rw [counit_tensor_f] at h
  exact h.trans (Category.assoc _ _ _)

/-- The action on the left dual is compatible with the coevaluation. -/
theorem leftDualAction_coevaluation (Y : Center C) :
    map K (η_ (ᘁY.1 : C) Y.1) ≫ comul K (ᘁY.1 : C) Y.1 ≫
        (leftDualAction K Y ⊗ₘ (counit K Y).f) =
      comulUnit K ≫ η_ (ᘁY.1 : C) Y.1 := by
  have h := map_counit_f K (X := 𝟙_ (Center C)) (Y := centerLeftDual Y ⊗ Y)
    (η_ (ᘁ(toDrinfeldCenter Y)) (toDrinfeldCenter Y))
  rw [counit_tensor_f] at h
  exact h

/-- The transpose of a morphism of the centre lies over the transpose in `C`. -/
theorem rightAdjointMate_f {X Y : DrinfeldCenter C} (φ : X ⟶ Y) :
    (DrinfeldCenter.forget C).map (φᘁ) = ((DrinfeldCenter.forget C).map φ)ᘁ := by
  simp only [rightAdjointMate, Functor.map_comp, DrinfeldCenter.forget_map_rightUnitor_inv,
    DrinfeldCenter.forget_map_associator_inv]
  rfl

/-- The left transpose of a morphism of the centre lies over the left transpose in `C`. -/
theorem leftAdjointMate_f {X Y : DrinfeldCenter C} (φ : X ⟶ Y) :
    (DrinfeldCenter.forget C).map (ᘁφ) = (ᘁ((DrinfeldCenter.forget C).map φ)) := by
  simp only [leftAdjointMate, Functor.map_comp, DrinfeldCenter.forget_map_leftUnitor_inv]
  rfl

/-- The actions on right duals are natural in the central object. -/
theorem rightDualAction_natural {X Y : Center C} (φ : X ⟶ Y) :
    map K (φ.fᘁ) ≫ rightDualAction K X = rightDualAction K Y ≫ φ.fᘁ := by
  let φ' : toDrinfeldCenter X ⟶ toDrinfeldCenter Y := φ
  let ψ := rightAdjointMate φ'
  have h := map_counit_f K (X := centerRightDual Y) (Y := centerRightDual X) ψ
  have e : (ψ : centerRightDual Y ⟶ centerRightDual X).f = φ.fᘁ :=
    rightAdjointMate_f φ'
  rw [e] at h
  exact h

/-- The actions on left duals are natural in the central object. -/
theorem leftDualAction_natural {X Y : Center C} (φ : X ⟶ Y) :
    map K (ᘁφ.f) ≫ leftDualAction K X = leftDualAction K Y ≫ (ᘁφ.f) := by
  let φ' : toDrinfeldCenter X ⟶ toDrinfeldCenter Y := φ
  let ψ := leftAdjointMate φ'
  have h := map_counit_f K (X := centerLeftDual Y) (Y := centerLeftDual X) ψ
  have e : (ψ : centerLeftDual Y ⟶ centerLeftDual X).f = (ᘁφ.f) :=
    leftAdjointMate_f φ'
  rw [e] at h
  exact h

/-- The left antipode `T ((T X)ᘁ) ⟶ Xᘁ` of the central monad. -/
noncomputable def antipode (X : C) : (K ((K X).T)ᘁ).T ⟶ (Xᘁ : C) :=
  rightDualAction K (K X).center ≫ ((K X).ι)ᘁ

/-- The left antipode is natural. -/
theorem antipode_naturality {X Y : C} (f : X ⟶ Y) :
    map K ((map K f)ᘁ) ≫ antipode K X = antipode K Y ≫ fᘁ := by
  have h := rightDualAction_natural K (freeMap K f)
  rw [freeMap_f] at h
  simp only [antipode, Category.assoc]
  rw [← Category.assoc (map K _)]
  erw [h]
  rw [Category.assoc, ← comp_rightAdjointMate, ← comp_rightAdjointMate, ι_naturality]

/-- The action on the dual of a free object is the transpose of the multiplication followed by
the antipode. -/
theorem map_mu_antipode (X : C) :
    map K ((mu K X)ᘁ) ≫ antipode K (K X).T = rightDualAction K (K X).center := by
  have h := rightDualAction_natural K (counit K (K X).center)
  rw [counit_center_f] at h
  simp only [antipode, ← Category.assoc]
  erw [h]
  rw [Category.assoc, ← comp_rightAdjointMate, ι_mu, rightAdjointMate_id, Category.comp_id]

/-- The left antipode axiom for the evaluation. -/
theorem antipode_evaluation (X : C) :
    map K (((K X).ι)ᘁ ▷ X ≫ ε_ X (Xᘁ : C)) ≫ comulUnit K =
      comul K ((K X).Tᘁ : C) X ≫
        (map K ((mu K X)ᘁ) ≫ antipode K (K X).T) ▷ (K X).T ≫ ε_ (K X).T ((K X).Tᘁ : C) := by
  rw [map_mu_antipode, rightAdjointMate_comp_evaluation, map_comp, Category.assoc]
  erw [rightDualAction_evaluation K (K X).center]
  rw [← id_tensorHom]
  erw [map_comul_assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc, map_id, Category.id_comp,
    counit_center_f, map_ι_mu, tensorHom_id]

/-- The left antipode axiom for the coevaluation. -/
theorem antipode_coevaluation (X : C) :
    comulUnit K ≫ η_ X (Xᘁ : C) ≫ (K X).ι ▷ (Xᘁ : C) =
      map K (η_ (K X).T ((K X).Tᘁ : C)) ≫ comul K (K X).T ((K X).Tᘁ : C) ≫
        (mu K X ⊗ₘ antipode K X) := by
  have h := rightDualAction_coevaluation K (K X).center =≫ (K X).T ◁ ((K X).ι)ᘁ
  rw [← coevaluation_comp_rightAdjointMate]
  simp only [Category.assoc] at h
  refine h.symm.trans ?_
  rw [← id_tensorHom]
  erw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, counit_center_f]
  rfl

/-- The right antipode `T (ᘁ(T X)) ⟶ ᘁX` of the central monad. -/
noncomputable def antipode' (X : C) : (K (ᘁ((K X).T))).T ⟶ (ᘁX : C) :=
  leftDualAction K (K X).center ≫ (ᘁ((K X).ι))

/-- The right antipode is natural. -/
theorem antipode'_naturality {X Y : C} (f : X ⟶ Y) :
    map K (ᘁ(map K f)) ≫ antipode' K X = antipode' K Y ≫ (ᘁf) := by
  have h := leftDualAction_natural K (freeMap K f)
  rw [freeMap_f] at h
  simp only [antipode', Category.assoc]
  rw [← Category.assoc (map K _)]
  erw [h]
  rw [Category.assoc, ← comp_leftAdjointMate, ← comp_leftAdjointMate, ι_naturality]

/-- The action on the left dual of a free object is the transpose of the multiplication followed
by the right antipode. -/
theorem map_mu_antipode' (X : C) :
    map K (ᘁ(mu K X)) ≫ antipode' K (K X).T = leftDualAction K (K X).center := by
  have h := leftDualAction_natural K (counit K (K X).center)
  rw [counit_center_f] at h
  simp only [antipode', ← Category.assoc]
  erw [h]
  rw [Category.assoc, ← comp_leftAdjointMate, ι_mu, leftAdjointMate_id, Category.comp_id]

/-- The right antipode axiom for the evaluation. -/
theorem antipode'_evaluation (X : C) :
    map K (X ◁ (ᘁ((K X).ι)) ≫ ε_ (ᘁX : C) X) ≫ comulUnit K =
      comul K X (ᘁ((K X).T)) ≫
        (K X).T ◁ (map K (ᘁ(mu K X)) ≫ antipode' K (K X).T) ≫ ε_ (ᘁ((K X).T)) (K X).T := by
  rw [map_mu_antipode', leftAdjointMate_comp_evaluation, map_comp, Category.assoc]
  erw [leftDualAction_evaluation K (K X).center]
  rw [← tensorHom_id]
  erw [map_comul_assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc, map_id, Category.id_comp,
    counit_center_f, map_ι_mu, id_tensorHom]

/-- The right antipode axiom for the coevaluation. -/
theorem antipode'_coevaluation (X : C) :
    comulUnit K ≫ η_ (ᘁX : C) X ≫ (ᘁX : C) ◁ (K X).ι =
      map K (η_ (ᘁ((K X).T)) (K X).T) ≫ comul K (ᘁ((K X).T)) (K X).T ≫
        (antipode' K X ⊗ₘ mu K X) := by
  have h := leftDualAction_coevaluation K (K X).center =≫ (ᘁ((K X).ι)) ▷ (K X).T
  rw [← coevaluation_comp_leftAdjointMate]
  simp only [Category.assoc] at h
  refine h.symm.trans ?_
  rw [← tensorHom_id]
  erw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, counit_center_f]
  rfl

end CentralMonad

end CategoryTheory
