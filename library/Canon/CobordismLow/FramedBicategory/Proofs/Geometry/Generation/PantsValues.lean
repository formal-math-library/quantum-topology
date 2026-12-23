import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.PantsCircle

/-!
# Values over pairs of pants

A property of closed framed cells kept by composition and juxtaposition which holds of the
rotations of standard circles holds of all cells over the product and the coproduct of the circle
once it holds of the cells of pairs of pants `productCell` and `coproductCell`.

## Main results

* `CobordismLow.FramedModel.of_productCell`, `CobordismLow.FramedModel.of_coproductCell`.
-/

open CategoryTheory Bicategory
open Canon Canon.Bord2 SymmetricMonoidalBicategoryData
open scoped MonObj ComonObj

noncomputable section

namespace CobordismLow.FramedModel

attribute [local instance] orientedCircleMonObj orientedCircleComonObj

/-- The product of the oriented circle is the whiskered saddle. -/
theorem heq_mul_orientedCircle : HEq (μ[orientedCircle])
    (coevHom (1 : ℤˣ) ◁ ((saddlePair (1 : ℤˣ)).hom ▷ evHom 1)) := by
  change HEq (𝟙 ((coevHom (1 : ℤˣ) ≫ evHom 1) ≫ coevHom 1 ≫ evHom 1) ⊗≫
    coevHom (1 : ℤˣ) ◁ (saddlePair (1 : ℤˣ)).hom ▷ evHom 1 ⊗≫ 𝟙 (coevHom 1 ≫ evHom 1)) _
  simp [bicategoricalComp, Strict.leftUnitor_eqToIso, Strict.associator_eqToIso]

/-- The coproduct of the oriented circle is the whiskered saddle. -/
theorem heq_comul_orientedCircle : HEq (Δ[orientedCircle])
    (coevHom (1 : ℤˣ) ◁ ((saddlePair (1 : ℤˣ)).inv ▷ evHom 1)) := by
  change HEq (𝟙 (coevHom (1 : ℤˣ) ≫ evHom 1) ⊗≫
    coevHom (1 : ℤˣ) ◁ (saddlePair (1 : ℤˣ)).inv ▷ evHom 1 ⊗≫
      𝟙 ((coevHom 1 ≫ evHom 1) ≫ coevHom 1 ≫ evHom 1)) _
  simp [bicategoricalComp, Strict.leftUnitor_eqToIso, Strict.associator_eqToIso]

section

variable (G : ∀ {P Q : FramedBordism FramedPoints.empty FramedPoints.empty}, (P ⟶ Q) → Prop)
  (hvcomp : ∀ {P Q R : FramedBordism FramedPoints.empty FramedPoints.empty} (x : P ⟶ Q)
    (y : Q ⟶ R), G x → G y → G (x ≫ y))
  (hhcomp : ∀ {P P' Q Q' : FramedBordism FramedPoints.empty FramedPoints.empty} (x : P ⟶ P')
    (y : Q ⟶ Q'), G x → G y →
      G ((FramedTwoCell.whiskerRight x Q).vcomp (FramedTwoCell.whiskerLeft P' y) :
        P.comp Q ⟶ P'.comp Q'))
  (hrot : ∀ n k, G (FramedBordism.rotationHom rfl rfl (circleTurn n) k))

include hhcomp hrot

/-- Turnings of either of two standard circles have the property. -/
theorem rotation_whiskered (x y : ℤ) (k : ℤ) :
    G (FramedTwoCell.whiskerRight (FramedBordism.rotationHom rfl rfl (circleTurn x) k)
        (circleTurn y) : (circleTurn x).comp (circleTurn y) ⟶ _) ∧
      G (FramedTwoCell.whiskerLeft (circleTurn x)
        (FramedBordism.rotationHom rfl rfl (circleTurn y) k) :
        (circleTurn x).comp (circleTurn y) ⟶ _) := by
  constructor
  · convert hhcomp _ _ (hrot x k) (hrot y 0) using 1
    erw [FramedBordism.rotationHom_zero, FramedTwoCell.whiskerLeft_id]
    refine Eq.symm ?_
    exact Category.comp_id (X := (circleTurn x).comp (circleTurn y)) _
  · convert hhcomp _ _ (hrot x 0) (hrot y k) using 1
    erw [FramedBordism.rotationHom_zero, FramedTwoCell.id_whiskerRight]
    refine Eq.symm ?_
    exact Category.id_comp (X := (circleTurn x).comp (circleTurn y)) _

include hvcomp

/-- The cells over the product of the circle have the property once the cells of pairs of pants
have it. -/
theorem of_productCell
    (hcell : ∀ (x y z n : ℤ) (j : stateArrow y ⟶ coevFoldArrow 1 ≫ lineArrow n)
      (i : stateArrow x ≫ lineArrow n ≅ stateArrow z), IsIso j → G (productCell j i.hom))
    (x y z : ℤ) (θ : (circleTurn x).comp (circleTurn y) ⟶ circleTurn z)
    (hθ : closedOriented.map θ =
      eqToHom (by rw [closedOriented_obj_comp, closedOriented_obj_circleTurn_eq,
        closedOriented_obj_circleTurn_eq]) ≫ μ[orientedCircle] ≫
        eqToHom (closedOriented_obj_circleTurn_eq z).symm) : G θ := by
  obtain ⟨k, l, n, j, i, hj, e⟩ := exists_eq_productCell θ
    ((underlies_orientedEnds_map _ θ).heq_oriented.symm.trans ((heq_of_eq hθ).trans
      (((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans heq_mul_orientedCircle)))
  let A := Bicategory.whiskerRightIso (B := FramedPoints)
    (FramedBordism.rotationIso rfl rfl (circleTurn x) k) (circleTurn y)
  let B := Bicategory.whiskerLeftIso (B := FramedPoints) (circleTurn x)
    (FramedBordism.rotationIso rfl rfl (circleTurn y) l)
  rw [show θ = A.inv ≫ B.inv ≫ productCell j i.hom from
    (Iso.eq_inv_comp A).2 ((Iso.eq_inv_comp B).2 e)]
  exact hvcomp _ _ (rotation_whiskered G hhcomp hrot x y (-k)).1
    (hvcomp _ _ (rotation_whiskered G hhcomp hrot x y (-l)).2 (hcell x y z n j i hj))

/-- The cells over the coproduct of the circle have the property once the cells of pairs of pants
have it. -/
theorem of_coproductCell
    (hcell : ∀ (x y z n : ℤ) (i : stateArrow y ≫ lineArrow n ≅ stateArrow x)
      (j : coevFoldArrow (-1) ≫ lineArrow n ⟶ stateArrow z), IsIso j →
        G (coproductCell i.inv j))
    (x y z : ℤ) (θ : circleTurn x ⟶ (circleTurn y).comp (circleTurn z))
    (hθ : closedOriented.map θ =
      eqToHom (closedOriented_obj_circleTurn_eq x) ≫ Δ[orientedCircle] ≫
        eqToHom (by rw [closedOriented_obj_comp, closedOriented_obj_circleTurn_eq,
          closedOriented_obj_circleTurn_eq])) : G θ := by
  obtain ⟨k, l, n, i, j, hj, e⟩ := exists_eq_coproductCell θ
    ((underlies_orientedEnds_map _ θ).heq_oriented.symm.trans ((heq_of_eq hθ).trans
      (((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans heq_comul_orientedCircle)))
  let A := Bicategory.whiskerRightIso (B := FramedPoints)
    (FramedBordism.rotationIso rfl rfl (circleTurn y) k) (circleTurn z)
  let B := Bicategory.whiskerLeftIso (B := FramedPoints) (circleTurn y)
    (FramedBordism.rotationIso rfl rfl (circleTurn z) l)
  rw [show θ = (coproductCell i.inv j ≫ B.inv) ≫ A.inv from
    (Iso.eq_comp_inv A).2 ((Iso.eq_comp_inv B).2 ((Category.assoc _ _ _).trans e))]
  exact hvcomp _ _ (hvcomp _ _ (hcell x y z n i j hj)
    (rotation_whiskered G hhcomp hrot y z (-l)).2) (rotation_whiskered G hhcomp hrot y z (-k)).1

end

end CobordismLow.FramedModel
