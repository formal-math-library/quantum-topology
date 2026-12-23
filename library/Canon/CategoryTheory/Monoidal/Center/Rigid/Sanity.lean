import Canon.CategoryTheory.Monoidal.Center.Rigid

namespace CategoryTheory

open MonoidalCategory PivotalCategory BraidedCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- The mate equation: `dualBraidingMate X U`, whiskered by `Z` and closed with `ε`, is
`β U` closed with `ε`. -/
theorem dualBraidingMate_mate (X : Center C) (U : C) :
    X.1 ◁ Center.dualBraidingMate X U ≫ (α_ _ _ _).inv ≫ ε_ (ᘁX.1 : C) X.1 ▷ U ≫ (λ_ U).hom =
      (α_ _ _ _).inv ≫ (X.2.β U).hom ▷ _ ≫ (α_ _ _ _).hom ≫ U ◁ ε_ (ᘁX.1 : C) X.1 ≫
        (ρ_ U).hom :=
  (tensorLeftHomEquiv (U ⊗ (ᘁX.1 : C)) (ᘁX.1 : C) X.1 U).left_inv ((α_ _ _ _).inv ≫
    (X.2.β U).hom ▷ _ ≫ (α_ _ _ _).hom ≫ U ◁ ε_ (ᘁX.1 : C) X.1 ≫ (ρ_ U).hom)

/-- For `C` braided, the mate of the braiding `β_ Y U` is the inverse braiding of `ᘁY` and `U`. -/
theorem dualBraidingMate_ofBraided [BraidedCategory C] (Y U : C) :
    Center.dualBraidingMate (Center.ofBraidedObj Y) U = (β_ (ᘁY : C) U).inv := by
  apply (tensorLeftHomEquiv (U ⊗ (ᘁY : C)) (ᘁY : C) Y U).symm.injective
  refine ((tensorLeftHomEquiv (U ⊗ (ᘁY : C)) (ᘁY : C) Y U).left_inv ((α_ _ _ _).inv ≫
    (β_ Y U).hom ▷ _ ≫ (α_ _ _ _).hom ≫ U ◁ ε_ (ᘁY : C) Y ≫ (ρ_ U).hom)).trans ?_
  change _ = Y ◁ (β_ (ᘁY : C) U).inv ≫ (α_ _ _ _).inv ≫ ε_ (ᘁY : C) Y ▷ U ≫ (λ_ U).hom
  have h := BraidedCategory.braiding_naturality_left (ε_ (ᘁY : C) Y) U
  rw [braiding_tensor_left_hom, braiding_tensorUnit_left] at h
  symm
  calc _ = Y ◁ (β_ (ᘁY : C) U).inv ≫ (α_ _ _ _).inv ≫
        (ε_ (ᘁY : C) Y ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv) ≫ (ρ_ U).hom := by simp
    _ = _ := by rw [h]; simp

variable [PivotalCategory C]

/-- For `C` braided and pivotal, the dual half-braiding of `Y` with its braiding is the braiding
of `ᘁY` (compared as isomorphisms). -/
theorem dualHalfBraiding_ofBraided [BraidedCategory C] (Y U : C) :
    (Center.dualHalfBraiding (Center.ofBraidedObj Y)).β U = β_ (ᘁY : C) U :=
  Iso.ext ((Iso.inv_eq_inv _ _).1 (by
    rw [Center.dualHalfBraiding_β_inv]; exact dualBraidingMate_ofBraided Y U))

/-- For `C` braided and pivotal, the forward map of the dual half-braiding of `Y` with its
braiding, computed from its formula (not from the inverse), is the braiding `β_ (ᘁY) U`. -/
theorem dualHalfBraiding_ofBraided_hom [BraidedCategory C] (Y U : C) :
    ((Center.dualHalfBraiding (Center.ofBraidedObj Y)).β U).hom = (β_ (ᘁY : C) U).hom := by
  let _ : ExactPairing U (ᘁU : C) := exactPairingCongrLeft (pivot U)
  change (λ_ ((ᘁY : C) ⊗ U)).inv ≫ η_ U (ᘁU : C) ▷ ((ᘁY : C) ⊗ U) ≫
      (α_ U (ᘁU : C) ((ᘁY : C) ⊗ U)).hom ≫ U ◁ ((α_ (ᘁU : C) (ᘁY : C) U).inv ≫
      Center.dualBraidingMate (Center.ofBraidedObj Y) (ᘁU : C) ▷ U ≫
        (α_ (ᘁY : C) (ᘁU : C) U).hom ≫ (ᘁY : C) ◁ ε_ U (ᘁU : C) ≫ (ρ_ (ᘁY : C)).hom) = _
  rw [dualBraidingMate_ofBraided]
  have h := BraidedCategory.braiding_naturality_right (ᘁY : C) (ε_ U (ᘁU : C))
  rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at h
  calc _ = 𝟙 _ ⊗≫ η_ U (ᘁU : C) ▷ ((ᘁY : C) ⊗ U) ⊗≫ U ◁ (β_ (ᘁY : C) (ᘁU : C)).inv ▷ U ⊗≫
        U ◁ ((ᘁY : C) ◁ ε_ U (ᘁU : C) ≫ (ρ_ _).hom ≫ (λ_ _).inv) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ η_ U (ᘁU : C) ▷ ((ᘁY : C) ⊗ U) ⊗≫
        U ◁ ((β_ (ᘁY : C) (ᘁU : C)).inv ▷ U ≫ (β_ (ᘁY : C) (ᘁU : C)).hom ▷ U) ⊗≫
        U ◁ (ᘁU : C) ◁ (β_ (ᘁY : C) U).hom ⊗≫ U ◁ ε_ U (ᘁU : C) ▷ (ᘁY : C) ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ U (ᘁU : C) ▷ ((ᘁY : C) ⊗ U) ≫ (U ⊗ (ᘁU : C)) ◁ (β_ (ᘁY : C) U).hom) ⊗≫
        U ◁ ε_ U (ᘁU : C) ▷ (ᘁY : C) ⊗≫ 𝟙 _ := by
      rw [inv_hom_whiskerRight]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ (ᘁY : C) U).hom ⊗≫
        (η_ U (ᘁU : C) ▷ U ⊗≫ U ◁ ε_ U (ᘁU : C)) ▷ (ᘁY : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- Test (a): the left dual of `X` in `Center C` has underlying object `ᘁX.1`. -/
theorem leftDual_fst (X : Center C) : (ᘁX : Center C).1 = ᘁX.1 := rfl

/-- Test (a): the evaluation of the left dual of `X` in `Center C` is that of `C`. -/
theorem evaluation_f (X : Center C) : (ε_ (ᘁX : Center C) X).f = ε_ (ᘁX.1 : C) X.1 := rfl

/-- The coevaluation of the left dual of `X` in `Center C` is that of `C`. -/
theorem coevaluation_f (X : Center C) : (η_ (ᘁX : Center C) X).f = η_ (ᘁX.1 : C) X.1 := rfl

end CategoryTheory
