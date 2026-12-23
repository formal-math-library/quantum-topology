/-
How weights move through the crossings of an object of `C_A`.
-/
import Canon.DefectTQFT.Orbifold.CrossingCategory
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Balanced
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Weights

/-!
# Weights and crossings

Elements of `A` acting on the object or on the line pass through a crossing as the sheets of the
foam say.

## Main results

* `DefectTQFT.SpecialOrbifoldDatum.weightLeft_eq`, `weightAt_eq`, `weightLeftInv_eq`,
  `weightAtInv_eq`: the weights as single actions.
* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.tau_isBalanced`,
  `CrossingObject.tauBar_isBalanced`: the crossings are balanced.
* `CrossingObject.actRightBy_tau`, `tau_actAtBy`, `actAtBy_tau`, `actLeftBy_tau`,
  `actOtherBy_tau` and their analogues for `tauBar`: the moves.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum

variable (D : SpecialOrbifoldDatum k θ)

/-- The surface weight is central. -/
theorem isCentralEnd_psi : IsCentralEnd D.psi.hom := ⟨D.psi_mul_left, D.psi_mul_right⟩

/-- So is its inverse. -/
theorem isCentralEnd_psi_inv : IsCentralEnd D.psi.inv := D.isCentralEnd_psi.inv

/-- The square of the left weight as one action. -/
theorem weightLeft_eq :
    D.weightLeft = actLeftBy D.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) :=
  actLeftBy_comp D.bimodule.mul_actLeft _ D.psi_mul_right

/-- Its inverse as one action. -/
theorem weightLeftInv_eq :
    D.weightLeftInv = actLeftBy D.bimodule.actLeft (D.psi.inv ≫ D.psi.inv) :=
  actLeftBy_comp D.bimodule.mul_actLeft _ D.isCentralEnd_psi_inv.mul_right

/-- The square of the weight of a sheet as one action. -/
theorem weightAt_eq (i : Fin 2) :
    D.weightAt i = actRightBy (D.actAt i) (D.psi.hom ≫ D.psi.hom) :=
  actRightBy_comp (D.actAt_mul i) _ D.psi_mul_left

/-- Its inverse as one action. -/
theorem weightAtInv_eq (i : Fin 2) :
    D.weightAtInv i = actRightBy (D.actAt i) (D.psi.inv ≫ D.psi.inv) :=
  actRightBy_comp (D.actAt_mul i) _ D.isCentralEnd_psi_inv.mul_left

/-- The two powers of `ψ` cancel. -/
theorem psi_sq_psi_inv_sq : (D.psi.hom ≫ D.psi.hom) ≫ D.psi.inv ≫ D.psi.inv = 𝟙 D.A := by simp

/-- The two powers of `ψ` cancel the other way round. -/
theorem psi_inv_sq_psi_sq : (D.psi.inv ≫ D.psi.inv) ≫ D.psi.hom ≫ D.psi.hom = 𝟙 D.A := by simp

/-- The weight from the left and its inverse cancel. -/
@[reassoc]
theorem weightLeft_weightLeftInv : D.weightLeft ≫ D.weightLeftInv = 𝟙 D.T := by
  rw [weightLeft_eq, weightLeftInv_eq, actLeftBy_comp D.bimodule.mul_actLeft _
    (D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv).mul_right, psi_sq_psi_inv_sq,
    actLeftBy_id D.bimodule.one_actLeft]

/-- The inverse weight from the left and the weight cancel. -/
@[reassoc]
theorem weightLeftInv_weightLeft : D.weightLeftInv ≫ D.weightLeft = 𝟙 D.T := by
  rw [weightLeft_eq, weightLeftInv_eq, actLeftBy_comp D.bimodule.mul_actLeft _
    (D.isCentralEnd_psi.comp D.isCentralEnd_psi).mul_right, psi_inv_sq_psi_sq,
    actLeftBy_id D.bimodule.one_actLeft]

/-- The weight of a sheet and its inverse cancel. -/
@[reassoc]
theorem weightAt_weightAtInv (i : Fin 2) : D.weightAt i ≫ D.weightAtInv i = 𝟙 D.T := by
  rw [weightAt_eq, weightAtInv_eq, actRightBy_comp (D.actAt_mul i) _
    (D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv).mul_left, psi_sq_psi_inv_sq,
    actRightBy_id (D.actAt_one i)]

/-- The inverse weight of a sheet and the weight cancel. -/
@[reassoc]
theorem weightAtInv_weightAt (i : Fin 2) : D.weightAtInv i ≫ D.weightAt i = 𝟙 D.T := by
  rw [weightAt_eq, weightAtInv_eq, actRightBy_comp (D.actAt_mul i) _
    (D.isCentralEnd_psi.comp D.isCentralEnd_psi).mul_left, psi_inv_sq_psi_sq,
    actRightBy_id (D.actAt_one i)]

namespace CrossingObject

variable {D} (X : D.CrossingObject) (i : Fin 2)

/-- A crossing equalises the inner actions below it. -/
theorem tau_isBalanced : IsBalancedPairing X.bimodule.actRight D.bimodule.actLeft (X.tau i) := by
  rw [← X.contraction_tau i]
  exact (contraction_isBalanced X.bimodule.actRight_mul D.bimodule.mul_actLeft).comp _

/-- A crossing back equalises the inner actions below it. -/
theorem tauBar_isBalanced : IsBalancedPairing (D.actAt i) X.bimodule.actLeft (X.tauBar i) := by
  rw [← X.contraction_tauBar i]
  exact (contraction_isBalanced (D.actAt_mul i) X.bimodule.mul_actLeft).comp _

/-- An element on the right of `X` below a crossing is one on the left of `T`. -/
theorem actRightBy_tau (f : D.A ⟶ D.A) :
    actRightBy X.bimodule.actRight f ▷ D.T ≫ X.tau i =
      X.X ◁ actLeftBy D.bimodule.actLeft f ≫ X.tau i := by
  rw [← X.contraction_tau i, ← Category.assoc, ← Category.assoc,
    (contraction_isBalanced X.bimodule.actRight_mul D.bimodule.mul_actLeft).actRightBy_eq]

/-- An element on the sheet below a crossing back is one on the left of `X`. -/
theorem actAtBy_tauBar (f : D.A ⟶ D.A) :
    actRightBy (D.actAt i) f ▷ X.X ≫ X.tauBar i =
      D.T ◁ actLeftBy X.bimodule.actLeft f ≫ X.tauBar i := by
  rw [← X.contraction_tauBar i, ← Category.assoc, ← Category.assoc,
    (contraction_isBalanced (D.actAt_mul i) X.bimodule.mul_actLeft).actRightBy_eq]

/-- An element on the sheet above a crossing is one on the left of `X`. -/
theorem tau_actAtBy {f : D.A ⟶ D.A} (hf : IsCentralEnd f) :
    X.tau i ≫ actRightBy (D.actAt i) f ▷ X.X =
      X.tau i ≫ D.T ◁ actLeftBy X.bimodule.actLeft f := by
  rw [← X.tau_contraction i, Category.assoc, Category.assoc,
    contraction_actRightBy (D.actAt_mul i) X.bimodule.mul_actLeft hf]

/-- An element on the right of `X` above a crossing back is one on the left of `T`. -/
theorem tauBar_actRightBy {f : D.A ⟶ D.A} (hf : IsCentralEnd f) :
    X.tauBar i ≫ actRightBy X.bimodule.actRight f ▷ D.T =
      X.tauBar i ≫ X.X ◁ actLeftBy D.bimodule.actLeft f := by
  rw [← X.tauBar_contraction i, Category.assoc, Category.assoc,
    contraction_actRightBy X.bimodule.actRight_mul D.bimodule.mul_actLeft hf]

/-- An element on the sheet below a crossing is one on the right of `X` above it. -/
theorem actAtBy_tau (f : D.A ⟶ D.A) :
    X.X ◁ actRightBy (D.actAt i) f ≫ X.tau i =
      X.tau i ≫ D.T ◁ actRightBy X.bimodule.actRight f := by
  have h := actRightBy_naturality (X.tau_right i).symm f
  rwa [actRightBy_actSecondRight, actRightBy_actSecondRight] at h

/-- An element on the right of `X` below a crossing back is one on the sheet above it. -/
theorem actRightBy_tauBar (f : D.A ⟶ D.A) :
    D.T ◁ actRightBy X.bimodule.actRight f ≫ X.tauBar i =
      X.tauBar i ≫ X.X ◁ actRightBy (D.actAt i) f := by
  have h := actRightBy_naturality (X.tauBar_right i).symm f
  rwa [actRightBy_actSecondRight, actRightBy_actSecondRight] at h

/-- An element on the left of `X` below a crossing is one on the left of `T` above it. -/
theorem actLeftBy_tau (f : D.A ⟶ D.A) :
    actLeftBy X.bimodule.actLeft f ▷ D.T ≫ X.tau i =
      X.tau i ≫ actLeftBy D.bimodule.actLeft f ▷ X.X := by
  have h := actLeftBy_naturality (X.tau_left i).symm f
  rwa [actLeftBy_actFirstLeft, actLeftBy_actFirstLeft] at h

/-- An element on the left of `T` below a crossing back is one on the left of `X` above it. -/
theorem actLeftBy_tauBar (f : D.A ⟶ D.A) :
    actLeftBy D.bimodule.actLeft f ▷ X.X ≫ X.tauBar i =
      X.tauBar i ≫ actLeftBy X.bimodule.actLeft f ▷ D.T := by
  have h := actLeftBy_naturality (X.tauBar_left i).symm f
  rwa [actLeftBy_actFirstLeft, actLeftBy_actFirstLeft] at h

/-- An element on the other sheet passes a crossing. -/
theorem actOtherBy_tau (f : D.A ⟶ D.A) :
    X.X ◁ actRightBy (D.actAt i.rev) f ≫ X.tau i =
      X.tau i ≫ actRightBy (D.actAt i.rev) f ▷ X.X := by
  have h := actRightBy_naturality (X.tau_right_other i).symm f
  rwa [actRightBy_actSecondRight, actRightBy_actFirstRight] at h

/-- An element on the other sheet passes a crossing back. -/
theorem actOtherBy_tauBar (f : D.A ⟶ D.A) :
    actRightBy (D.actAt i.rev) f ▷ X.X ≫ X.tauBar i =
      X.tauBar i ≫ X.X ◁ actRightBy (D.actAt i.rev) f := by
  have h := actRightBy_naturality (X.tauBar_right_other i).symm f
  rwa [actRightBy_actFirstRight, actRightBy_actSecondRight] at h

end CrossingObject

end SpecialOrbifoldDatum

end DefectTQFT

end
