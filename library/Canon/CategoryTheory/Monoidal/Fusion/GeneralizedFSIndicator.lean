import Canon.CategoryTheory.Monoidal.Graphical.Pivotal
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Trace

noncomputable section

universe v u

namespace CategoryTheory

open MonoidalCategory PivotalCategory

namespace GFSIndicator

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

def powN (V : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => V ⊗ powN V n

def powNShift (V : C) : (n : ℕ) → (V ⊗ powN V n ≅ powN V n ⊗ V)
  | 0 => ρ_ V ≪≫ (λ_ V).symm
  | n + 1 => whiskerLeftIso V (powNShift V n) ≪≫ (α_ V (powN V n) V).symm

def powNComm (V : C) : (a b : ℕ) → (powN V a ⊗ powN V b ≅ powN V b ⊗ powN V a)
  | 0, b => λ_ (powN V b) ≪≫ (ρ_ (powN V b)).symm
  | a + 1, b => α_ V (powN V a) (powN V b) ≪≫ whiskerLeftIso V (powNComm V a b) ≪≫
      (α_ V (powN V b) (powN V a)).symm ≪≫ whiskerRightIso (powNShift V b) (powN V a) ≪≫
      α_ (powN V b) V (powN V a)

variable [LeftRigidCategory C]

def unitDual : 𝟙_ C ≅ @HasLeftDual.leftDual C _ _ (𝟙_ C) (LeftRigidCategory.leftDual (𝟙_ C)) :=
  leftDualIso exactPairingUnit (LeftRigidCategory.leftDual (𝟙_ C)).exact

def dualIso {A B : C} (i : A ≅ B) : (ᘁB : C) ≅ (ᘁA : C) where
  hom := leftAdjointMate i.hom
  inv := leftAdjointMate i.inv
  hom_inv_id := by rw [← comp_leftAdjointMate, i.inv_hom_id, leftAdjointMate_id]
  inv_hom_id := by rw [← comp_leftAdjointMate, i.hom_inv_id, leftAdjointMate_id]

def tN (V : C) : (n : ℕ) → (powN (ᘁV) n ≅ ᘁ(powN V n))
  | 0 => unitDual
  | n + 1 => powNShift (ᘁV) n ≪≫ whiskerRightIso (tN V n) (ᘁV) ≪≫
      (leftDualTensorIso V (powN V n)).symm

def powZ (V : C) : ℤ → C
  | Int.ofNat n => powN V n
  | Int.negSucc n => powN (ᘁV) (n + 1)

def jSame (V : C) : (m l : ℤ) → 0 ≤ m * l → (powZ V m ⊗ powZ V l ≅ powZ V l ⊗ powZ V m)
  | Int.ofNat a, Int.ofNat b, _ => powNComm V a b
  | Int.negSucc a, Int.negSucc b, _ => powNComm (ᘁV) (a + 1) (b + 1)
  | Int.ofNat 0, Int.negSucc b, _ => powNComm (ᘁV) 0 (b + 1)
  | Int.negSucc a, Int.ofNat 0, _ => powNComm (ᘁV) (a + 1) 0
  | Int.ofNat (a + 1), Int.negSucc b, h => absurd h (not_le.mpr
      (mul_neg_of_pos_of_neg (Int.ofNat_succ_pos a) (Int.negSucc_lt_zero b)))
  | Int.negSucc a, Int.ofNat (b + 1), h => absurd h (not_le.mpr
      (mul_neg_of_neg_of_pos (Int.negSucc_lt_zero a) (Int.ofNat_succ_pos b)))

def jOpp (V : C) : (m l : ℤ) → ¬ 0 ≤ m * l → (powZ V (-l) ⊗ powZ V m ≅ powZ V m ⊗ powZ V (-l))
  | Int.ofNat (a + 1), Int.negSucc b, _ => powNComm V (b + 1) (a + 1)
  | Int.negSucc a, Int.ofNat (b + 1), _ => powNComm (ᘁV) (b + 1) (a + 1)
  | Int.ofNat a, Int.ofNat b, h => absurd (Int.mul_nonneg (Int.natCast_nonneg a)
      (Int.natCast_nonneg b)) h
  | Int.negSucc a, Int.negSucc b, h => absurd (mul_pos_of_neg_of_neg (Int.negSucc_lt_zero a)
      (Int.negSucc_lt_zero b)).le h
  | Int.ofNat 0, Int.negSucc _, h => absurd (le_of_eq (Int.zero_mul _).symm) h
  | Int.negSucc _, Int.ofNat 0, h => absurd (le_of_eq (Int.mul_zero _).symm) h

variable [PivotalCategory C]

@[instance_reducible]
def pairing (V : C) : ExactPairing V (ᘁV) := exactPairingCongrLeft (pivot V)

def t (V : C) : (m : ℤ) → (powZ V (-m) ≅ ᘁ(powZ V m))
  | Int.ofNat 0 => tN V 0
  | Int.ofNat (n + 1) => tN V (n + 1)
  | Int.negSucc n => pivot (powN V (n + 1)) ≪≫ dualIso (tN V (n + 1))

def ev (V : C) (m : ℤ) : powZ V (-m) ⊗ powZ V m ⟶ 𝟙_ C :=
  (t V m).hom ▷ powZ V m ≫ (pairing (powZ V m)).evaluation'

def db (V : C) (m : ℤ) : 𝟙_ C ⟶ powZ V m ⊗ powZ V (-m) :=
  (pairing (powZ V m)).coevaluation' ≫ powZ V m ◁ (t V m).inv

def dbNeg (V : C) : (l : ℤ) → (𝟙_ C ⟶ powZ V (-l) ⊗ powZ V l)
  | Int.ofNat 0 => db V (-Int.ofNat 0)
  | Int.ofNat (n + 1) => db V (-Int.ofNat (n + 1))
  | Int.negSucc n => db V (-Int.negSucc n)

def J (V : C) (m l : ℤ) : powZ V (-l) ⊗ (powZ V m ⊗ powZ V l) ⟶ powZ V m :=
  if h : 0 ≤ m * l then
    powZ V (-l) ◁ (jSame V m l h).hom ≫ (α_ _ _ _).inv ≫ ev V l ▷ powZ V m ≫ (λ_ _).hom
  else
    (α_ _ _ _).inv ≫ (jOpp V m l h).hom ▷ powZ V l ≫ (α_ _ _ _).hom ≫ powZ V m ◁ ev V l ≫
      (ρ_ _).hom

def D (X : Center C) (V : C) (l : ℤ) : X.1 ⟶ powZ V (-l) ⊗ (X.1 ⊗ powZ V l) :=
  (ρ_ X.1).inv ≫ X.1 ◁ dbNeg V l ≫ (α_ _ _ _).inv ≫ (X.2.β (powZ V (-l))).hom ▷ powZ V l ≫
    (α_ _ _ _).hom

variable (k : Type*) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

def E (X : Center C) (V : C) (m l : ℤ) : (X.1 ⟶ powZ V m) →ₗ[k] (X.1 ⟶ powZ V m) where
  toFun f := D X V l ≫ (powZ V (-l) ◁ (f ▷ powZ V l)) ≫ J V m l
  map_add' f g := by
    simp only [MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c f := by
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, RingHom.id_apply]

end GFSIndicator

end CategoryTheory
