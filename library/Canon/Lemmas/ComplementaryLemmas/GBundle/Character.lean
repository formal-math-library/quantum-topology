import Canon.AlgebraicGeometry.Group.FiniteRepresentation
import Canon.Lemmas.Links2.GroupFunctor.Weight

/-!
# The characters of the multiplicative group

The finite-dimensional representations of `𝔾_m` of rank one: for every integer `n` the line on which
`t` acts by `t ^ n`. The tensor product adds the exponents.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct Published2.GroupFunctor

noncomputable section

namespace ComplementaryLemmas

variable (F : Type u) [CommRing F]

/-- The line on which the multiplicative group acts by `t ↦ t ^ n`. -/
def characterLine (n : ℤ) : FinRep (unitsFunctor F) where
  obj := ⟨F, weight F n⟩
  property := ⟨inferInstanceAs (Module.Finite F F), inferInstanceAs (Module.Projective F F)⟩

variable {F}

theorem weightHom_add_lid (m n : ℤ) (R : CommAlgCat.{u} F) (t : Rˣ) (x y : R ⊗[F] F) :
    weightHom F (m + n) R t ((TensorProduct.lid F F).toLinearMap.baseChange R (baseMul x y)) =
      (TensorProduct.lid F F).toLinearMap.baseChange R
        (baseMul (weightHom F m R t x) (weightHom F n R t y)) := by
  simp only [weightHom_apply, map_smul, LinearMap.smul_apply, smul_smul, zpow_add, Units.val_mul,
    mul_comm]

/-- The tensor product of two characters. -/
def characterLineTensor (m n : ℤ) :
    characterLine F m ⊗ characterLine F n ≅ characterLine F (m + n) :=
  ObjectProperty.isoMk _ (Rep.isoOfLinearEquiv (TensorProduct.lid F F) fun R (t : Rˣ) =>
    hom_ext_baseMul fun x y => (weightHom_add_lid m n R t x y).trans
      (congrArg ((TensorProduct.lid F F).toLinearMap.baseChange R)
        (Rep.tensorObj_act (characterLine F m).obj (characterLine F n).obj R t x y)).symm)

/-- The character `t ^ 0` is the unit. -/
def characterLineZero : 𝟙_ (FinRep (unitsFunctor F)) ≅ characterLine F 0 :=
  ObjectProperty.isoMk _ (Rep.isoOfLinearEquiv (.refl F F) fun R (t : Rˣ) =>
    LinearMap.ext fun x => by
      have h : ((t ^ (0 : ℤ) : Rˣ) : R) = 1 := by rw [zpow_zero, Units.val_one]
      exact (congrArg (· • (LinearMap.id (R := F) (M := F)).baseChange R x) h).trans (one_smul R _))

end ComplementaryLemmas
