/-
Tensor products with the trivial net.
-/
import Canon.ConformalNet.Duality
import Canon.Lemmas.ConformalNet.Coercions
import Canon.Lemmas.VonNeumann.SpatialTensor.Unit

/-!
# Tensor products with the trivial net

A net is its own tensor product with the trivial net, by `x ↦ x ⊗ 1`.

## Main definitions

* `ConformalNet.TensorUnit.unitRight`, `ConformalNet.TensorUnit.unitLeft`: a net tensored with
  the trivial net on either side.
-/

open VonNeumannAlgebra VonNeumannAlgebra.ScalarBimodule

noncomputable section

namespace ConformalNet.TensorUnit

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

variable {A B : Net}

/-- The algebra of scalars is scalar. -/
theorem isScalar_scalarAlgebra : IsScalar scalarAlgebra.alg := isScalar

/-- The space of the scalars is nonzero. -/
theorem nontrivial_scalarAlgebra : Nontrivial scalarAlgebra.space := inferInstanceAs (Nontrivial ℂ)

attribute [local instance] nontrivial_scalarAlgebra

/-- In a product with scalars a scalar element is the same on either factor. -/
theorem leftFactor_smul_one {M N : VonNeumannAlgCat.{0}} (c : ℂ) :
    leftFactor N.alg (c • (1 : M.Elements)) = rightFactor M.alg (c • (1 : N.Elements)) :=
  calc leftFactor N.alg (c • (1 : M.Elements))
    _ = (leftFactorHom M.alg N.alg).toStarAlgHom (c • (1 : M.Elements)) := rfl
    _ = c • 1 := by rw [map_smul, map_one]
    _ = (rightFactorHom M.alg N.alg).toStarAlgHom (c • (1 : N.Elements)) := by rw [map_smul, map_one]
    _ = rightFactor M.alg (c • (1 : N.Elements)) := rfl

/-- An element on the trivial factor is a scalar on the other. -/
theorem eq_smul_one_of_leftFactor {M : VonNeumannAlgCat.{0}} {z : M.Elements}
    {y : scalarAlgebra.Elements}
    (h : leftFactor scalarAlgebra.alg z = rightFactor M.alg y) :
    ∃ c : ℂ, z = c • 1 ∧ y = c • 1 := by
  obtain ⟨c, hc⟩ := isScalar_scalarAlgebra y
  refine ⟨c, injective_leftFactorHom (M := M.alg) (N := scalarAlgebra.alg) ?_, hc⟩
  rw [hc, ← leftFactor_smul_one] at h
  exact h

/-- Unital maps respect the agreement of the two factors of a product with scalars. -/
theorem leftFactor_map_eq {M M' : VonNeumannAlgCat.{0}} {φ : M.Elements →ₗ[ℂ] M'.Elements}
    {ψ : scalarAlgebra.Elements →ₗ[ℂ] scalarAlgebra.Elements} (hφ : φ 1 = 1) (hψ : ψ 1 = 1)
    {z : M.Elements} {y : scalarAlgebra.Elements}
    (h : leftFactor scalarAlgebra.alg z = rightFactor M.alg y) :
    leftFactor scalarAlgebra.alg (φ z) = rightFactor M'.alg (ψ y) := by
  obtain ⟨c, rfl, rfl⟩ := eq_smul_one_of_leftFactor h
  rw [map_smul, hφ, map_smul, hψ]
  exact leftFactor_smul_one c

/-- A net is its tensor product with the trivial net. -/
def unitRight (A : Net) : Net.TensorProduct A Net.trivial A where
  iso I := leftFactorHom (A.alg I).alg scalarAlgebra.alg
  bijective I := ⟨injective_leftFactorHom, surjective_leftFactorHom isScalar_scalarAlgebra⟩
  map_left {I J} f z x h := by
    rw [show z = x from injective_leftFactorHom h]
    rfl
  map_right f z y h := leftFactor_map_eq (A.map_one f) (Net.trivial.map_one f) h

/-- An element on the trivial first factor is a scalar on the other. -/
theorem eq_smul_one_of_rightFactor {M : VonNeumannAlgCat.{0}} {z : M.Elements}
    {y : scalarAlgebra.Elements}
    (h : rightFactor scalarAlgebra.alg z = leftFactor M.alg y) :
    ∃ c : ℂ, z = c • 1 ∧ y = c • 1 := by
  obtain ⟨c, hc⟩ := isScalar_scalarAlgebra y
  refine ⟨c, injective_rightFactorHom (M := scalarAlgebra.alg) (N := M.alg) ?_, hc⟩
  rw [hc, leftFactor_smul_one] at h
  exact h

/-- A net is the tensor product of the trivial net with itself, by `y ↦ 1 ⊗ y`. -/
def unitLeft (A : Net) : Net.TensorProduct Net.trivial A A where
  iso I := rightFactorHom scalarAlgebra.alg (A.alg I).alg
  bijective I := ⟨injective_rightFactorHom, surjective_rightFactorHom isScalar_scalarAlgebra⟩
  map_left f z x h := by
    obtain ⟨c, rfl, rfl⟩ := eq_smul_one_of_rightFactor h
    rw [map_smul (A.map f), A.map_one f]
    exact (leftFactor_smul_one c).symm
  map_right {I J} f z y h := by
    rw [show z = y from injective_rightFactorHom h]
    rfl

/-- For the trivial net the two units agree. -/
theorem unitRight_trivial (I : Interval) (x : (Net.trivial.alg I).Elements) :
    (unitRight Net.trivial).iso I x = rightFactor _ x := by
  obtain ⟨c, rfl⟩ := isScalar_scalarAlgebra x
  exact leftFactor_smul_one c

end ConformalNet.TensorUnit
