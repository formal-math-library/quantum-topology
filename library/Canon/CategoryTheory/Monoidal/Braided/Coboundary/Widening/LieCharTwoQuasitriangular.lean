import Canon.CategoryTheory.Monoidal.Braided.Coboundary

noncomputable section

open scoped TensorProduct

namespace LieCharTwoQuasitriangular

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The quasitriangular Lie quasi-bialgebra `(k, 1 ⊗ 1)` over a commutative ring `k`, the Lie
algebra being `k` with the zero bracket.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.7, unnumbered (pdf p. 285).
Catalogue: qt-def-quasitriangular-lie-quasi-bialgebra. -/
def oneTensor (k : Type*) [CommRing k] : QuasitriangularLieQuasiBialgebra k k where
  t := (1 : k) ⊗ₜ[k] (1 : k)
  comm_t := by simp only [TensorProduct.comm_tmul]
  t_mem := by
    rw [LieModule.mem_maxTrivSubmodule]; intro x
    simp only [TensorProduct.LieModule.lie_tmul_right, Ring.lie_def, mul_one, one_mul, sub_self,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]

/-- The declaration holds of the instance over `ZMod 2`, not degenerately: its `t` is not zero
(its image under `a ⊗ b ↦ a b` is `1`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.7, unnumbered (pdf p. 285).
Catalogue: qt-def-quasitriangular-lie-quasi-bialgebra. -/
theorem oneTensor_zmod_two_t_ne_zero : (oneTensor (ZMod 2)).t ≠ 0 := fun h => by
  have h1 := congrArg (TensorProduct.lid (ZMod 2) (ZMod 2)) h
  simp only [oneTensor, TensorProduct.lid_tmul, one_smul, map_zero] at h1
  exact one_ne_zero h1

/-- The source's standing assumption fails at the instance: `ZMod 2` is not of characteristic
zero.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.7, unnumbered (pdf p. 285).
Catalogue: qt-def-quasitriangular-lie-quasi-bialgebra. -/
theorem not_charZero : ¬ CharZero (ZMod 2) := fun _ =>
  absurd (Nat.cast_injective (R := ZMod 2) (by decide : ((2 : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2)))
    (by decide)

/-- The condition under which the rendering agrees with `S²g` fails too: `2` is not invertible in
`ZMod 2`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.7, unnumbered (pdf p. 285).
Catalogue: qt-def-quasitriangular-lie-quasi-bialgebra. -/
theorem not_isUnit_two : ¬ IsUnit (2 : ZMod 2) := by decide

/-- The printed case back: over `ℚ`, a field of characteristic zero, the same construction is an
instance inside the source's regime.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.7, unnumbered (pdf p. 285).
Catalogue: qt-def-quasitriangular-lie-quasi-bialgebra. -/
theorem oneTensor_rat : CharZero ℚ ∧ (oneTensor ℚ).t = (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) :=
  ⟨inferInstance, rfl⟩

end LieCharTwoQuasitriangular
