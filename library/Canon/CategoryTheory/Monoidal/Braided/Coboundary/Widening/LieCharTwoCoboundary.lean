import Canon.CategoryTheory.Monoidal.Braided.Coboundary

noncomputable section

open scoped TensorProduct

namespace LieCharTwoCoboundary

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The coboundary Lie quasi-bialgebra `(ZMod 2, (1 ⊗ 1) ⊗ 1)` over `ZMod 2`, the Lie algebra being
`ZMod 2` with its (zero) commutator bracket.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.7, unnumbered (pdf p. 286).
Catalogue: qt-def-coboundary-lie-quasi-bialgebra. -/
def charTwoCube : CoboundaryLieQuasiBialgebra (ZMod 2) (ZMod 2) where
  φ := ((1 : ZMod 2) ⊗ₜ[ZMod 2] (1 : ZMod 2)) ⊗ₜ[ZMod 2] (1 : ZMod 2)
  swap₁₂ := by
    simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      LinearMap.id_coe, id]
    exact (ZModModule.neg_eq_self _).symm
  swap₂₃ := by
    simp only [TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul, LinearMap.id_coe, id, TensorProduct.assoc_symm_tmul]
    exact (ZModModule.neg_eq_self _).symm
  φ_mem := by
    rw [LieModule.mem_maxTrivSubmodule]; intro x
    simp only [TensorProduct.LieModule.lie_tmul_right, Ring.lie_def, mul_one, one_mul, sub_self,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]

/-- The declaration holds of the instance, not degenerately: its `φ` is not zero (its image under
`(a ⊗ b) ⊗ c ↦ a b c` is `1`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.7, unnumbered (pdf p. 286).
Catalogue: qt-def-coboundary-lie-quasi-bialgebra. -/
theorem charTwoCube_φ_ne_zero : charTwoCube.φ ≠ 0 := fun h => by
  have h1 := congrArg (fun x => TensorProduct.lid (ZMod 2) (ZMod 2)
    (TensorProduct.rid (ZMod 2) (ZMod 2 ⊗[ZMod 2] ZMod 2) x)) h
  simp only [charTwoCube, TensorProduct.rid_tmul, TensorProduct.lid_tmul, one_smul,
    map_zero] at h1
  exact one_ne_zero h1

/-- The source's standing assumption fails at the instance: `ZMod 2` is not of characteristic
zero.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.7, unnumbered (pdf p. 286).
Catalogue: qt-def-coboundary-lie-quasi-bialgebra. -/
theorem not_charZero : ¬ CharZero (ZMod 2) := fun _ =>
  absurd (Nat.cast_injective (R := ZMod 2) (by decide : ((2 : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2)))
    (by decide)

/-- A condition under which the rendering would agree with `∧³g` (the agreement is not proved here) fails too: `6` is not invertible in
`ZMod 2`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.7, unnumbered (pdf p. 286).
Catalogue: qt-def-coboundary-lie-quasi-bialgebra. -/
theorem not_isUnit_six : ¬ IsUnit (6 : ZMod 2) := by decide

end LieCharTwoCoboundary
