import Canon.Algebra.Lie.Bialgebra.Deformation
import Canon.Lemmas.Algebra.Lie.Bialgebra.Affine
import Mathlib.Tactic.Module


noncomputable section

namespace AffineDerivationExample

open TensorProduct

open AffineLie

theorem derivation_standard_apply (a : AffineLie) :
    standard.derivation a = (2 * a.snd) • y := by
  rw [LieBialgebra.derivation, LinearMap.comp_apply, standard_cobracket_apply, map_smul,
    toModuleHom_wedge, smul_smul, mul_comm]

theorem derivation_standard_x : standard.derivation x = 0 := by
  rw [derivation_standard_apply, snd_x, mul_zero, zero_smul]

theorem derivation_standard_y : standard.derivation y = (2 : ℚ) • y := by
  rw [derivation_standard_apply, snd_y, mul_one]

theorem derivation_standard_y_ne_zero : standard.derivation y ≠ 0 := by
  rw [derivation_standard_y]
  exact smul_ne_zero two_ne_zero y_ne_zero

theorem derivation_standard_ne_zero : standard.derivation ≠ 0 := fun h =>
  derivation_standard_y_ne_zero (by rw [h, LinearMap.zero_apply])

theorem derivation_standard_x_ne_y : standard.derivation x ≠ standard.derivation y := by
  rw [derivation_standard_x]
  exact derivation_standard_y_ne_zero.symm

theorem derivation_standard_eq : standard.derivation = (2 : ℚ) • LieModule.toEnd ℚ _ _ x := by
  refine LinearMap.ext fun a => ?_
  rw [derivation_standard_apply]
  exact ext (by simp) (by simp)

theorem derivation_standard_lie (a b : AffineLie) :
    standard.derivation ⁅a, b⁆ = ⁅standard.derivation a, b⁆ + ⁅a, standard.derivation b⁆ := by
  simp only [derivation_standard_apply]
  exact ext (by simp) (by simp; ring)

theorem derivation_jordanian_apply (a : AffineLie) :
    jordanian.derivation a = (2 * a.fst) • y := by
  rw [LieBialgebra.derivation, LinearMap.comp_apply, jordanian_cobracket_apply, map_smul,
    toModuleHom_wedge, smul_smul, mul_comm]

theorem derivation_jordanian_x : jordanian.derivation x = (2 : ℚ) • y := by
  rw [derivation_jordanian_apply, fst_x, mul_one]

theorem derivation_jordanian_y : jordanian.derivation y = 0 := by
  rw [derivation_jordanian_apply, fst_y, mul_zero, zero_smul]

theorem derivation_jordanian_ne_zero : jordanian.derivation ≠ 0 := fun h => by
  have hx := derivation_jordanian_x
  rw [h, LinearMap.zero_apply] at hx
  exact smul_ne_zero two_ne_zero y_ne_zero hx.symm

theorem derivation_jordanian_eq :
    jordanian.derivation = (-2 : ℚ) • LieModule.toEnd ℚ _ _ y := by
  refine LinearMap.ext fun a => ?_
  rw [derivation_jordanian_apply]
  exact ext (by simp) (by simp)

theorem derivation_jordanian_lie (a b : AffineLie) :
    jordanian.derivation ⁅a, b⁆ = ⁅jordanian.derivation a, b⁆ + ⁅a, jordanian.derivation b⁆ := by
  simp only [derivation_jordanian_apply]
  exact ext (by simp) (by simp; ring)

theorem derivation_standard_ne_jordanian : standard.derivation ≠ jordanian.derivation :=
  fun h => by
    have hx := LinearMap.congr_fun h x
    rw [derivation_standard_x, derivation_jordanian_x] at hx
    exact smul_ne_zero two_ne_zero y_ne_zero hx.symm

end AffineDerivationExample
