import Canon.AlgebraicTopology.Spectrum.Cyclotomic.Genuine
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.QuotientGroup

open CategoryTheory OrthogonalSpectrum

universe u

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Cyclotomic.Genuine

/-- A continuous homomorphism `T →* O(k)` lands in `SO(k)`: `det ∘ Q` is continuous on the
connected `T`, takes values in `{±1}`, and is `1` at `1`. -/
theorem det_circleRep_eq_one {k : ℕ} (Q : Circle →* Matrix.orthogonalGroup (Fin k) ℝ)
    (hQ : Continuous fun z => (Q z : Matrix (Fin k) (Fin k) ℝ)) (z : Circle) :
    (Q z : Matrix (Fin k) (Fin k) ℝ).det = 1 := by
  have hsq (w : Circle) : (Q w : Matrix (Fin k) (Fin k) ℝ).det *
      (Q w : Matrix (Fin k) (Fin k) ℝ).det = 1 := by
    have h := Matrix.det_of_mem_unitary (Q w).2
    rw [Unitary.mem_iff] at h
    simpa using h.1
  have hcont : Continuous fun w : Circle => (Q w : Matrix (Fin k) (Fin k) ℝ).det :=
    hQ.matrix_det
  have hpre : _root_.IsPreconnected
      (Set.range fun w : Circle => (Q w : Matrix (Fin k) (Fin k) ℝ).det) :=
    isPreconnected_range hcont
  have h1 : (Q 1 : Matrix (Fin k) (Fin k) ℝ).det = 1 := by simp
  rcases mul_self_eq_one_iff.1 (hsq z) with h | h
  · exact h
  · exfalso
    have hsub := hpre.Icc_subset ⟨z, h⟩ ⟨1, h1⟩
    obtain ⟨w, hw⟩ := hsub (show (0 : ℝ) ∈ Set.Icc (-1) 1 from ⟨by norm_num, by norm_num⟩)
    have := hsq w
    simp only at hw
    rw [hw, mul_zero] at this
    exact zero_ne_one this

/-- The subgroup `C_2 = {1, -1} ⊆ T`. -/
def circleTwo : Subgroup Circle := Subgroup.zpowers (Circle.exp Real.pi)

/-- `-1 = exp(iπ)` has order `2` in `T`. -/
theorem orderOf_exp_pi : orderOf (Circle.exp Real.pi) = 2 := by
  refine orderOf_eq_prime ?_ Circle.exp_pi_ne_one
  rw [sq, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]

/-- `C_2` is finite. -/
instance : Finite circleTwo :=
  (finite_zpowers.2 (orderOf_pos_iff.1 (by rw [orderOf_exp_pi]; norm_num))).to_subtype

/-- `|C_2| = 2`. -/
theorem card_circleTwo : Nat.card circleTwo = 2 := by
  rw [circleTwo, Nat.card_zpowers, orderOf_exp_pi]

/-- The generator `-1 ∈ C_2`. -/
def circleTwoGen : circleTwo := ⟨Circle.exp Real.pi, Subgroup.mem_zpowers _⟩

/-- The regular permutation matrix of `-1 ∈ C_2` on `ℝ¹ ⊗ ρ_{C_2}` has determinant `-1`. -/
theorem det_regularMatrix_circleTwoGen :
    ((regularMatrix circleTwo 1 circleTwoGen : Matrix.orthogonalGroup _ ℝ) :
      Matrix (Fin (1 * Nat.card circleTwo)) (Fin (1 * Nat.card circleTwo)) ℝ).det = -1 := by
  classical
  have : Fintype circleTwo := Fintype.ofFinite _
  change ((regularPerm circleTwo 1 circleTwoGen).permMatrix ℝ).det = -1
  rw [Matrix.det_permutation, regularPerm, Equiv.Perm.sign_symm_trans_trans]
  have hprod : (Equiv.refl (Fin 1)).prodCongr (Equiv.mulLeft circleTwoGen⁻¹) =
      Equiv.prodCongrRight fun _ => Equiv.mulLeft circleTwoGen⁻¹ := rfl
  have hgen : circleTwoGen⁻¹ ≠ 1 := fun h =>
    Circle.exp_pi_ne_one (congrArg Subtype.val (inv_eq_one.1 h))
  have hswap : (Equiv.mulLeft circleTwoGen⁻¹ : Equiv.Perm circleTwo).IsSwap := by
    rw [← Equiv.Perm.card_support_eq_two]
    have hsupp : (Equiv.mulLeft circleTwoGen⁻¹ : Equiv.Perm circleTwo).support =
        Finset.univ := Finset.eq_univ_of_forall fun x => Equiv.Perm.mem_support.2 fun h =>
      hgen (mul_eq_right.1 h)
    rw [hsupp, Finset.card_univ, Fintype.card_eq_nat_card, card_circleTwo]
  rw [hprod, Equiv.Perm.sign_prodCongrRight, Fin.prod_univ_one, hswap.sign_eq]
  simp

/-- No continuous `Q : T →* O(1·|C_2|)` restricts on `C_2` to the regular permutation matrices:
the residual `T`-action on the classical `Φ^{C_2}` cannot be written as `act(Q z) ∘ ρ_X z`. -/
theorem not_exists_circleRep_extending_regularMatrix :
    ¬ ∃ Q : Circle →* Matrix.orthogonalGroup (Fin (1 * Nat.card circleTwo)) ℝ,
      Continuous (fun z => (Q z : Matrix (Fin (1 * Nat.card circleTwo))
        (Fin (1 * Nat.card circleTwo)) ℝ)) ∧
      ∀ g : circleTwo, Q g = regularMatrix circleTwo 1 g := by
  rintro ⟨Q, hQ, hg⟩
  have h := det_circleRep_eq_one Q hQ (circleTwoGen : Circle)
  rw [hg circleTwoGen, det_regularMatrix_circleTwoGen] at h
  norm_num at h

end HT.Witnesses.AlgebraicTopology.Spectrum.Cyclotomic.Genuine
