import Canon.AlgebraicGeometry.Group.Reductive.CompletelyReducible
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A unipotent representation of the integers

The representation `n ↦ [[1, n], [0, 1]]` of `ℤ` in `GL₂(ℂ)`.  The group of upper triangular matrices
is minimal among the parabolic subgroups that contain its image.
-/

open Matrix Matrix.GeneralLinearGroup

noncomputable section

namespace ComplementaryLemmas.Unipotent

/-- The matrix `[[1, 1], [0, 1]]`. -/
def shear : (⊤ : Subgroup (GL (Fin 2) ℂ)) :=
  ⟨mkOfDetNeZero !![1, 1; 0, 1] (by simp [det_fin_two_of]), Subgroup.mem_top _⟩

theorem coe_shear : ((shear : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 1; 0, 1] := rfl

/-- The representation `n ↦ [[1, n], [0, 1]]` of `ℤ`. -/
def representation : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 2) ℂ)) := zpowersHom _ shear

theorem representation_ofAdd_one : representation (Multiplicative.ofAdd 1) = shear := zpow_one _

theorem representation_ne_one : representation ≠ 1 := fun h => by
  have h1 := representation_ofAdd_one
  rw [h] at h1
  have h2 := congrArg (fun x : (⊤ : Subgroup (GL (Fin 2) ℂ)) =>
    ((x : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h1
  simp [coe_shear] at h2

/-- The cocharacter `t ↦ diag(t, t⁻¹)`. -/
def cocharacter : Cocharacter (⊤ : Subgroup (GL (Fin 2) ℂ)) :=
  ⟨1, ![1, -1], fun _ => Subgroup.mem_top _⟩

theorem blockTriangular_iff (M : Matrix (Fin 2) (Fin 2) ℂ) (b : Fin 2 → ℤ) :
    M.BlockTriangular b ↔ (b 1 < b 0 → M 0 1 = 0) ∧ (b 0 < b 1 → M 1 0 = 0) := by
  refine ⟨fun h => ⟨fun hb => h hb, fun hb => h hb⟩, fun ⟨h01, h10⟩ i j hij => ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd hij (lt_irrefl _)
  · exact h01 hij
  · exact h10 hij
  · exact absurd hij (lt_irrefl _)

/-- The parabolic subgroup of `t ↦ diag(t, t⁻¹)` is the group of upper triangular matrices. -/
theorem mem_parabolic_cocharacter (x : (⊤ : Subgroup (GL (Fin 2) ℂ))) :
    x ∈ cocharacter.parabolic ↔ ((x : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
  rw [Cocharacter.mem_parabolic, blockTriangular_iff]
  simp [cocharacter]

/-- The entries of `g⁻¹ y g` off the diagonal. -/
theorem conj_apply (g : GL (Fin 2) ℂ) (y : Matrix (Fin 2) (Fin 2) ℂ) :
    (((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * y * g) 1 0 = g.1.det⁻¹ *
        (g 0 0 * (y 1 0 * g 0 0 + y 1 1 * g 1 0) - g 1 0 * (y 0 0 * g 0 0 + y 0 1 * g 1 0)) ∧
      (((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * y * g) 0 1 = g.1.det⁻¹ *
        (g 1 1 * (y 0 0 * g 0 1 + y 0 1 * g 1 1) - g 0 1 * (y 1 0 * g 0 1 + y 1 1 * g 1 1)) := by
  rw [coe_units_inv, inv_def, adjugate_fin_two, Ring.inverse_eq_inv']
  constructor <;>
  · simp only [mul_apply, Fin.sum_univ_two, Matrix.smul_apply, of_apply, cons_val_zero, cons_val_one,
      smul_eq_mul]
    ring

/-- A parabolic subgroup that contains `[[1, 1], [0, 1]]` contains all upper triangular matrices. -/
theorem parabolic_cocharacter_le (c : Cocharacter (⊤ : Subgroup (GL (Fin 2) ℂ)))
    (hc : shear ∈ c.parabolic) : cocharacter.parabolic ≤ c.parabolic := by
  intro x hx
  rw [mem_parabolic_cocharacter] at hx
  have hD := inv_ne_zero c.conj.det_ne_zero
  rw [Cocharacter.mem_parabolic, blockTriangular_iff, Units.val_mul, Units.val_mul,
    (conj_apply _ _).1, (conj_apply _ _).2] at hc ⊢
  simp only [coe_shear, of_apply, cons_val_zero, cons_val_one, mul_eq_zero, hD, false_or] at hc ⊢
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : c.conj 1 1 = 0 := mul_self_eq_zero.1 (by linear_combination hc.1 h)
    rw [h1, hx]
    ring
  · have h1 : c.conj 1 0 = 0 := mul_self_eq_zero.1 (by linear_combination -hc.2 h)
    rw [h1, hx]
    ring

/-- The group of upper triangular matrices is minimal among the parabolic subgroups that contain
the image. -/
theorem minimal_parabolic_cocharacter :
    Minimal (fun Q => Q ∈ Set.range Cocharacter.parabolic ∧
      ∀ g, MonoidHom.id _ (representation g) ∈ Q) cocharacter.parabolic := by
  refine ⟨⟨⟨_, rfl⟩, fun g => zpow_mem ((mem_parabolic_cocharacter _).2 rfl) _⟩, ?_⟩
  rintro _ ⟨⟨c, rfl⟩, hc⟩ -
  exact parabolic_cocharacter_le c (representation_ofAdd_one ▸ hc (Multiplicative.ofAdd 1))

end ComplementaryLemmas.Unipotent

end
