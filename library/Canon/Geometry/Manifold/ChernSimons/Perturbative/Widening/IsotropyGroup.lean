import Canon.Geometry.Manifold.ChernSimons.Perturbative
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Order.Interval.Set.Infinite

open Matrix

namespace ChernSimons.PerturbativeWidening.Isotropy

open ChernSimons DihedralGroup

/-- The holonomy representation `ℤ →* D₃` sending the generator to the rotation `r 1`. -/
def rho : Multiplicative ℤ →* DihedralGroup 3 := zpowersHom (DihedralGroup 3) (r 1)

/-- The declaration evaluated at the instance `G = D₃`: the isotropy group of `rho` is the
rotation subgroup `{r 0, r 1, r 2}`, the centraliser of `r 1` in `D₃`. -/
theorem mem_isotropyGroup_rho_iff (g : DihedralGroup 3) :
    g ∈ isotropyGroup rho ↔ ∃ i : ZMod 3, g = r i := by
  have key : ∀ g : DihedralGroup 3, r 1 * g = g * r 1 ↔ ∃ i : ZMod 3, g = r i := by decide
  rw [isotropyGroup, Subgroup.mem_centralizer_iff, ← key]
  constructor
  · intro h
    exact h (r 1) ⟨Multiplicative.ofAdd 1, by simp [rho]⟩
  · rintro h _ ⟨n, rfl⟩
    have hc : Commute (r 1) g := h
    exact (hc.zpow_left n.toAdd).eq

/-- The isotropy group of `rho` is not the whole of `D₃`: the reflection `sr 0` is not in it. -/
theorem sr_zero_not_mem_isotropyGroup_rho : sr 0 ∉ isotropyGroup rho := by
  rw [mem_isotropyGroup_rho_iff]
  rintro ⟨i, hi⟩
  cases hi

/-- The isotropy group of `rho` is not trivial: the rotation `r 1` is in it. -/
theorem r_one_mem_isotropyGroup_rho : r 1 ∈ isotropyGroup rho :=
  (mem_isotropyGroup_rho_iff _).2 ⟨1, rfl⟩

/-- The rotation matrix `[[x, −y], [y, x]]` with `x² + y² = 1` lies in `SU(2)`. -/
theorem rot_mem_specialUnitaryGroup (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) :
    !![(x : ℂ), -(y : ℂ); (y : ℂ), (x : ℂ)] ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have hc : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = 1 := by exact_mod_cast h
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, det_fin_two_of]
  refine ⟨?_, by linear_combination hc⟩
  rw [star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination hc | ring

/-- `SU(2)` is infinite: `x ↦ [[x, −√(1 − x²)], [√(1 − x²), x]]` embeds `[−1, 1]` in it. -/
theorem infinite_specialUnitaryGroup : Infinite (specialUnitaryGroup (Fin 2) ℂ) := by
  have hsq (x : Set.Icc (-1 : ℝ) 1) : (x : ℝ) ^ 2 + √(1 - (x : ℝ) ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by nlinarith [x.2.1, x.2.2])]
    ring
  let f : Set.Icc (-1 : ℝ) 1 → specialUnitaryGroup (Fin 2) ℂ := fun x ↦
    ⟨_, rot_mem_specialUnitaryGroup _ _ (hsq x)⟩
  have hf : Function.Injective f := by
    intro x y h
    have h00 := congrArg (fun g : specialUnitaryGroup (Fin 2) ℂ ↦
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
    simp only [f, of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one,
      Complex.ofReal_inj] at h00
    exact Subtype.ext h00
  have : Infinite (Set.Icc (-1 : ℝ) 1) := Set.Icc.infinite (by norm_num)
  exact Infinite.of_injective f hf

/-- The source's assumption `G = SU(2)` fails at the instance: there is no bijection between
`D₃` and `SU(2)` (so in particular no group isomorphism), since `D₃` is finite and `SU(2)` is
not. -/
theorem isEmpty_equiv_specialUnitaryGroup :
    IsEmpty (DihedralGroup 3 ≃ specialUnitaryGroup (Fin 2) ℂ) := by
  refine ⟨fun e ↦ ?_⟩
  have := infinite_specialUnitaryGroup
  have : Infinite (DihedralGroup 3) := Infinite.of_injective e.symm e.symm.injective
  exact not_finite (DihedralGroup 3)

end ChernSimons.PerturbativeWidening.Isotropy
