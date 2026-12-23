import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.GenusOne
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.HeckeMap
import Mathlib.GroupTheory.Schreier

/-!
# Finiteness of cusp forms and periods

The cusp forms of weight two and level `N` form a space of finite dimension, and their periods form
a finitely generated group.

## Main results

* `ComplementaryLemmas.WeightTwoPeriods.finite_jacobianPeriodLattice`
* `ComplementaryLemmas.WeightTwoPeriods.finiteDimensional_cuspForm`
-/

open UpperHalfPlane hiding I
open CongruenceSubgroup
open scoped MatrixGroups ModularForm

noncomputable section

namespace ComplementaryLemmas.WeightTwoPeriods

variable (N : ℕ) [NeZero N]

/-- The group `SL(2, ℤ)` is finitely generated. -/
theorem fg_specialLinearGroup : Group.FG SL(2, ℤ) :=
  Group.fg_iff.2 ⟨_, SpecialLinearGroup.SL2Z_generators, Set.toFinite _⟩

/-- The lattice of periods is finitely generated. -/
instance finite_jacobianPeriodLattice :
    Module.Finite ℤ (ModularCurve.jacobianPeriodLattice N) := by
  have := fg_specialLinearGroup
  let p : Gamma0 N →* Multiplicative (ModularCurve.jacobianPeriodLattice N) :=
    .mk' (fun γ ↦ .ofAdd ⟨periodFunctional γ, mem_jacobianPeriodLattice_iff.2 ⟨γ, rfl⟩⟩)
      fun γ δ ↦ congrArg Multiplicative.ofAdd (Subtype.ext (periodFunctional_mul γ δ))
  have hp : Function.Surjective p := fun φ ↦ by
    obtain ⟨γ, hγ⟩ := mem_jacobianPeriodLattice_iff.1 φ.toAdd.2
    exact ⟨γ, congrArg Multiplicative.ofAdd (Subtype.ext hγ)⟩
  exact Module.Finite.iff_addGroup_fg.2 (AddGroup.fg_iff_mul_fg.2 (Group.fg_of_surjective hp))

/-- Cusp forms of weight two and level `N` form a space of finite dimension. -/
instance finiteDimensional_cuspForm : FiniteDimensional ℂ (CuspForm (Gamma0 N) 2) := by
  have h1 := one_mem_strictPeriods_gamma0 N
  have hT : ModularGroup.T ∈ Gamma0 (2 * N) := Gamma0_mem.2 (by simp [ModularGroup.T])
  have hS : ModularGroup.S ∉ Gamma0 (2 * N) := fun h ↦ by
    have h2 : ((2 * N : ℕ) : ℤ) ∣ 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa [ModularGroup.S] using Gamma0_mem.1 h)
    have h3 := Int.le_of_dvd one_pos h2
    have h4 := NeZero.pos N
    omega
  have hle : (Gamma0 (2 * N) : Subgroup (GL (Fin 2) ℝ)) ≤ Gamma0 N :=
    Subgroup.map_mono fun γ h ↦ Gamma0_mem.2 <| (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 <|
      dvd_trans (by simp) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 h))
  let m := Nat.card (𝒮ℒ ⧸ (Gamma0 (2 * N) : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)
  let L : CuspForm (Gamma0 N) 2 →ₗ[ℂ] Fin m → ℂ :=
    { toFun f i := (qExpansion 1 f).coeff i
      map_add' f g := funext fun i ↦ by
        rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos h1, map_add, Pi.add_apply]
      map_smul' c f := funext fun i ↦ by
        rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos h1]
        simp }
  refine FiniteDimensional.of_injective L ((injective_iff_map_eq_zero _).2 fun f hf ↦ ?_)
  let g : CuspForm (Gamma0 (2 * N)) 2 :=
    { toFun := f
      slash_action_eq' γ hγ := f.slash_action_eq' γ (hle hγ)
      holo' := f.holo'
      zero_at_cusps' hc := f.zero_at_cusps' (hc.mono hle) }
  have hg : g = 0 := eq_zero_of_coeff_eq_zero _ hT hS (m := m) (by omega) g fun n hn ↦
    congrFun hf ⟨n, hn⟩
  exact DFunLike.ext _ _ fun z ↦ DFunLike.congr_fun hg z

end ComplementaryLemmas.WeightTwoPeriods
