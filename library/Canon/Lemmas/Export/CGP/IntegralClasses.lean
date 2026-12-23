import Canon.Export.CGP.SurgeryData
import Canon.Lemmas.SingularCohomology.ChangeCoefficients

/-!
# Integral classes with coefficients in `ℂ/2ℤ`

A class of `H¹(X; ℂ/2ℤ)` takes values of `ℤ/2ℤ` on all loops if and only if it comes from
`H¹(X; ℤ/2ℤ)`.

## Main definitions

* `Export.parityInclusion`: the inclusion of `ℤ/2ℤ` in `ℂ/2ℤ`.

## Main results

* `Export.isNotIntegral_iff`
-/

universe u

open AlgebraicTopology

noncomputable section

namespace Export

/-- The inclusion of `ℤ/2ℤ` in `ℂ/2ℤ`. -/
def parityInclusion : ZMod 2 →ₗ[ℤ] ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
  (ZMod.lift 2 ⟨(QuotientAddGroup.mk' _).comp (Int.castAddHom ℂ),
    (QuotientAddGroup.eq_zero_iff _).2 (by simp)⟩).toIntLinearMap

theorem parityInclusion_intCast (k : ℤ) :
    parityInclusion k = ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  rw [parityInclusion, AddMonoidHom.coe_toIntLinearMap, ZMod.lift_coe]
  rfl

theorem parityInclusion_injective : Function.Injective parityInclusion := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  rw [parityInclusion_intCast, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at ha
  obtain ⟨m, hm⟩ := ha
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 ⟨m, ?_⟩
  rw [zsmul_eq_mul, mul_comm] at hm
  exact_mod_cast hm.symm

/-- A class with coefficients in `ℂ/2ℤ` is integral if and only if it comes from `ℤ/2ℤ`. -/
theorem isNotIntegral_iff {X : Type u} [TopologicalSpace X]
    {w : singularCohomologyB ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} : IsNotIntegral w ↔
      w ∉ LinearMap.range (singularCohomologyB.mapCoefficients parityInclusion 1) := by
  rw [singularCohomologyB.mem_range_mapCoefficients_iff _ parityInclusion_injective, IsNotIntegral]
  push Not
  refine exists₂_congr fun y γ ↦ ⟨?_, ?_⟩
  · rintro h ⟨a, ha⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    exact h k (ha.symm.trans (parityInclusion_intCast k))
  · exact fun h k hk ↦ h ⟨k, (parityInclusion_intCast k).trans hk.symm⟩

end Export
