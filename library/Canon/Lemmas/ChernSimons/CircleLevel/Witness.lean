/-
A level of the circle whose invariant form is not zero.
-/
import Canon.ChernSimons.Classical.UniversalData
import Canon.Lemmas.ChernSimons.CircleLevel.CyclePairing
import Canon.Lemmas.ChernSimons.CircleLevel.Periods
import Canon.Lemmas.MilnorJoin.Principal
import Canon.Lemmas.Topology.NumerableBundle
import Canon.Topology.MilnorJoin

/-!
# The square of the first Chern class of the circle

On Milnor's classifying space of the circle the square of the winding cocycle is a level, and the
invariant form with the value `1 / (4π²)` on the derivative of the exponential is its form.

## Main results

* `CircleLevel.isFormOfLevel_windingSquare`, `CircleLevel.exists_isFormOfLevel_circle`.
-/

open Set Manifold CategoryTheory Simplicial Opposite Bundle AlgebraicTopology
open scoped ContDiff Real

noncomputable section

namespace CircleLevel

/-- Milnor's bundle of the circle is universal. -/
theorem isUniversalPrincipalBundle_circle :
    IsUniversalPrincipalBundle Circle (MilnorJoin.proj Circle) := by
  obtain ⟨ρ, e, he⟩ := MilnorJoin.exists_partitionOfUnity_trivialization (G := Circle)
  exact ⟨⟨_, ρ, e, he⟩, fun g x => MilnorJoin.eq_one_of_smul_eq,
    fun x y => MilnorJoin.proj_eq_proj_iff.trans
      ⟨fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩,
        fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩⟩,
    MilnorJoin.isPrincipalBundle_proj.isOpenQuotientMap.isQuotientMap, inferInstance⟩

/-- **The form of the square of the first Chern class.** The level of the circle given by the
square of the winding cocycle has the form with the value `1 / (4π²)` on the derivative of the
exponential. -/
theorem isFormOfLevel_windingSquare :
    ChernSimons.IsFormOfLevel (𝓡 1) Circle (MilnorJoin.proj Circle)
      (Submodule.Quotient.mk (windingSquare MilnorJoin.isPrincipalBundle_proj)) levelForm := by
  have hq : IsPrincipalBundle Circle (MilnorJoin.proj Circle) := MilnorJoin.isPrincipalBundle_proj
  refine ⟨isUniversalPrincipalBundle_circle, ?_⟩
  intro X _ _ _ _ _ o EP HP _ _ _ IP P _ _ hP Θ hΘ Ω hΩ γ hγ z hz α hα
  obtain ⟨-, hb, f, hfe, hf⟩ := hγ
  have hfe' : ∀ (c : Circle) (p : P.E), f (MulOpposite.op c • p) = c⁻¹ • f p := fun c p => by
    have h := hfe c⁻¹ p
    change f (MulOpposite.op (c⁻¹)⁻¹ • p) = _ at h
    rwa [inv_inv] at h
  obtain ⟨K, hK⟩ := exists_chainIntegral_eq (q := MilnorJoin.proj Circle) (γ := γ) (f := f)
    hΘ hb hq hf hfe' hΩ
  have hz0 := chainBoundary_eq_zero_of_isFundamentalCycle hz
  obtain ⟨β, hβ⟩ : α.1 - (windingSquare hq).1 ∈
      singularCoboundariesB ℤ (MilnorJoin.Base Circle) ℤ 4 :=
    (Submodule.Quotient.eq
      ((singularCoboundariesB ℤ (MilnorJoin.Base Circle) ℤ 4).submoduleOf
        (singularCocyclesB ℤ (MilnorJoin.Base Circle) ℤ 4))).1 hα
  have hα' : α.1 = (windingSquare hq).1 + singularCoboundary ℤ _ ℤ 3 β := by
    rw [hβ, add_sub_cancel]
  rw [hK z, hz0, map_zero, add_zero, hα', map_add]
  refine congrArg Int.cast ?_
  simp only [Pi.add_apply, mul_add]
  rw [Finsupp.sum_add, sum_singularCochainMap_coboundary γ β hz0, add_zero]

/-- **A level of the circle whose form is not zero.** -/
theorem exists_isFormOfLevel_circle :
    ∃ (lam : singularCohomologyB ℤ (MilnorJoin.Base Circle) ℤ 4)
      (pol : LieGroup.invariantForms (𝓡 1) Circle 2),
      pol.1 ![expVector, expVector] = 1 / (4 * π ^ 2) ∧
        ChernSimons.IsFormOfLevel (𝓡 1) Circle (MilnorJoin.proj Circle) lam pol :=
  ⟨_, levelForm, by rw [levelForm_apply, levelCoord_expVector]; ring, isFormOfLevel_windingSquare⟩

end CircleLevel
