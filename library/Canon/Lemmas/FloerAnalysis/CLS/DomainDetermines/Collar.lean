/-
Extending a homotopy of the boundary circle over the disk.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.Homotopy.Basic

/-!
# Homotopies of the boundary of a disk

A homotopy of the restriction of a map of the closed disk to the circle extends to a homotopy of
the map, by pushing the disk into a smaller one.

## Main results

* `FloerAnalysis.DomainDetermines.exists_homotopy_extension`: the extension.
-/

open Set Metric
open scoped unitInterval

noncomputable section

namespace FloerAnalysis.DomainDetermines

/-- A homotopy of the boundary circle of a map of the closed disk extends to the disk. -/
theorem exists_homotopy_extension {X : Type*} [TopologicalSpace X]
    (u : C(closedBall (0 : ℂ) 1, X)) (H : C(I × sphere (0 : ℂ) 1, X))
    (hH : ∀ z, H (0, z) = u ⟨z.1, sphere_subset_closedBall z.2⟩) :
    ∃ U : C(I × closedBall (0 : ℂ) 1, X), (∀ z, U (0, z) = u z) ∧
      ∀ (r : I) (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1),
        U (r, z) = H (r, ⟨z, mem_sphere_zero_iff_norm.2 hz⟩) := by
  let ρ : I × closedBall (0 : ℂ) 1 → ℝ := fun p => 1 - (p.1 : ℝ) / 2
  have hρ : ∀ p, 1 / 2 ≤ ρ p := fun p => by
    have := p.1.2.2
    simp only [ρ]
    linarith
  have hρc : Continuous ρ := by fun_prop
  -- the radial projections to the disk and to the circle
  have hmem : ∀ p : I × closedBall (0 : ℂ) 1,
      (max ‖(p.2 : ℂ)‖ (ρ p))⁻¹ • (p.2 : ℂ) ∈ closedBall (0 : ℂ) 1 := fun p => by
    have h0 : 0 < max ‖(p.2 : ℂ)‖ (ρ p) := lt_max_of_lt_right (by linarith [hρ p])
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h0.le,
      inv_mul_le_iff₀ h0, mul_one]
    exact le_max_left _ _
  let shrink : C(I × closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
    ⟨fun p => ⟨_, hmem p⟩, Continuous.subtype_mk
      ((Continuous.inv₀ (Continuous.max (by fun_prop) hρc) fun p =>
        (lt_max_of_lt_right (show (0 : ℝ) < ρ p by linarith [hρ p])).ne').smul (by fun_prop)) _⟩
  have hdir : ∀ p : {p : I × closedBall (0 : ℂ) 1 // ρ p ≤ ‖(p.2 : ℂ)‖},
      ‖(p.1.2 : ℂ)‖⁻¹ • (p.1.2 : ℂ) ∈ sphere (0 : ℂ) 1 := fun p => by
    have h0 : 0 < ‖(p.1.2 : ℂ)‖ := by linarith [hρ p.1, p.2]
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  let outer : {p : I × closedBall (0 : ℂ) 1 // ρ p ≤ ‖(p.2 : ℂ)‖} → X := fun p =>
    H (projIcc 0 1 zero_le_one (2 * ‖(p.1.2 : ℂ)‖ - 2 + p.1.1), ⟨_, hdir p⟩)
  have houter : Continuous outer := by
    have hc : Continuous fun p : {p : I × closedBall (0 : ℂ) 1 // ρ p ≤ ‖(p.2 : ℂ)‖} =>
        (p.1.2 : ℂ) := by fun_prop
    refine H.continuous.comp ((continuous_projIcc.comp (by fun_prop)).prodMk
      (Continuous.subtype_mk ((Continuous.inv₀ hc.norm fun p => ?_).smul hc) _))
    have := hρ p.1
    have := p.2
    intro h
    linarith
  classical
  let U : I × closedBall (0 : ℂ) 1 → X := fun p =>
    if h : ρ p ≤ ‖(p.2 : ℂ)‖ then outer ⟨p, h⟩ else u (shrink p)
  have hU : Continuous U := by
    have hA : IsClosed {p : I × closedBall (0 : ℂ) 1 | ρ p ≤ ‖(p.2 : ℂ)‖} :=
      isClosed_le hρc (by fun_prop)
    have hB : IsClosed {p : I × closedBall (0 : ℂ) 1 | ‖(p.2 : ℂ)‖ ≤ ρ p} :=
      isClosed_le (by fun_prop) hρc
    rw [← continuousOn_univ, show (univ : Set (I × closedBall (0 : ℂ) 1)) =
      {p | ρ p ≤ ‖(p.2 : ℂ)‖} ∪ {p | ‖(p.2 : ℂ)‖ ≤ ρ p} from
      (eq_univ_of_forall (s := _ ∪ _) fun p => le_total (ρ p) ‖(p.2 : ℂ)‖).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
    · rw [continuousOn_iff_continuous_domRestrict]
      exact houter.congr fun p => by simp [Set.domRestrict, U, dif_pos (show ρ p.1 ≤ _ from p.2)]
    · refine (u.continuous.comp shrink.continuous).continuousOn.congr fun p hp => ?_
      by_cases h : ρ p ≤ ‖(p.2 : ℂ)‖
      · have he : ‖(p.2 : ℂ)‖ = ρ p := le_antisymm hp h
        have h0 : projIcc 0 1 zero_le_one (2 * ‖(p.2 : ℂ)‖ - 2 + p.1) = 0 := by
          rw [he]
          exact (congrArg (projIcc 0 1 zero_le_one) (by simp only [ρ]; ring)).trans (projIcc_left _)
        simp only [U, dif_pos h, outer, h0, hH, Function.comp_apply]
        refine congrArg u (Subtype.ext ?_)
        simp [shrink, he]
      · simp [U, dif_neg h]
  refine ⟨⟨U, hU⟩, fun z => ?_, fun r z hz => ?_⟩
  · change U (0, z) = u z
    have hz1 := mem_closedBall_zero_iff.1 z.2
    have hρ1 : ρ (0, z) = 1 := by simp [ρ]
    by_cases h : ρ (0, z) ≤ ‖(z : ℂ)‖
    · have he : ‖(z : ℂ)‖ = 1 := le_antisymm hz1 (hρ1.ge.trans h)
      simp only [U, dif_pos h, outer, he]
      norm_num [hH]
    · simp only [U, dif_neg h]
      refine congrArg u (Subtype.ext ?_)
      simp [shrink, hρ1, max_eq_right hz1]
  · change U (r, z) = _
    have h : ρ (r, z) ≤ ‖(z : ℂ)‖ := by
      have := r.2.1
      simp only [ρ, hz]
      linarith
    simp only [U, dif_pos h, outer]
    congr 1
    refine Prod.ext ?_ (Subtype.ext (by simp [hz]))
    simp [hz, projIcc_val]

end FloerAnalysis.DomainDetermines
