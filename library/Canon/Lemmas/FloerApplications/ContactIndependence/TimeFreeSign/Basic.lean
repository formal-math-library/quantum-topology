/-
First lemmas: operators that commute with translations.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Intertwining

/-!
# Operators that commute with translations: first lemmas
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open Bundle (TotalSpace)

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace FarFloer.ContactIndependence

section Coefficients

variable {d : ℕ}

/-- Near an interior point a decaying section is any given smooth function. -/
theorem exists_section_eventuallyEq {q : ℝ × ℝ} (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    {g : ℝ × ℝ → Fin d → ℂ} (hg : ContDiff ℝ ∞ g) :
    ∃ ξ ∈ stripSections d, ξ =ᶠ[𝓝 q] g := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq)
  let χ : ContDiffBump q := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hzero : ∀ x ∉ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), indicator strip (fun x => χ x • g x) x = 0 :=
    fun x hx => Set.indicator_apply_eq_zero.2 fun _ => by
      simp [χ.zero_of_le_dist (not_lt.1 fun h => hx (hsub h))]
  refine ⟨indicator strip fun x => χ x • g x,
    ⟨indicator_mem_stripTargets χ.hasCompactSupport.smul_right (χ.contDiff.smul hg),
      fun t => ⟨?_, ?_⟩⟩, ?_⟩
  · rw [hzero (0, t) fun h => lt_irrefl (0 : ℝ) h.1.1]
    exact fun _ => rfl
  · rw [hzero (1, t) fun h => lt_irrefl (1 : ℝ) h.1.2]
    exact fun _ => rfl
  · filter_upwards [χ.eventuallyEq_one, (isOpen_Ioo.prod isOpen_univ).mem_nhds hq] with x hx hx'
    rw [indicator_of_mem (show x ∈ strip from ⟨Ioo_subset_Icc_self hx'.1, hx'.2⟩)]
    simp [hx]

end Coefficients

end FarFloer.ContactIndependence

end
