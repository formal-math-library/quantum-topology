/-
A trivialising pair of words gives a simply connected surgery on the simple knot.
-/
import Canon.Lemmas.FloerApplications.LensSpace.BergeGroup.Generation
import Canon.Lemmas.FloerApplications.LensSpace.BergeGroup.Slope
import Canon.Lemmas.FloerApplications.LensSpace.BergeGroup.Surgery

/-!
# Simply connected surgeries on simple knots

The two letters generate the group of the simple knot, the word of the lens space is trivial in it
and the slope loop is conjugate to the second word.  So the surgery with the coefficient of the
last letter is simply connected when the two words kill both letters.

## Main results

* `FarFloer.LensBerge.Surgered.simplyConnectedSpace`: the surgery of a trivialising datum.
-/

open Set Metric Real unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensBerge

variable {d : Datum} {L : Type} [TopologicalSpace L] [T2Space L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [IsManifold (𝓡 3) ∞ L]
  {oL : Manifold.Orientation (𝓡 3) L} {S : TubedKnot d oL}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- The two letters generate the group of the simple knot. -/
theorem Datum.closure_letters_eq_top (π' : Projection d.p d.q oL) :
    Subgroup.closure
      {d.letterIn π'.isQuotientProjection, d.letterOut π'.isQuotientProjection} = ⊤ := by
  rw [eq_top_iff, ← d.closure_eq_top π', Subgroup.closure_le]
  obtain ⟨h₁, h₂⟩ := d.letters_mem π'.isQuotientProjection
    (H := Subgroup.closure
      {d.letterIn π'.isQuotientProjection, d.letterOut π'.isQuotientProjection})
    (Subgroup.subset_closure (mem_insert _ _)) (Subgroup.subset_closure (mem_insert_of_mem _ rfl))
  exact insert_subset h₁ (singleton_subset_iff.2 h₂)

/-- **The surgery of a trivialising datum is simply connected.** -/
theorem Surgered.simplyConnectedSpace {m : Bool}
    (hkills : BergeWords.KillsBoth d.p (d.q % d.p).toNat d.i.toNat d.a.toNat m)
    (R : Surgered S (bif m then 0 else 1) oM) : SimplyConnectedSpace M := by
  obtain ⟨t, u, y, c, η, hc, hconj⟩ := S.exists_slope_loop m
  exact R.simplyConnectedSpace_of_killsBoth η c u t (fun s => hc s)
    (d.closure_letters_eq_top S.proj) hkills (d.segment_hit_eq_one S.proj.isQuotientProjection)
    hconj.symm

end FarFloer.LensBerge

end
