/-
The curve graph of a sphere with at most three punctures.
-/
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Surface.PuncturedPlane
import Canon.Surface.CurveGraph

/-!
# Spheres with at most three punctures

The plane without at most two points is a sphere with at most three punctures.  Each simple closed
curve on it has at most one puncture on one of its sides, so it is trivial or peripheral, and the
curve graph is empty (Masur–Minsky, 2.2).

## Main results

* `Checks.isEmpty_essentialCurveClass_of_encard_compl_le`: the curve graph has no vertices.
-/

open Metric Set Surface Topology

namespace Checks

/-- **A sphere with at most three punctures has an empty curve graph.** -/
theorem isEmpty_essentialCurveClass_of_encard_compl_le {U : Set ℂ} (hU : Uᶜ.encard ≤ 2) :
    IsEmpty (EssentialCurveClass ↥U) := by
  refine ⟨fun a => ?_⟩
  obtain ⟨C, hC, -⟩ := a.exists_mk
  obtain ⟨γ, hγ, rfl⟩ := hC.1
  obtain ⟨Φ, hΦ⟩ := Jordan.IsJordanCurve.exists_homeomorph_image_eq_sphere
    (J := range fun z => (γ z : ℂ)) ⟨_, continuous_subtype_val.comp hγ.continuous,
      Subtype.val_injective.comp hγ.injective, rfl⟩
  set e : ↥U ≃ₜ ↥(Φ '' U) := Φ.image U
  have hS : sphere (0 : ℂ) 1 ⊆ Φ '' U := by
    rw [← hΦ]
    exact image_mono (range_subset_iff.2 fun z => (γ z).2)
  have hcurve : e '' range γ = {x : ↥(Φ '' U) | (x : ℂ) ∈ sphere 0 1} := by
    rw [← hΦ]
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, rfl⟩, hz⟩
      exact ⟨_, ⟨z, rfl⟩, Subtype.ext hz⟩
  have hC' := hC.image e
  rw [hcurve] at hC'
  have hcard : (Φ '' U)ᶜ.encard ≤ 2 := by
    rwa [← image_compl_eq Φ.bijective, Φ.injective.encard_image]
  by_cases h0 : (Φ '' U)ᶜ ⊆ ball 0 1
  · exact hC'.2.2 (PuncturedPlane.exists_isClosedEmbedding_of_subset_ball one_pos h0)
  obtain ⟨w, hw, hwb⟩ := not_subset.1 h0
  have hfin : (Φ '' U)ᶜ.Finite := finite_of_encard_le_coe (k := 2) hcard
  have hlt : ((Φ '' U)ᶜ ∩ ball 0 1).encard < 2 := (Finite.encard_lt_encard
    (hfin.subset inter_subset_left) ⟨inter_subset_left, fun h => hwb (h hw).2⟩).trans_le hcard
  rcases encard_le_one_iff_eq.1 (ENat.lt_add_one_iff (by simp) |>.1 hlt) with h | ⟨v, hv⟩
  · refine hC'.2.1 ((PuncturedPlane.exists_isEmbedding_closedBall_iff one_pos hS).2 ?_)
    rw [← ball_union_sphere]
    exact union_subset (fun z hz => by_contra fun hzU => (h ▸ ⟨hzU, hz⟩ : z ∈ (∅ : Set ℂ))) hS
  · exact hC'.2.2 (PuncturedPlane.exists_isClosedEmbedding_of_inter_ball_eq hS hv)

end Checks
