/-
A compact set lies in a compact region with smooth boundary.
-/
import Canon.Lemmas.Manifold.RegularValue
import Canon.Lemmas.Manifold.SquareRootDouble.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Regions round a compact set

Every compact set `K` in an open set `V` of a manifold lies in a compact region `0 ≤ f` inside `V`,
for a smooth function `f` which is `1` near `K` and has `0` as a regular value.

## Main results

* `Checks.TwistOrder.exists_regularZero`
-/

open scoped Manifold ContDiff Topology
open Manifold Set

noncomputable section

namespace Checks.TwistOrder

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **A region round a compact set.** -/
theorem exists_regularZero {K V : Set M} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ f : M → ℝ, RegularZero n f ∧ IsCompact {p | 0 ≤ f p} ∧ (∀ᶠ p in 𝓝ˢ K, f p = 1) ∧
      ∀ p ∉ V, f p < 0 := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡 n)
  obtain ⟨W, hW, hKW, hWV, hWc⟩ := exists_open_between_and_isCompact_closure hK hV hKV
  obtain ⟨u, hu1, hu0, hu⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 n) (n := ⊤)
    hK.isClosed (hW.interior_eq.symm ▸ hKW)
  obtain ⟨c, hc, hreg⟩ := exists_mem_Ioo_forall_mfderiv_ne_zero (I := 𝓡 n)
    (fun _ => BoundarylessManifold.isInteriorPoint) u.contMDiff zero_lt_one
  have hc' : 0 < 1 - c := sub_pos.2 hc.2
  have hneg : ∀ p ∉ W, (u p - c) / (1 - c) < 0 := fun p hp =>
    div_neg_of_neg_of_pos (by rw [hu0 p hp, zero_sub]; exact neg_neg_of_pos hc.1) hc'
  have hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun p => (u p - c) / (1 - c) :=
    ((contDiff_id.sub contDiff_const).div_const _).contMDiff.comp u.contMDiff
  refine ⟨fun p => (u p - c) / (1 - c), ⟨hs, fun p hp h0 => ?_⟩, ?_, ?_, fun p hp =>
    hneg p fun hpW => hp (hWV (subset_closure hpW))⟩
  · refine hreg p (by rw [div_eq_zero_iff, or_iff_left hc'.ne'] at hp; linarith) ?_
    have h1 : (fun t : ℝ => (1 - c) * t + c) ∘ (fun p => (u p - c) / (1 - c)) = u :=
      funext fun p => by
        show (1 - c) * ((u p - c) / (1 - c)) + c = u p
        rw [mul_div_cancel₀ _ hc'.ne', sub_add_cancel]
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => (1 - c) * t + c)
        ((u p - c) / (1 - c)) :=
      ((contDiff_const.mul contDiff_id).add contDiff_const : ContDiff ℝ ∞ _).contMDiff
        |>.mdifferentiable (by simp) _
    have h3 := mfderiv_comp p h2 ((hs p).mdifferentiableAt (by simp))
    rw [h1] at h3
    refine h3.trans ?_
    exact (congrArg _
      (show mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun p => (u p - c) / (1 - c)) p = 0 from h0)).trans
      (ContinuousLinearMap.comp_zero _)
  · exact hWc.of_isClosed_subset (isClosed_le continuous_const hs.continuous) fun p hp =>
      subset_closure (not_not.1 fun hpW => not_lt.2 hp (hneg p hpW))
  · filter_upwards [hu1] with p hp
    rw [hp, div_self hc'.ne']

end Checks.TwistOrder
