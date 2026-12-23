/-
Level spheres of functions which increase along the rays from the origin.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Radial levels

A family of functions on a ball about the origin, continuous in the point and the parameter and
strictly increasing along every ray from the origin, takes a value a little above the value at the
origin exactly once on every ray, at a radius which depends continuously on the parameter and the
direction.

## Main results

* `BordismPresentation.Surgery.exists_radialLevel`: the radius.
-/

open Set Metric Filter
open scoped Topology

noncomputable section

namespace BordismPresentation.Surgery

variable {K V : Type*} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A family increasing along the rays up to the radius `r` takes every value slightly above the
value `v` at the origin once on each ray, at a continuous radius. -/
theorem exists_radialLevel {g : K × V → ℝ} {r v : ℝ} (hr : 0 < r)
    (hg : ContinuousOn g {q | ‖q.2‖ ≤ r}) (h0 : ∀ k, g (k, 0) = v)
    (hmono : ∀ (k : K) (θ : V), ‖θ‖ = 1 → StrictMonoOn (fun t : ℝ => g (k, t • θ)) (Icc 0 r)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ ρ : K × sphere (0 : V) 1 → ℝ, Continuous ρ ∧
        (∀ q, ρ q ∈ Ioo 0 r ∧ g (q.1, ρ q • (q.2 : V)) = v + ε) ∧
        ∀ q, ∀ t ∈ Icc 0 r, g (q.1, t • (q.2 : V)) = v + ε → t = ρ q := by
  have : CompactSpace (sphere (0 : V) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hn : ∀ θ : sphere (0 : V) 1, ‖(θ : V)‖ = 1 := fun θ => mem_sphere_zero_iff_norm.1 θ.2
  let h : K × sphere (0 : V) 1 → ℝ → ℝ := fun q t => g (q.1, t • (q.2 : V))
  have hmem : ∀ (q : K × sphere (0 : V) 1), ∀ t ∈ Icc (0 : ℝ) r,
      (q.1, t • (q.2 : V)) ∈ {q : K × V | ‖q.2‖ ≤ r} := fun q t ht => by
    show ‖t • (q.2 : V)‖ ≤ r
    rw [norm_smul, hn, mul_one, Real.norm_of_nonneg ht.1]
    exact ht.2
  have hcont : ∀ t ∈ Icc (0 : ℝ) r, Continuous fun q => h q t := fun t ht =>
    hg.comp_continuous (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).const_smul t)) fun q => hmem q t ht
  have hh : ∀ q, ContinuousOn (h q) (Icc 0 r) := fun q =>
    hg.comp (by fun_prop) fun t ht => hmem q t ht
  have hm : ∀ q, StrictMonoOn (h q) (Icc 0 r) := fun q => hmono q.1 _ (hn q.2)
  have hhr : ∀ q, v < h q r := fun q => by
    have := hm q (left_mem_Icc.2 hr.le) (right_mem_Icc.2 hr.le) hr
    simpa [h, h0] using this
  obtain ⟨ε₀, hε₀, hlow⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ q, v + ε₀ ≤ h q r := by
    rcases isEmpty_or_nonempty (K × sphere (0 : V) 1) with he | he
    · exact ⟨1, one_pos, fun q => isEmptyElim q⟩
    · obtain ⟨q₀, -, hq₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
        (hcont r (right_mem_Icc.2 hr.le)).continuousOn
      exact ⟨h q₀ r - v, sub_pos.2 (hhr q₀), fun q => by
        rw [add_sub_cancel]; exact hq₀ (mem_univ q)⟩
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ => ?_⟩
  have hsol : ∀ q, ∃ t ∈ Ioo (0 : ℝ) r, h q t = v + ε := fun q => by
    obtain ⟨t, ht, e⟩ := intermediate_value_Ioo hr.le (hh q)
      (show v + ε ∈ Ioo (h q 0) (h q r) from
        ⟨by simp [h, h0]; linarith, by linarith [hlow q]⟩)
    exact ⟨t, ht, e⟩
  choose ρ hρ hρv using hsol
  refine ⟨ρ, continuous_iff_continuousAt.2 fun q => ?_, fun q => ⟨hρ q, hρv q⟩,
    fun q t ht e => (hm q).injOn ht (Ioo_subset_Icc_self (hρ q)) (e.trans (hρv q).symm)⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · by_cases h0a : a < 0
    · exact Eventually.of_forall fun q' => h0a.trans (hρ q').1
    · have ha' : a ∈ Icc (0 : ℝ) r := ⟨not_lt.1 h0a, (ha.trans (hρ q).2).le⟩
      filter_upwards [(hcont a ha').continuousAt.eventually_lt (g := fun _ => v + ε)
        continuousAt_const ((hm q ha' (Ioo_subset_Icc_self (hρ q)) ha).trans_eq (hρv q))]
          with q' hq'
      by_contra! hle
      exact (((hm q').le_iff_le (Ioo_subset_Icc_self (hρ q')) ha').2 hle).not_gt
        (hq'.trans_eq (hρv q').symm)
  · by_cases hra : r < a
    · exact Eventually.of_forall fun q' => (hρ q').2.trans hra
    · have ha' : a ∈ Icc (0 : ℝ) r := ⟨((hρ q).1.trans ha).le, not_lt.1 hra⟩
      filter_upwards [continuousAt_const.eventually_lt (f := fun _ => v + ε)
        (hcont a ha').continuousAt
        ((hρv q).symm.trans_lt (hm q (Ioo_subset_Icc_self (hρ q)) ha' ha))] with q' hq'
      by_contra! hle
      exact (((hm q').le_iff_le ha' (Ioo_subset_Icc_self (hρ q'))).2 hle).not_gt
        ((hρv q').trans_lt hq')

end BordismPresentation.Surgery
