/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# A linear lower bound for a map with nondegenerate zeros on a compact set

Let `f` be a continuous map on a compact subset `R` of a finite-dimensional normed space, and
suppose that `f` is differentiable with an injective derivative at each of its zeros in `R`.  Then
the norm of `f` is bounded below on `R` by a positive multiple of the distance to the zero set,
cut off at `1`: near each zero the map is bounded below by its derivative, which is bounded below
because it is injective, and away from the zeros one uses compactness.

## Main results

* `HasFDerivAt.exists_pos_mul_dist_le_norm`: the local bound at one zero.
* `IsCompact.exists_pos_mul_min_le_norm`: the bound on a compact set, in a form which needs no
  case distinction on whether there are zeros: `c * min d 1 ≤ ‖f p‖` whenever every zero in `R`
  is at distance at least `d` from `p`.
* `IsCompact.exists_pos_mul_infDist_le_norm`: `c * infDist p Z ≤ ‖f p‖` when the zero set `Z`
  in `R` is nonempty.
* `IsCompact.exists_pos_mul_min_le_norm_of_det_ne_zero`: the first bound for a continuously
  differentiable self-map of a finite-dimensional space, such as the plane, whose derivatives at
  the zeros have nonzero determinant.
-/

open Set Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F} {R : Set E}

/-- Near a zero at which a map on a finite-dimensional space has an injective derivative, the
norm of the map is bounded below by a positive multiple of the distance to the zero. -/
theorem HasFDerivAt.exists_pos_mul_dist_le_norm [FiniteDimensional ℝ E] {f' : E →L[ℝ] F} {q : E}
    (hf : HasFDerivAt f f' q) (hq : f q = 0) (hinj : Function.Injective f') :
    ∃ c > 0, ∀ᶠ p in 𝓝 q, c * dist p q ≤ ‖f p‖ := by
  obtain ⟨K, hK, hanti⟩ :=
    f'.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
  have hK' : (0 : ℝ) < K := hK
  refine ⟨(2 * (K : ℝ))⁻¹, by positivity, (hf.isLittleO.def (c := (2 * (K : ℝ))⁻¹)
    (by positivity)).mono fun p hp => ?_⟩
  have h1 : ‖p - q‖ ≤ K * ‖f' (p - q)‖ := by
    simpa [dist_eq_norm] using hanti.le_mul_dist (p - q) 0
  have h2 : ‖f' (p - q)‖ ≤ ‖f p‖ + (2 * (K : ℝ))⁻¹ * ‖p - q‖ := by
    have h3 : f' (p - q) = f p - (f p - f q - f' (p - q)) := by rw [hq]; abel
    rw [h3]
    exact (norm_sub_le _ _).trans (by gcongr)
  have h4 : ‖p - q‖ ≤ K * ‖f p‖ + ‖p - q‖ / 2 := by
    calc ‖p - q‖ ≤ K * (‖f p‖ + (2 * (K : ℝ))⁻¹ * ‖p - q‖) := h1.trans (by gcongr)
      _ = K * ‖f p‖ + ‖p - q‖ / 2 := by field_simp
  rw [dist_eq_norm, inv_mul_le_iff₀ (by positivity)]
  linarith

/-- **Linear lower bound at nondegenerate zeros.**  A continuous map on a compact subset `R` of a
finite-dimensional space which is differentiable with an injective derivative at each of its
zeros in `R` satisfies `c * min d 1 ≤ ‖f p‖` for one `c > 0`, every `p ∈ R` and every `d` such
that all the zeros in `R` are at distance at least `d` from `p`. -/
theorem IsCompact.exists_pos_mul_min_le_norm [FiniteDimensional ℝ E] (hR : IsCompact R)
    (hf : ContinuousOn f R)
    (hd : ∀ q ∈ R, f q = 0 → DifferentiableAt ℝ f q ∧ Function.Injective (fderiv ℝ f q)) :
    ∃ c > 0, ∀ p ∈ R, ∀ d : ℝ, (∀ q ∈ R, f q = 0 → d ≤ dist p q) → c * min d 1 ≤ ‖f p‖ := by
  have hZc : IsCompact (R ∩ f ⁻¹' {0}) :=
    hR.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hR.isClosed isClosed_singleton)
      inter_subset_left
  have hloc : ∀ q ∈ R ∩ f ⁻¹' {0}, ∃ c > 0, ∀ᶠ p in 𝓝 q, c * dist p q ≤ ‖f p‖ := fun q hq =>
    (hd q hq.1 hq.2).1.hasFDerivAt.exists_pos_mul_dist_le_norm hq.2 (hd q hq.1 hq.2).2
  choose! c hc hev using hloc
  obtain ⟨t, htZ, hcover⟩ := hZc.elim_nhds_subcover
    (fun q => interior {p | c q * dist p q ≤ ‖f p‖}) fun q hq => interior_mem_nhds.2 (hev q hq)
  have hW : IsOpen (⋃ q ∈ t, interior {p | c q * dist p q ≤ ‖f p‖}) :=
    isOpen_biUnion fun _ _ => isOpen_interior
  obtain ⟨m, hm, hmle⟩ : ∃ m > 0,
      ∀ p ∈ R \ ⋃ q ∈ t, interior {p | c q * dist p q ≤ ‖f p‖}, m ≤ ‖f p‖ := by
    rcases (R \ ⋃ q ∈ t, interior {p | c q * dist p q ≤ ‖f p‖}).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨p₀, hp₀, hmin⟩ := (hR.diff hW).exists_isMinOn h (hf.mono sdiff_subset).norm
      exact ⟨‖f p₀‖, norm_pos_iff.2 fun h0 => hp₀.2 (hcover ⟨hp₀.1, h0⟩), fun p hp => hmin hp⟩
  obtain ⟨c₀, hc₀, hc₀le⟩ : ∃ c₀ > 0, ∀ q ∈ t, c₀ ≤ c q := by
    rcases t.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨q₀, hq₀, hmin⟩ := t.exists_min_image c h
      exact ⟨c q₀, hc q₀ (htZ q₀ hq₀), hmin⟩
  refine ⟨min c₀ m, lt_min hc₀ hm, fun p hp d hdist => ?_⟩
  rcases le_or_gt d 0 with hd0 | hd0
  · exact (mul_nonpos_of_nonneg_of_nonpos (lt_min hc₀ hm).le
      ((min_le_left _ _).trans hd0)).trans (norm_nonneg _)
  by_cases hpW : p ∈ ⋃ q ∈ t, interior {p | c q * dist p q ≤ ‖f p‖}
  · obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 hpW
    calc min c₀ m * min d 1 ≤ c q * dist p q :=
          mul_le_mul ((min_le_left _ _).trans (hc₀le q hq))
            ((min_le_left _ _).trans (hdist q (htZ q hq).1 (htZ q hq).2))
            (le_min hd0.le zero_le_one) (hc q (htZ q hq)).le
      _ ≤ ‖f p‖ := (interior_subset hpq : p ∈ {p | c q * dist p q ≤ ‖f p‖})
  · calc min c₀ m * min d 1 ≤ m * 1 :=
          mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min hd0.le zero_le_one) hm.le
      _ ≤ ‖f p‖ := by simpa using hmle p ⟨hp, hpW⟩

/-- The linear lower bound at nondegenerate zeros in terms of the distance to the zero set, when
there is a zero. -/
theorem IsCompact.exists_pos_mul_infDist_le_norm [FiniteDimensional ℝ E] (hR : IsCompact R)
    (hf : ContinuousOn f R)
    (hd : ∀ q ∈ R, f q = 0 → DifferentiableAt ℝ f q ∧ Function.Injective (fderiv ℝ f q))
    (hne : ∃ q ∈ R, f q = 0) :
    ∃ c > 0, ∀ p ∈ R, c * Metric.infDist p {q | q ∈ R ∧ f q = 0} ≤ ‖f p‖ := by
  obtain ⟨c, hc, h⟩ := hR.exists_pos_mul_min_le_norm hf hd
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hR.isBounded
  obtain ⟨q₀, hq₀R, hq₀⟩ := hne
  refine ⟨c / max D 1, by positivity, fun p hp => ?_⟩
  have h1 : Metric.infDist p {q | q ∈ R ∧ f q = 0} ≤ max D 1 :=
    (Metric.infDist_le_dist_of_mem (show q₀ ∈ {q | q ∈ R ∧ f q = 0} from ⟨hq₀R, hq₀⟩)).trans
      ((hD hp hq₀R).trans (le_max_left _ _))
  have h0 : 0 ≤ Metric.infDist p {q | q ∈ R ∧ f q = 0} := Metric.infDist_nonneg
  have hmax : (1 : ℝ) ≤ max D 1 := le_max_right _ _
  calc c / max D 1 * Metric.infDist p {q | q ∈ R ∧ f q = 0}
      = c * (Metric.infDist p {q | q ∈ R ∧ f q = 0} / max D 1) := by ring
    _ ≤ c * min (Metric.infDist p {q | q ∈ R ∧ f q = 0}) 1 := by
        gcongr
        exact le_min (div_le_self h0 hmax) ((div_le_one (by positivity)).2 h1)
    _ ≤ ‖f p‖ := h p hp _ fun q hqR hq => Metric.infDist_le_dist_of_mem ⟨hqR, hq⟩

/-- The linear lower bound for a continuously differentiable self-map of a finite-dimensional
space, such as the plane: if `f` is continuously differentiable on an open set containing the
compact set `R` and its derivative has nonzero determinant at each zero in `R`, then
`c * min d 1 ≤ ‖f p‖` for one `c > 0`, every `p ∈ R` and every `d` such that all the zeros in `R`
are at distance at least `d` from `p`. -/
theorem IsCompact.exists_pos_mul_min_le_norm_of_det_ne_zero [FiniteDimensional ℝ E] {f : E → E}
    {U : Set E} (hR : IsCompact R) (hU : IsOpen U) (hRU : R ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hdet : ∀ q ∈ R, f q = 0 → (fderiv ℝ f q).det ≠ 0) :
    ∃ c > 0, ∀ p ∈ R, ∀ d : ℝ, (∀ q ∈ R, f q = 0 → d ≤ dist p q) → c * min d 1 ≤ ‖f p‖ :=
  hR.exists_pos_mul_min_le_norm (hf.continuousOn.mono hRU) fun q hq h0 =>
    ⟨(hf.contDiffAt (hU.mem_nhds (hRU hq))).differentiableAt_one,
      (LinearMap.equivOfDetNeZero _ (hdet q hq h0)).injective⟩
