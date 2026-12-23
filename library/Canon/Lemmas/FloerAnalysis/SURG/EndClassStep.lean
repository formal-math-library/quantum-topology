/-
The families of a step between two winding diagrams.
-/
import Canon.Lemmas.FloerAnalysis.INV.CrossingSlide
import Canon.Lemmas.FloerAnalysis.SURG.EndClassDip
import Canon.Lemmas.FloerAnalysis.SURG.EndClassFamilies

/-!
# The families of a step

A step leads from the winding family with `a` and `b + 1` turns to that with `a + 1` and `b`.  Its
middle family is a small translate of the second by the dip along the wound longitude and by
cosines elsewhere, and its last family a small translate of the first by one wave.  Both are
graphs of waves in bands about the family they translate.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.middleHeight`: the heights of the middle family.
* `FloerAnalysis.Surgery.WindingFrame.dippedBand`: the bands in which it is the graph of a wave.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand.exists_isBandFamily_dippedBand`: the bands.
* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand.range_middle`: the middle family in them.
* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand.range_dippedBand_core`: their cores.
* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand.bandCurve_windingBand`: the last family.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy (IsBand IsBandFamily bandCurve wave waveGraph)

/-- The motion of the angle takes every value. -/
theorem surjective_dipAngle : Surjective dipAngle := fun x => by
  have hc : Continuous dipAngle := dipAngle_spec.1.continuous
  have hb : ∀ s, |dipAngle s - s| ≤ π := fun s => by
    rw [dipAngle, sub_sub_cancel_left, abs_neg, abs_mul, abs_two]
    set y := Real.arctan (99 / 100 * Real.sin s / (1 + 99 / 100 * Real.cos s)) with hy
    obtain ⟨h1, h2⟩ := Real.arctan_mem_Ioo (99 / 100 * Real.sin s / (1 + 99 / 100 * Real.cos s))
    rw [← hy] at h1 h2
    have h3 : |y| ≤ π / 2 := abs_le.2 ⟨h1.le, h2.le⟩
    linarith
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc
    (show x - π - 1 ≤ x + π + 1 by linarith [Real.pi_pos]) hc.continuousOn
    (show x ∈ Icc (dipAngle (x - π - 1)) (dipAngle (x + π + 1)) from
      ⟨by linarith [(abs_le.1 (hb (x - π - 1))).2], by linarith [(abs_le.1 (hb (x + π + 1))).1]⟩)
  exact ⟨s, hs⟩

namespace WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)

/-- The heights of the middle family: `c η` times the dip along the wound longitude and
`-η cos (s - ψ)` elsewhere. -/
def middleHeight (e ψ c η : ℝ) : Fin d → ℝ → ℝ :=
  update (fun _ s => -(η * Real.cos (s - ψ))) F.μ fun θ => c * η * dipHeight e θ

/-- The bands about a winding family in which the middle family is the graph of a wave. -/
def dippedBand (L : ℝ × ℝ → S) (a b : ℕ) (e ψ c : ℝ) : Fin d → ℝ × ℝ → S :=
  update (fun j p => F.windingBand L a b j (p.1 + ψ, p.2)) F.μ
    (dipBand (F.windingBand L a b F.μ) e c)

/-- The heights of the middle family are smooth, periodic and small. -/
theorem middleHeight_spec {e ψ c η : ℝ} (hc : |c| ≤ 1) (hη : |η| < 1) :
    (∀ j, ContDiff ℝ ∞ (F.middleHeight e ψ c η j)) ∧
      (∀ j, Periodic (F.middleHeight e ψ c η j) (2 * π)) ∧
        ∀ j s, |F.middleHeight e ψ c η j s| ≤ |η| ∧ |F.middleHeight e ψ c η j s| < 1 := by
  refine ⟨fun j => ?_, fun j => ?_, fun j s => and_iff_left_of_imp (·.trans_lt hη) |>.2 ?_⟩ <;>
    rcases eq_or_ne j F.μ with rfl | hj
  · rw [middleHeight, update_self]
    exact contDiff_const.mul (contDiff_dipHeight e)
  · rw [middleHeight, update_of_ne hj]
    exact (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_id.sub contDiff_const))).neg
  · rw [middleHeight, update_self]
    exact fun θ => by simp only [periodic_dipHeight e θ]
  · rw [middleHeight, update_of_ne hj]
    exact fun θ => by simp [show θ + 2 * π - ψ = θ - ψ + 2 * π by ring]
  · rw [middleHeight, update_self, abs_mul, abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (abs_dipHeight_le e s)).trans
      (mul_le_of_le_one_left (abs_nonneg η) hc)
  · rw [middleHeight, update_of_ne hj, abs_neg, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg η) (Real.abs_cos_le_one _)

namespace IsLongitudeBand

variable {F} [RiemannSurface S] {κ : ℝ} {L : ℝ × ℝ → S} (hL : F.IsLongitudeBand κ L) {a b : ℕ}

include hL

/-- **The bands are a band family** for all small `c`, off every set off the winding bands. -/
theorem exists_isBandFamily_dippedBand :
    ∃ c₀ ∈ Ioc (0 : ℝ) 1, ∀ (a b : ℕ) (e ψ : ℝ) {c : ℝ}, 0 < c → c ≤ c₀ → ∀ K : Set S,
      (∀ j (p : ℝ × ℝ), |p.2| < 1 → F.windingBand L a b j p ∉ K) →
        IsBandFamily K (F.dippedBand L a b e ψ c) := by
  obtain ⟨c₀, hc₀, hband⟩ := exists_isBand_dipBand (S := S)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).bddAbove_image
    dipScale_spec.2.continuous.continuousOn
  have hscale : ∀ x, dipScale x ≤ C := fun x => by
    obtain ⟨y, hy, he⟩ := dipScale_spec.1.exists_mem_Ico₀ Real.two_pi_pos x
    rw [he]
    exact hC (mem_image_of_mem _ (Ico_subset_Icc_self hy))
  have hC0 : 0 < C := (dipScale_pos 0).trans_le (hscale 0)
  refine ⟨min (min c₀ C⁻¹) 1, ⟨by positivity, min_le_right _ _⟩,
    fun a b e ψ c hc hcc K hK => ?_⟩
  obtain ⟨⟨hcc₀, hcC⟩, -⟩ := (le_min_iff.trans (and_congr_left' le_min_iff)).1 hcc
  have hlift : ∀ j (p : ℝ × ℝ), |p.2| < 1 → ∃ q : ℝ × ℝ, |q.2| < 1 ∧
      F.dippedBand L a b e ψ c j p = F.windingBand L a b j q := fun j p hp => by
    rcases eq_or_ne j F.μ with rfl | hj
    · refine ⟨(dipAngle p.1 - 3 / 8 - e, c * dipScale (dipAngle p.1) * p.2), ?_, ?_⟩
      · have h : c * dipScale (dipAngle p.1) ≤ 1 :=
          (mul_le_mul hcC (hscale _) (dipScale_pos _).le (inv_nonneg.2 hC0.le)).trans
            (inv_mul_cancel₀ hC0.ne').le
        rw [abs_mul, abs_of_pos (mul_pos hc (dipScale_pos _))]
        exact (mul_le_of_le_one_left (abs_nonneg _) h).trans_lt hp
      · rw [dippedBand, update_self]; rfl
    · exact ⟨(p.1 + ψ, p.2), hp, by rw [dippedBand, update_of_ne hj]⟩
  have hband' : ∀ j, IsBand (F.dippedBand L a b e ψ c j) := fun j => by
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [dippedBand, update_self]
      exact hband _ (hL.isBand_windingBand _) e c hc hcc₀
    · rw [dippedBand, update_of_ne hj]
      exact INV.isBand_shift (hL.isBand_windingBand j) ψ
  refine ⟨hband', fun i j p q hp hq h => ?_, fun i p hp => ?_⟩
  · obtain ⟨p', hp', hpe⟩ := hlift i p hp
    obtain ⟨q', hq', hqe⟩ := hlift j q hq
    exact hL.windingBand_disjoint i j p' q' hp' hq' (hpe.symm.trans (h.trans hqe))
  · obtain ⟨q, hq, he⟩ := hlift i p hp
    exact he ▸ hK i q hq

omit [RiemannSurface S] in
/-- The cores of the bands are the circles of the winding family. -/
theorem range_dippedBand_core (e ψ c : ℝ) (j : Fin d) :
    (range fun s => F.dippedBand L a b e ψ c j (s, 0)) = range (F.winding a b j) := by
  rw [← Circle.exp_surjective.range_comp (F.winding a b j)]
  have h : F.winding a b j ∘ Circle.exp = fun s => F.windingBand L a b j (s, 0) :=
    funext (hL.winding_exp j)
  rw [h]
  rcases eq_or_ne j F.μ with rfl | hj
  · simp only [dippedBand, update_self, dipBand, mul_zero]
    refine Subset.antisymm (range_subset_iff.2 fun s => ⟨_, rfl⟩) (range_subset_iff.2 fun θ => ?_)
    obtain ⟨s, hs⟩ := surjective_dipAngle (θ + 3 / 8 + e)
    exact ⟨s, by simp only [hs]; ring_nf⟩
  · simp only [dippedBand, update_of_ne hj]
    refine Subset.antisymm (range_subset_iff.2 fun s => ⟨_, rfl⟩) (range_subset_iff.2 fun θ => ?_)
    exact ⟨θ - ψ, by simp only [sub_add_cancel]⟩

/-- **The middle family is a wave** in these bands. -/
theorem range_middle {e ψ c η : ℝ} (hc : |c| ≤ 1) (hη : |η| < 1) (j : Fin d) :
    range (F.graphFamily L a b (F.middleHeight e ψ c η) j) =
      range fun s => F.dippedBand L a b e ψ c j (s, wave (0, -η) s) := by
  obtain ⟨-, hper, -⟩ := F.middleHeight_spec (e := e) (ψ := ψ) hc hη
  have h : F.graphFamily L a b (F.middleHeight e ψ c η) j ∘ Circle.exp =
      fun s => F.windingBand L a b j (s, F.middleHeight e ψ c η j s) :=
    funext (hL.graphFamily_exp hper j)
  rw [← Circle.exp_surjective.range_comp (F.graphFamily L a b _ j), h]
  rcases eq_or_ne j F.μ with rfl | hj
  · simp only [dippedBand, middleHeight, update_self, dipBand_wave]
    refine Subset.antisymm (range_subset_iff.2 fun θ => ?_) (range_subset_iff.2 fun s => ⟨_, rfl⟩)
    obtain ⟨s, hs⟩ := surjective_dipAngle (θ + 3 / 8 + e)
    exact ⟨s, by simp only [hs]; ring_nf⟩
  · simp only [dippedBand, middleHeight, update_of_ne hj, wave, zero_mul, zero_add, neg_mul]
    refine Subset.antisymm (range_subset_iff.2 fun θ => ?_) (range_subset_iff.2 fun s => ?_)
    · exact ⟨θ - ψ, by simp only [sub_add_cancel]⟩
    · exact ⟨s + ψ, by simp only [add_sub_cancel_right]⟩

/-- **The last family is a wave** in the winding bands. -/
theorem bandCurve_windingBand (v : ℝ × ℝ) :
    bandCurve (F.windingBand L a b) v = F.graphFamily L a b fun _ => wave v :=
  funext fun j => funext fun u => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [hL.graphFamily_exp fun _ => Isotopy.periodic_wave v]
    exact Manifold.circleDescent_exp (fun t => by
      simp only [waveGraph, Isotopy.periodic_wave v t, (hL.isBand_windingBand j).periodic]) s

end IsLongitudeBand

end WindingFrame

end FloerAnalysis.Surgery
