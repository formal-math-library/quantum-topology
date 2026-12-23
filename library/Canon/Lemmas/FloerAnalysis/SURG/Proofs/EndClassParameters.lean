/-
The band along the longitude of a frame and generic parameters of a step.
-/
import Canon.Lemmas.FloerAnalysis.SURG.EndClassBand
import Canon.Lemmas.FloerAnalysis.SURG.EndClassStep
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingRank

/-!
# Generic parameters of a step

A frame has a band along the longitude that misses the middle halves of the other bands.  The
angles at which a winding circle meets the lower circles are countable, so the shift of the dip,
the angle of the wave and that of the middle family can be chosen such that the two zeros of each
wave on each core are off the lower circles.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.exists_isLongitudeBand`: the band along the longitude.
* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand.exists_stepParameters`: the parameters.
-/

noncomputable section

open Set Function Filter HeegaardFloer Manifold3
open scoped Manifold ContDiff Topology Real

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  (F : WindingFrame S d)

/-- **The band along the longitude.** -/
theorem exists_isLongitudeBand : ∃ κ L, F.IsLongitudeBand κ L := by
  have : CompactSpace S := F.isOfType.compactSpace
  set K : Set S := ⋃ j ∈ {j | j ≠ F.μ}, F.band j '' (Icc (-π) π ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2))
    with hK
  have hKc : IsClosed K := ((toFinite _).isCompact_biUnion fun j _ =>
    (isCompact_Icc.prod isCompact_Icc).image (F.isBand j).contMDiff.continuous).isClosed
  obtain ⟨L, κ, hL, hLK⟩ := exists_isLongBand (F.isBand F.μ) F.isRadius hKc
    (disjoint_left.2 fun x ⟨u, hu⟩ hx => by
      simp only [hK, mem_iUnion₂, mem_image] at hx
      obtain ⟨j, hj, p, hp, rfl⟩ := hx
      exact F.long_notMem_band j p u hj (by
        rw [abs_lt]; constructor <;> linarith [hp.2.1, hp.2.2]) hu)
  refine ⟨κ, L, { toIsLongBand := hL, notMem_band := fun j hj p q hp hq h => hLK q hq ?_ }⟩
  obtain ⟨m, hm⟩ := exists_int_abs_le_pi p.1
  refine mem_iUnion₂.2 ⟨j, hj, (p.1 + m * (2 * π), p.2), ⟨abs_le.1 hm, abs_le.1 hp⟩, ?_⟩
  rw [h]
  exact Periodic.int_mul (f := fun t => F.band j (t, p.2))
    (fun t => (F.isBand j).periodic t p.2) m p.1

/-- The angles at which the winding circles meet the lower circles are countable. -/
theorem countable_crossing_angles (a b : ℕ) (j : Fin d) :
    {t : ℝ | F.winding a b j (Circle.exp t) ∈ circleSet F.lower}.Countable := by
  refine Set.Countable.mono (s₂ := ⋃ u ∈ {u | ∃ i, F.winding a b j u ∈ range (F.lower i)},
    {t : ℝ | Circle.exp t = u}) (fun t ht => ?_)
    ((F.finite_winding_lower a b j).countable.biUnion fun u _ => ?_)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 ht
    exact mem_iUnion₂.2 ⟨_, ⟨i, hi⟩, rfl⟩
  · obtain ⟨t₀, rfl⟩ := Circle.exp_surjective u
    refine (countable_range fun n : ℤ => t₀ + n * (2 * π)).mono fun t ht => ?_
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ht
    exact ⟨n, hn.symm⟩

/-- An open interval has a point none of whose translates by given numbers is in a countable
set. -/
theorem exists_mem_Ioo_forall_add_notMem {ι : Type*} [Countable ι] {B : ι → Set ℝ}
    (hB : ∀ i, (B i).Countable) (t : ι → ℝ) {l r : ℝ} (h : l < r) :
    ∃ x ∈ Ioo l r, ∀ i, x + t i ∉ B i := by
  by_contra! hc
  refine Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 h) ?_
  exact (countable_iUnion fun i => (hB i).image fun y => y - t i).mono fun x hx => by
    obtain ⟨i, hi⟩ := hc x hx
    exact mem_iUnion.2 ⟨i, x + t i, hi, by ring⟩

variable {F}

/-- **Generic parameters.**  The zeros of the two waves of a step on the cores of their bands are
off the lower circles. -/
theorem IsLongitudeBand.exists_stepParameters {κ : ℝ} {L : ℝ × ℝ → S}
    (hL : F.IsLongitudeBand κ L) (a b : ℕ) :
    ∃ e φ ψ : ℝ, |e| ≤ 1 / 128 ∧ |φ| < 1 / 4 ∧ ψ + π / 2 < φ ∧ φ < ψ + 3 * π / 2 ∧
      (∀ (j : Fin d) (c : ℝ) (k : ℤ),
        F.dippedBand L (a + 1) b e ψ c j (π / 2 + k * π, 0) ∉ circleSet F.lower) ∧
      ∀ (j : Fin d) (s : ℝ), Real.sin (s - φ) = 0 →
        F.windingBand L a (b + 1) j (s, 0) ∉ circleSet F.lower := by
  set B := fun a b (j : Fin d) => {t : ℝ | F.winding a b j (Circle.exp t) ∈ circleSet F.lower}
  obtain ⟨φ, hφ, hφB⟩ := exists_mem_Ioo_forall_add_notMem
    (B := fun i : Fin d × ℤ => B a (b + 1) i.1) (fun i => F.countable_crossing_angles _ _ i.1)
    (fun i => i.2 * π) (show -(1 / 4 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨e, he, heB⟩ := exists_mem_Ioo_forall_add_notMem
    (B := fun _ : ℤ => (fun y => -y) '' B (a + 1) b F.μ)
    (fun _ => (F.countable_crossing_angles _ _ _).image _)
    (fun k => 3 / 8 - dipAngle (π / 2 + k * π)) (show -(1 / 128 : ℝ) < 1 / 128 by norm_num)
  obtain ⟨ψ, hψ, hψB⟩ := exists_mem_Ioo_forall_add_notMem
    (B := fun i : Fin d × ℤ => B (a + 1) b i.1) (fun i => F.countable_crossing_angles _ _ i.1)
    (fun i => π / 2 + i.2 * π)
    (show φ - 3 * π / 2 < φ - π / 2 by linarith [Real.pi_pos])
  refine ⟨e, φ, ψ, (abs_lt.2 he).le, abs_lt.2 hφ, by linarith [hψ.2], by linarith [hψ.1],
    fun j c k => ?_, fun j s hs => ?_⟩
  · rcases eq_or_ne j F.μ with rfl | hj
    · rw [dippedBand, update_self, dipBand, mul_zero, ← hL.winding_exp]
      exact fun h => heB k ⟨_, h, by ring⟩
    · rw [dippedBand, update_of_ne hj]
      simp only
      rw [← hL.winding_exp]
      intro h
      refine hψB (j, k) ?_
      show F.winding (a + 1) b j (Circle.exp (ψ + (π / 2 + k * π))) ∈ circleSet F.lower
      rwa [add_comm ψ]
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hs
    rw [show s = φ + k * π by linarith, ← hL.winding_exp]
    exact hφB (j, k)

end FloerAnalysis.Surgery.WindingFrame

end
