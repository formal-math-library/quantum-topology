/-
Periodic domains of a balanced diagram are bounded by whole circles.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DegreeBoundary
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExtension
import Canon.Lemmas.Sutured.DiagramCircles

/-!
# Domains bounded by whole circles

Let two families of curves cross on a surface and let a function be constant on the regions.  At a
crossing the alternating sum of its four values is the difference of its two jumps across one of
the curves, before and after the crossing.  So its boundary has no corners exactly when it jumps
across every curve by one number, that is, when its boundary is a sum of whole curves with integer
coefficients.  Hence a balanced diagram is admissible exactly when zero is the only function
without negative values that is bounded by whole circles and vanishes in the outer regions.

## Main results

* `Checks.WholeCircles.isPeriodicDomain_iff`: no corners means whole curves.
* `Checks.WholeCircles.isAdmissible_iff`: admissibility with sums of whole circles.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis

noncomputable section

namespace Checks.WholeCircles

section Families

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {g h : Fin d → Circle → S} {b : Set S} {φ : S → ℤ}

/-- A function that is constant on the regions and jumps across every curve of the first family by
one number has no corners. -/
theorem sum_quarters_eq_zero (hg : IsCurveFamily g) (hh : IsCurveFamily h) (hgh : Crosses g h)
    (hφ : ∀ x ∉ circleSet g ∪ circleSet h,
      ∀ y ∈ connectedComponentIn (circleSet g ∪ circleSet h)ᶜ x, φ y = φ x)
    {m : Fin d → ℤ} (hm : ∀ i, HasCircleJump φ (circleSet h) (g i) (m i)) {p : S}
    (hp : p ∈ circleSet g ∩ circleSet h) {c : OpenPartialHomeomorph (univ : Set S) ℂ}
    (hc : IsCrossingChart univ (circleSet g) (circleSet h) p c) {q : ZMod 4 → S}
    (hq : ∀ j, q j ∈ cornerSet c j) : ∑ j : ZMod 4, (-1) ^ j.val * φ (q j) = 0 := by
  obtain ⟨⟨i, s, rfl⟩, j, t, ht⟩ : (∃ i s, g i s = p) ∧ ∃ j t, h j t = p := by
    simpa [circleSet] using hp
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨η, rfl⟩ := Circle.exp_surjective t
  obtain ⟨r, σ, Ψ, hr, -, -, -, hΨ, -, hpar, -, hax⟩ :=
    exists_straightening_crossing (n := 1) one_ne_zero hg hh hgh hg.contMDiff hh.contMDiff
      ht.symm (U := univ) univ_mem
  have hΨc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  obtain ⟨hright, hleft⟩ := DomainBoundary.eventually_hasJump_crossing hg hh hφ hΨ hr hpar hax
  have hjump : ∀ t, g i (Circle.exp t) ∉ circleSet h → HasJump φ (g i) t (m i) := fun t ht => by
    filter_upwards [hm i (Circle.exp t) ht] with ε hε
    simpa only [sidePoint, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using hε
  have hoff : ∀ᶠ t in 𝓝[≠] θ, g i (Circle.exp t) ∉ circleSet h := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (sub_lt_self θ hr) (lt_add_of_pos_right θ hr)),
      self_mem_nhdsWithin] with t ht (hne : t ≠ θ) hmem
    have hu : |(t - θ) / r| < 1 := by
      rw [abs_div, abs_of_pos hr, div_lt_one hr, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    have hu' : (((t - θ) / r : ℝ) : ℂ) ∈ Ψ.target := by
      rw [hΨ.target_eq, mem_ball_zero_iff, Complex.norm_real]
      exact hu
    have hpt : g i (Circle.exp t) = Ψ.symm ((t - θ) / r : ℝ) := by
      rw [hpar _ hu, mul_div_cancel₀ _ hr.ne', add_sub_cancel]
    have h0 := (hax _ (Ψ.map_target hu')).2.1 (hpt ▸ hmem)
    rw [Ψ.right_inv hu', Complex.ofReal_re, div_eq_zero_iff] at h0
    exact h0.elim (fun h => hne (sub_eq_zero.1 h)) hr.ne'
  obtain ⟨t₁, h₁, h₁'⟩ := (hright.and ((nhdsGT_le_nhdsNE θ) hoff)).exists
  obtain ⟨t₂, h₂, h₂'⟩ := (hleft.and ((nhdsLT_le_nhdsNE θ) hoff)).exists
  have e₁ := h₁.unique (hjump _ h₁')
  have e₂ := h₂.unique (hjump _ h₂')
  have hzero : CornerChart.alternatingSum φ c = 0 := by
    have h0 : CornerChart.alternatingSum φ (CornerChart.onUniv Ψ) = 0 := by
      simp only [CornerChart.alternatingSum]
      linarith
    rcases CornerChart.alternatingSum_eq_or_neg hφ hc hΨc with h | h <;> rw [h, h0]
    rw [neg_zero]
  have e : ∀ j, φ (q j) = φ (quadrantPoint c j) := fun j => by
    obtain ⟨w, hw, hwq⟩ := hq j
    rw [← hwq]
    exact CornerChart.apply_eq_quadrantPoint hφ hc hw
  simp only [CornerChart.alternatingSum] at hzero
  simp only [e]
  rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
    show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl]
  linarith

/-- **No corners means whole curves.**  A function is a periodic domain exactly when it is constant
on the regions, vanishes at the given points and jumps across every curve of either family by one
number, off the other family: its boundary is the sum of the whole curves with these numbers as
coefficients. -/
theorem isPeriodicDomain_iff (hg : IsCurveFamily g) (hh : IsCurveFamily h) (hgh : Crosses g h) :
    IsPeriodicDomain univ (circleSet g) (circleSet h) b φ ↔
      (∀ x ∉ circleSet g ∪ circleSet h,
        ∀ y ∈ connectedComponentIn (circleSet g ∪ circleSet h)ᶜ x, φ y = φ x) ∧
      (∀ y ∈ b, φ y = 0) ∧
      ∃ m n : Fin d → ℤ, (∀ i, HasCircleJump φ (circleSet h) (g i) (m i)) ∧
        ∀ j, HasCircleJump φ (circleSet g) (h j) (n j) := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  constructor
  · intro hφ
    have hgc : IsClosed (circleSet g) := isClosed_iUnion_of_finite hg.isClosed_range
    have hhc : IsClosed (circleSet h) := isClosed_iUnion_of_finite hh.isClosed_range
    have hs := isSplit_of_isPeriodicDomain hgc hhc
      (fun p hp => MOV.exists_isCrossingChart_of_crosses hg hh hgh hp) hφ
    have hs' : IsSplit (circleSet h) (circleSet g) φ := fun p => by
      obtain ⟨U, hU, hp, u, v, hu, hv, huv⟩ := hs p
      exact ⟨U, hU, hp, v, u, hv, hu, fun x hx => by
        rw [huv x ⟨hx.1, fun hh' => hx.2 hh'.symm⟩, add_comm]⟩
    have hfin : (circleSet g ∩ circleSet h).Finite := finite_curves_inter hg hh hgh
    choose m hm using Surgery.exists_hasJump_of_isSplit hg hhc hfin hs
    choose n hn using Surgery.exists_hasJump_of_isSplit hh hgc (inter_comm _ _ ▸ hfin) hs'
    refine ⟨fun x hx y hy => hφ.1 x ⟨trivial, hx⟩ y ?_, hφ.2.1, m, n,
      fun i => FloerTheory.AbsoluteGrading.hasCircleJump_of_forall_hasJump (hm i),
      fun j => FloerTheory.AbsoluteGrading.hasCircleJump_of_forall_hasJump (hn j)⟩
    rwa [← compl_eq_univ_sdiff]
  · rintro ⟨hφ, hb, m, n, hm, -⟩
    refine ⟨fun x hx y hy => hφ x hx.2 y ?_, hb, fun p hp c hc q hq =>
      sum_quarters_eq_zero hg hh hgh hφ hm hp hc hq⟩
    rwa [compl_eq_univ_sdiff]

end Families

section Diagram

open Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **Admissibility with sums of whole circles.**  A balanced diagram is admissible exactly when
every integer function on its regions that vanishes in the outer regions, is bounded by a sum of
whole circles and has no negative value is zero. -/
theorem isAdmissible_iff (D : BalancedDiagram γ) : D.IsAdmissible ↔
    ∀ φ : D.Surface → ℤ,
      (∀ x ∉ circleSet D.lower ∪ circleSet D.upper,
        ∀ y ∈ connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ x, φ y = φ x) →
      (∀ y ∈ D.outerRegions, φ y = 0) →
      (∃ m n : Fin D.size → ℤ, (∀ i, HasCircleJump φ (circleSet D.upper) (D.lower i) (m i)) ∧
        ∀ j, HasCircleJump φ (circleSet D.lower) (D.upper j) (n j)) →
      (∀ y ∉ circleSet D.lower ∪ circleSet D.upper, 0 ≤ φ y) →
      ∀ y ∉ circleSet D.lower ∪ circleSet D.upper, φ y = 0 := by
  have key : ∀ φ : D.Surface → ℤ, _ := fun φ => isPeriodicDomain_iff (b := D.outerRegions) (φ := φ)
    D.isCurveFamily_lower D.isCurveFamily_upper D.transverse
  simp only [BalancedDiagram.IsAdmissible, IsAdmissibleDiagram, key, and_imp, Set.mem_sdiff,
    mem_univ, true_and]

end Diagram

end Checks.WholeCircles

end
