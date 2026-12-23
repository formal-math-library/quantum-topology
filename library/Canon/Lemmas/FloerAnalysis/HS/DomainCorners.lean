/-
The domain of a class of Whitney disks has the corners of its two ends.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump

/-!
# The corners of a domain

The domain of a class jumps across the curves of the first family by the passages of paths from
the first end to the second.  At a crossing these jumps change by one at the points of the two
ends, so the alternating sum of the four coefficients around the crossing is the number of the
points of the first end there less that of the second.  This is the converse of
`FloerAnalysis.DomainBoundary.exists_boundary`.

## Main results

* `FloerAnalysis.IsDomain.hasCorners`: the corners of the domain of a class.
* `FloerAnalysis.DomainBoundary.HasCorners.alternatingSum_eq`: they are seen in every positive
  crossing chart.
-/

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily
open scoped Real

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {a b : Fin d → Circle → S}
  {x y : SymmetricProductSpace S d}

open Classical in
/-- A tuple on the curves of a family passes through a point of one curve as often as its angle
there names the point. -/
theorem count_points_mk_curves (ha : IsCurveFamily a) (s : Fin d → ℝ) (i : Fin d) (θ : ℝ) :
    ((SymmetricProductSpace.points (SymmetricProductSpace.mk
      fun k => a k (Circle.exp (s k)))).count (a i (Circle.exp θ)) : ℤ) =
      if Circle.exp (s i) = Circle.exp θ then 1 else 0 := by
  rw [DomainBoundary.count_points_mk]
  have he : (Finset.univ.filter fun k => a k (Circle.exp (s k)) = a i (Circle.exp θ)) =
      if Circle.exp (s i) = Circle.exp θ then {i} else ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hk : k = i
    · subst hk
      split_ifs with h <;> simp [(ha.injective k).eq_iff, h]
    · have hne : a k (Circle.exp (s k)) ≠ a i (Circle.exp θ) := fun h =>
        Set.disjoint_left.1 (ha.disjoint hk) ⟨_, rfl⟩ ⟨_, h.symm⟩
      split_ifs <;> simp [hne, hk]
  rw [he]
  split_ifs <;> simp

variable [RiemannSurface S] [Nonempty S]

/-- **The corners of a domain**: around every crossing, in a positive crossing chart, its
alternating sum is the number of the points of `x` there less that of the points of `y`. -/
theorem IsDomain.hasCorners (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y} {f : S → ℤ}
    (hf : IsDomain (range ∘ a) (range ∘ b) φ f) :
    DomainBoundary.HasCorners (⋃ k, range (a k)) (⋃ k, range (b k)) f x y := by
  classical
  obtain ⟨s, t, -, -, hs, ht, -, -, hjump, -⟩ := exists_boundary_jumps ha hb hf
  intro p hp
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hp.1
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨j, v, hjv⟩ := mem_iUnion.1 hp.2
  obtain ⟨φ', rfl⟩ := Circle.exp_surjective v
  obtain ⟨r, -, Ψ, hr, -, -, -, hΨ, -, hpar, -, hax⟩ := exists_straightening_crossing
    (n := 1) one_ne_zero ha hb hab ha.contMDiff hb.contMDiff hjv.symm (U := univ) univ_mem
  refine ⟨Ψ, hΨ, hax, ?_⟩
  have hreg : ∀ z ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ z, f w = f z :=
    fun z hz w hw => hf.eq_of_mem_connectedComponentIn
      (fun k => (isCompact_range (ha.continuous k)).isClosed)
      (fun k => (isCompact_range (hb.continuous k)).isClosed) hz hw
  obtain ⟨hjr, hjl⟩ := DomainBoundary.eventually_hasJump_crossing ha hb hreg hΨ hr hpar hax
  -- next to the crossing the curve leaves the other family
  have hoff : ∀ᶠ t' in 𝓝[≠] θ, ∀ j, a i (Circle.exp t') ∉ range (b j) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioo_mem_nhds (show θ - r < θ by linarith) (show θ < θ + r by linarith)]
      with t' ht' hne j' hmem
    have hu : |(t' - θ) / r| < 1 := by
      rw [abs_div, abs_of_pos hr, div_lt_one hr, abs_lt]
      exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    have hz : (((t' - θ) / r : ℝ) : ℂ) ∈ Ψ.target := by
      rw [hΨ.target_eq, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact hu
    have h := (hax _ (Ψ.map_target hz)).2.1 (by
      rw [hpar _ hu, mul_div_cancel₀ _ hr.ne', add_sub_cancel]
      exact mem_iUnion.2 ⟨j', hmem⟩)
    rw [Ψ.right_inv hz, Complex.ofReal_re, div_eq_zero_iff] at h
    exact hne (sub_eq_zero.1 (h.resolve_right hr.ne'))
  obtain ⟨Ns, δs, hδs, hsl, hsr⟩ := DomainBoundary.exists_floor_eventually (s i) θ
  obtain ⟨Nt, δt, hδt, htl, htr⟩ := DomainBoundary.exists_floor_eventually (t i) θ
  have hl := ((hjl.and hsl).and htl).and
    (hoff.filter_mono (nhdsWithin_mono _ fun _ => ne_of_lt))
  have hr' := ((hjr.and hsr).and htr).and
    (hoff.filter_mono (nhdsWithin_mono _ fun _ => ne_of_gt))
  obtain ⟨t₁, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := hl.exists
  obtain ⟨t₂, ⟨⟨k1, k2⟩, k3⟩, k4⟩ := hr'.exists
  have el := h1.unique (hjump i t₁ h4)
  have er := k1.unique (hjump i t₂ k4)
  simp only [crossCount, h2, h3] at el
  simp only [crossCount, k2, k3] at er
  rw [← hs, ← ht, count_points_mk_curves ha, count_points_mk_curves ha]
  have e1 : (if Circle.exp (s i) = Circle.exp θ then (1 : ℤ) else 0) = δs := by
    split_ifs with h
    · exact (hδs.1 h).symm
    · exact (hδs.2 h).symm
  have e2 : (if Circle.exp (t i) = Circle.exp θ then (1 : ℤ) else 0) = δt := by
    split_ifs with h
    · exact (hδt.1 h).symm
    · exact (hδt.2 h).symm
  rw [e1, e2]
  simp only [CornerChart.alternatingSum]
  omega

omit [RiemannSurface S] [Nonempty S] in
open Classical in
/-- The corners of a function on the regions are the alternating sums in every positive crossing
chart. -/
theorem DomainBoundary.HasCorners.alternatingSum_eq {A B : Set S} {f : S → ℤ}
    (h : DomainBoundary.HasCorners A B f x y)
    (hf : ∀ z ∉ A ∪ B, ∀ w ∈ connectedComponentIn (A ∪ B)ᶜ z, f w = f z) {p : S}
    (hp : p ∈ A ∩ B) {n : ℕ∞} (hn : n ≠ 0) {Ψ : OpenPartialHomeomorph S ℂ}
    (hΨ : IsStraightening n p Ψ)
    (hax : ∀ z ∈ Ψ.source, (z ∈ A ↔ (Ψ z).im = 0) ∧ (z ∈ B ↔ (Ψ z).re = 0)) :
    CornerChart.alternatingSum f (CornerChart.onUniv Ψ) =
      ((SymmetricProductSpace.points x).count p : ℤ) - (SymmetricProductSpace.points y).count p := by
  obtain ⟨Ψ₀, hΨ₀, hax₀, h₀⟩ := h p hp
  exact (CornerChart.alternatingSum_eq_of_isStraightening hf hn one_ne_zero hΨ hΨ₀ hax hax₀).trans
    h₀

end FloerAnalysis
