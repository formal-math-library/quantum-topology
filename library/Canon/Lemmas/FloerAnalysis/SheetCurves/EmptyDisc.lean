/-
Holomorphic curves over the strip that do not meet a circle.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.SymmetricProduct
import Canon.Lemmas.FloerAnalysis.SheetCurves.Walls
import Canon.Manifold3.PointedHeegaardDiagram
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Curves that do not meet a circle

If the boundary of an open set of the surface does not meet a holomorphic curve, the curve has
points in the set for all parameters or for none. So a curve over the strip whose edge lies off a
disc and which does not meet its boundary does not meet the disc.

## Main results

* `FloerAnalysis.eventually_forall_eq_zero_iff`: curves that do not meet the boundary of a set.
* `FloerAnalysis.eq_zero_of_forall_norm_eq`: curves over the strip that do not meet a circle.
-/

open Complex Filter Manifold3 Metric Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped Manifold

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] [ConnectedSpace S] {N : ℂ → S → ℕ∞}

/-- **Curves that do not meet the boundary** of an open set have points in this set for all nearby
parameters or for none. -/
theorem eventually_forall_eq_zero_iff {σ₀ : ℂ} (h : ∀ p, IsSheetCurveAt N (σ₀, p))
    (hN : ∃ p, N σ₀ p ≠ ⊤) {D : Set S} (hD : IsOpen D) (h0 : ∀ p ∈ frontier D, N σ₀ p = 0) :
    ∀ᶠ σ in 𝓝 σ₀, (∀ p ∈ D, N σ p = 0) ↔ ∀ p ∈ D, N σ₀ p = 0 := by
  classical
  obtain ⟨d, u, hu, hev, h₀⟩ := exists_tuple_of_isSheetCurveAt h
  replace h₀ := h₀ hN
  by_cases hD0 : ∀ p ∈ D, N σ₀ p = 0
  · have h2 : ∀ p ∈ points (u σ₀), p ∈ (closure D)ᶜ := fun p hp hpD => by
      refine Multiset.count_ne_zero.2 hp (Nat.cast_eq_zero.1 ((h₀ p).trans ?_))
      exact (em (p ∈ D)).elim (hD0 p) fun h3 => h0 p ⟨hpD, by rwa [hD.interior_eq]⟩
    filter_upwards [hu.continuousAt.eventually_mem ((isOpen_setOf_forall_mem
      isClosed_closure.isOpen_compl).mem_nhds h2), eventually_nhdsWithin_iff.1 hev] with σ h3 h4
    refine iff_of_true (fun p hp => ?_) hD0
    obtain rfl | hne := eq_or_ne σ σ₀
    · exact hD0 p hp
    rw [← h4 hne p, Nat.cast_eq_zero, Multiset.count_eq_zero]
    exact fun h5 => h3 p h5 (subset_closure hp)
  · simp only [hD0, iff_false]
    by_contra hfr
    push Not at hD0
    obtain ⟨p, hp, hp0⟩ := hD0
    have hfr' : ∃ᶠ σ in 𝓝[≠] σ₀, ∀ q ∈ D, N σ q = 0 ∨ N σ q = ⊤ :=
      frequently_nhdsWithin_iff.2 ((not_eventually.1 hfr).mono fun σ hσ =>
        ⟨fun q hq => Or.inl (not_not.1 hσ q hq), fun h3 => hp0 (h3 ▸ not_not.1 hσ p hp)⟩)
    obtain ⟨V, hV, -, hV'⟩ := (h p).exists_forall_eq_zero (hD.mem_nhds hp) hfr'
    exact (hV' p (mem_of_mem_nhds hV)).elim hp0 fun h3 => ENat.natCast_ne_top _ ((h₀ p).trans h3)

/-- **Curves that do not meet a circle** off the curves `b` do not meet its disc. -/
theorem eq_zero_of_forall_norm_eq {g : ℕ} {b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
    {r : ℝ} (hr : 0 < r) (hct : closedBall 0 r ⊆ c.target)
    (hcb : Disjoint (circleSet b) (c.symm '' closedBall 0 r))
    (h : ∀ ζ ∈ verticalStrip 0 1, ∀ p, IsSheetCurveAt N (ζ, p)) {t : ℝ}
    (h0 : ∀ p ∉ circleSet b, IsSheetCurveAt N (t * I, p) ∧
      ∀ᶠ q in 𝓝 ((t * I : ℂ), p), q.1.re < 0 → N q.1 q.2 = 0 ∨ N q.1 q.2 = ⊤)
    (hN : ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ = r → N (ρ + t * I) (c.symm w) = 0) {ρ : ℝ}
    (hρ : ρ ∈ Ioo 0 1) {w : ℂ} (hw : ‖w‖ ≤ r) : N (ρ + t * I) (c.symm w) = 0 := by
  have hK : IsClosed (c.symm '' closedBall 0 r) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono hct)).isClosed
  have hD : IsOpen (c.symm '' ball 0 r) :=
    c.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hct)
  have hfr : ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ p ∈ frontier (c.symm '' ball 0 r), N (ρ + t * I) p = 0 := by
    intro ρ hρ p hp
    obtain ⟨w, hw, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall) hK hp.1
    refine hN ρ hρ w ((mem_closedBall_zero_iff.1 hw).antisymm (not_lt.1 fun h1 => hp.2 ?_))
    rw [hD.interior_eq]
    exact mem_image_of_mem _ (mem_ball_zero_iff.2 h1)
  have hcont (ρ : ℝ) : ContinuousAt (fun ρ : ℝ => (ρ + t * I : ℂ)) ρ := by fun_prop
  have hstep : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
      (∀ p ∈ c.symm '' ball 0 r, N (x + t * I) p = 0) →
        ∀ p ∈ c.symm '' ball 0 r, N (y + t * I) p = 0 := by
    intro x hx y hy
    refine isPreconnected_Ioo.induction₂' (fun x y : ℝ =>
      (∀ p ∈ c.symm '' ball 0 r, N (x + t * I) p = 0) →
        ∀ p ∈ c.symm '' ball 0 r, N (y + t * I) p = 0) (fun x hx => ?_)
      (fun x y z _ _ _ h1 h2 h3 => h2 (h1 h3)) hx hy
    have h1 := eventually_forall_eq_zero_iff (h (x + t * I) (by simpa [verticalStrip] using hx))
      ⟨c.symm r, by rw [hN x hx r (by simp [hr.le])]; exact ENat.zero_ne_top⟩ hD (hfr x hx)
    exact ((hcont x).eventually h1 |>.filter_mono nhdsWithin_le_nhds).mono fun y hy =>
      ⟨hy.2, hy.1⟩
  obtain h1 | h1 := hw.eq_or_lt
  · exact hN ρ hρ w h1
  have h2 := eventually_eq_zero_of_isSheetCurveAt (σ₀ := t * I) (Ω' := {ζ : ℂ | ζ.re < 0})
    (isOpen_lt continuous_re continuous_const) (by simp [closure_setOfPred_re_lt])
    hK.isOpen_compl (subset_compl_iff_disjoint_right.2 hcb) h0
  have h3 : Tendsto (fun ρ : ℝ => (ρ + t * I : ℂ)) (𝓝[>] 0) (𝓝[≠] (t * I)) :=
    tendsto_nhdsWithin_iff.2 ⟨((hcont 0).tendsto.mono_left nhdsWithin_le_nhds).trans (by simp), by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      simpa using (mem_Ioi.1 hρ).ne'⟩
  obtain ⟨x, hx, hx'⟩ := ((h3.eventually h2).and (Ioo_mem_nhdsGT one_pos)).exists
  refine hstep x hx' ρ hρ (fun p hp => hx p fun h4 => h4 (image_mono ball_subset_closedBall hp)) _
    (mem_image_of_mem _ (mem_ball_zero_iff.2 h1))

end FloerAnalysis
