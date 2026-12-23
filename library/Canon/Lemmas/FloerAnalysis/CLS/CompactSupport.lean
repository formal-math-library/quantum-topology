/-
Jumps of functions of compact support are invisible to additive invariants of paths.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ChainVanishing

/-!
# Functions of compact support

A compact set is covered by finitely many coordinate discs, on each of which an additive
invariant of paths has a potential, with circles in general position.  So the invariant sums to
zero on paths whose passages are the jumps of a function of compact support.

## Main results

* `FloerAnalysis.IsArrangement.sum_curvePath_eq_zero`: the vanishing for compact support.
-/

noncomputable section

namespace FloerAnalysis

open Set Filter Topology Function Metric HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : Type*}
  {g : ι → Circle → S} (hg : IsArrangement g)

/-- Near a point off a coordinate circle the membership of its closed disc does not change. -/
theorem eventually_mem_coordDisc {x : S} {r : ℝ} (hr : 0 < r)
    (hb : closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target) {p : S}
    (hp : p ∉ range (coordCircle x r)) :
    ∀ᶠ z in 𝓝 p, z ∈ (chartAt ℂ x).symm '' closedBall (chartAt ℂ x x) r ↔
      p ∈ (chartAt ℂ x).symm '' closedBall (chartAt ℂ x x) r := by
  set φ := chartAt ℂ x
  by_cases hpD : p ∈ φ.symm '' closedBall (φ x) r
  · obtain ⟨w, hw, rfl⟩ := hpD
    have hwb : w ∈ ball (φ x) r := (mem_closedBall.1 hw).lt_of_ne fun h => hp
      ((mem_range_coordCircle_iff hr hb).2 ⟨φ.map_target (hb hw),
        by rw [φ.right_inv (hb hw), ← dist_eq_norm, h]⟩)
    filter_upwards [(φ.isOpen_image_symm_of_subset_target isOpen_ball
      (ball_subset_closedBall.trans hb)).mem_nhds (mem_image_of_mem _ hwb)] with z hz
    exact iff_of_true (image_mono ball_subset_closedBall hz) (mem_image_of_mem _ hw)
  · have hcl : IsClosed (φ.symm '' closedBall (φ x) r) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hb)).isClosed
    filter_upwards [hcl.isOpen_compl.eventually_mem hpD] with z hz
    exact iff_of_false hz hpD

include hg in
/-- An additive invariant of paths sums to zero on the paths along the curves whose passages are
the jumps of a function of compact support that is locally constant off the curves. -/
theorem IsArrangement.sum_curvePath_eq_zero [Fintype ι] {G : Type*} [AddCommGroup G]
    {Θ : ∀ ⦃p q : S⦄, Path p q → G} (hΘ : IsPathInvariant Θ) {f : S → ℤ}
    (hf : ∀ p ∉ ⋃ i, range (g i), ∀ᶠ z in 𝓝 p, f z = f p)
    (hsupp : IsCompact (closure {p | p ∉ ⋃ i, range (g i) ∧ f p ≠ 0})) {s t : ι → ℝ}
    (hjump : ∀ i θ, (∀ j, j ≠ i → g i (Circle.exp θ) ∉ range (g j)) →
      (∀ m : ℤ, θ ≠ s i + m * (2 * π)) → (∀ m : ℤ, θ ≠ t i + m * (2 * π)) →
      HasJump f (g i) θ (crossCount θ (s i) (t i))) :
    ∑ i, Θ (curvePath (g i) (hg.continuous i) (s i) (t i)) = 0 := by
  have hrad : ∀ x : S, ∃ R > 0, closedBall (chartAt ℂ x x) R ⊆ (chartAt ℂ x).target := fun x =>
    nhds_basis_closedBall.mem_iff.1
      ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))
  choose R hR hball using hrad
  obtain ⟨F, -, hF⟩ := hsupp.elim_nhds_subcover
    (fun x => (chartAt ℂ x).symm '' ball (chartAt ℂ x x) (R x / 2)) fun x _ =>
    ((chartAt ℂ x).isOpen_image_symm_of_subset_target isOpen_ball ((ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith [hR x]))).trans (hball x))).mem_nhds
        ⟨_, mem_ball_self (half_pos (hR x)), (chartAt ℂ x).left_inv (mem_chart_source ℂ x)⟩
  set x : Fin F.card → S := fun m => (F.equivFin.symm m : S)
  have htwo : ∀ m, 2 * (R (x m) / 2) = R (x m) := fun m => by ring
  obtain ⟨r, hr, hgc⟩ := exists_arrangement_sum_coordCircle hg x (fun m => R (x m) / 2)
    (fun m => half_pos (hR _)) fun m => by rw [htwo]; exact hball _
  have hr0 : ∀ m, 0 < r m := fun m => (half_pos (hR _)).trans (hr m).1
  have hrb : ∀ m, closedBall (chartAt ℂ (x m) (x m)) (r m) ⊆ (chartAt ℂ (x m)).target :=
    fun m => (closedBall_subset_closedBall ((hr m).2.le.trans (htwo m).le)).trans (hball _)
  set D : Fin F.card → Set S := fun m =>
    (chartAt ℂ (x m)).symm '' closedBall (chartAt ℂ (x m) (x m)) (r m)
  have hne : ∀ p, p ∉ ⋃ i, range (Sum.elim g (fun m => coordCircle (x m) (r m)) i) →
      p ∉ ⋃ i, range (g i) := fun p hp h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hp (mem_iUnion.2 ⟨Sum.inl i, hi⟩)
  have h := hgc.sum_curvePath_eq_zero_of_cover hΘ (fun p hp => hf p (hne p hp)) (D := D)
    (fun m => ((isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt ℂ (x m)).continuousOn_symm.mono (hrb m))).isClosed)
    (fun m p hp => eventually_mem_coordDisc (hr0 m) (hrb m) fun hm =>
      hp (mem_iUnion.2 ⟨Sum.inr m, hm⟩))
    (fun m => ?_) (fun p hp hp0 => ?_) (s := Sum.elim s 0) (t := Sum.elim t 0)
    (fun i θ hoth hs ht => ?_)
  · rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr] at h
    have hzero : ∑ m, Θ (curvePath (coordCircle (x m) (r m)) (hgc.continuous (Sum.inr m))
        ((0 : Fin F.card → ℝ) m) ((0 : Fin F.card → ℝ) m)) = 0 :=
      Finset.sum_eq_zero fun m _ =>
        (curvePath_eq_primitive (c := coordCircle (x m) (r m)) (hgc.continuous (Sum.inr m))
          hΘ 0 0).trans (sub_self _)
    rw [hzero, add_zero] at h
    exact h
  · obtain ⟨h, hh⟩ := exists_potential hΘ (chartAt ℂ (x m)) (convex_closedBall _ (r m)) (hrb m)
    refine ⟨h, fun p q γ hγ => hh p q γ fun e => ?_⟩
    obtain ⟨w, hw, hwr⟩ := hγ e
    rw [← hwr, (chartAt ℂ (x m)).right_inv (hrb m hw)]
    exact ⟨(chartAt ℂ (x m)).map_target (hrb m hw), hw⟩
  · obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 (hF (subset_closure ⟨hne p hp, hp0⟩))
    refine ⟨F.equivFin ⟨y, hy⟩, image_mono (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (hr _).1.le)) ?_⟩
    simpa [x] using hpy
  · rcases i with i | m
    · exact hjump i θ (fun j hj => hoth (Sum.inl j) fun e => hj (Sum.inl.inj e)) hs ht
    · have hoff : coordCircle (x m) (r m) (Circle.exp θ) ∉ ⋃ i, range (g i) := fun h => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact hoth (Sum.inl i) Sum.inl_ne_inr hi
      simp only [Sum.elim_inr, Pi.zero_apply, crossCount_self]
      filter_upwards [((tendsto_sidePoint _ θ).mono_left nhdsWithin_le_nhds).eventually
        (hf _ hoff), ((tendsto_sidePoint _ θ).comp ((continuous_neg.tendsto' 0 0
          neg_zero).mono_left nhdsWithin_le_nhds)).eventually (hf _ hoff)] with ε h1 h2
      exact sub_eq_zero.2 (h1.trans h2.symm)

end FloerAnalysis
