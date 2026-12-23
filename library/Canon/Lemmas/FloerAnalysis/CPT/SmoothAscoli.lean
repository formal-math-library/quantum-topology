/-
Subsequences that converge with all derivatives, from local bounds on all derivatives.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local bounds on all derivatives give convergence with all derivatives

Let `f n` be a sequence of maps between finite-dimensional normed spaces and `s` a convex set in
which derivatives are unique, such as an open set, a closed half plane or a closed strip.  If
near every point of `s` the maps are eventually smooth, with eventually bounded derivatives of
every order, then a subsequence converges locally uniformly on `s`, with all derivatives, to a
smooth map.  The maps need not be defined, or smooth, on all of `s` for any single `n`: the
rescaled maps of a bubbling argument are smooth on larger and larger pieces of the plane or of the
half plane.

## Main results

* `FloerAnalysis.exists_subseq_contDiffOn_tendsto`: the subsequence and its limit.
-/

open Filter Metric Set
open scoped Topology ContDiff

namespace FloerAnalysis

namespace SmoothAscoli

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `k`-fold derivatives in a finite-dimensional setting form a finite-dimensional space. -/
theorem finiteDimensional_cmm [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (k : ℕ) :
    FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F) :=
  FiniteDimensional.of_injective
    (ContinuousMultilinearMap.toMultilinearMapLinear :
      ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F →ₗ[ℝ]
        MultilinearMap ℝ (fun _ : Fin k => E) F)
    ContinuousMultilinearMap.toMultilinearMap_injective

variable {s : Set E} {f : E → F} {x : E} {r : ℝ}

/-- On a convex piece `s ∩ ball x r` where `f` is smooth, the derivative within `s` of the
iterated derivative within `s` is the next one. -/
theorem hasFDerivWithinAt_iteratedFDerivWithin (hu : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ ∞ f (s ∩ ball x r)) (k : ℕ) {y : E} (hy : y ∈ s ∩ ball x r) :
    HasFDerivWithinAt (iteratedFDerivWithin ℝ k f s)
      (iteratedFDerivWithin ℝ (k + 1) f s y).curryLeft (s ∩ ball x r) y := by
  have hut : UniqueDiffOn ℝ (s ∩ ball x r) := hu.inter isOpen_ball
  have h := (hf.ftaylorSeriesWithin hut).fderivWithin k
    (by exact_mod_cast ENat.natCast_lt_top k) y hy
  simp only [ftaylorSeriesWithin, Nat.succ_eq_add_one] at h
  rw [iteratedFDerivWithin_inter_open isOpen_ball hy.2] at h
  refine h.congr (fun z hz => ?_) ?_
  · exact (iteratedFDerivWithin_inter_open isOpen_ball hz.2).symm
  · exact (iteratedFDerivWithin_inter_open isOpen_ball hy.2).symm

/-- A bound on the derivative of order `k + 1` makes the derivative of order `k` Lipschitz. -/
theorem norm_iteratedFDerivWithin_sub_le (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ ∞ f (s ∩ ball x r)) {k : ℕ} {C : ℝ}
    (hC : ∀ y ∈ s ∩ ball x r, ‖iteratedFDerivWithin ℝ (k + 1) f s y‖ ≤ C)
    {y z : E} (hy : y ∈ s ∩ ball x r) (hz : z ∈ s ∩ ball x r) :
    ‖iteratedFDerivWithin ℝ k f s y - iteratedFDerivWithin ℝ k f s z‖ ≤ C * ‖y - z‖ :=
  (hs.inter (convex_ball x r)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun _ hw => hasFDerivWithinAt_iteratedFDerivWithin hu hf k hw)
    (fun w hw => by rw [ContinuousMultilinearMap.curryLeft_norm]; exact hC w hw) hz hy

/-- A bound on the derivative of order `k + 2` bounds the error of the linear approximation of
the derivative of order `k`. -/
theorem norm_iteratedFDerivWithin_sub_sub_le (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ ∞ f (s ∩ ball x r)) {k : ℕ} {C : ℝ}
    (hC : ∀ y ∈ s ∩ ball x r, ‖iteratedFDerivWithin ℝ (k + 2) f s y‖ ≤ C)
    {y : E} (hx : x ∈ s ∩ ball x r) (hy : y ∈ s ∩ ball x r) :
    ‖iteratedFDerivWithin ℝ k f s y - iteratedFDerivWithin ℝ k f s x -
      (iteratedFDerivWithin ℝ (k + 1) f s x).curryLeft (y - x)‖ ≤
      C * ‖y - x‖ * ‖y - x‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x hx)
  have hxy : x ∈ (s ∩ ball x r) ∩ closedBall x ‖y - x‖ :=
    ⟨hx, mem_closedBall_self (norm_nonneg _)⟩
  have hyy : y ∈ (s ∩ ball x r) ∩ closedBall x ‖y - x‖ :=
    ⟨hy, by rw [mem_closedBall, dist_eq_norm]⟩
  refine ((hs.inter (convex_ball x r)).inter
    (convex_closedBall x ‖y - x‖)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun w hw => (hasFDerivWithinAt_iteratedFDerivWithin hu hf k hw.1).mono inter_subset_left)
    (fun w hw => ?_) hxy hyy
  have hsub : (iteratedFDerivWithin ℝ (k + 1) f s w).curryLeft -
      (iteratedFDerivWithin ℝ (k + 1) f s x).curryLeft =
      (iteratedFDerivWithin ℝ (k + 1) f s w - iteratedFDerivWithin ℝ (k + 1) f s x).curryLeft := by
    ext
    simp
  rw [hsub, ContinuousMultilinearMap.curryLeft_norm]
  refine (norm_iteratedFDerivWithin_sub_le hs hu hf hC hw.1 hx).trans ?_
  have := hw.2
  rw [mem_closedBall, dist_eq_norm] at this
  exact mul_le_mul_of_nonneg_left this hC0

end SmoothAscoli

open SmoothAscoli

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Let `s` be a convex set with unique derivatives and `f n` maps which, near every point of
`s`, are eventually smooth and have eventually bounded derivatives of every order.  Then a
subsequence converges to a smooth map, locally uniformly on `s` with all its derivatives. -/
theorem exists_subseq_contDiffOn_tendsto {s : Set E} (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    {f : ℕ → E → F}
    (hf : ∀ x ∈ s, ∃ r > 0, (∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) (s ∩ ball x r)) ∧
      ∀ k : ℕ, ∃ C, ∀ᶠ n in atTop, ∀ y ∈ s ∩ ball x r,
        ‖iteratedFDerivWithin ℝ k (f n) s y‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : E → F), StrictMono φ ∧ ContDiffOn ℝ ∞ g s ∧
      TendstoLocallyUniformlyOn (fun n => f (φ n)) g atTop s ∧
      ∀ k : ℕ, TendstoLocallyUniformlyOn (fun n => iteratedFDerivWithin ℝ k (f (φ n)) s)
        (iteratedFDerivWithin ℝ k g s) atTop s := by
  classical
  have hfin : ∀ k, FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F) :=
    finiteDimensional_cmm
  have hprop : ∀ k, ProperSpace (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F) := fun k =>
    haveI := hfin k; FiniteDimensional.proper ℝ _
  choose! r hr hsmooth hbd using hf
  choose! C hC using hbd
  obtain ⟨c, hcc, hcd⟩ := TopologicalSpace.exists_countable_dense s
  have : Countable c := hcc.to_subtype
  -- a subsequence along which every derivative converges at every point of a countable dense set
  have hbound : ∀ i : Σ _ : ℕ, c, ∃ B, ∀ n,
      ‖iteratedFDerivWithin ℝ i.1 (f n) s ((i.2 : s) : E)‖ ≤ B := by
    rintro ⟨k, ⟨⟨d, hd⟩, _⟩⟩
    have h1 : ∀ᶠ n in atTop, ‖iteratedFDerivWithin ℝ k (f n) s d‖ ≤ C d k :=
      (hC d hd k).mono fun n hn => hn d ⟨hd, mem_ball_self (hr d hd)⟩
    obtain ⟨B, hB⟩ := IsBoundedUnder.bddAbove_range
      (f := fun n => ‖iteratedFDerivWithin ℝ k (f n) s d‖) (isBoundedUnder_of_eventually_le h1)
    exact ⟨B, fun n => hB ⟨n, rfl⟩⟩
  choose B hB using hbound
  have hcpt : IsCompact (univ.pi fun i : Σ _ : ℕ, c =>
      closedBall (0 : ContinuousMultilinearMap ℝ (fun _ : Fin i.1 => E) F) (B i)) :=
    isCompact_univ_pi fun i => haveI := hprop i.1; isCompact_closedBall _ _
  obtain ⟨lim, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq
    (x := fun n (i : Σ _ : ℕ, c) => iteratedFDerivWithin ℝ i.1 (f n) s ((i.2 : s) : E))
    fun n i _ => mem_closedBall_zero_iff.2 (hB i n)
  rw [tendsto_pi_nhds] at hlim
  have htop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  -- the derivatives are uniformly Cauchy near every point
  have hcauchy : ∀ (k : ℕ), ∀ x ∈ s, ∀ ε > 0, ∃ δ > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      ∀ y ∈ s ∩ ball x δ,
        ‖iteratedFDerivWithin ℝ k (f (φ m)) s y - iteratedFDerivWithin ℝ k (f (φ n)) s y‖ < ε := by
    intro k x hx ε hε
    set A := max (C x (k + 1)) 1 with hA
    have hA0 : 0 < A := lt_of_lt_of_le one_pos (le_max_right _ _)
    set δ := min (r x) (ε / (8 * A)) with hδdef
    have hδ : 0 < δ := lt_min (hr x hx) (by positivity)
    obtain ⟨d, hdx, hdc⟩ :=
      (hcd.inter_open_nonempty (Subtype.val ⁻¹' ball x δ)
        (isOpen_ball.preimage continuous_subtype_val)
        ⟨⟨x, hx⟩, mem_ball_self hδ⟩)
    have hcd' := (hlim ⟨k, ⟨d, hdc⟩⟩).cauchySeq
    rw [Metric.cauchySeq_iff] at hcd'
    obtain ⟨N₁, hN₁⟩ := hcd' (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
      (htop.eventually ((hsmooth x hx).and (hC x hx (k + 1))))
    refine ⟨δ, hδ, max N₁ N₂, fun m hm n hn y hy => ?_⟩
    have hyr : y ∈ s ∩ ball x (r x) := ⟨hy.1, ball_subset_ball (min_le_left _ _) hy.2⟩
    have hdr : (d : E) ∈ s ∩ ball x (r x) := ⟨d.2, ball_subset_ball (min_le_left _ _) hdx⟩
    have hyd : ‖y - d‖ ≤ 2 * δ := by
      have h1 := mem_ball.1 hy.2
      have h2 := mem_ball.1 (show (d : E) ∈ ball x δ from hdx)
      have := dist_triangle_right y (d : E) x
      rw [dist_eq_norm] at this
      linarith
    have hlip : ∀ i ≥ N₂, ‖iteratedFDerivWithin ℝ k (f (φ i)) s y -
        iteratedFDerivWithin ℝ k (f (φ i)) s d‖ ≤ A * (2 * δ) := fun i hi =>
      (norm_iteratedFDerivWithin_sub_le hs hu (hN₂ i hi).1
        (fun w hw => ((hN₂ i hi).2 w hw).trans (le_max_left _ _)) hyr hdr).trans
        (mul_le_mul_of_nonneg_left hyd hA0.le)
    have hm1 := hlip m (le_of_max_le_right hm)
    have hn1 := hlip n (le_of_max_le_right hn)
    have hmn := hN₁ m (le_of_max_le_left hm) n (le_of_max_le_left hn)
    rw [dist_eq_norm] at hmn
    simp only [Function.comp_apply] at hmn
    have hsmall : A * (2 * δ) ≤ ε / 4 := by
      have := mul_le_mul_of_nonneg_left (min_le_right (r x) (ε / (8 * A))) hA0.le
      have h8 : A * (ε / (8 * A)) = ε / 8 := by field_simp
      nlinarith
    rw [norm_sub_rev] at hn1
    calc ‖iteratedFDerivWithin ℝ k (f (φ m)) s y - iteratedFDerivWithin ℝ k (f (φ n)) s y‖
        = ‖(iteratedFDerivWithin ℝ k (f (φ m)) s y - iteratedFDerivWithin ℝ k (f (φ m)) s d) +
            (iteratedFDerivWithin ℝ k (f (φ m)) s d - iteratedFDerivWithin ℝ k (f (φ n)) s d) +
            (iteratedFDerivWithin ℝ k (f (φ n)) s d -
              iteratedFDerivWithin ℝ k (f (φ n)) s y)‖ := by congr 1; abel
      _ ≤ _ := norm_add₃_le
      _ < ε := by linarith
  have hpt : ∀ k, ∀ x ∈ s, ∃ p : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F,
      Tendsto (fun n => iteratedFDerivWithin ℝ k (f (φ n)) s x) atTop (𝓝 p) := by
    intro k x hx
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨δ, hδ, N, hN⟩ := hcauchy k x hx ε hε
    exact ⟨N, fun m hm n hn => by
      rw [dist_eq_norm]
      exact hN m hm n hn x ⟨hx, mem_ball_self hδ⟩⟩
  choose! p hp using hpt
  -- the limits converge locally uniformly
  have hunif : ∀ k, TendstoLocallyUniformlyOn
      (fun n => iteratedFDerivWithin ℝ k (f (φ n)) s) (p k) atTop s := by
    intro k
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    obtain ⟨δ, hδ, N, hN⟩ := hcauchy k x hx (ε / 2) (half_pos hε)
    refine ⟨s ∩ ball x δ, inter_mem_nhdsWithin _ (ball_mem_nhds x hδ),
      eventually_atTop.2 ⟨N, fun n hn y hy => ?_⟩⟩
    have h1 : Tendsto (fun m => ‖iteratedFDerivWithin ℝ k (f (φ m)) s y -
        iteratedFDerivWithin ℝ k (f (φ n)) s y‖) atTop
        (𝓝 ‖p k y - iteratedFDerivWithin ℝ k (f (φ n)) s y‖) :=
      ((hp k y hy.1).sub_const _).norm
    rw [dist_eq_norm]
    exact lt_of_le_of_lt
      (le_of_tendsto h1 (eventually_atTop.2 ⟨N, fun m hm => (hN m hm n hn y hy).le⟩))
      (half_lt_self hε)
  -- they are the derivatives of the limit
  set g : E → F := fun x => (p 0 x).curry0 with hgdef
  set P : E → FormalMultilinearSeries ℝ E F := fun x k => p k x with hPdef
  have hT : HasFTaylorSeriesUpToOn ∞ g P s := by
    refine (hasFTaylorSeriesUpToOn_top_iff' le_rfl).2 ?_
    refine ⟨fun x _ => rfl, fun k x hx => ?_⟩
    have hmem : s ∩ ball x (r x) ∈ 𝓝[s] x :=
      inter_mem_nhdsWithin _ (ball_mem_nhds x (hr x hx))
    have hbound : ∀ y ∈ s ∩ ball x (r x),
        ‖p k y - p k x - (p (k + 1) x).curryLeft (y - x)‖ ≤
          C x (k + 2) * ‖y - x‖ * ‖y - x‖ := by
      intro y hy
      have hlim' : Tendsto (fun n => ‖iteratedFDerivWithin ℝ k (f (φ n)) s y -
          iteratedFDerivWithin ℝ k (f (φ n)) s x -
          (iteratedFDerivWithin ℝ (k + 1) (f (φ n)) s x).curryLeft (y - x)‖) atTop
          (𝓝 ‖p k y - p k x - (p (k + 1) x).curryLeft (y - x)‖) := by
        refine (((hp k y hy.1).sub (hp k x hx)).sub ?_).norm
        exact ((ContinuousLinearMap.apply ℝ _ (y - x)).continuous.comp
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F).continuous).tendsto
            _ |>.comp (hp (k + 1) x hx)
      refine le_of_tendsto hlim' ?_
      filter_upwards [htop.eventually ((hsmooth x hx).and (hC x hx (k + 2)))] with n hn
      exact norm_iteratedFDerivWithin_sub_sub_le hs hu hn.1 hn.2
        ⟨hx, mem_ball_self (hr x hx)⟩ hy
    rw [hasFDerivWithinAt_iff_tendsto]
    refine squeeze_zero' (Eventually.of_forall fun y => by positivity)
      (g := fun y => |C x (k + 2)| * ‖y - x‖) ?_ ?_
    · filter_upwards [hmem] with y hy
      rcases eq_or_ne y x with h | h
      · simp [h]
      · rw [inv_mul_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 h))]
        refine (hbound y hy).trans ?_
        calc C x (k + 2) * ‖y - x‖ * ‖y - x‖ ≤ |C x (k + 2)| * ‖y - x‖ * ‖y - x‖ := by
              gcongr; exact le_abs_self _
          _ = _ := by ring
    · have h0 : Tendsto (fun y : E => |C x (k + 2)| * ‖y - x‖) (𝓝 x) (𝓝 0) := by
        simpa using (continuous_const.mul ((continuous_id.sub continuous_const).norm)).tendsto'
          (f := fun y : E => |C x (k + 2)| * ‖y - x‖) x 0 (by simp)
      exact h0.mono_left nhdsWithin_le_nhds
  have heq : ∀ k, EqOn (p k) (iteratedFDerivWithin ℝ k g s) s := fun k x hx =>
    hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast le_top) hu hx
  refine ⟨φ, g, hφ, hT.contDiffOn, ?_, fun k => (hunif k).congr_right (heq k)⟩
  have h0 := (continuousMultilinearCurryFin0 ℝ E F).lipschitz.uniformContinuous
    |>.comp_tendstoLocallyUniformlyOn (hunif 0)
  refine (h0.congr fun n x _ => ?_).congr_right fun x _ => rfl
  simp [iteratedFDerivWithin_zero_eq_comp]

end FloerAnalysis
