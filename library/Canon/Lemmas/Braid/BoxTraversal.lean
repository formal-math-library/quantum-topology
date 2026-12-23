import Canon.Lemmas.Braid.ShortCircuitDiagram
import Canon.Lemmas.Braid.SmoothMotion
import Canon.Lemmas.Braid.StrandTraversal
import Canon.Lemmas.Knot.OneBridge

/-!
# A knot that meets the box of the braids in a geometric braid

Let a knot meet the box of the braids on `n` strands exactly in the geometric braid of a word; no
assumption is made on the knot outside the box. This file collects the local facts on the
parameters at which the knot is in the box: near such a parameter the knot stays on the same
strand while it is in the box, its height has a non-vanishing derivative there, and the knot is
not contained in the box.

## Main results

* `Braid.BoxTraversal.eventually_eq_point`: near a parameter at which the knot is on the strand
  `k`, it is on the strand `k` whenever it is in the box.
* `Braid.BoxTraversal.deriv_height_ne_zero`: the derivative of the height of the knot does not
  vanish at the parameters at which the knot is in the box.
* `Braid.BoxTraversal.exists_notMem_box`: the knot leaves the box.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Braid

namespace BoxTraversal

open Traversal

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A parameter at which the knot is in the box is on a strand. -/
theorem exists_eq_point (hbox : K.carrier ∩ braidBox n = geometricBraid w) {t : ℝ}
    (ht : K 0 t ∈ braidBox n) :
    ∃ k : Fin n, K 0 t = point w k (1 - K 0 t 2) ∧ 0 ≤ 1 - K 0 t 2 ∧ 1 - K 0 t 2 ≤ 1 := by
  have hmem : K 0 t ∈ geometricBraid w := by
    rw [← hbox]
    exact ⟨mem_iUnion.2 ⟨0, t, rfl⟩, ht⟩
  exact eq_point_of_mem_geometricBraid hmem

/-- The points of the strands between the top and the bottom lie in the box. -/
theorem point_mem_braidBox (w : List (Fin (n - 1) × Bool)) (k : Fin n) {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ 1) : point w k s ∈ braidBox n := by
  have hre := strand_re_mem w k (w.length * s)
  have him := abs_le.1 (strand_abs_im_le w k (w.length * s))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [point_apply_zero]; linarith [hre.1]
  · rw [point_apply_zero]; linarith [hre.2]
  · rw [point_apply_one]; linarith [him.1]
  · rw [point_apply_one]; linarith [him.2]
  · rw [point_apply_two]; linarith
  · rw [point_apply_two]; linarith

/-- Distinct strands keep a positive distance from one another at every depth. -/
theorem exists_pos_le_dist (w : List (Fin (n - 1) × Bool)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s : ℝ) (i j : Fin n), i ≠ j → δ ≤ dist (point w i s) (point w j s) := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_le_norm_sub (n := n)
    (f := fun k s => strand w k (w.length * s))
    (fun k => (contDiff_strand w k).continuous.comp (continuous_const.mul continuous_id))
    (fun k s hs => by
      have hN : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
      rw [strand_of_nonpos w k (mul_nonpos_of_nonneg_of_nonpos hN hs), mul_zero, strand_zero])
    (fun k s hs => by
      have hN : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
      rw [strand_of_length_le w k (by nlinarith), strand_of_length_le w k (by linarith)])
    (fun s => strand_injective w _)
  refine ⟨δ, hδ, fun s i j hij => (h s i j hij).trans ?_⟩
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three, Complex.norm_eq_sqrt_sq_add_sq]
  refine Real.sqrt_le_sqrt ?_
  simp only [point_apply_zero, point_apply_one, point_apply_two, Complex.sub_re, Complex.sub_im,
    Real.dist_eq, sq_abs, sub_self, abs_zero]
  nlinarith [sq_nonneg (0 : ℝ)]

/-- The depth of the knot is a continuous function of the parameter. -/
theorem continuous_depth
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    Continuous fun t => 1 - K 0 t 2 :=
  continuous_const.sub ((continuous_coord 2).comp (continuous_knot K))

/-- **The knot stays on its strand.** Near a parameter at which the knot is on the strand `k`, it
is on the strand `k` at every parameter at which it is in the box. -/
theorem eventually_eq_point (hbox : K.carrier ∩ braidBox n = geometricBraid w) {t₀ : ℝ}
    {k : Fin n} (h : K 0 t₀ = point w k (1 - K 0 t₀ 2)) :
    ∀ᶠ t in 𝓝 t₀, K 0 t ∈ braidBox n → K 0 t = point w k (1 - K 0 t 2) := by
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_le_dist w
  have hg : Continuous fun t => dist (K 0 t) (point w k (1 - K 0 t 2)) :=
    (continuous_knot K).dist ((continuous_point w k).comp (continuous_depth K))
  have h0 : dist (K 0 t₀) (point w k (1 - K 0 t₀ 2)) < δ := by
    rw [← h, dist_self]
    exact hδ
  filter_upwards [hg.continuousAt.eventually (gt_mem_nhds h0)] with t ht hin
  obtain ⟨k', hk', -, -⟩ := exists_eq_point hbox hin
  by_cases hkk : k' = k
  · rw [← hkk]
    exact hk'
  · exfalso
    have := hsep (1 - K 0 t 2) k' k hkk
    rw [← hk'] at this
    exact absurd ht (not_lt.2 this)

/-- Near a parameter at which the knot is on the strand `k` or on the vertical line through one of
its ends, it is on the strand `k` at every parameter at which its height is strictly between the
bottom and the top of the box. -/
theorem eventually_eq_point_of_depth (hbox : K.carrier ∩ braidBox n = geometricBraid w) {t₀ : ℝ}
    {k : Fin n} (h : K 0 t₀ = point w k (1 - K 0 t₀ 2)) :
    ∀ᶠ t in 𝓝 t₀, 0 < 1 - K 0 t 2 → 1 - K 0 t 2 < 1 → K 0 t = point w k (1 - K 0 t 2) := by
  have hre := strand_re_mem w k (w.length * (1 - K 0 t₀ 2))
  have him := abs_le.1 (strand_abs_im_le w k (w.length * (1 - K 0 t₀ 2)))
  have h0 : K 0 t₀ 0 = (strand w k (w.length * (1 - K 0 t₀ 2))).re := by
    conv_lhs => rw [h]
    rfl
  have h1 : K 0 t₀ 1 = (strand w k (w.length * (1 - K 0 t₀ 2))).im := by
    conv_lhs => rw [h]
    rfl
  have hc0 : Continuous fun t => K 0 t 0 := (continuous_coord 0).comp (continuous_knot K)
  have hc1 : Continuous fun t => K 0 t 1 := (continuous_coord 1).comp (continuous_knot K)
  have e1 : ∀ᶠ t in 𝓝 t₀, -1 / 2 < K 0 t 0 :=
    hc0.continuousAt.eventually (lt_mem_nhds (by
      show (-1 / 2 : ℝ) < K 0 t₀ 0
      rw [h0]; linarith [hre.1]))
  have e2 : ∀ᶠ t in 𝓝 t₀, K 0 t 0 < (n : ℝ) - 1 / 2 :=
    hc0.continuousAt.eventually (gt_mem_nhds (by
      show K 0 t₀ 0 < (n : ℝ) - 1 / 2
      rw [h0]; linarith [hre.2]))
  have e3 : ∀ᶠ t in 𝓝 t₀, -1 < K 0 t 1 :=
    hc1.continuousAt.eventually (lt_mem_nhds (by
      show (-1 : ℝ) < K 0 t₀ 1
      rw [h1]; linarith [him.1]))
  have e4 : ∀ᶠ t in 𝓝 t₀, K 0 t 1 < 1 :=
    hc1.continuousAt.eventually (gt_mem_nhds (by
      show K 0 t₀ 1 < (1 : ℝ)
      rw [h1]; linarith [him.2]))
  filter_upwards [e1, e2, e3, e4, eventually_eq_point hbox h] with t h1 h2 h3 h4 h5 hd0 hd1
  exact h5 ⟨h1.le, h2.le, h3.le, h4.le, by linarith, by linarith⟩

/-- Near a parameter at which the knot is in the box, strictly between the top and the bottom, the
knot is in the box. -/
theorem eventually_mem_box (hbox : K.carrier ∩ braidBox n = geometricBraid w) {t₀ : ℝ}
    (hin : K 0 t₀ ∈ braidBox n) (h0 : 0 < 1 - K 0 t₀ 2) (h1 : 1 - K 0 t₀ 2 < 1) :
    ∀ᶠ t in 𝓝 t₀, K 0 t ∈ braidBox n := by
  obtain ⟨k, hk, -, -⟩ := exists_eq_point hbox hin
  have hopen : K 0 t₀ ∈ openBox n := by
    rw [hk]
    exact point_mem_openBox w k h0 h1
  filter_upwards [(continuous_knot K).continuousAt.eventually
    ((isOpen_openBox n).mem_nhds hopen)] with t ht
  exact openBox_subset n ht

/-- Arbitrarily near a parameter at which the knot is on the strand `k` in the box there are other
parameters at which the knot is on the strand `k`. -/
theorem frequently_eq_point (hbox : K.carrier ∩ braidBox n = geometricBraid w) {t₀ : ℝ}
    {k : Fin n} (h : K 0 t₀ = point w k (1 - K 0 t₀ 2)) (h0 : 0 ≤ 1 - K 0 t₀ 2)
    (h1 : 1 - K 0 t₀ 2 ≤ 1) :
    ∃ᶠ t in 𝓝[≠] t₀, K 0 t = point w k (1 - K 0 t 2) := by
  by_cases hint : 0 < 1 - K 0 t₀ 2 ∧ 1 - K 0 t₀ 2 < 1
  · have hin : K 0 t₀ ∈ braidBox n := by
      rw [h]
      exact point_mem_braidBox w k h0 h1
    have hev : ∀ᶠ t in 𝓝 t₀, K 0 t = point w k (1 - K 0 t 2) := by
      filter_upwards [eventually_mem_box hbox hin hint.1 hint.2, eventually_eq_point hbox h]
        with t ht1 ht2
      exact ht2 ht1
    exact (hev.filter_mono nhdsWithin_le_nhds).frequently
  · have he : 1 - K 0 t₀ 2 = 0 ∨ 1 - K 0 t₀ 2 = 1 := by
      by_contra hne
      rw [not_or] at hne
      exact hint ⟨lt_of_le_of_ne h0 (Ne.symm hne.1), lt_of_le_of_ne h1 hne.2⟩
    rw [(nhdsWithin_hasBasis Metric.nhds_basis_ball _).frequently_iff]
    intro η hη
    obtain ⟨u, s, hu, hs0, hs1, hus⟩ := exists_near_param hbox k he h hη
    have hdepth : 1 - K 0 u 2 = s := by
      rw [hus, point_apply_two]
      ring
    refine ⟨u, ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      exact hu
    · rintro rfl
      rw [hdepth] at he
      rcases he with he | he <;> linarith
    · rw [hdepth]
      exact hus

/-- **The height of the knot along a strand.** At a parameter at which the knot is in the box, the
derivative of its height does not vanish. -/
theorem deriv_height_ne_zero (hbox : K.carrier ∩ braidBox n = geometricBraid w) {t₀ : ℝ}
    (hin : K 0 t₀ ∈ braidBox n) : deriv (fun t => K 0 t 2) t₀ ≠ 0 := by
  intro hz
  obtain ⟨k, hk, h0, h1⟩ := exists_eq_point hbox hin
  have hh : HasDerivAt (fun t => 1 - K 0 t 2) (0 : ℝ) t₀ := by
    have := (hasDerivAt_coord K 2 t₀).const_sub 1
    rwa [hz, neg_zero] at this
  have hp : HasDerivAt (point w k) (deriv (point w k) (1 - K 0 t₀ 2)) (1 - K 0 t₀ 2) :=
    ((contDiff_point w k).differentiable (by simp) _).hasDerivAt
  have hφ : HasDerivAt (fun t => point w k (1 - K 0 t 2)) (0 : EuclideanSpace ℝ (Fin 3)) t₀ := by
    have := hp.scomp t₀ hh
    rwa [zero_smul] at this
  have hK : HasDerivAt (K 0) (deriv (K 0) t₀) t₀ :=
    ((K.contDiff 0).differentiable (by simp) t₀).hasDerivAt
  have hg := hK.sub hφ
  rw [sub_zero] at hg
  have hslope := hasDerivAt_iff_tendsto_slope.1 hg
  have hfreq : ∃ᶠ t in 𝓝[≠] t₀,
      slope (fun t => K 0 t - point w k (1 - K 0 t 2)) t₀ t = (0 : EuclideanSpace ℝ (Fin 3)) := by
    refine (frequently_eq_point hbox hk h0 h1).mono fun t ht => ?_
    rw [slope_def_module]
    simp only
    rw [← ht, ← hk, sub_self, sub_self, sub_zero, smul_zero]
  have : deriv (K 0) t₀ = 0 :=
    tendsto_nhds_unique_of_frequently_eq hslope tendsto_const_nhds hfreq
  exact K.deriv_ne_zero 0 t₀ this

/-- **The knot leaves the box.** A knot that meets the box in a geometric braid is not contained
in the box. -/
theorem exists_notMem_box (hbox : K.carrier ∩ braidBox n = geometricBraid w) :
    ∃ t, K 0 t ∉ braidBox n := by
  by_contra hall
  rw [not_exists] at hall
  have hall : ∀ t, K 0 t ∈ braidBox n := fun t => not_not.1 (hall t)
  have hc : Continuous fun t => K 0 t 2 := (continuous_coord 2).comp (continuous_knot K)
  obtain ⟨t₁, -, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 Real.two_pi_pos.le) hc.continuousOn
  have hglob : ∀ t, K 0 t 2 ≤ K 0 t₁ 2 := by
    intro t
    obtain ⟨t', ht', he⟩ := (K.periodic 0).exists_mem_Ico₀ Real.two_pi_pos t
    have : K 0 t' 2 ≤ K 0 t₁ 2 := hmax (Ico_subset_Icc_self ht')
    rw [he]
    exact this
  have hloc : IsLocalMax (fun t => K 0 t 2) t₁ := Filter.Eventually.of_forall hglob
  exact deriv_height_ne_zero hbox (hall t₁) hloc.deriv_eq_zero

end BoxTraversal

end Braid
