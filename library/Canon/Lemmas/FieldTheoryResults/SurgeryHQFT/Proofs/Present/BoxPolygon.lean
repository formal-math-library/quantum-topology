/-
A link braided with a slab about its straight crossings of the first page at rest.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Straight
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Configuration
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Present.BoxMoves
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Present.Drawing

/-!
# Braiding with the slab of the coupons at rest

A link that meets a slab about a rectangle of the first page only in straight segments across it
is made braided by an isotopy that fixes every point of a thinner slab.  The segments of the link
are blended, over a transition zone, into a smoothed polygon near it, and Alexander's moves leave
the zone at rest.

## Main results

* `FieldTheoryResults.SurgeryHQFT.monoRate_mollify`: mollifications keep rates of advance.
* `FieldTheoryResults.SurgeryHQFT.exists_straightBraid`: the braided link.
-/

open Set Function
open PolyLink Knot IsotopyExtension Braid MeasureTheory
open FieldTheoryResults.Orbifold
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

section Rate

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A differentiable curve that advances at a rate has at least this speed in the direction. -/
theorem le_inner_deriv_of_monoRate {f : ℝ → F} {w : F} {μ lo hi x : ℝ}
    (hf : DifferentiableAt ℝ f x) (h : MonoRate f w μ lo hi) (hlo : lo ≤ x) (hhi : x < hi) :
    μ ≤ ⟪deriv f x, w⟫_ℝ := by
  have hd : HasDerivAt (fun y => ⟪f y, w⟫_ℝ) ⟪deriv f x, w⟫_ℝ x := by
    simpa using hf.hasDerivAt.inner ℝ (hasDerivAt_const x w)
  refine ge_of_tendsto (x := 𝓝[>] x) ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono x fun y (hy : x < y) => hy.ne')) ?_
  filter_upwards [Ioo_mem_nhdsGT hhi] with y hy
  rw [slope_def_field, le_div_iff₀ (sub_pos.2 hy.1), ← inner_sub_left]
  exact h x y hlo hy.1.le hy.2.le

/-- The mollification of a path advances at every rate at which the path does, away from the
ends of the interval. -/
theorem monoRate_mollify [CompleteSpace F] (φ : ContDiffBump (0 : ℝ)) {q : ℝ → F}
    (hq : Continuous q) {w : F} {μ lo hi : ℝ} (h : MonoRate q w μ lo hi) :
    MonoRate (mollify φ q) w μ (lo + φ.rOut) (hi - φ.rOut) := fun a b ha hab hb => by
  have hint : ∀ z, ⟪mollify φ q z, w⟫_ℝ = ∫ t, φ.normed volume t * ⟪q (z - t), w⟫_ℝ := fun z => by
    rw [mollify_apply, real_inner_comm, ← integral_inner (integrable_mollify φ hq z)]
    congr 1
    funext t
    rw [real_inner_smul_right, real_inner_comm]
  have hI : ∀ z, Integrable (fun t => φ.normed volume t * ⟪q (z - t), w⟫_ℝ) := fun z =>
    ((integrable_mollify φ hq z).inner_const (𝕜 := ℝ) w).congr
      (Filter.Eventually.of_forall fun t => by simp only [real_inner_smul_left])
  rw [inner_sub_left, hint, hint, ← integral_sub (hI b) (hI a)]
  calc μ * (b - a) = ∫ t, φ.normed volume t * (μ * (b - a)) := by
        rw [integral_mul_const, φ.integral_normed, one_mul]
    _ ≤ _ := integral_mono ((φ.integrable_normed).mul_const _) ((hI b).sub (hI a)) fun t => ?_
  show φ.normed volume t * (μ * (b - a)) ≤
    φ.normed volume t * ⟪q (b - t), w⟫_ℝ - φ.normed volume t * ⟪q (a - t), w⟫_ℝ
  rw [← mul_sub, ← inner_sub_left]
  by_cases ht : t ∈ Metric.ball (0 : ℝ) φ.rOut
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
    have h' := h (a - t) (b - t) (by linarith) (by linarith) (by linarith)
    rw [sub_sub_sub_cancel_right] at h'
    exact mul_le_mul_of_nonneg_left h' (φ.nonneg_normed t)
  · have h0 : φ.normed volume t = 0 := by
      rw [← notMem_support, φ.support_normed_eq]
      exact ht
    rw [h0, zero_mul, zero_mul]

end Rate

variable {n g : ℕ}

/-- A slab about the rectangle is compact. -/
theorem isCompact_pageSlab (g : ℕ) (d : ℝ) : IsCompact (pageSlab g d) := by
  have hc : ∀ k : Fin 3, Continuous fun x : R3 => x k := fun k =>
    (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).continuous
  refine (Metric.isBounded_iff_subset_closedBall (0 : R3)).2
    ⟨((g : ℝ) + 2 + |d|) + |d| + (1 + |d|), fun x hx => ?_⟩ |>.isCompact_closure.of_isClosed_subset
    (((isClosed_Icc.preimage (hc 0)).inter ((isClosed_le (hc 1).abs continuous_const).inter
      (isClosed_le (hc 2).abs continuous_const)))) subset_closure
  obtain ⟨⟨h0, h0'⟩, h1, h2⟩ := hx
  have hd1 := le_abs_self d
  have hd2 := neg_abs_le d
  rw [Metric.mem_closedBall, dist_zero_right]
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have a0 : |x 0| ≤ (g : ℝ) + 2 + |d| := abs_le.2 ⟨by linarith, by linarith⟩
  calc ‖x‖ ≤ |x 0| + |x 1| + |x 2| := by
        rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        simp only [Fin.sum_univ_three, Real.norm_eq_abs]
        nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2),
          mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)),
          mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 2)),
          mul_nonneg (abs_nonneg (x 1)) (abs_nonneg (x 2))]
    _ ≤ _ := by linarith

/-- Slabs grow with the half width. -/
theorem pageSlab_mono (g : ℕ) {d d' : ℝ} (h : d ≤ d') : pageSlab g d ⊆ pageSlab g d' :=
  fun _ ⟨⟨h0, h0'⟩, h1, h2⟩ =>
    ⟨⟨by linarith, by linarith⟩, h1.trans h, h2.trans (by linarith)⟩

/-- Points near the middle plane of a slab belong to a wider one. -/
theorem mem_pageSlab_of_near {p q : R3} {d e d' : ℝ} (hd : d + e ≤ d')
    (h0 : q 0 ∈ Icc (1 - d) ((g : ℝ) + 1 + d)) (h1 : |q 1| ≤ d) (h2 : q 2 = 0)
    (hpq : ‖p - q‖ ≤ e) : p ∈ pageSlab g d' := by
  have k0 := abs_le.1 ((abs_apply_sub_le p q 0).trans hpq)
  have k1 := abs_le.1 ((abs_apply_sub_le p q 1).trans hpq)
  have k2 := abs_le.1 ((abs_apply_sub_le p q 2).trans hpq)
  have he : 0 ≤ e := (norm_nonneg _).trans hpq
  rw [h2, sub_zero] at k2
  rw [abs_le] at h1
  exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, abs_le.2 ⟨by linarith, by linarith⟩,
    abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- Weights along a link, `1` where it is near the middle of the rectangle, `0` away from it,
with a bounded rate of change. -/
theorem exists_weights (L : Knot.Link (𝓡 3) R3 n) (g : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (c i)) ∧ (∀ i, Periodic (c i) (2 * Real.pi)) ∧
      (∀ i t, c i t ∈ Icc (0 : ℝ) 1) ∧
      (∀ i t, c i t ≠ 0 → L i t 0 ∈ Icc (1 - δ / 16) ((g : ℝ) + 1 + δ / 16) ∧
        |L i t 1| ≤ δ / 16) ∧
      (∀ i t, L i t 0 ∈ Icc (1 - δ / 32) ((g : ℝ) + 1 + δ / 32) → |L i t 1| ≤ δ / 32 →
        c i t = 1) ∧
      ∃ C, 0 ≤ C ∧ ∀ i t, |deriv (c i) t| ≤ C := by
  let β₀ : ContDiffBump (((g : ℝ) + 2) / 2) := ⟨(g : ℝ) / 2 + δ / 32, (g : ℝ) / 2 + δ / 16,
    by positivity, by linarith⟩
  let β₁ : ContDiffBump (0 : ℝ) := ⟨δ / 32, δ / 16, by positivity, by linarith⟩
  let c : Fin n → ℝ → ℝ := fun i t => β₀ (L i t 0) * β₁ (L i t 1)
  have hcs : ∀ i, ContDiff ℝ ∞ (c i) := fun i =>
    (β₀.contDiff.comp ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.comp
      (L.contDiff i))).mul
      (β₁.contDiff.comp ((EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.comp
        (L.contDiff i)))
  have hcper : ∀ i, Periodic (c i) (2 * Real.pi) := fun i t => by
    simp only [c, L.periodic i t]
  refine ⟨c, hcs, hcper, fun i t =>
    ⟨mul_nonneg β₀.nonneg β₁.nonneg, mul_le_one₀ β₀.le_one β₁.nonneg β₁.le_one⟩,
    fun i t h => ?_, fun i t h0 h1 => ?_, ?_⟩
  · constructor
    · have h' : dist (L i t 0) (((g : ℝ) + 2) / 2) < (g : ℝ) / 2 + δ / 16 := by
        by_contra hn
        exact h (by simp [c, β₀.zero_of_le_dist (not_lt.1 hn)])
      rw [Real.dist_eq, abs_lt] at h'
      constructor <;> linarith
    · by_contra hn
      refine h ?_
      simp [c, β₁.zero_of_le_dist (show δ / 16 ≤ dist (L i t 1) 0 by
        rw [Real.dist_eq, sub_zero]; exact (not_le.1 hn).le)]
  · simp only [c]
    rw [β₀.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq]
      show _ ≤ (g : ℝ) / 2 + δ / 32
      rw [abs_le]
      constructor <;> linarith [h0.1, h0.2]), β₁.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact h1), one_mul]
  · have hb : ∀ i, ∃ C, ∀ t, |deriv (c i) t| ≤ C := fun i => by
      have hp : Periodic (deriv (c i)) (2 * Real.pi) := fun t => by
        rw [← deriv_comp_add_const, funext (hcper i)]
      obtain ⟨C, hC⟩ := ((hp.compact_of_continuous Real.two_pi_pos.ne'
        ((hcs i).continuous_deriv (by simp))).image continuous_abs).bddAbove
      exact ⟨C, fun t => hC ⟨_, mem_range_self t, rfl⟩⟩
    choose C hC using hb
    exact ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i t => (hC i t).trans
      ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (C j))
        (Finset.mem_univ i)))⟩

/-- Near a straight crossing the link and the smoothings of a polygon near it go up through the
page, and counterclockwise about the axis seen from the nearby points. -/
theorem rates_near (L : Knot.Link (𝓡 3) R3 n) {δ m η : ℝ} (hm : 0 < m) (hη : 0 < η)
    {q : ℝ → R3} (hqc : Continuous q) {φ : ContDiffBump (0 : ℝ)} (hφ : φ.rOut < η / 8) {i : Fin n}
    {t₀ t : ℝ}
    (hst : ∀ y ∈ Ioo (t₀ - η) (t₀ + η), L i y 0 = L i t₀ 0 ∧
      ∀ z ∈ Ioo (t₀ - η) (t₀ + η), y ≤ z → m * (z - y) ≤ L i z 1 - L i y 1)
    (hup : ∀ y z, t₀ - η / 4 ≤ y → y ≤ z → z ≤ t₀ + η / 4 →
      m / 2 * (z - y) ≤ q z 1 - q y 1 ∧ ∀ X : R3, 1 / 2 ≤ X 0 → |X 1| ≤ δ + 1 →
        1 * m / 8 * (z - y) ≤ ⟪q z - q y, quarterTurn X⟫_ℝ)
    (ht : |t - t₀| < η / 8) :
    m / 2 ≤ deriv (mollify φ q) t 1 ∧ m / 2 ≤ deriv (L i) t 1 ∧
      ∀ X : R3, 1 / 2 ≤ X 0 → |X 1| ≤ δ + 1 →
        m / 8 ≤ ⟪deriv (mollify φ q) t, quarterTurn X⟫_ℝ ∧
          m / 8 ≤ ⟪deriv (L i) t, quarterTurn X⟫_ℝ := by
  rw [abs_lt] at ht
  have hrM : ∀ {v : R3} {μ : ℝ}, MonoRate q v μ (t₀ - η / 4) (t₀ + η / 4) →
      μ ≤ ⟪deriv (mollify φ q) t, v⟫_ℝ := fun h =>
    le_inner_deriv_of_monoRate ((contDiff_mollify φ hqc).differentiable (by simp) t)
      (monoRate_mollify φ hqc h) (by linarith) (by linarith)
  have hrL : ∀ {v : R3} {μ : ℝ}, (∀ y z, y ∈ Ioo (t₀ - η) (t₀ + η) →
      z ∈ Ioo (t₀ - η) (t₀ + η) → y ≤ z → μ * (z - y) ≤ ⟪L i z - L i y, v⟫_ℝ) →
      μ ≤ ⟪deriv (L i) t, v⟫_ℝ := fun h =>
    le_inner_deriv_of_monoRate ((L.contDiff i).differentiable (by simp) t)
      (lo := t₀ - η / 4) (hi := t₀ + η / 4)
      (fun y z hy hyz hz => h y z ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hyz)
      (by linarith) (by linarith)
  have hLco : ∀ y z, y ∈ Ioo (t₀ - η) (t₀ + η) → z ∈ Ioo (t₀ - η) (t₀ + η) → y ≤ z →
      L i z 0 - L i y 0 = 0 ∧ m * (z - y) ≤ L i z 1 - L i y 1 := fun y z hy hz hyz =>
    ⟨by rw [(hst y hy).1, (hst z hz).1, sub_self], (hst y hy).2 z hz hyz⟩
  refine ⟨?_, ?_, fun X hX0 hX1 => ⟨?_, ?_⟩⟩
  · simpa [EuclideanSpace.inner_single_right] using hrM (v := EuclideanSpace.single 1 1)
      fun y z hy hyz hz => by
        simpa [EuclideanSpace.inner_single_right] using (hup y z hy hyz hz).1
  · simpa [EuclideanSpace.inner_single_right] using hrL (v := EuclideanSpace.single 1 1)
      (μ := m / 2) fun y z hy hz hyz => by
        have := (hLco y z hy hz hyz).2
        have := mul_nonneg hm.le (sub_nonneg.2 hyz)
        simpa [EuclideanSpace.inner_single_right] using (by linarith :
          m / 2 * (z - y) ≤ L i z 1 - L i y 1)
  · exact hrM fun y z hy hyz hz => by
      simpa only [one_mul] using (hup y z hy hyz hz).2 X hX0 hX1
  · refine hrL fun y z hy hz hyz => ?_
    obtain ⟨e0, e1⟩ := hLco y z hy hz hyz
    rw [inner_quarterTurn, PiLp.sub_apply, PiLp.sub_apply, e0, mul_zero, sub_zero]
    have := mul_le_mul hX0 e1 (mul_nonneg hm.le (sub_nonneg.2 hyz)) (by linarith : 0 ≤ X 0)
    linarith [mul_nonneg hm.le (sub_nonneg.2 hyz)]

/-- The velocity of a blend of two curves. -/
theorem hasDerivAt_blend {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {M L : ℝ → F}
    {w : ℝ → ℝ} {t w' : ℝ} {M' L' : F} (hM : HasDerivAt M M' t) (hL : HasDerivAt L L' t)
    (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => (1 - w s) • M s + w s • L s)
      ((1 - w t) • M' + w t • L' + w' • (L t - M t)) t :=
  (((hw.const_sub 1).smul hM).add (hw.smul hL)).congr_deriv (by module)

/-- **The blend.**  A link and a family of closed curves close to it that segments join to it are
blended by weights: if near every point of positive weight both go up at a rate, the blend is a
link, and an isotopy fixes every point of a compact set in an open set where the weight is `1`. -/
theorem exists_isotopyFixed_blend (L : Knot.Link (𝓡 3) R3 n) {M : Fin n → ℝ → R3}
    (hMs : ∀ i, ContDiff ℝ ∞ (M i)) (hMp : ∀ i, Periodic (M i) (2 * Real.pi))
    {c : Fin n → ℝ → ℝ} (hcs : ∀ i, ContDiff ℝ ∞ (c i))
    (hcp : ∀ i, Periodic (c i) (2 * Real.pi)) (hc01 : ∀ i t, c i t ∈ Icc (0 : ℝ) 1)
    {C e cf η m : ℝ} (he : 0 ≤ e) (hC : ∀ i t, |deriv (c i) t| ≤ C)
    (hML : ∀ i t, ‖L i t - M i t‖ ≤ 2 * e) (heC : C * (2 * e) < m / 2)
    (hfar : FarSep (fun i t => L i t) (η / 8) cf) (hecf : 5 * e < cf) (hη : 0 < η)
    (hseg : ∀ u ∈ Icc (0 : ℝ) 1, (∀ i t, (1 - u) • deriv (M i) t + u • deriv (L i) t ≠ 0) ∧
      ∀ i j s t, (1 - u) • M i s + u • L i s = (1 - u) • M j t + u • L j t →
        i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hrate : ∀ i t₀, c i t₀ ≠ 0 → ∀ t, |t - t₀| < η / 8 →
      m / 2 ≤ deriv (M i) t 1 ∧ m / 2 ≤ deriv (L i) t 1)
    {K U : Set R3} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hone : ∀ i t x, x ∈ U → ‖x - L i t‖ ≤ 2 * e → c i t = 1) :
    ∃ (ψ : ℝ → R3 → R3) (K₀ : Knot.Link (𝓡 3) R3 n), IsAmbientIsotopyRel ∅ ψ ∧
      (∀ u, EqOn (ψ u) id K) ∧ (∀ i t, ψ 1 (L i t) = K₀ i t) ∧
      ∀ i t, K₀ i t = (1 - c i t) • M i t + c i t • L i t := by
  let w : ℝ → Fin n → ℝ → ℝ := fun u i t => 1 - Real.smoothTransition u * (1 - c i t)
  let G : Fin n → ℝ → ℝ → R3 := fun i u t => (1 - w u i t) • M i t + w u i t • L i t
  have hw01 : ∀ u i t, w u i t ∈ Icc (0 : ℝ) 1 := fun u i t => by
    have h1 := (hc01 i t).1
    have h2 := (hc01 i t).2
    have h3 : Real.smoothTransition u * (1 - c i t) ≤ 1 * (1 - c i t) :=
      mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one u) (by linarith)
    have h4 := mul_nonneg (Real.smoothTransition.nonneg u) (sub_nonneg.2 h2)
    constructor <;> simp only [w] <;> linarith
  have hws : ∀ i, ContDiff ℝ ∞ fun y : ℝ × ℝ => w y.1 i y.2 := fun i =>
    contDiff_const.sub ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (contDiff_const.sub ((hcs i).comp contDiff_snd)))
  have hGs : ∀ i, ContDiff ℝ ∞ fun y : ℝ × ℝ => G i y.1 y.2 := fun i =>
    ((contDiff_const.sub (hws i)).smul ((hMs i).comp contDiff_snd)).add
      ((hws i).smul ((L.contDiff i).comp contDiff_snd))
  have hGp : ∀ i u, Periodic (G i u) (2 * Real.pi) := fun i u t => by
    simp only [G, w, hcp i t, hMp i t, L.periodic i t]
  have hGL : ∀ i u t, ‖G i u t - L i t‖ ≤ 2 * e := fun i u t => by
    rw [show G i u t - L i t = -((1 - w u i t) • (L i t - M i t)) by simp only [G]; module,
      norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hw01 u i t).2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hw01 u i t).1])).trans (hML i t)
  have hGd : ∀ i u t, HasDerivAt (G i u) ((1 - w u i t) • deriv (M i) t +
      w u i t • deriv (L i) t +
        (Real.smoothTransition u * deriv (c i) t) • (L i t - M i t)) t := fun i u t =>
    hasDerivAt_blend (((hMs i).differentiable (by simp)) t).hasDerivAt
      (((L.contDiff i).differentiable (by simp)) t).hasDerivAt
      ((((((hcs i).differentiable (by simp)) t).hasDerivAt.const_sub (1 : ℝ)).const_mul
        (Real.smoothTransition u)).const_sub 1 |>.congr_deriv (by ring))
  have hup : ∀ i t₀, c i t₀ ≠ 0 → ∀ u t, |t - t₀| < η / 8 → 0 < deriv (G i u) t 1 := by
    intro i t₀ h0 u t ht
    obtain ⟨hM1, hL1⟩ := hrate i t₀ h0 t ht
    have hterm : |(Real.smoothTransition u * deriv (c i) t) * (L i t - M i t) 1| ≤ C * (2 * e) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg u)]
      exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _)
        (Real.smoothTransition.le_one u)).trans (hC i t))
        (((PiLp.norm_apply_le (L i t - M i t) 1).trans (hML i t))) (abs_nonneg _)
        ((abs_nonneg _).trans (hC i t))
    rw [(hGd i u t).deriv, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    linarith [(abs_le.1 hterm).1, mul_le_mul_of_nonneg_left hM1 (sub_nonneg.2 (hw01 u i t).2),
      mul_le_mul_of_nonneg_left hL1 (hw01 u i t).1]
  have hder : ∀ i u t, deriv (G i u) t ≠ 0 := fun i u t h0 => by
    by_cases h : c i t = 0
    · rw [(hGd i u t).deriv,
        IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun s => h ▸ (hc01 i s).1),
        mul_zero, zero_smul, add_zero] at h0
      exact (hseg _ (hw01 u i t)).1 i t h0
    · have := hup i t h u t (by rw [sub_self, abs_zero]; positivity)
      rw [h0] at this
      simp at this
  have hkey : ∀ u i j s t, c i s ≠ 0 → G i u s = G j u t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun u i j s t h0 heq => by
    have hlt : ‖L i s - L j t‖ < cf := by
      have h1 := hGL i u s
      have h2 := hGL j u t
      rw [heq, norm_sub_rev] at h1
      linarith [norm_sub_le_norm_sub_add_norm_sub (L i s) (G j u t) (L j t)]
    have hno : ¬(i ≠ j ∨ ∀ k : ℤ, η / 8 ≤ |s - t - k * (2 * Real.pi)|) := fun h =>
      not_le.2 hlt (hfar i j s t h)
    push Not at hno
    obtain ⟨rfl, k, hk⟩ := hno
    refine ⟨rfl, k, ?_⟩
    rw [abs_lt] at hk
    rw [← ((hGp i u).int_mul k) t] at heq
    have hd' : ∀ τ, HasDerivAt (fun τ => G i u τ 1) (deriv (G i u) τ 1) τ := fun τ =>
      (EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt τ
        ((hGd i u τ).differentiableAt.hasDerivAt)
    have hsm : StrictMonoOn (fun τ => G i u τ 1) (Ioo (s - η / 8) (s + η / 8)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        (fun τ _ => (hd' τ).continuousAt.continuousWithinAt) fun τ hτ => ?_
      rw [interior_Ioo] at hτ
      rw [(hd' τ).deriv]
      exact hup i s h0 u τ (abs_lt.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    have := hsm.injOn (show s ∈ Ioo (s - η / 8) (s + η / 8) from ⟨by linarith, by linarith⟩)
      (show t + k * (2 * Real.pi) ∈ Ioo (s - η / 8) (s + η / 8) from
        ⟨by linarith, by linarith⟩) (congrArg (fun p : R3 => p 1) heq)
    linarith
  have hinj : ∀ u i j s t, G i u s = G j u t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro u i j s t heq
    by_cases hi : c i s = 0
    · by_cases hj : c j t = 0
      · refine (hseg _ (hw01 u i s)).2 i j s t ?_
        simp only [G, w, hi, hj] at heq ⊢
        exact heq
      · obtain ⟨h, k, hk⟩ := hkey u j i t s hj heq.symm
        exact ⟨h.symm, -k, by push_cast; linarith⟩
    · exact hkey u i j s t hi heq
  obtain ⟨ψ, hψ, hψK, hψ1⟩ := exists_isotopyFixed_of_closedFamily hK hU hKU hGs hGp hinj hder
    (fun i u t ht s => by simp [G, w, hone i t _ ht (hGL i u t)])
  have hG1 : ∀ i t, G i 1 t = (1 - c i t) • M i t + c i t • L i t := fun i t => by simp [G, w]
  have hG0 : ∀ i t, G i 0 t = L i t := fun i t => by simp [G, w, Real.smoothTransition.zero]
  let γ : Fin n → ℝ → R3 := fun i => G i 1
  have hγs : ∀ i, ContDiff ℝ ∞ (γ i) := fun i =>
    (hGs i).comp (f := fun t => ((1 : ℝ), t)) (contDiff_const.prodMk contDiff_id)
  have hγp : ∀ i, Periodic (γ i) (2 * Real.pi) := fun i => hGp i 1
  have hγd : ∀ i t, deriv (γ i) t ≠ 0 := fun i t => hder i 1 t
  have hγi : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := hinj 1
  let K₀ := Knot.Link.ofContDiff γ hγs hγp hγd hγi
  have hK₀ : ∀ i t, K₀ i t = G i 1 t := fun _ _ => rfl
  exact ⟨ψ, K₀, hψ, hψK, fun i t => by rw [hK₀, ← hψ1, hG0], fun i t => by rw [hK₀, hG1]⟩

/-- **Braiding with a slab at rest.**  A link that meets a slab about the rectangle of `g` unit
squares only in straight segments across it is made braided by an isotopy that fixes every point
of a thinner slab; the braided link meets this slab only in the segments. -/
theorem exists_straightBraid (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {d : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1 / 2)
    (hL : ∀ i t, L i t ∈ pageSlab g d →
      L i t 2 = 0 ∧ (∃ j : Fin g, L i t 0 = (g : ℝ) + 1 / 2 - (j : ℕ)) ∧ 0 < deriv (L i) t 1) :
    ∃ (H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      IsAmbientIsotopyRel ∅ H ∧ (∀ i t, H 1 (L i t) = K i t) ∧ IsBraided K ∧
      (∀ u, EqOn (H u) id (pageSlab g (d / 256))) ∧
      ∀ i t, K i t ∈ pageSlab g (d / 256) →
        K i t 2 = 0 ∧ ∃ j : Fin g, K i t 0 = (g : ℝ) + 1 / 2 - (j : ℕ) := by
  set δ := d / 2 with hδdef
  have hδ : 0 < δ := half_pos hd
  set x : Fin g → ℝ := fun j => (g : ℝ) + 1 / 2 - (j : ℕ) with hxdef
  have hx : ∀ j : Fin g, (1 : ℝ) < x j := fun j => by
    have : ((j : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
    simp only [hxdef]
    linarith
  have hSc : IsCompact (pageSlab g (d / 256)) := isCompact_pageSlab g _
  -- the column
  obtain ⟨L₁, hcol, -, -, hcolK, -⟩ := exists_isotopy_offColumn L (a := 1) (b := (g : ℝ) + 1)
    (h := 1 / 2 + δ) (by linarith [Nat.cast_nonneg (α := ℝ) g]) (by linarith) hδ x
    (fun i t h0 h1 h2 => hL i t ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, h1.trans (by linarith),
      h2.trans (by linarith)⟩) isClosed_empty (empty_subset _) (fun _ => notMem_empty _)
  obtain ⟨ψ₁, hψ₁, hψ₁S, hψ₁L⟩ := hcolK _ hSc fun p hp => hp.2.2.trans_lt (by linarith)
  obtain ⟨m, hm, η, hη, hst⟩ := exists_straight_near L₁ hδ x hcol
  obtain ⟨cf, hcf, hfar⟩ := exists_farSep (K := Unit) (fun _ i t => L₁ i t)
    (fun i => ((L₁.contDiff i).continuous).comp continuous_snd) (fun _ i => L₁.periodic i)
    (fun _ i j s t he => L₁.injective he) (show 0 < η / 8 by positivity)
  obtain ⟨c, hcs, hcp, hc01, hsupp, hone, C, hC0, hC⟩ := exists_weights L₁ g hδ
  obtain ⟨R, hR0, hR⟩ : ∃ R, 0 ≤ R ∧ ∀ i t, ‖L₁ i t‖ ≤ R := by
    obtain ⟨R, hR⟩ := ((isCompact_iUnion fun i => (L₁.periodic i).compact_of_continuous
      Real.two_pi_pos.ne' (L₁.contDiff i).continuous).image continuous_norm).bddAbove
    exact ⟨|R|, abs_nonneg R, fun i t => le_trans (hR ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩)
      (le_abs_self R)⟩
  have hsmall : ∀ {l : ℝ}, 0 < l → ∀ᶠ e in 𝓝[>] (0 : ℝ), e < l := fun hl =>
    nhdsWithin_le_nhds (Iio_mem_nhds hl)
  obtain ⟨e, he, heδ, hecf, heC⟩ :=
    (eventually_mem_nhdsWithin.and ((hsmall (show 0 < δ / 128 by positivity)).and
      ((hsmall (show 0 < cf / 5 by positivity)).and
        (hsmall (show 0 < m / 8 / (2 * C * (R + 1) + 1) by positivity))))).exists
  rw [mem_Ioi] at he
  rw [lt_div_iff₀ (by positivity)] at heC
  have heC' : C * (2 * e) ≤ C * (2 * e) * (R + 1) := le_mul_of_one_le_right (by positivity)
    (by linarith)
  -- the polygon, braided with the transition zone at rest
  obtain ⟨P, Bk, γ, q, hq, hE, hG, hnear, hneg, hup, ρ, hρ, ε₂, hε₂, hsegm⟩ :=
    exists_nearPolygon L₁ one_pos hδ hm hη he (by linarith) x hx hcol hst
  have hKbQ : pageSlab g (δ / 10) ⊆ interior (pageSlab g (δ / 8)) := fun p ⟨⟨h0, h0'⟩, h1, h2⟩ => by
    rw [mem_interior_iff_mem_nhds]
    have hc : ∀ k : Fin 3, Continuous fun x : R3 => x k := fun k =>
      (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).continuous
    filter_upwards [((isOpen_Ioo.preimage (hc 0)).inter
      ((isOpen_lt (hc 1).abs continuous_const).inter (isOpen_lt (hc 2).abs continuous_const))
      ).mem_nhds (show p ∈ (fun x : R3 => x 0) ⁻¹' Ioo (1 - δ / 8) ((g : ℝ) + 1 + δ / 8) ∩
        ({x : R3 | |x 1| < δ / 8} ∩ {x : R3 | |x 2| < 1 / 2 + δ / 8}) from
        ⟨⟨by linarith, by linarith⟩, show |p 1| < _ by linarith, show |p 2| < _ by linarith⟩)]
      with y hy
    exact ⟨Ioo_subset_Icc_self hy.1, hy.2.1.le, hy.2.2.le⟩
  obtain ⟨P', Bk', γ', q', hq', -, hpos', -, η₁, hη₁, hψb⟩ :=
    exists_fixedEquiv_braided (isCompact_pageSlab g _) hKbQ (isCompact_pageSlab g _) hE hG
      (fun E hE' hcr p hp y hy hpy => by
        have hlt := hneg E hE' hcr p hp (by rw [hpy.1]; exact hy.1)
        rw [hpy.2] at hlt
        linarith [hy.2.1]) hq
  obtain ⟨ρ₁, hρ₁, ε₁, hε₁, hang⟩ := hq'.exists_pos_angular hpos'
  obtain ⟨η₂, hη₂, hmoll⟩ := exists_forall_norm_mollify_sub_le (fun i => hq.continuous i)
    hq.periodic (lt_min he hε₂)
  obtain ⟨η₃, hη₃, hmoll'⟩ := exists_forall_norm_mollify_sub_le (fun i => hq'.continuous i)
    hq'.periodic hε₁
  obtain ⟨φ, hφ⟩ : ∃ φ : ContDiffBump (0 : ℝ),
      φ.rOut < min (min η₁ η₂) (min (min η₃ ρ) (min ρ₁ (η / 8))) := by
    have hm₀ : 0 < min (min η₁ η₂) (min (min η₃ ρ) (min ρ₁ (η / 8))) := by positivity
    exact ⟨⟨_ / 4, _ / 2, div_pos hm₀ four_pos, by linarith⟩, half_lt_self hm₀⟩
  simp only [lt_min_iff] at hφ
  obtain ⟨⟨hφ₁, hφ₂⟩, ⟨hφ₃, hφρ⟩, hφρ₁, hφη⟩ := hφ
  obtain ⟨ψb, hψbi, hψbK, hψb1⟩ := hψb φ hφ₁
  have hMs : ∀ i, ContDiff ℝ ∞ (mollify φ (q i)) := fun i => contDiff_mollify φ (hq.continuous i)
  have hML : ∀ i t, ‖L₁ i t - mollify φ (q i) t‖ ≤ 2 * e := fun i t => by
    have h1 := hnear i t
    have h2 := (hmoll φ hφ₂.le i t).trans (min_le_left _ _)
    rw [norm_sub_rev] at h1 h2
    linarith [norm_sub_le_norm_sub_add_norm_sub (L₁ i t) (q i t) (mollify φ (q i) t)]
  have hrate : ∀ i t₀, c i t₀ ≠ 0 → ∀ t, |t - t₀| < η / 8 → _ := fun i t₀ h0 t ht => by
    obtain ⟨⟨h0, h0'⟩, h1⟩ := hsupp i t₀ h0
    exact rates_near L₁ hm hη (hq.continuous i) hφη
      (fun y hy => ⟨(hst i t₀ ⟨by linarith, by linarith⟩ (h1.trans (by linarith)) y hy).2.2.1,
        (hst i t₀ ⟨by linarith, by linarith⟩ (h1.trans (by linarith)) y hy).2.2.2⟩)
      (hup i t₀ ⟨by linarith, by linarith⟩ (h1.trans (by linarith))) ht
  set U : Set R3 := {p | p 0 ∈ Ioo (1 - δ / 64) ((g : ℝ) + 1 + δ / 64) ∧ |p 1| < δ / 64 ∧
    |p 2| < 1 / 2 + δ}
  have hUo : IsOpen U := by
    have hc : ∀ k : Fin 3, Continuous fun x : R3 => x k := fun k =>
      (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).continuous
    exact (isOpen_Ioo.preimage (hc 0)).inter
      ((isOpen_lt (hc 1).abs continuous_const).inter (isOpen_lt (hc 2).abs continuous_const))
  have honeU : ∀ i t p, p 0 ∈ Icc (1 - δ / 64) ((g : ℝ) + 1 + δ / 64) → |p 1| ≤ δ / 64 →
      ‖p - L₁ i t‖ ≤ 2 * e → c i t = 1 := fun i t p h0 h1 hp => by
    have k0 := abs_le.1 ((abs_apply_sub_le p (L₁ i t) 0).trans hp)
    have k1 := abs_le.1 ((abs_apply_sub_le p (L₁ i t) 1).trans hp)
    rw [abs_le] at h1
    exact hone i t ⟨by linarith [h0.1], by linarith [h0.2]⟩
      (abs_le.2 ⟨by linarith, by linarith⟩)
  obtain ⟨ψg, K₀, hψg, hψgS, hψg1, hK₀⟩ := exists_isotopyFixed_blend L₁ hMs
    (fun i => periodic_mollify φ (hq.periodic i)) hcs hcp hc01 he.le hC hML (by linarith)
    (hfar ()) (by linarith) hη
    (hsegm _ (fun i => (hMs i).differentiable (by simp))
      (fun i => periodic_mollify φ (hq.periodic i))
      (isNear_mollify φ (fun i => hq.continuous i) hφρ
        fun i t => (hmoll φ hφ₂.le i t).trans (min_le_right _ _)))
    (fun i t₀ h0 t ht => ⟨(hrate i t₀ h0 t ht).1, (hrate i t₀ h0 t ht).2.1⟩) hSc hUo
    (fun p ⟨⟨h0, h0'⟩, h1, h2⟩ => ⟨⟨by linarith, by linarith⟩, h1.trans_lt (by linarith),
      h2.trans_lt (by linarith)⟩)
    fun i t p hp => honeU i t p (Ioo_subset_Icc_self hp.1) hp.2.1.le
  have hKL : ∀ i t, ‖K₀ i t - L₁ i t‖ ≤ 2 * e := fun i t => by
    rw [hK₀, show (1 - c i t) • mollify φ (q i) t + c i t • L₁ i t - L₁ i t =
      -((1 - c i t) • (L₁ i t - mollify φ (q i) t)) by module, norm_neg, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.2 (hc01 i t).2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hc01 i t).1])).trans (hML i t)
  obtain ⟨D, hD⟩ := exists_diffeomorph_of_isotopy hψbi
  have hK₁ : ∀ i t, K₀.mapDiffeo D i t = ψb 1 (K₀ i t) := fun i t => by
    rw [Knot.Link.mapDiffeo_apply, hD]
  have hfixed : ∀ i t, c i t ≠ 0 → ψb 1 (K₀ i t) = K₀ i t ∧
      mollify φ (q' i) t = mollify φ (q i) t := fun i t h => by
    obtain ⟨⟨h0, h0'⟩, h1⟩ := hsupp i t h
    obtain ⟨h2, -⟩ := hcol i t ⟨by linarith, by linarith⟩ (h1.trans (by linarith))
    refine ⟨hψbK 1 (mem_pageSlab_of_near (d := δ / 16) (e := 2 * e) (by linarith)
      ⟨h0, h0'⟩ h1 h2 (hKL i t)), ?_⟩
    rw [← hψb1]
    exact hψbK 1 (mem_pageSlab_of_near (d := δ / 16) (e := 2 * e) (by linarith)
      ⟨h0, h0'⟩ h1 h2 (by rw [norm_sub_rev]; exact hML i t))
  refine ⟨fun u p => ψb u (ψg u (ψ₁ u p)), K₀.mapDiffeo D, (hψ₁.comp hψg).comp hψbi,
    fun i t => ?_, fun i t => ?_, fun u p hp => ?_, fun i t ht => ?_⟩
  · simp only
    rw [hψ₁L, hK₁, hψg1]
  · -- the blend is braided
    have hcd := (((hcs i).differentiable (by simp)) t).hasDerivAt
    by_cases h : c i t = 0
    · have hev : (K₀.mapDiffeo D i : ℝ → R3) = fun s =>
          (1 - c i s) • mollify φ (q' i) s + c i s • L₁ i s := funext fun s => by
        by_cases hs : c i s = 0
        · rw [hK₁, hK₀, hs]
          simp [hψb1]
        · rw [hK₁, (hfixed i s hs).1, (hfixed i s hs).2, hK₀]
      rw [IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun s => h ▸ (hc01 i s).1)] at hcd
      rw [hev, (hasDerivAt_blend
        (((contDiff_mollify φ (hq'.continuous i)).differentiable (by simp)) t).hasDerivAt
        (((L₁.contDiff i).differentiable (by simp)) t).hasDerivAt hcd).deriv]
      simpa [h] using hang _ (isNear_mollify φ (fun i => hq'.continuous i) hφρ₁
        fun i t => hmoll' φ hφ₃.le i t) i t
    · have hev : (K₀.mapDiffeo D i : ℝ → R3) =ᶠ[𝓝 t] fun s =>
          (1 - c i s) • mollify φ (q i) s + c i s • L₁ i s := by
        filter_upwards [(hcs i).continuous.continuousAt.eventually_ne h] with s hs
        rw [hK₁, (hfixed i s hs).1, hK₀]
      rw [hev.deriv_eq, hev.eq_of_nhds, (hasDerivAt_blend
        (((hMs i).differentiable (by simp)) t).hasDerivAt
        (((L₁.contDiff i).differentiable (by simp)) t).hasDerivAt hcd).deriv, ← hK₀,
        ← inner_quarterTurn]
      obtain ⟨⟨h0, h0'⟩, h1⟩ := hsupp i t h
      have k0 := abs_le.1 ((abs_apply_sub_le (K₀ i t) (L₁ i t) 0).trans (hKL i t))
      have k1 := abs_le.1 ((abs_apply_sub_le (K₀ i t) (L₁ i t) 1).trans (hKL i t))
      rw [abs_le] at h1
      obtain ⟨hXM, hXL⟩ := (hrate i t h t (by rw [sub_self, abs_zero]; positivity)).2.2
        (K₀ i t) (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)
      have hnorm : ‖quarterTurn (K₀ i t)‖ ≤ R + 1 :=
        (norm_quarterTurn_le _).trans (by
          linarith [norm_le_norm_add_norm_sub' (K₀ i t) (L₁ i t), hR i t, hKL i t])
      have hterm : |⟪deriv (c i) t • (L₁ i t - mollify φ (q i) t), quarterTurn (K₀ i t)⟫_ℝ| ≤
          C * (2 * e) * (R + 1) := by
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ hnorm (norm_nonneg _)
          (by positivity))
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hC i t) (hML i t) (norm_nonneg _) hC0
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      linarith [mul_le_mul_of_nonneg_left hXM (sub_nonneg.2 (hc01 i t).2),
        mul_le_mul_of_nonneg_left hXL (hc01 i t).1, (abs_le.1 hterm).1]
  · simp only
    rw [hψ₁S u hp, id_eq, hψgS u hp, id_eq, hψbK u (pageSlab_mono g (by linarith) hp)]
    rfl
  · -- meeting the slab
    rw [hK₁] at ht ⊢
    have hfx : ψb 1 (ψb 1 (K₀ i t)) = ψb 1 (K₀ i t) :=
      hψbK 1 (pageSlab_mono g (by linarith) ht)
    obtain ⟨⟨Ki, -, hl, -⟩, -⟩ := hψbi.2.2 1
    have e1 : ψb 1 (K₀ i t) = K₀ i t := by
      have := congrArg Ki hfx
      rwa [hl, hl] at this
    rw [e1] at ht ⊢
    obtain ⟨⟨h0, h0'⟩, h1, -⟩ := ht
    have e2 : K₀ i t = L₁ i t := by
      rw [hK₀, honeU i t _ ⟨by linarith, by linarith⟩ (h1.trans (by linarith)) (hKL i t)]
      simp
    rw [e2] at h0 h0' h1 ⊢
    obtain ⟨h2, hj, -⟩ := hcol i t ⟨by linarith, by linarith⟩ (h1.trans (by linarith))
    exact ⟨h2, hj⟩

end FieldTheoryResults.SurgeryHQFT

end
