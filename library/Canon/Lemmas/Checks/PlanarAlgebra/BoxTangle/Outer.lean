/-
Planar tangles near the upper and the lower edge of the standard box.
-/
import Canon.Lemmas.AnnularIsotopy.AnnulusMarks
import Canon.Lemmas.BordismPresentation.Model.PlaneSmale.Shear
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Basic
import Canon.Lemmas.Planar.BoxCircle
import Canon.Lemmas.Planar.NetworkImage
import Canon.Lemmas.PlanarDomain.Diffeo.Isotopy
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Crossing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Planar tangles near the edges of the standard box

The strings of a planar tangle cross the upper and the lower edge of the standard box in its marked
points. An isotopy that fixes the boundary of the box makes them vertical there.

## Main results

* `Checks.BoxTangle.exists_isotopy_graphs`: near finitely many points, graphs over the height are
  carried onto other graphs.
* `Checks.BoxTangle.exists_isBoxIsotopy_vertical`: the strings of a tangle become vertical near the
  edges.
-/

open Set Filter Function Metric Topology PlanarAlgebra FurtherNotions.PlanarIsotopy
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

/-- Strings that pass through finitely many points as graphs over the height are replaced near these
points by other graphs through them. The smooth isotopy keeps the height, fixes the horizontal lines
through the points and moves only points near them. -/
theorem exists_isotopy_graphs {B : Finset ℂ} {g l : ℂ → ℝ → ℝ} (hg : ∀ p ∈ B, ContDiff ℝ ∞ (g p))
    (hl : ∀ p ∈ B, ContDiff ℝ ∞ (l p)) (hgl : ∀ p ∈ B, g p p.im = l p p.im) {U : Set ℂ}
    (hU : IsOpen U) (hBU : ∀ p ∈ B, p ∈ U) :
    ∃ K K' : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℂ => K p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => K' p.1 p.2) ∧ (∀ s, LeftInverse (K' s) (K s)) ∧
      (∀ s, LeftInverse (K s) (K' s)) ∧ (∀ z, K 0 z = z) ∧ (∀ s z, (K s z).im = z.im) ∧
      (∀ s z, ∀ p ∈ B, z.im = p.im → K s z = z) ∧ (∀ s, ∀ z ∉ U, K s z = z) ∧
      ∀ p ∈ B, ∀ᶠ z in 𝓝 p, K 1 z = z + ((l p z.im - g p z.im : ℝ) : ℂ) := by
  -- a common size of the neighbourhoods of the points
  obtain ⟨ε, ⟨⟨hεU, hεB⟩, hεim⟩, hε⟩ : ∃ ε : ℝ, (((∀ p ∈ B, closedBall p (2 * ε) ⊆ U) ∧
      ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 4 * ε < ‖p - q‖) ∧
      ∀ p ∈ B, ∀ q ∈ B, p.im ≠ q.im → ε < |p.im - q.im|) ∧ 0 < ε := by
    have h1 : ∀ a : ℝ, Tendsto (fun ε : ℝ => a * ε) (𝓝[>] 0) (𝓝 0) := fun a =>
      ((continuous_const_mul a).tendsto' _ _ (mul_zero a)).mono_left nhdsWithin_le_nhds
    have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p ∈ B, closedBall p (2 * ε) ⊆ U :=
      (Finset.eventually_all _).2 fun p hp => ((tendsto_closedBall_smallSets _).comp
        (h1 2)).eventually (eventually_smallSets_subset.2 (hU.mem_nhds (hBU p hp)))
    have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 4 * ε < ‖p - q‖ :=
      (Finset.eventually_all _).2 fun p _ => (Finset.eventually_all _).2 fun q _ =>
        eventually_imp_distrib_left.2 fun hpq =>
          (h1 4).eventually_lt_const (norm_pos_iff.2 (sub_ne_zero.2 hpq))
    have h4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p ∈ B, ∀ q ∈ B, p.im ≠ q.im → ε < |p.im - q.im| :=
      (Finset.eventually_all _).2 fun p _ => (Finset.eventually_all _).2 fun q _ =>
        eventually_imp_distrib_left.2 fun hpq => nhdsWithin_le_nhds
          (eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 hpq)))
    exact (((h2.and h3).and h4).and self_mem_nhdsWithin).exists
  let χ : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨M, hM⟩ := (hχ.continuous_deriv (by simp)).bounded_above_of_compact_support
    χ.hasCompactSupport.deriv
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hη : 0 < 1 / (2 * (B.card * M + 1)) := by positivity
  -- near its point each graph is close to the other one
  obtain ⟨δ, ⟨hδε, hδg⟩, hδ⟩ : ∃ δ : ℝ, (δ ≤ ε ∧ ∀ p ∈ B, ∀ y, |y - p.im| ≤ δ →
      |l p y - g p y| ≤ 1 / (2 * (B.card * M + 1))) ∧ 0 < δ := by
    have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ p ∈ B, ∀ y, |y - p.im| ≤ δ →
        |l p y - g p y| ≤ 1 / (2 * (B.card * M + 1)) := by
      refine (Finset.eventually_all _).2 fun p hp => ?_
      have h2 : Tendsto (fun y => |l p y - g p y|) (𝓝 p.im) (𝓝 0) :=
        ((hl p hp).continuous.sub (hg p hp).continuous).abs.tendsto' _ _ (by simp [hgl p hp])
      have h3 := (tendsto_closedBall_smallSets p.im).eventually
        (eventually_smallSets_subset.2 (h2.eventually_lt_const hη))
      filter_upwards [nhdsWithin_le_nhds h3] with δ hδ y hy
      exact (hδ (mem_closedBall_iff_norm.2 hy)).le
    have h2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ ε := nhdsWithin_le_nhds (eventually_le_nhds hε)
    exact ((h2.and h1).and self_mem_nhdsWithin).exists
  let w : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hw : ContDiff ℝ ∞ w := w.contDiff
  have hw0 : ∀ y, δ ≤ |y| → w y = 0 := fun y hy => w.zero_of_le_dist (by simpa using hy)
  have hχ0 : ∀ x, ε ≤ |x| → χ x = 0 := fun x hx => χ.zero_of_le_dist (by simpa using hx)
  -- the shift of the points
  let h : ℂ → ℝ := fun z =>
    ∑ p ∈ B, χ (z.re - p.re) * (w (z.im - p.im) * (l p z.im - g p z.im))
  have hre : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  have hh : ContDiff ℝ ∞ h := ContDiff.sum fun p hp => (hχ.comp (hre.sub contDiff_const)).mul
    ((hw.comp (him.sub contDiff_const)).mul (((hl p hp).comp him).sub ((hg p hp).comp him)))
  have hd : ∀ z, |lineDeriv ℝ h z 1| ≤ 1 / 2 := fun z => by
    have h1 : HasDerivAt (fun t : ℝ => h (z + t • (1 : ℂ)))
        (∑ p ∈ B, deriv χ (z.re - p.re) * (w (z.im - p.im) * (l p z.im - g p z.im))) 0 := by
      have h2 : ∀ t : ℝ, h (z + t • (1 : ℂ)) = ∑ p ∈ B, χ (z.re + t - p.re) *
          (w (z.im - p.im) * (l p z.im - g p z.im)) := fun t => by simp [h]
      simp_rw [h2]
      refine HasDerivAt.fun_sum fun p _ => ?_
      have h3 : HasDerivAt (fun t : ℝ => z.re + t - p.re) 1 0 :=
        ((hasDerivAt_id' (0 : ℝ)).const_add z.re).sub_const p.re
      have h4 := ((hχ.differentiable (by simp)) (z.re + 0 - p.re)).hasDerivAt.comp (0 : ℝ) h3
      rw [add_zero, mul_one] at h4
      exact h4.mul_const _
    rw [lineDeriv, h1.deriv]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h2 : ∑ p ∈ B, |deriv χ (z.re - p.re) * (w (z.im - p.im) * (l p z.im - g p z.im))| ≤
        B.card • (M * (1 / (2 * (B.card * M + 1)))) := Finset.sum_le_card_nsmul _ _ _ fun p hp => by
      rw [abs_mul]
      refine mul_le_mul (hM _) ?_ (abs_nonneg _) hM0
      rcases le_or_gt |z.im - p.im| δ with hz | hz
      · rw [abs_mul, abs_of_nonneg w.nonneg]
        exact (mul_le_of_le_one_left (abs_nonneg _) w.le_one).trans (hδg p hp _ hz)
      · rw [hw0 _ hz.le, zero_mul, abs_zero]
        exact hη.le
    refine h2.trans ?_
    rw [nsmul_eq_mul, ← mul_assoc, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) B.card) hM0]
  have hσ : ∀ s, |Real.smoothTransition s| ≤ 1 := fun s =>
    abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg s], Real.smoothTransition.le_one s⟩
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℂ => Real.smoothTransition p.1 * h p.2 :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).mul (hh.comp contDiff_snd)
  -- the shift moves only points near the given ones
  have hzero : ∀ (z p : ℂ), 2 * ε < ‖z - p‖ →
      χ (z.re - p.re) * (w (z.im - p.im) * (l p z.im - g p z.im)) = 0 := fun z p hz => by
    by_contra hne
    have h1 : |z.re - p.re| < ε := lt_of_not_ge fun h1 => hne (by rw [hχ0 _ h1, zero_mul])
    have h2 : |z.im - p.im| < δ := lt_of_not_ge fun h1 => hne (by
      rw [hw0 _ h1, zero_mul, mul_zero])
    have h3 := Complex.norm_le_abs_re_add_abs_im (z - p)
    rw [Complex.sub_re, Complex.sub_im] at h3
    linarith
  have hout : ∀ z ∉ ⋃ p ∈ B, closedBall p (2 * ε), h z = 0 := fun z hz =>
    Finset.sum_eq_zero fun p hp => hzero z p (lt_of_not_ge fun h1 =>
      hz (mem_biUnion hp (mem_closedBall_iff_norm.2 h1)))
  obtain ⟨D, hD⟩ := hh.continuous.bounded_above_of_compact_support (HasCompactSupport.intro
    (B.isCompact_biUnion fun p _ => isCompact_closedBall p (2 * ε)) hout)
  obtain ⟨ψ, hψ, hl', hr⟩ := BordismPresentation.PlaneSmale.exists_shearInverse
    (u := fun s z => Real.smoothTransition s * h z) hu (e := (1 : ℂ)) (B := D)
    (fun s z => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hσ s)).trans (hD z)) fun s z => by
      have h1 : lineDeriv ℝ (fun z => Real.smoothTransition s * h z) z 1 =
          Real.smoothTransition s * lineDeriv ℝ h z 1 := by
        rw [((hh.differentiable (by simp)).const_mul _ z).lineDeriv_eq_fderiv,
          (hh.differentiable (by simp) z).lineDeriv_eq_fderiv,
          fderiv_const_mul (hh.differentiable (by simp) z), _root_.smul_apply, smul_eq_mul]
      have h2 : |lineDeriv ℝ (fun z => Real.smoothTransition s * h z) z 1| ≤ 1 / 2 := by
        rw [h1, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hσ s)).trans (hd z)
      linarith [(abs_le.1 h2).1]
  refine ⟨fun s z => z + (Real.smoothTransition s * h z) • 1, ψ,
    contDiff_snd.add (hu.smul contDiff_const), hψ, hl', hr, fun z => ?_, fun s z => ?_,
    fun s z p hp hz => ?_, fun s z hz => ?_, fun p hp => ?_⟩
  · simp [Real.smoothTransition.zero]
  · simp
  · have h1 : h z = 0 := Finset.sum_eq_zero fun q hq => by
      rcases eq_or_ne p.im q.im with hpq | hpq
      · simp [hz, hpq, hgl q hq]
      · rw [hz, hw0 _ (hδε.trans (hεim p hp q hq hpq).le), zero_mul, mul_zero]
    simp [h1]
  · simp [hout z fun h1 => hz (iUnion₂_subset hεU h1)]
  · have h1 : ∀ᶠ z : ℂ in 𝓝 p, (|z.re - p.re| < ε / 2 ∧ |z.im - p.im| < δ / 2) ∧ ‖z - p‖ < ε := by
      have h2 : Tendsto (fun z : ℂ => |z.re - p.re|) (𝓝 p) (𝓝 0) :=
        (Complex.continuous_re.sub continuous_const).abs.tendsto' _ _ (by simp)
      have h3 : Tendsto (fun z : ℂ => |z.im - p.im|) (𝓝 p) (𝓝 0) :=
        (Complex.continuous_im.sub continuous_const).abs.tendsto' _ _ (by simp)
      exact ((h2.eventually_lt_const (half_pos hε)).and (h3.eventually_lt_const
        (half_pos hδ))).and (eventually_of_mem (ball_mem_nhds p hε) fun z hz =>
          mem_ball_iff_norm.1 hz)
    filter_upwards [h1] with z ⟨⟨hz, hz'⟩, hz''⟩
    have h2 : w (z.im - p.im) = 1 := w.one_of_mem_closedBall (by simpa using hz'.le)
    have h3 : χ (z.re - p.re) = 1 := χ.one_of_mem_closedBall (by simpa using hz.le)
    have h4 : h z = l p z.im - g p z.im := by
      refine (Finset.sum_eq_single_of_mem p hp fun q hq hne => hzero z q ?_).trans ?_
      · have h5 := hεB p hp q hq hne.symm
        have h6 : ‖p - q‖ ≤ ‖z - q‖ + ‖z - p‖ := by
          rw [← norm_neg (z - p)]
          exact (congrArg norm (by ring)).trans_le (norm_add_le _ _)
        linarith
      · rw [h2, h3, one_mul, one_mul]
    simp [h4, Real.smoothTransition.one]

/-- Near a marked point of the standard box a planar network is a graph over the height. -/
theorem isRegularAt_carrier {N : PlanarNetwork} {k : ℕ} {T : Set ℂ} (hN : N.IsPlanarTangle k T)
    {p : ℂ} (hp : p ∈ range (standardBoxMark k)) : IsRegularAt N.carrier p := by
  obtain ⟨-, -, hs, hd, -⟩ := hN
  obtain ⟨s, t, ht, rfl, h1⟩ := exists_map_nhds_support N.curves (hs hp).1 (hs hp).2
  obtain ⟨g, hg, h2⟩ := isRegularAt_of_map_nhds (N.curves.smooth s) h1 (hd s t ht hp)
  refine ⟨g, hg, ?_⟩
  filter_upwards [h2, (isClosed_boxUnion N.size N.chart).isOpen_compl.mem_nhds fun h =>
    disjoint_left.1 N.interior (hs hp) h] with w hw hw'
  rw [PlanarNetwork.carrier, mem_union, or_iff_left hw', hw]

/-- The vertical lines through the marked points of the standard box form a closed set. -/
theorem isClosed_vertical (k : ℕ) : IsClosed {w : ℂ | ∃ j < k, w.re = (j : ℝ) + 1} := by
  have h1 : {w : ℂ | ∃ j < k, w.re = (j : ℝ) + 1} =
      ⋃ j ∈ Finset.range k, {w : ℂ | w.re = (j : ℝ) + 1} := by
    ext w
    simp
  rw [h1]
  exact isClosed_biUnion_finset fun j _ => isClosed_eq Complex.continuous_re continuous_const

/-- Near the upper and the lower edge of the standard box the strings of a tangle become vertical,
up to an isotopy that fixes the boundary of the box. If the first `m` strings are vertical lines,
the isotopy moves only points on their right. -/
theorem exists_isBoxIsotopy_vertical {N : PlanarNetwork} {k m : ℕ}
    (hN : N.IsPlanarTangle k (N.carrier ∩ standardBox k))
    (hm : ∀ i < m, ∀ y ∈ Icc (0 : ℝ) 1, (⟨(i : ℝ) + 1, y⟩ : ℂ) ∈ N.carrier) :
    ∃ Φ, IsBoxIsotopy k Φ ∧ (∀ t, ∀ z : ℂ, z.re ≤ (m : ℝ) + 1 / 2 → Φ t z = z) ∧
      ∃ δ > 0, ∀ z ∈ standardBox k, z.im ≤ δ ∨ 1 - δ ≤ z.im →
        (z ∈ Φ 1 '' N.carrier ↔ ∃ j < k, z.re = (j : ℝ) + 1) := by
  classical
  let B : Finset ℂ := (finite_range (standardBoxMark k)).toFinset
  have hB : ∀ p, p ∈ B ↔ (∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ p.re = i) ∧ (p.im = 0 ∨ p.im = 1) := fun p =>
    (Finite.mem_toFinset _).trans ComparisonTheorems.AnnularIsotopy.mem_range_standardBoxMark
  have hreg : ∀ p ∈ B, IsRegularAt N.carrier p := fun p hp =>
    isRegularAt_carrier hN ((Finite.mem_toFinset _).1 hp)
  choose! g hg hgN using hreg
  have hmem : ∀ p ∈ B, p ∈ N.carrier := fun p hp =>
    (hN.2.1.ge ((Finite.mem_toFinset _).1 hp)).2
  -- the marked points on the right of the lines
  set U : Set ℂ := {z | (m : ℝ) + 1 / 2 < z.re ∧ z.re < k + 1 / 2}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hBU : ∀ p ∈ B, p ∈ U ∨ ∃ i < m, p.re = (i : ℝ) + 1 := fun p hp => by
    obtain ⟨⟨i, h1, h2, h3⟩, -⟩ := (hB p).1 hp
    have h5 : (i : ℝ) ≤ k := by exact_mod_cast h2
    rcases le_or_gt i m with h | h
    · exact .inr ⟨i - 1, by omega, by rw [h3, Nat.cast_sub h1]; simp⟩
    · have h4 : (m : ℝ) + 1 ≤ i := by exact_mod_cast h
      exact .inl ⟨by linarith, by linarith⟩
  obtain ⟨K, K', hK, hK', hl, hr, h0, him, hline, hout, hnear⟩ := exists_isotopy_graphs
    (B := B.filter (· ∈ U)) (l := fun p _ => p.re) (fun p hp => hg p (Finset.mem_filter.1 hp).1)
    (fun _ _ => contDiff_const) (fun p hp => ((hgN p (Finset.mem_filter.1 hp).1).self_of_nhds.1
      (hmem p (Finset.mem_filter.1 hp).1)).symm) hU fun p hp => (Finset.mem_filter.1 hp).2
  have hfix : ∀ s, ∀ z ∈ frontier (standardBox k), K s z = z := fun s z hz => by
    by_cases hzU : z ∈ U
    · have h1 : z.im = 0 ∨ z.im = 1 := by
        rcases ((mem_frontier_standardBox' rfl).1 hz).2 with h | h | h | h
        · linarith [hzU.1, m.cast_nonneg (α := ℝ)]
        · linarith [hzU.2]
        · exact .inl h
        · exact .inr h
      have h2 : (m : ℝ) < k := by linarith [hzU.1, hzU.2]
      have h3 : m + 1 ≤ k := by exact_mod_cast h2
      have h4 : (m : ℝ) + 1 ≤ k := by exact_mod_cast h3
      exact hline s z ⟨(m : ℝ) + 1, z.im⟩ (Finset.mem_filter.2 ⟨(hB _).2
        ⟨⟨m + 1, by omega, h3, by simp⟩, h1⟩, by simp only; linarith, by simp only; linarith⟩) rfl
    · exact hout s z hzU
  let Φ : ℝ → ℂ ≃ₜ ℂ := fun s =>
    { toFun := K s, invFun := K' s, left_inv := hl s, right_inv := hr s
      continuous_toFun := (hK.comp (contDiff_const.prodMk contDiff_id)).continuous
      continuous_invFun := (hK'.comp (contDiff_const.prodMk contDiff_id)).continuous }
  have hΦ : ∀ s, IsOrientedDiffeo (Φ s) := fun s => by
    obtain ⟨F, hF, hFK⟩ := PlaneDiffeo.exists_isOrientedDiffeo_of_isotopy
      (Φ := fun p => K (p.1 * s) p.2) (Ψ := fun p => K' (p.1 * s) p.2)
      (hK.comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd))
      (hK'.comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd))
      (fun t z => ⟨hl _ _, hr _ _⟩) fun z => by simp [h0]
    have h1 : F = Φ s := Homeomorph.ext fun z => by
      rw [hFK, one_mul]
      rfl
    exact isOrientedDiffeo_iff.2 (h1 ▸ hF)
  refine ⟨Φ, ⟨hK, hΦ, h0, hfix⟩, fun t z hz => hout t z fun h => h.1.not_ge hz, ?_⟩
  -- the points near the edges
  have hT : IsClosed (Φ 1 '' N.carrier) := (Φ 1).isClosedMap _
    ((isCompact_support _).isClosed.union (isClosed_boxUnion _ _))
  have hlocal : ∀ q ∈ standardBox k, q.im = 0 ∨ q.im = 1 → ∀ᶠ w in 𝓝 q, w.im ∈ Icc (0 : ℝ) 1 →
      (w ∈ Φ 1 '' N.carrier ↔ ∃ j < k, w.re = (j : ℝ) + 1) := fun q hq hq' => by
    have hqf : q ∈ frontier (standardBox k) :=
      (mem_frontier_standardBox' rfl).2 ⟨hq, .inr (.inr hq')⟩
    by_cases hqB : q ∈ B
    · obtain ⟨⟨i, hi, hik, hqi⟩, -⟩ := (hB q).1 hqB
      have h2 : Tendsto (fun w : ℂ => |w.re - q.re|) (𝓝 q) (𝓝 0) :=
        (Complex.continuous_re.sub continuous_const).abs.tendsto' _ _ (by simp)
      have h3 : ∀ᶠ w in 𝓝 q, w.im ∈ Icc (0 : ℝ) 1 → (w ∈ Φ 1 '' N.carrier ↔ w.re = q.re) := by
        rcases hBU q hqB with hqU | ⟨n, hn, hqn⟩
        · have h1 : Tendsto (Φ 1).symm (𝓝 q) (𝓝 q) := by
            have h2 := (Φ 1).symm.continuous.tendsto q
            rwa [(Φ 1).symm_apply_eq.2 (hfix 1 q hqf).symm] at h2
          filter_upwards [h1.eventually (hnear q (Finset.mem_filter.2 ⟨hqB, hqU⟩)),
            h1.eventually (hgN q hqB)] with w hw hw' _
          have h3 : w.re = ((Φ 1).symm w).re + (q.re - g q ((Φ 1).symm w).im) := by
            have h4 := congrArg Complex.re (((Φ 1).apply_symm_apply w).symm.trans hw)
            rwa [Complex.add_re, Complex.ofReal_re] at h4
          rw [(Φ 1).image_eq_preimage_symm, mem_preimage, hw']
          constructor <;> intro h <;> linarith
        · have h1 : q.re < (m : ℝ) + 1 / 2 := by
            have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hn
            linarith
          have h2 : Tendsto (fun w : ℂ => (⟨(n : ℝ) + 1, w.im⟩ : ℂ)) (𝓝 q) (𝓝 q) := by
            refine Continuous.tendsto' ?_ _ _ (Complex.ext hqn.symm rfl)
            exact Complex.equivRealProdCLM.symm.continuous.comp
              (continuous_const.prodMk Complex.continuous_im)
          filter_upwards [(Complex.continuous_re.tendsto q).eventually (gt_mem_nhds h1),
            hgN q hqB, h2.eventually (hgN q hqB)] with w h1 h2 h3 hw
          have h4 : Φ 1 w = w := hout 1 w fun h => h.1.not_gt h1
          nth_rw 1 [← h4]
          rw [(Φ 1).injective.mem_set_image, h2, hqn, ← h3.1 (hm n hn _ hw)]
      filter_upwards [h3, h2.eventually_lt_const one_pos] with w h4 hw'' hw
      rw [h4 hw]
      refine ⟨fun h => ⟨i - 1, by omega, ?_⟩, fun ⟨j, hj, h⟩ => ?_⟩
      · rw [h, hqi, Nat.cast_sub hi, Nat.cast_one, sub_add_cancel]
      · have h5 : |((j + 1 - i : ℤ) : ℝ)| < 1 := by
          rw [h, hqi] at hw''
          exact_mod_cast hw''
        have h6 : (j + 1 - i : ℤ) = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h5)
        rw [h, hqi]
        exact_mod_cast sub_eq_zero.1 h6
    · have h1 : q ∉ Φ 1 '' N.carrier := by
        rintro ⟨z, hz, hzq⟩
        obtain rfl : z = q := (Φ 1).injective (hzq.trans (hfix 1 q hqf).symm)
        exact hqB ((Finite.mem_toFinset _).2 (hN.2.1.le ⟨hqf, hz⟩))
      have h2 : q ∉ {w : ℂ | ∃ j < k, w.re = (j : ℝ) + 1} := fun ⟨j, hj, h⟩ =>
        hqB ((hB q).2 ⟨⟨j + 1, by omega, hj, by simpa using h⟩, hq'⟩)
      filter_upwards [hT.isOpen_compl.mem_nhds h1,
        (isClosed_vertical k).isOpen_compl.mem_nhds h2] with w hw hw' _
      exact iff_of_false hw hw'
  have hedge : ∀ y₀ : ℝ, y₀ = 0 ∨ y₀ = 1 → ∀ᶠ y in 𝓝 y₀, ∀ x ∈ Icc (0 : ℝ) (k + 1),
      y ∈ Icc (0 : ℝ) 1 → ((⟨x, y⟩ : ℂ) ∈ Φ 1 '' N.carrier ↔ ∃ j < k, x = (j : ℝ) + 1) :=
    fun y₀ hy₀ =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => by
      have h1 : Tendsto (fun p : ℝ × ℝ => (⟨p.2, p.1⟩ : ℂ)) (𝓝 (y₀, x)) (𝓝 ⟨x, y₀⟩) :=
        (Complex.equivRealProdCLM.symm.continuous.comp continuous_swap).tendsto (y₀, x)
      exact h1.eventually (hlocal ⟨x, y₀⟩ ⟨hx, by rcases hy₀ with h | h <;> simp [h]⟩ hy₀)
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 (hedge 0 (.inl rfl))
  obtain ⟨ε', hε', h2⟩ := Metric.eventually_nhds_iff.1 (hedge 1 (.inr rfl))
  refine ⟨min ε ε' / 2, half_pos (lt_min hε hε'), fun z hz h => ?_⟩
  have h3 : min ε ε' / 2 < min ε ε' := half_lt_self (lt_min hε hε')
  rcases h with h | h
  · refine h1 (y := z.im) ?_ z.re hz.1 hz.2
    rw [Real.dist_0_eq_abs, abs_of_nonneg hz.2.1]
    exact h.trans_lt (h3.trans_le (min_le_left _ _))
  · refine h2 (y := z.im) ?_ z.re hz.1 hz.2
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hz.2.2)]
    linarith [min_le_right ε ε']

end Checks.BoxTangle
