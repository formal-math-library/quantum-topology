/-
Compactness in square mean of functions with bounded derivative and common compact support.
-/
import Canon.Lemmas.Analysis.DiracSystem.Mollify
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Sequences

/-!
# The compactness of Rellich

Functions with support in one compact set that are bounded in square mean together with their
derivatives have a subsequence that is Cauchy in square mean. They are close to their
mollifications, and the mollifications at one radius are uniformly bounded and equicontinuous, so
each radius sorts the sequence into finitely many classes of small diameter; a subsequence is
eventually in one class for every radius.

## Main results

* `DiracSystem.exists_subseq_cauchy_integral_norm_sq`: the subsequence.
* `DiracSystem.exists_subseq_cauchy_integral_norm_sq_of_basis`: the same from bounds on the
  derivatives along a basis.
-/

open MeasureTheory Metric Filter
open scoped Pointwise Topology

noncomputable section

namespace DiracSystem

/-- Sequences sorted by countably many finite colourings have a subsequence that is eventually of
one colour in each. -/
theorem exists_subseq_eventually_eq {β : ℕ → Type*} [∀ k, Finite (β k)] (c : ∀ k, ℕ → β k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ∃ N, ∀ i, N ≤ i → ∀ j, N ≤ j → c k (φ i) = c k (φ j) := by
  choose m e using fun k => Finite.exists_equiv_fin (β k)
  let Φ : ℕ → ∀ k, Fin (m k) := fun n k => (e k).some (c k n)
  obtain ⟨a, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq Φ
  refine ⟨φ, hφ, fun k => ?_⟩
  have h := (tendsto_pi_nhds.1 hlim) k
  rw [nhds_discrete, tendsto_pure, eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun i hi j hj => (e k).some.injective ((hN i hi).trans (hN j hj).symm)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] in
/-- The norm of a function with support in a compact set has integral at most the root of the
volume times the norm in square mean. -/
theorem integral_norm_le_sqrt {K : Set E} (hK : IsCompact K) {u : E → F} (hu : Continuous u)
    (h0 : ∀ x ∉ K, u x = 0) :
    ∫ x, ‖u x‖ ∂μ ≤ Real.sqrt (μ.real K * ∫ x, ‖u x‖ ^ 2 ∂μ) := by
  have hr : ∀ g : E → ℝ, (∀ x ∉ K, g x = 0) → ∫ x in K, g x ∂μ = ∫ x, g x ∂μ := fun g hg =>
    setIntegral_eq_integral_of_forall_compl_eq_zero hg
  have hint : ∀ g : E → ℝ, Continuous g → Integrable g (μ.restrict K) := fun g hg =>
    hg.continuousOn.integrableOn_compact hK
  refine Real.le_sqrt_of_sq_le ?_
  have h := sq_integral_mul_le (ν := μ.restrict K) (h := fun _ => 1) (f := fun x => ‖u x‖)
    (fun _ => zero_le_one) (hint _ continuous_const) (hint _ (continuous_const.mul hu.norm))
    (hint _ (continuous_const.mul (hu.norm.pow 2)))
  simp only [one_mul, integral_const, smul_eq_mul, mul_one] at h
  rw [hr _ fun x hx => by simp [h0 x hx], hr _ fun x hx => by simp [h0 x hx],
    measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter] at h
  exact h

/-- For a radius, mollifications of functions with a common compact support and a common bound
in square mean are uniformly bounded and equicontinuous. -/
theorem exists_bound_mollify {K : Set E} (hK : IsCompact K) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∃ R : ℝ, ∀ u : E → F, Continuous u → (∀ x ∉ K, u x = 0) → ∫ x, ‖u x‖ ^ 2 ∂μ ≤ B →
      ∀ x, ‖mollify μ ε u x‖ ≤ R) ∧
    ∀ σ > 0, ∃ η > 0, ∀ u : E → F, Continuous u → (∀ x ∉ K, u x = 0) →
      ∫ x, ‖u x‖ ^ 2 ∂μ ≤ B → ∀ x y, dist x y < η →
        ‖mollify μ ε u x - mollify μ ε u y‖ ≤ σ := by
  set ρ : E → ℝ := mollifier μ ε
  have hρc : Continuous ρ := (contDiff_mollifier ε).continuous
  have hρs : HasCompactSupport ρ := hasCompactSupport_mollifier hε
  set S : ℝ := Real.sqrt (μ.real K * B)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS : ∀ u : E → F, Continuous u → (∀ x ∉ K, u x = 0) → ∫ x, ‖u x‖ ^ 2 ∂μ ≤ B →
      ∫ x, ‖u x‖ ∂μ ≤ S := fun u hu h0 hB =>
    (integral_norm_le_sqrt hK hu h0).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hB measureReal_nonneg))
  have hv : ∀ (u : E → F) (x : E), mollify μ ε u x = ∫ s, ρ (x - s) • u s ∂μ := fun u x => by
    rw [mollify_apply, ← integral_sub_left_eq_self _ μ x]
    simp [ρ]
  have hsup : ∀ u : E → F, (∀ x ∉ K, u x = 0) → HasCompactSupport u := fun u h0 =>
    HasCompactSupport.intro hK h0
  have hle : ∀ (u : E → F) (g : E → ℝ) (C : ℝ), Continuous u → (∀ x ∉ K, u x = 0) → Continuous g →
      (∀ s, |g s| ≤ C) → ‖∫ s, g s • u s ∂μ‖ ≤ C * ∫ s, ‖u s‖ ∂μ := fun u g C hu h0 hg hgC => by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hu.norm.integrable_of_hasCompactSupport
      (hsup u h0).norm).const_mul C) (ae_of_all _ fun s => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hgC s) (norm_nonneg _)
  constructor
  · obtain ⟨C, hC⟩ := hρc.bounded_above_of_compact_support hρs
    refine ⟨C * S, fun u hu h0 hB x => ?_⟩
    rw [hv]
    exact (hle u _ C hu h0 (hρc.comp (by fun_prop)) fun s => hC _).trans
      (mul_le_mul_of_nonneg_left (hS u hu h0 hB) ((norm_nonneg _).trans (hC 0)))
  · intro σ hσ
    obtain ⟨η, hη, hηρ⟩ := Metric.uniformContinuous_iff.1
      (hρc.uniformContinuous_of_tendsto_cocompact hρs.is_zero_at_infty) (σ / (S + 1))
      (div_pos hσ (by linarith))
    refine ⟨η, hη, fun u hu h0 hB x y hxy => ?_⟩
    have hint : ∀ z, Integrable (fun s => ρ (z - s) • u s) μ := fun z =>
      ((hρc.comp (by fun_prop)).smul hu).integrable_of_hasCompactSupport (hsup u h0).smul_left
    rw [hv, hv, ← integral_sub (hint x) (hint y)]
    simp_rw [← sub_smul]
    refine (hle u _ (σ / (S + 1)) hu h0 ((hρc.comp (by fun_prop)).sub (hρc.comp (by fun_prop)))
      fun s => ?_).trans ?_
    · rw [Pi.sub_apply, Function.comp_apply, Function.comp_apply, ← Real.dist_eq]
      exact (hηρ (by rwa [dist_sub_right])).le
    · calc σ / (S + 1) * ∫ s, ‖u s‖ ∂μ ≤ σ / (S + 1) * (S + 1) :=
            mul_le_mul_of_nonneg_left ((hS u hu h0 hB).trans (by linarith))
              (div_nonneg hσ.le (by linarith))
        _ = σ := div_mul_cancel₀ _ (by linarith)

/-- For every positive `δ`, functions with a common compact support and a common bound in square
mean of themselves and their derivatives fall into finitely many classes, two functions of one
class being `δ`-close in square mean. -/
theorem exists_finite_colouring [FiniteDimensional ℝ F] {K : Set E} (hK : IsCompact K)
    {u : ℕ → E → F} (hu : ∀ n, ContDiff ℝ 1 (u n)) (h0 : ∀ n, ∀ x ∉ K, u n x = 0) {B : ℝ}
    (h2 : ∀ n, ∫ x, ‖u n x‖ ^ 2 ∂μ ≤ B) (hD : ∀ n, ∫ x, ‖fderiv ℝ (u n) x‖ ^ 2 ∂μ ≤ B)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (c : ℕ → Fin N), ∀ n m, c n = c m → ∫ x, ‖u n x - u m x‖ ^ 2 ∂μ < δ := by
  classical
  have hcs : ∀ n, HasCompactSupport (u n) := fun n => HasCompactSupport.intro hK (h0 n)
  have hB : 0 ≤ B := (integral_nonneg fun _ => by positivity).trans (h2 0)
  -- the radius
  obtain ⟨ε, hε, hεB⟩ : ∃ ε : ℝ, 0 < ε ∧ 3 * (ε ^ 2 * B) < δ / 4 := by
    refine ⟨Real.sqrt (δ / (16 * (B + 1))), Real.sqrt_pos.2 (by positivity), ?_⟩
    rw [Real.sq_sqrt (by positivity), div_mul_eq_mul_div, ← mul_div_assoc,
      div_lt_iff₀ (by positivity)]
    nlinarith
  set K' : Set E := K + closedBall (0 : E) ε
  have hK' : IsCompact K' := hK.add (isCompact_closedBall _ _)
  have hvc : ∀ n, Continuous (mollify μ ε (u n)) := fun n =>
    (contDiff_mollify hε (hu n).continuous.locallyIntegrable).continuous
  have hv0 : ∀ n, ∀ x ∉ K', mollify μ ε (u n) x = 0 := fun n x hx =>
    mollify_eq_zero hε fun y hy => h0 n y fun hyK =>
      hx ⟨y, hyK, x - y, mem_closedBall_zero_iff.2 hy.le, add_sub_cancel y x⟩
  obtain ⟨⟨R, hR⟩, hequi⟩ := exists_bound_mollify (μ := μ) (F := F) hK B hε
  -- the tolerance for the mollifications
  obtain ⟨σ, hσ, hσK⟩ : ∃ σ : ℝ, 0 < σ ∧ 3 * ((3 * σ) ^ 2 * μ.real K') < δ / 4 := by
    have hm : 0 ≤ μ.real K' := measureReal_nonneg
    refine ⟨Real.sqrt (δ / (120 * (μ.real K' + 1))), Real.sqrt_pos.2 (by positivity), ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, div_mul_eq_mul_div,
      ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨η, hη, hηu⟩ := hequi σ hσ
  obtain ⟨t, -, ht, htc⟩ := hK'.finite_cover_balls hη
  have : Fintype t := ht.fintype
  -- the classes: the values at the points of the net, up to `σ`
  have hcpt : IsCompact (closedBall (0 : t → F) (max R 0)) := isCompact_closedBall _ _
  obtain ⟨s, -, hs, hsc⟩ := hcpt.finite_cover_balls (half_pos hσ)
  have : Fintype s := hs.fintype
  have hmem : ∀ n, ∃ a : s, (fun p : t => mollify μ ε (u n) p) ∈ ball (a : t → F) (σ / 2) :=
    fun n => by
      have hb : (fun p : t => mollify μ ε (u n) p) ∈ closedBall (0 : t → F) (max R 0) :=
        mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun p =>
          (hR _ (hu n).continuous (h0 n) (h2 n) _).trans (le_max_left _ _))
      simpa using hsc hb
  choose a ha using hmem
  refine ⟨Fintype.card s, fun n => Fintype.equivFin s (a n), fun n m hnm => ?_⟩
  have hnm' : a n = a m := (Fintype.equivFin s).injective hnm
  have hsup : ∀ x, ‖mollify μ ε (u n) x - mollify μ ε (u m) x‖ ^ 2 ≤
      K'.indicator (fun _ => (3 * σ) ^ 2) x := fun x => by
    by_cases hx : x ∈ K'
    · rw [Set.indicator_of_mem hx]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 (htc hx)
      rw [mem_ball] at hxp
      have h1 := hηu _ (hu n).continuous (h0 n) (h2 n) x p hxp
      have h3 := hηu _ (hu m).continuous (h0 m) (h2 m) p x (by rwa [dist_comm])
      have hd : dist (fun p : t => mollify μ ε (u n) p) (fun p : t => mollify μ ε (u m) p) < σ := by
        have e1 := mem_ball.1 (ha n)
        have e2 := mem_ball.1 (ha m)
        rw [hnm'] at e1
        linarith [dist_triangle_right (fun p : t => mollify μ ε (u n) p)
          (fun p : t => mollify μ ε (u m) p) (a m : t → F)]
      have hp' := (dist_le_pi_dist (fun p : t => mollify μ ε (u n) p)
        (fun p : t => mollify μ ε (u m) p) ⟨p, hp⟩).trans hd.le
      rw [dist_eq_norm] at hp'
      linarith [norm_sub_le_norm_sub_add_norm_sub (mollify μ ε (u n) x) (mollify μ ε (u n) p)
        (mollify μ ε (u m) x), norm_sub_le_norm_sub_add_norm_sub (mollify μ ε (u n) p)
        (mollify μ ε (u m) p) (mollify μ ε (u m) x)]
    · simp [Set.indicator_of_notMem hx, hv0 n x hx, hv0 m x hx]
  have hvs : ∀ k, HasCompactSupport (mollify μ ε (u k)) := fun k =>
    HasCompactSupport.intro hK' (hv0 k)
  have hint : ∀ {g : E → F}, Continuous g → HasCompactSupport g →
      Integrable (fun x => ‖g x‖ ^ 2) μ := fun {g} hg hgs =>
    (hg.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hgs fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  have i1 := hint ((hvc n).sub (hu n).continuous) ((hvs n).sub (hcs n))
  have i2 := hint ((hvc n).sub (hvc m)) ((hvs n).sub (hvs m))
  have i3 := hint ((hvc m).sub (hu m).continuous) ((hvs m).sub (hcs m))
  have i0 := hint ((hu n).continuous.sub (hu m).continuous) ((hcs n).sub (hcs m))
  simp only [Pi.sub_apply] at i0 i1 i2 i3
  have hmid : ∫ x, ‖mollify μ ε (u n) x - mollify μ ε (u m) x‖ ^ 2 ∂μ ≤
      (3 * σ) ^ 2 * μ.real K' := by
    refine (integral_mono i2 ((integrableOn_const hK'.measure_lt_top.ne).integrable_indicator
      hK'.measurableSet) hsup).trans_eq ?_
    rw [integral_indicator hK'.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
  have hpt : ∀ x, ‖u n x - u m x‖ ^ 2 ≤ 3 * ‖mollify μ ε (u n) x - u n x‖ ^ 2 +
      3 * ‖mollify μ ε (u n) x - mollify μ ε (u m) x‖ ^ 2 +
      3 * ‖mollify μ ε (u m) x - u m x‖ ^ 2 := fun x => by
    have h : ‖u n x - u m x‖ ≤ ‖mollify μ ε (u n) x - u n x‖ +
        ‖mollify μ ε (u n) x - mollify μ ε (u m) x‖ + ‖mollify μ ε (u m) x - u m x‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (u n x) (mollify μ ε (u n) x) (u m x)
      have := norm_sub_le_norm_sub_add_norm_sub (mollify μ ε (u n) x) (mollify μ ε (u m) x) (u m x)
      rw [norm_sub_rev (u n x) (mollify μ ε (u n) x)] at *
      linarith
    nlinarith [norm_nonneg (u n x - u m x), norm_nonneg (mollify μ ε (u n) x - u n x),
      sq_nonneg (‖mollify μ ε (u n) x - u n x‖ - ‖mollify μ ε (u n) x - mollify μ ε (u m) x‖),
      sq_nonneg (‖mollify μ ε (u n) x - u n x‖ - ‖mollify μ ε (u m) x - u m x‖),
      sq_nonneg (‖mollify μ ε (u m) x - u m x‖ - ‖mollify μ ε (u n) x - mollify μ ε (u m) x‖)]
  have e1 := integral_norm_sq_mollify_sub_le (μ := μ) hε (hu n) (hcs n)
  have e3 := integral_norm_sq_mollify_sub_le (μ := μ) hε (hu m) (hcs m)
  have hfin : ∫ x, ‖u n x - u m x‖ ^ 2 ∂μ ≤ ∫ x, (3 * ‖mollify μ ε (u n) x - u n x‖ ^ 2 +
      3 * ‖mollify μ ε (u n) x - mollify μ ε (u m) x‖ ^ 2 +
      3 * ‖mollify μ ε (u m) x - u m x‖ ^ 2) ∂μ :=
    integral_mono i0 (((i1.const_mul 3).add (i2.const_mul 3)).add (i3.const_mul 3)) hpt
  rw [integral_add ((i1.const_mul 3).fun_add (i2.const_mul 3)) (i3.const_mul 3),
    integral_add (i1.const_mul 3) (i2.const_mul 3), integral_const_mul, integral_const_mul,
    integral_const_mul] at hfin
  have := mul_le_mul_of_nonneg_left (hD n) (sq_nonneg ε)
  have := mul_le_mul_of_nonneg_left (hD m) (sq_nonneg ε)
  linarith

/-- **Rellich compactness**: continuously differentiable functions with support in one compact
set, bounded in square mean together with their derivatives, have a subsequence that is Cauchy
in square mean. -/
theorem exists_subseq_cauchy_integral_norm_sq [FiniteDimensional ℝ F] {K : Set E}
    (hK : IsCompact K) {u : ℕ → E → F} (hu : ∀ n, ContDiff ℝ 1 (u n))
    (h0 : ∀ n, ∀ x ∉ K, u n x = 0) {B : ℝ} (h2 : ∀ n, ∫ x, ‖u n x‖ ^ 2 ∂μ ≤ B)
    (hD : ∀ n, ∫ x, ‖fderiv ℝ (u n) x‖ ^ 2 ∂μ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ δ > 0, ∃ N, ∀ i, N ≤ i → ∀ j, N ≤ j →
      ∫ x, ‖u (φ i) x - u (φ j) x‖ ^ 2 ∂μ < δ := by
  choose M c hc using fun k : ℕ =>
    exists_finite_colouring hK hu h0 h2 hD (δ := (1 : ℝ) / (k + 1)) (by positivity)
  obtain ⟨φ, hφ, hev⟩ := exists_subseq_eventually_eq c
  refine ⟨φ, hφ, fun δ hδ => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨N, hN⟩ := hev k
  exact ⟨N, fun i hi j hj => (hc k _ _ (hN i hi j hj)).trans hk⟩

/-- The compactness from bounds on the derivatives along a basis, as the a priori inequality
gives them. -/
theorem exists_subseq_cauchy_integral_norm_sq_of_basis [FiniteDimensional ℝ F] {ι : Type*}
    [Fintype ι] (b : Module.Basis ι ℝ E) {K : Set E} (hK : IsCompact K) {u : ℕ → E → F}
    (hu : ∀ n, ContDiff ℝ 1 (u n)) (h0 : ∀ n, ∀ x ∉ K, u n x = 0) {B : ℝ}
    (h2 : ∀ n, ∫ x, ‖u n x‖ ^ 2 ∂μ ≤ B)
    (hD : ∀ n, ∑ i, ∫ x, ‖fderiv ℝ (u n) x (b i)‖ ^ 2 ∂μ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ δ > 0, ∃ N, ∀ i, N ≤ i → ∀ j, N ≤ j →
      ∫ x, ‖u (φ i) x - u (φ j) x‖ ^ 2 ∂μ < δ := by
  obtain ⟨C, hC, hop⟩ := b.exists_opNorm_le (F := F)
  refine exists_subseq_cauchy_integral_norm_sq hK hu h0 (B := max B (C ^ 2 * B))
    (fun n => (h2 n).trans (le_max_left _ _)) fun n => le_max_of_le_right ?_
  set L := fderiv ℝ (u n) with hL
  have hcont : Continuous L := (hu n).continuous_fderiv one_ne_zero
  have hs : HasCompactSupport L := (HasCompactSupport.intro hK (h0 n)).fderiv ℝ
  have hi : ∀ i, Integrable (fun x => ‖L x (b i)‖ ^ 2) μ := fun i =>
    ((hcont.clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hs fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  have hpt : ∀ x, ‖L x‖ ^ 2 ≤ C ^ 2 * ∑ i, ‖L x (b i)‖ ^ 2 := fun x => by
    have h := @hop (L x) (Real.sqrt (∑ i, ‖L x (b i)‖ ^ 2)) (Real.sqrt_nonneg _) fun i =>
      Real.le_sqrt_of_sq_le (Finset.single_le_sum
        (f := fun j => ‖L x (b j)‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  calc ∫ x, ‖L x‖ ^ 2 ∂μ ≤ ∫ x, C ^ 2 * ∑ i, ‖L x (b i)‖ ^ 2 ∂μ :=
        integral_mono ((hcont.norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.intro hs fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]))
          ((integrable_finsetSum _ fun i _ => hi i).const_mul _) hpt
    _ ≤ C ^ 2 * B := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
        exact mul_le_mul_of_nonneg_left (hD n) (sq_nonneg _)

end DiracSystem

end
