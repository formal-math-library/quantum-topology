/-
Bands in which given points of the core and of a graph have distinct angles.
-/
import Canon.Lemmas.FloerAnalysis.ISO.GraphCurves
import Canon.Lemmas.FloerAnalysis.ISO.SineCoordinates
import Canon.Lemmas.FloerAnalysis.ISO.Subdivision
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Sheared bands

Let `g` be a small periodic function on each of finitely many bands.  The change of coordinates
that shears by a small multiple of the height, corrected so that it keeps the graph of `g`, keeps
the core pointwise and the graph as a set, and for all but countably many multiples separates
the angles of countably many given points of the core from those of the given points of the
graph, as long as `g` does not vanish at the former.

## Main results

* `FloerAnalysis.Isotopy.exists_shear`: the change of coordinates of one strip.
* `FloerAnalysis.Isotopy.IsBandFamily.exists_sheared`: the bands.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace FloerAnalysis.Isotopy

/-- **The shear of a strip along a graph.**  For a multiple `κ` with `|κ| * L` small, `L` a bound
of the derivative of `g`, the strip has coordinates that keep the core pointwise and read the
graph of `g` at `t` as its point at `t + κ * g t`. -/
theorem exists_shear {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgp : Periodic g (2 * π)) {M L κ : ℝ}
    (hM : M < 1) (hgM : ∀ t, |g t| ≤ M) (hL : ∀ t, |deriv g t| ≤ L)
    (hκ : |κ| * L < (1 - M) / 2) :
    ∃ (A : ℝ × ℝ → ℝ × ℝ) (g' : ℝ → ℝ), ContDiff ℝ ∞ A ∧ (∀ p, |(A p).2| < 1) ∧
      (∀ u y, A (u + 2 * π, y) = A (u, y) + (2 * π, 0)) ∧ Injective A ∧
      (∀ p, Bijective (fderiv ℝ A p)) ∧ (∀ t, A (t, 0) = (t, 0)) ∧
      ContDiff ℝ ∞ g' ∧ Periodic g' (2 * π) ∧ (∀ t, |g' t| < 1 / 4) ∧
      (∀ t, A (t, g' t) = (t + κ * g t, g (t + κ * g t))) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hgM 0)
  set ρ := (1 + M) / 2 with hρ
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : ρ < 1 := by linarith
  have hκ1 : |κ| * L < 1 := by linarith
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have hlip : ∀ x y, |g x - g y| ≤ L * |x - y| := fun x y => by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℝ) (f := g) (fun z _ => hd z) (fun z _ => by simpa using hL z) convex_univ
      (mem_univ y) (mem_univ x)
  have hq : ∀ t, |g t / ρ| < 1 := fun t => by
    rw [abs_div, abs_of_pos hρ0, div_lt_one hρ0]
    linarith [hgM t]
  set e : ℝ → ℝ := fun t => stripInverse (g t / ρ) with he
  have hes : ContDiff ℝ ∞ e := contDiff_iff_contDiffAt.2 fun t =>
    (contDiffAt_stripInverse (hq t)).comp (f := fun t => g t / ρ) t (hg.div_const ρ).contDiffAt
  have hep : Periodic e (2 * π) := fun t => by simp only [he, hgp t]
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * π)) hes.continuous.continuousOn
  set Λ := 4 * (|B| + 1) with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have heB : ∀ t, |e t| < 1 / 4 * Λ := fun t => by
    obtain ⟨t', ht', he'⟩ := hep.exists_mem_Ico₀ Real.two_pi_pos t
    rw [he']
    linarith [hB t' (Ico_subset_Icc_self ht'), le_abs_self B, Real.norm_eq_abs (e t')]
  set U : ℝ → ℝ := fun w => ρ * stripValue (Λ * w) with hU
  have hUs : ContDiff ℝ ∞ U :=
    contDiff_const.mul (contDiff_stripValue.comp (contDiff_const.mul contDiff_id))
  have hUb : ∀ w, |U w| ≤ ρ := fun w => by
    rw [hU, abs_mul, abs_of_pos hρ0]
    exact mul_le_of_le_one_right hρ0.le (abs_stripValue_lt _).le
  set A : ℝ × ℝ → ℝ × ℝ :=
    fun p => (p.1 + κ * U p.2, U p.2 + g (p.1 + κ * U p.2) - g p.1) with hA
  have hAs : ContDiff ℝ ∞ A :=
    (contDiff_fst.add (contDiff_const.mul (hUs.comp contDiff_snd))).prodMk
      (((hUs.comp contDiff_snd).add (hg.comp (contDiff_fst.add
        (contDiff_const.mul (hUs.comp contDiff_snd))))).sub (hg.comp contDiff_fst))
  refine ⟨A, fun t => e t / Λ, hAs, fun p => ?_, fun u y => ?_, ?_, fun p => ?_, fun t => ?_,
    hes.div_const Λ, fun t => by simp only [hep t], fun t => ?_, fun t => ?_⟩
  · calc |(A p).2| ≤ |U p.2| + |g (p.1 + κ * U p.2) - g p.1| := by
          simp only [hA, add_sub_assoc]; exact abs_add_le _ _
      _ ≤ ρ + L * |κ * U p.2| := add_le_add (hUb _) ((hlip _ _).trans (by simp))
      _ ≤ ρ + |κ| * L * 1 := by
          rw [abs_mul]
          have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
          nlinarith [hUb p.2, abs_nonneg κ, mul_nonneg hL0 (abs_nonneg κ)]
      _ < 1 := by linarith
  · have h : u + 2 * π + κ * U y = u + κ * U y + 2 * π := by ring
    simp only [hA, h, hgp u, hgp (u + κ * U y), Prod.mk_add_mk, add_zero]
  · rintro ⟨t₁, w₁⟩ ⟨t₂, w₂⟩ h
    simp only [hA, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    have h3 : U w₁ - U w₂ = g t₁ - g t₂ := by linarith
    have h4 : t₁ - t₂ = -κ * (U w₁ - U w₂) := by linarith
    have h5 := hlip t₁ t₂
    rw [← h3, h4, abs_mul, abs_neg] at h5
    have h6 : |U w₁ - U w₂| = 0 := by nlinarith [abs_nonneg (U w₁ - U w₂)]
    have h7 : U w₁ = U w₂ := sub_eq_zero.1 (abs_eq_zero.1 h6)
    refine Prod.ext (by simpa [h7] using h1) ?_
    exact mul_left_cancel₀ hΛ0.ne' (strictMono_stripValue.injective
      (mul_left_cancel₀ hρ0.ne' h7))
  · obtain ⟨t, w⟩ := p
    suffices hi : Injective (fderiv ℝ A (t, w)) from
      ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ A (t, w)).toLinearMap)).1 hi⟩
    have hUd : HasDerivAt U (ρ * (1 / ((1 + (Λ * w) ^ 2) * √(1 + (Λ * w) ^ 2)) * Λ)) w := by
      simpa using ((hasDerivAt_stripValue (Λ * w)).comp w
        ((hasDerivAt_id w).const_mul Λ)).const_mul ρ
    set c := ρ * (1 / ((1 + (Λ * w) ^ 2) * √(1 + (Λ * w) ^ 2)) * Λ)
    have hc : c ≠ 0 := by positivity
    have hs : HasFDerivAt (fun p : ℝ × ℝ => U p.2) (c • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, w) :=
      HasDerivAt.comp_hasFDerivAt (f := Prod.snd) (t, w) hUd hasFDerivAt_snd
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1 + κ * U p.2)
        (ContinuousLinearMap.fst ℝ ℝ ℝ + κ • c • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, w) :=
      hasFDerivAt_fst.add (hs.const_mul κ)
    have h2 := hs.add (HasDerivAt.comp_hasFDerivAt (f := fun p : ℝ × ℝ => p.1 + κ * U p.2) (t, w)
      (hd (t + κ * U w)).hasDerivAt h1)
    have h3 := h2.sub (HasDerivAt.comp_hasFDerivAt (f := Prod.fst) (t, w) (hd t).hasDerivAt
      hasFDerivAt_fst)
    rw [show fderiv ℝ A (t, w) = _ from (h1.prodMk h3).fderiv]
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    simp only [ContinuousLinearMap.prod_apply, sub_apply,
      add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.mk_eq_zero] at hab
    obtain ⟨ha, hb⟩ := hab
    rw [ha, mul_zero, add_zero, show a = -(κ * (c * b)) by linarith] at hb
    have hpos : 0 < 1 + κ * deriv g t := by
      have := neg_abs_le (κ * deriv g t)
      rw [abs_mul] at this
      nlinarith [hL t, abs_nonneg κ]
    have hb0 : c * b = 0 := (mul_eq_zero.1 (show (1 + κ * deriv g t) * (c * b) = 0 by
      linarith)).resolve_left hpos.ne'
    refine Prod.mk_eq_zero.2 ⟨?_, (mul_eq_zero.1 hb0).resolve_left hc⟩
    rw [show a = -(κ * (c * b)) by linarith, hb0, mul_zero, neg_zero]
  · simp [hA, hU, stripValue]
  · rw [abs_div, abs_of_pos hΛ0, div_lt_iff₀ hΛ0]
    exact heB t
  · have h : U (e t / Λ) = g t := by
      simp only [hU, mul_div_cancel₀ _ hΛ0.ne', he, stripValue_stripInverse (hq t)]
      rw [mul_div_cancel₀ _ hρ0.ne']
    simp only [hA, h]
    exact Prod.ext rfl (by simp)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : Type*}
  [Finite n] {K : Set S} {G : n → ℝ × ℝ → S}

/-- **Sheared bands.**  Bands with the old cores pointwise and the old graphs, now of height less
than a quarter, in which no given point of a core has the angle of a given point of the graph. -/
theorem IsBandFamily.exists_sheared (hG : IsBandFamily K G) {g : n → ℝ → ℝ}
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hgp : ∀ i, Periodic (g i) (2 * π))
    (hgb : ∀ i t, |g i t| < 1) {P Q : n → Set ℝ} (hP : ∀ i, (P i).Countable)
    (hQ : ∀ i, (Q i).Countable) (hne : ∀ i, ∀ a ∈ P i, g i a ≠ 0) :
    ∃ (G' : n → ℝ × ℝ → S) (g' : n → ℝ → ℝ), IsBandFamily K G' ∧
      (∀ i, ContDiff ℝ ∞ (g' i) ∧ Periodic (g' i) (2 * π) ∧ ∀ t, |g' i t| < 1 / 4) ∧
      (∀ i t, G' i (t, 0) = G i (t, 0)) ∧
      (∀ i, (range fun t => G' i (t, g' i t)) = range fun t => G i (t, g i t)) ∧
      ∀ i, ∀ a ∈ P i, ∀ b ∈ Q i, ∀ t, G' i (t, g' i t) = G i (b, g i b) →
        Circle.exp t ≠ Circle.exp a := by
  have hbd : ∀ i, ∃ M L : ℝ, M < 1 ∧ (∀ t, |g i t| ≤ M) ∧ ∀ t, |deriv (g i) t| ≤ L := fun i => by
    obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 Real.two_pi_pos.le)
      (hg i).continuous.abs.continuousOn
    obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (2 * π))
      ((hg i).continuous_deriv (by simp)).continuousOn
    refine ⟨|g i t₀|, L, hgb i t₀, fun t => ?_, fun t => ?_⟩
    · obtain ⟨t', ht', he⟩ := (hgp i).exists_mem_Ico₀ Real.two_pi_pos t
      rw [he]
      exact ht₀ (Ico_subset_Icc_self ht')
    · obtain ⟨t', ht', he⟩ := (periodic_deriv (hgp i)).exists_mem_Ico₀ Real.two_pi_pos t
      rw [he]
      exact hL t' (Ico_subset_Icc_self ht')
  choose M L hM hgM hL using hbd
  have hsmall : ∀ᶠ κ : ℝ in 𝓝 0, ∀ i, |κ| * L i < (1 - M i) / 2 := eventually_all.2 fun i =>
    (continuous_abs.mul continuous_const).continuousAt.eventually_lt continuousAt_const
      (show |(0 : ℝ)| * L i < _ by rw [abs_zero, zero_mul]; linarith [hM i])
  set Bad : Set ℝ := ⋃ i, ⋃ j : ℤ, ⋃ a ∈ P i, ⋃ b ∈ Q i, {(b - a + j * (2 * π)) / g i a}
  have hBad : Bad.Countable := countable_iUnion fun i => countable_iUnion fun j =>
    (hP i).biUnion fun a _ => (hQ i).biUnion fun b _ => countable_singleton _
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hsmall
  obtain ⟨κ, hκB, hκ⟩ := (Set.Countable.dense_compl ℝ hBad).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.2 (show -δ < δ by linarith))
  have hκd : ∀ i, |κ| * L i < (1 - M i) / 2 :=
    hδs (by rw [Real.dist_0_eq_abs, abs_lt]; exact hκ)
  choose A g' hA hAb hAp hAi hAd hA0 hg's hg'p hg'b hAg using fun i =>
    exists_shear (hg i) (hgp i) (hM i) (hgM i) (hL i) (hκd i)
  refine ⟨fun i => G i ∘ A i, g',
    ⟨fun i => (hG.isBand i).comp (hA i) (hAb i) (hAp i) (hAi i) (hAd i),
      fun i j p q _ _ h => hG.eq_of_apply_eq i j _ _ (hAb i p) (hAb j q) h,
      fun i p _ => hG.notMem i _ (hAb i p)⟩,
    fun i => ⟨hg's i, hg'p i, hg'b i⟩, fun i t => by simp [hA0], fun i => ?_, ?_⟩
  · simp only [comp_apply, hAg]
    exact (surjective_of_add_period (continuous_id.add (continuous_const.mul (hg i).continuous))
      fun t => by simp only [id, Pi.add_apply, Pi.mul_apply, hgp i t]; ring).range_comp
        fun u => G i (u, g i u)
  · intro i a ha b hb t he hta
    simp only [comp_apply, hAg] at he
    obtain ⟨-, m, hm⟩ := (hG.isBand i).injective _ _ (hgb i _) (hgb i _) he
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hta
    refine hκB (mem_iUnion₂.2 ⟨i, m - k, mem_iUnion₂.2 ⟨a, ha, mem_iUnion₂.2 ⟨b, hb, ?_⟩⟩⟩)
    rw [mem_singleton_iff, eq_div_iff (hne i a ha)]
    have hga : g i t = g i a := by rw [hk]; exact (hgp i).int_mul k a
    rw [hga] at hm
    push_cast
    linarith

end FloerAnalysis.Isotopy
