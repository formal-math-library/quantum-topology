/-
Double covers of an annulus that join two parallels to a closed braid, and a motion that keeps them.
-/
import Canon.Lasagna.SphereProduct.Proofs.Exchange.Swap
import Canon.Lemmas.StableMappingClass.EarleEells.Germ

/-!
# Double covers between two parallels and a closed braid

The saddle that joins two parallels of one direction is the double cover `(z - 7/12)² = G (t, θ)` of
an annulus with one branch point.  A motion that begins with the exchange of the parallels and ends
at the identity keeps it at every height.

## Main definitions and results

* `Knot.IsBraidCover G s δ`: the functions `G`, with the closed braid `z = 7/12 ± s θ` at the end.
* `Knot.IsBraidCover.exists_exponent`: a logarithm of `s`.
* `Knot.exists_speeds`: the speeds of the two parts of the motion.
* `Knot.IsBraidCover.slide_spins_mem_iff`: the motion keeps the double cover.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The speeds of the two parts of the motion that keeps a double cover. -/
theorem exists_speeds {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ u v : ℝ → ℝ, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧ (∀ ρ, v ρ ∈ Icc (0 : ℝ) 1) ∧
      (∀ ρ ≤ 1 / 4, u ρ = 0 ∧ v ρ = 0) ∧
      (u (1 / 2) = 1 ∧ v (1 / 2) = 1) ∧ (u 1 = 0 ∧ v 1 = 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, t ≤ δ ∧ u ((1 + t) / 2) = 1 ∨
        v ((1 + t) / 2) = 0 ∧ (u ((1 + t) / 2) = 1 ∨ 1 - δ ≤ t) := by
  have hs := Real.smoothTransition.contDiff (n := ⊤)
  have hc : ∀ a : ℝ, ContDiff ℝ ∞ fun ρ : ℝ =>
      Real.smoothTransition (4 * ρ - 1) * (1 - Real.smoothTransition ((2 * ρ - 1 - a) / δ)) :=
    fun a => (hs.comp (by fun_prop)).mul (contDiff_const.sub (hs.comp (by fun_prop)))
  have h4 : ∀ ρ : ℝ, 1 / 2 ≤ ρ → Real.smoothTransition (4 * ρ - 1) = 1 := fun ρ hρ =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have h0 : ∀ {ρ a : ℝ}, 2 * ρ - 1 ≤ a → Real.smoothTransition ((2 * ρ - 1 - a) / δ) = 0 :=
    fun h => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith) hδ.le)
  have h1 : ∀ {ρ a : ℝ}, a + δ ≤ 2 * ρ - 1 → Real.smoothTransition ((2 * ρ - 1 - a) / δ) = 1 :=
    fun h => Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))
  refine ⟨_, _, hc (1 - δ), hc 0, fun ρ => ⟨?_, ?_⟩, fun ρ hρ => ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    fun t ht => ?_⟩
  · exact mul_nonneg (Real.smoothTransition.nonneg _)
      (sub_nonneg.2 (Real.smoothTransition.le_one _))
  · exact mul_le_one₀ (Real.smoothTransition.le_one _)
      (sub_nonneg.2 (Real.smoothTransition.le_one _))
      (sub_le_self _ (Real.smoothTransition.nonneg _))
  · simp only [Real.smoothTransition.zero_of_nonpos (show 4 * ρ - 1 ≤ 0 by linarith), zero_mul,
      and_self]
  · rw [h4 _ le_rfl, h0 (by linarith), sub_zero, mul_one]
  · rw [h4 _ le_rfl, h0 (by linarith), sub_zero, mul_one]
  · rw [h1 (by linarith), sub_self, mul_zero]
  · rw [h1 (by linarith), sub_self, mul_zero]
  · have e := h4 ((1 + t) / 2) (by linarith [ht.1])
    rw [e]
    rcases le_total t δ with h | h
    · exact .inl ⟨h, by rw [h0 (by linarith), sub_zero, mul_one]⟩
    · refine .inr ⟨by rw [h1 (by linarith), sub_self, mul_zero], ?_⟩
      rcases le_total t (1 - δ) with h' | h'
      · exact .inl (by rw [h0 (by linarith), sub_zero, mul_one])
      · exact .inr h'

/-- **The double covers that join two parallels to a closed braid.**  The points `z` with
`(z - 7/12)² = G (t, θ)` are the places `1/2` and `2/3` near `t = 0`; near `t = 1` they are the
points `7/12 ± s θ` of one closed curve; and they meet at one point between. -/
structure IsBraidCover (G : ℝ × ℝ → ℂ) (s : ℝ → ℂ) (δ : ℝ) : Prop where
  /-- The function is continuous. -/
  continuous : Continuous G
  /-- It has the period of the circle. -/
  periodic : ∀ t θ, G (t, θ + 2 * Real.pi) = G (t, θ)
  /-- The closed braid is smooth. -/
  contDiff_root : ContDiff ℝ ∞ s
  /-- Its two strands do not meet. -/
  root_ne_zero : ∀ θ, s θ ≠ 0
  /-- They are exchanged along the circle. -/
  root_add : ∀ θ, s (θ + 2 * Real.pi) = -s θ
  /-- The margin is positive. -/
  margin_pos : 0 < δ
  /-- The two parallels. -/
  eq_of_le : ∀ t ∈ Icc 0 δ, ∀ θ, G (t, θ) = 1 / 144
  /-- The closed braid. -/
  eq_of_ge : ∀ t ∈ Icc (1 - δ) 1, ∀ θ, G (t, θ) = s θ ^ 2
  /-- The one zero. -/
  exists_zero : ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∃ θ₀, ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ,
    G (t, θ) = 0 ↔ t = t₀ ∧ ∃ k : ℤ, θ = θ₀ + k * (2 * Real.pi)

/-- The exponents between that of a closed braid and the one that grows at fixed speed. -/
def mixedExponent (ℓ : ℝ → ℂ) (w : ℤ) (v t : ℝ) : ℂ := (1 - v) * ℓ t + v * turning w t

/-- They are smooth. -/
theorem contDiff_mixedExponent {ℓ : ℝ → ℂ} (hℓ : ContDiff ℝ ∞ ℓ) (w : ℤ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ fun p : ℝ × ℝ => mixedExponent ℓ w (v p.1) p.2 := by
  have h := Complex.ofRealCLM.contDiff.comp (hv.comp (contDiff_fst (E := ℝ) (F := ℝ)))
  exact ((contDiff_const.sub h).mul (hℓ.comp contDiff_snd)).add
    (h.mul ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))

/-- The last of them. -/
theorem mixedExponent_one (ℓ : ℝ → ℂ) (w : ℤ) : mixedExponent ℓ w 1 = turning w := by
  funext t
  simp [mixedExponent]

/-- They grow by the same number of half turns. -/
theorem mixedExponent_add_two_pi {ℓ : ℝ → ℂ} {w : ℤ}
    (hper : ∀ t, ℓ (t + 2 * Real.pi) = ℓ t + w * Real.pi * Complex.I) (v t : ℝ) :
    mixedExponent ℓ w v (t + 2 * Real.pi) = mixedExponent ℓ w v t + w * Real.pi * Complex.I := by
  rw [mixedExponent, mixedExponent, hper, turning_add_two_pi]
  ring

/-- Their real parts are bounded. -/
theorem abs_re_mixedExponent_le {ℓ : ℝ → ℂ} {w : ℤ} {M : ℝ} (hM : ∀ t, |(ℓ t).re| ≤ M) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) (t : ℝ) : |(mixedExponent ℓ w v t).re| ≤ M := by
  have e : (mixedExponent ℓ w v t).re = (1 - v) * (ℓ t).re := by
    simp [mixedExponent, turning]
  rw [e, abs_mul, abs_of_nonneg (by linarith [hv.2])]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hv.1])).trans (hM t)

namespace IsBraidCover

variable {G : ℝ × ℝ → ℂ} {s : ℝ → ℂ} {δ : ℝ}

/-- The margin may be taken smaller. -/
theorem mono (h : IsBraidCover G s δ) {δ' : ℝ} (h0 : 0 < δ') (hδ : δ' ≤ δ) :
    IsBraidCover G s δ' :=
  { h with
    margin_pos := h0
    eq_of_le := fun t ht => h.eq_of_le t ⟨ht.1, ht.2.trans hδ⟩
    eq_of_ge := fun t ht => h.eq_of_ge t ⟨by linarith [ht.1], ht.2⟩ }

/-- The function is bounded. -/
theorem exists_bound (h : IsBraidCover G s δ) :
    ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, ‖G (t, θ)‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * Real.pi))).exists_bound_of_continuousOn
      h.continuous.continuousOn
  refine ⟨B, fun t ht θ => ?_⟩
  obtain ⟨θ', hθ', e⟩ := (show Function.Periodic (fun θ => G (t, θ)) (2 * Real.pi) from
    fun θ => h.periodic t θ).exists_mem_Ico₀ Real.two_pi_pos θ
  rw [show G (t, θ) = G (t, θ') from e]
  exact hB _ ⟨ht, Ico_subset_Icc_self hθ'⟩

/-- **The closed braid has a logarithm**, which grows by an odd number of half turns along the
circle. -/
theorem exists_exponent (h : IsBraidCover G s δ) : ∃ (w : ℤ) (ℓ : ℝ → ℂ) (M : ℝ), Odd w ∧
    ContDiff ℝ ∞ ℓ ∧ (∀ t, ℓ (t + 2 * Real.pi) = ℓ t + w * Real.pi * Complex.I) ∧
    (∀ t, |(ℓ t).re| ≤ M) ∧ ∀ t, Complex.exp (ℓ t) = s t := by
  obtain ⟨L, hL, hLs, -⟩ := StableMappingClass.EarleEells.exists_smooth_log
    (X := fun t => s t / s 0) (h.contDiff_root.div_const _)
    (fun t => div_ne_zero (h.root_ne_zero t) (h.root_ne_zero 0))
    (isPreconnected_singleton (x := (0 : ℝ))) (mem_singleton 0)
    (fun t ht => by rw [mem_singleton_iff.1 ht, div_self (h.root_ne_zero 0)])
  have he : ∀ t, Complex.exp (L t + Complex.log (s 0)) = s t := fun t => by
    rw [Complex.exp_add, hLs, Complex.exp_log (h.root_ne_zero 0),
      div_mul_cancel₀ _ (h.root_ne_zero 0)]
  set ℓ : ℝ → ℂ := fun t => L t + Complex.log (s 0) with hℓ'
  have hℓ : ContDiff ℝ ∞ ℓ := hL.add contDiff_const
  have hc : Complex.exp (ℓ (0 + 2 * Real.pi) - ℓ 0) = Complex.exp (Real.pi * Complex.I) := by
    rw [Complex.exp_sub, he, he, h.root_add, neg_div, div_self (h.root_ne_zero 0),
      Complex.exp_pi_mul_I]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hc
  have hper : ∀ t, ℓ (t + 2 * Real.pi) = ℓ t + (2 * n + 1 : ℤ) * Real.pi * Complex.I := by
    refine congrFun (Complex.eq_of_forall_exp_eq_exp (f := fun t => ℓ (t + 2 * Real.pi))
      (g := fun t => ℓ t + (2 * n + 1 : ℤ) * Real.pi * Complex.I)
      (hℓ.continuous.comp (continuous_add_const _)) (hℓ.continuous.add continuous_const)
      (fun t => ?_) (x₀ := 0) ?_)
    · have e : ((2 * n + 1 : ℤ) : ℂ) * Real.pi * Complex.I =
          Real.pi * Complex.I + n * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [he, h.root_add, e, Complex.exp_add, he, Complex.exp_add, Complex.exp_pi_mul_I,
        Complex.exp_int_mul_two_pi_mul_I]
      ring
    · push_cast
      linear_combination hn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 (2 * Real.pi))
    (f := fun t => (ℓ t).re) (Complex.continuous_re.comp hℓ.continuous).continuousOn
  refine ⟨2 * n + 1, ℓ, M, odd_two_mul_add_one n, hℓ, hper, fun t => ?_, he⟩
  obtain ⟨t', ht', e⟩ := (show Function.Periodic (fun t => (ℓ t).re) (2 * Real.pi) from
    fun t => by simp [hper]).exists_mem_Ico₀ Real.two_pi_pos t
  rw [show (ℓ t).re = (ℓ t').re from e]
  exact hM _ (Ico_subset_Icc_self ht')

/-- **A motion that keeps the double cover** at every height. -/
theorem slide_spins_mem_iff (h : IsBraidCover G s δ) {ℓ : ℝ → ℂ} {w : ℤ} (hw : Odd w)
    (hper : ∀ t, ℓ (t + 2 * Real.pi) = ℓ t + w * Real.pi * Complex.I) {M B : ℝ}
    (hM : ∀ t, |(ℓ t).re| ≤ M) (he : ∀ t, Complex.exp (ℓ t) = s t)
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, Real.exp (2 * M) * ‖G (t, θ)‖ ≤ B) {t u v : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (huv : t ≤ δ ∧ u = 1 ∨ v = 0 ∧ (u = 1 ∨ 1 - δ ≤ t)) (x : ℝ × ℂ) :
    ((slide (7 / 12) B (mixedExponent ℓ w v) u (spins v x)).2 - 7 / 12) ^ 2 =
        G (t, (slide (7 / 12) B (mixedExponent ℓ w v) u (spins v x)).1) ↔
      (x.2 - 7 / 12) ^ 2 = G (t, x.1) := by
  have key : ∀ y : ℝ × ℂ, ((slide (7 / 12) B (mixedExponent ℓ w v) 1 y).2 - 7 / 12) ^ 2 =
      G (t, (slide (7 / 12) B (mixedExponent ℓ w v) 1 y).1) ↔ (y.2 - 7 / 12) ^ 2 = G (t, y.1) := by
    have hd : ∀ y : ℝ × ℂ, (y.2 - 7 / 12) ^ 2 = G (t, y.1) →
        braidDist (7 / 12) (mixedExponent ℓ w v) y ≤ B := fun y hy => by
      refine le_trans ?_ (hB t ht y.1)
      rw [braidDist, Complex.normSq_eq_norm_sq, norm_mul, mul_pow, ← norm_pow (y.2 - 7 / 12), hy,
        Complex.norm_exp, ← Real.exp_nat_mul, Complex.neg_re]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      push_cast
      linarith [neg_le_of_abs_le (abs_re_mixedExponent_le (w := w) hM hv y.1)]
    intro y
    by_cases hy : braidDist (7 / 12) (mixedExponent ℓ w v) y ≤ B
    · rw [slide_one (mixedExponent_add_two_pi hper v) hw hy]
      simp only [h.periodic]
      rw [show (2 * (7 / 12) - y.2 - 7 / 12) ^ 2 = (y.2 - 7 / 12) ^ 2 by ring]
    · refine iff_of_false (fun h' => hy ?_) fun h' => hy (hd y h')
      rw [← braidDist_slide (B := B) 1 y]
      exact hd _ h'
  rcases huv with ⟨h0, rfl⟩ | ⟨rfl, rfl | h1⟩
  · rw [key, h.eq_of_le t ⟨ht.1, h0⟩, h.eq_of_le t ⟨ht.1, h0⟩, spins_snd_eq_iff]
  · rw [key, spins_zero]
  · have e : mixedExponent ℓ w 0 = ℓ := by
      funext t
      simp [mixedExponent]
    rw [spins_zero, h.eq_of_ge t ⟨h1, ht.2⟩, h.eq_of_ge t ⟨h1, ht.2⟩, e, ← he, ← he, slide_sub_sq]

end IsBraidCover

end Knot

end
