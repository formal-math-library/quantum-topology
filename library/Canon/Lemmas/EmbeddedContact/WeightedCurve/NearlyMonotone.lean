import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# Nearly monotone functions

Let `f n` be continuous functions on the line. If all limits of their translates are monotone, and
the constant limits have values in a discrete set, then the `f n` are nearly monotone for large `n`.
Otherwise they fall from some value `Λ` that is not in the set. A constant limit `Λ` is excluded, so
`f n` has fallen by a fixed amount within a bounded time after the last time at which it has the
value `Λ`, and a limit of the translates by these times is not monotone.

## Main results

* `EmbeddedContact.exists_forall_le_add`
-/

open Filter Set Topology

namespace EmbeddedContact

section

variable {f : ℕ → ℝ → ℝ} {S : Set ℝ}
  (hlim : ∀ (φ : ℕ → ℕ) (a : ℕ → ℝ), StrictMono φ → (∃ B, ∀ n, |f (φ n) (a n)| ≤ B) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ g : ℝ → ℝ, Monotone g ∧
      (∀ b t, Tendsto b atTop (𝓝 t) →
        Tendsto (fun n => f (φ (ψ n)) (a (ψ n) + b n)) atTop (𝓝 (g t))) ∧
      ∀ c, (∀ t, g t = c) → c ∈ S)

include hlim

/-- A value that no constant limit has is left in a bounded time. -/
theorem exists_le_abs_sub {Λ : ℝ} (hΛ : Λ ∉ S) : ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧
    ∀ᶠ n in atTop, ∀ a, ∃ t ∈ Icc (-R) R, δ ≤ |f n (a + t) - Λ| := by
  by_contra! h
  have h1 (k : ℕ) : ∃ᶠ n in atTop, ∃ a, ∀ t ∈ Icc (-((k : ℝ) + 1)) (k + 1),
      |f n (a + t) - Λ| < 1 / ((k : ℝ) + 1) :=
    h (k + 1) _ (by positivity) (by positivity)
  obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_frequently h1
  choose a ha using h2
  have h3 (n : ℕ) : (0 : ℝ) < n + 1 := by positivity
  obtain ⟨ψ, hψ, g, -, hg, hS⟩ := hlim φ a hφ ⟨|Λ| + 1, fun n => by
    have h4 := ha n 0 ⟨(neg_neg_of_pos (h3 n)).le, (h3 n).le⟩
    rw [add_zero] at h4
    have h5 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (h3 n)).2 (by simp)
    linarith [abs_sub_abs_le_abs_sub (f (φ n) (a n)) Λ]⟩
  refine hΛ (hS Λ fun t => tendsto_nhds_unique (hg (fun _ => t) t tendsto_const_nhds) ?_)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop))
  obtain ⟨N, hN⟩ := exists_nat_ge |t|
  filter_upwards [eventually_ge_atTop N] with n hn
  have h4 : (N : ℝ) ≤ ψ n := Nat.cast_le.2 (hn.trans hψ.le_apply)
  exact (ha (ψ n) t (abs_le.1 (by linarith))).le

/-- Limits of translates do not fall. -/
theorem not_frequently_le_sub {Λ δ D : ℝ} (hδ : 0 < δ) :
    ¬ ∃ᶠ n in atTop, ∃ c, ∃ d ∈ Icc 0 D, f n c = Λ ∧ f n (c + d) ≤ Λ - δ := by
  intro h
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop h
  choose c d hd hc hcd using h1
  obtain ⟨T, hT, χ, hχ, h2⟩ := isCompact_Icc.tendsto_subseq hd
  obtain ⟨ψ, hψ, g, hg, h3, -⟩ := hlim (φ ∘ χ) (c ∘ χ) (hφ.comp hχ)
    ⟨|Λ|, fun n => (congrArg abs (hc (χ n))).le⟩
  have h4 : g 0 = Λ := tendsto_nhds_unique (h3 (fun _ => 0) 0 tendsto_const_nhds)
    (tendsto_const_nhds.congr fun n => by simp [hc])
  have h5 : g T ≤ Λ - δ := le_of_tendsto (h3 (d ∘ χ ∘ ψ) T (h2.comp hψ.tendsto_atTop))
    (Eventually.of_forall fun n => hcd _)
  linarith [hg hT.1]

omit hlim in
/-- A continuous function that falls from a value to a smaller one has fallen to some extent within
a bounded time after the last time at which it has the value. -/
theorem exists_le_sub_of_fall {F : ℝ → ℝ} (hF : Continuous F) {s t Λ R δ δ' : ℝ} (hst : s ≤ t)
    (hs : Λ ≤ F s) (ht : F t ≤ Λ - δ') (hδ' : 0 < δ') (hδ : 0 < δ)
    (h : ∀ a, ∃ t ∈ Icc (-R) R, δ ≤ |F (a + t) - Λ|) :
    ∃ c, ∃ d ∈ Icc 0 (2 * R), F c = Λ ∧ F (c + d) ≤ Λ - min δ δ' := by
  have h1 : IsCompact (Icc s t ∩ F ⁻¹' Ici Λ) :=
    isCompact_Icc.inter_right (isClosed_Ici.preimage hF)
  obtain ⟨⟨hc, hc'⟩, h2⟩ := h1.isGreatest_sSup ⟨s, ⟨le_rfl, hst⟩, hs⟩
  set c := sSup (Icc s t ∩ F ⁻¹' Ici Λ)
  -- `c` is the last time at which the function has the value
  have h3 {x : ℝ} (hx : c < x) (hx' : x ≤ t) : F x < Λ := by
    by_contra! h3
    exact (h2 ⟨⟨hc.1.trans hx.le, hx'⟩, h3⟩).not_gt hx
  have hcΛ : F c = Λ := by
    obtain ⟨x, hx, hxΛ⟩ := intermediate_value_Icc' hc.2 hF.continuousOn
      ⟨ht.trans (by linarith), hc'⟩
    rcases hx.1.eq_or_lt with rfl | hx'
    · exact hxΛ
    · exact ((h3 hx' hx.2).ne hxΛ).elim
  refine ⟨c, ?_⟩
  rcases le_or_gt (t - c) (2 * R) with h4 | h4
  · exact ⟨t - c, ⟨sub_nonneg.2 hc.2, h4⟩, hcΛ, by
      rw [add_sub_cancel]
      linarith [min_le_right δ δ']⟩
  · obtain ⟨r, hr, h5⟩ := h (c + R)
    refine ⟨R + r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, hcΛ, ?_⟩
    rw [← add_assoc]
    rcases (show c ≤ c + R + r by linarith [hr.1]).eq_or_lt with h6 | h6
    · rw [← h6, hcΛ, sub_self, abs_zero] at h5
      linarith
    · have h7 := h3 h6 (by linarith [hr.2])
      rw [abs_of_neg (sub_neg.2 h7)] at h5
      linarith [min_le_left δ δ']

/-- Bounded values do not fall. -/
theorem not_frequently_add_le (hf : ∀ n, Continuous (f n)) (hS : ∀ B, (S ∩ Icc (-B) B).Finite)
    {B ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ᶠ n in atTop, ∃ s t, s ≤ t ∧ f n t + ε ≤ f n s ∧ -B ≤ f n t ∧ f n s ≤ B := by
  intro h
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop h
  choose s t hst h2 h3 h4 using h1
  obtain ⟨u, hu, χ, hχ, h5⟩ := isCompact_Icc.tendsto_subseq (s := Icc (-B) B)
    (x := fun n => f (φ n) (t n)) fun n => ⟨h3 n, by linarith [h2 n, h4 n]⟩
  -- a value between the ends that no constant limit has
  obtain ⟨Λ, hΛ, hΛS⟩ := (Ioo_infinite (show u < u + ε by linarith)).exists_notMem_finite
    (hS (|u| + ε))
  have hΛS : Λ ∉ S := fun h' => hΛS ⟨h', by linarith [neg_abs_le u, hΛ.1], by
    linarith [le_abs_self u, hΛ.2]⟩
  obtain ⟨R, δ, hR, hδ, h6⟩ := exists_le_abs_sub hlim hΛS
  have hδ' : 0 < (Λ - u) / 2 := by linarith [hΛ.1]
  refine not_frequently_le_sub hlim (Λ := Λ) (D := 2 * R) (lt_min hδ hδ') ?_
  refine (hφ.comp hχ).tendsto_atTop.frequently (Eventually.frequently ?_)
  filter_upwards [h5.eventually (gt_mem_nhds (show u < Λ - (Λ - u) / 2 by linarith [hΛ.1])),
    h5.eventually (lt_mem_nhds (show Λ - ε < u by linarith [hΛ.2])),
    (hφ.comp hχ).tendsto_atTop.eventually h6] with n h7 h8 h9
  dsimp only [Function.comp_apply] at h7 h8 h9 ⊢
  exact exists_le_sub_of_fall (hf _) (hst (χ n)) (by linarith [h2 (χ n)]) h7.le hδ' hδ h9

end

/-- **Nearly monotone functions**: if all limits of translates of continuous functions `f n` are
monotone, and the constant ones have values in a discrete set, the `f n` are nearly monotone. -/
theorem exists_forall_le_add {f : ℕ → ℝ → ℝ} {S : Set ℝ} {L : ℝ} (hf : ∀ n, Continuous (f n))
    (hS : ∀ B, (S ∩ Icc (-B) B).Finite)
    (hlim : ∀ (φ : ℕ → ℕ) (a : ℕ → ℝ), StrictMono φ → (∃ B, ∀ n, |f (φ n) (a n)| ≤ B) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ g : ℝ → ℝ, Monotone g ∧
        (∀ b t, Tendsto b atTop (𝓝 t) →
          Tendsto (fun n => f (φ (ψ n)) (a (ψ n) + b n)) atTop (𝓝 (g t))) ∧
        ∀ c, (∀ t, g t = c) → c ∈ S)
    (htop : ∀ δ > 0, ∀ᶠ n in atTop, ∀ᶠ s in atTop, f n s ∈ Icc (-δ) (L + δ))
    (hbot : ∀ δ > 0, ∀ᶠ n in atTop, ∀ᶠ s in atBot, f n s ∈ Icc (-δ) (L + δ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∀ s t, s ≤ t → f n s ≤ f n t + ε) ∧ ∀ t, f n t ∈ Icc (-ε) (L + ε) := by
  have hL : 0 ≤ L := by
    by_contra! h
    obtain ⟨n, hn⟩ := (htop (-L / 4) (by linarith)).exists
    obtain ⟨s, hs⟩ := hn.exists
    linarith [hs.1, hs.2]
  have h1 := not_frequently_add_le hlim hf hS (B := L + ε) (show 0 < ε / 4 by positivity)
  rw [not_frequently] at h1
  filter_upwards [h1, htop (ε / 4) (by positivity), hbot (ε / 4) (by positivity)] with n hn hp hq
  have h2 (s t) (hst : s ≤ t) : f n s ≤ f n t + ε / 2 := by
    by_contra! h3
    refine hn ?_
    rcases lt_or_ge (L + ε) (f n s) with h4 | h4
    · -- from a high value to one at the top
      obtain ⟨t', ht', h5⟩ := ((eventually_ge_atTop s).and hp).exists
      obtain ⟨s', hs', h7⟩ := intermediate_value_Icc' ht' (hf n).continuousOn
        (show L + ε ∈ Icc (f n t') (f n s) from ⟨by linarith [h5.2], h4.le⟩)
      exact ⟨s', t', hs'.2, by linarith [h5.2], by linarith [h5.1], h7.le⟩
    · rcases lt_or_ge (f n t) (-ε) with h5 | h5
      · -- from a value at the bottom to a low one
        obtain ⟨s', hs', h6⟩ := ((eventually_le_atBot t).and hq).exists
        obtain ⟨t', ht', h8⟩ := intermediate_value_Icc' hs' (hf n).continuousOn
          (show -ε ∈ Icc (f n t) (f n s') from ⟨h5.le, by linarith [h6.1]⟩)
        exact ⟨s', t', ht'.1, by linarith [h6.1], by linarith, by linarith [h6.2]⟩
      · exact ⟨s, t, hst, by linarith, by linarith, h4⟩
  refine ⟨fun s t hst => by linarith [h2 s t hst], fun t => ⟨?_, ?_⟩⟩
  · obtain ⟨s, hs, h3⟩ := ((eventually_le_atBot t).and hq).exists
    linarith [h2 s t hs, h3.1]
  · obtain ⟨s, hs, h3⟩ := ((eventually_ge_atTop t).and hp).exists
    linarith [h2 t s hs, h3.2]

end EmbeddedContact
