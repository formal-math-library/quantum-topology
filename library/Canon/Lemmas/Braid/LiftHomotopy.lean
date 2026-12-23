/-
Homotopies from the strands of a braid whose pairs have no winding to raised vertical strands.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.ProjIcc

/-!
# Raising the strands of a braid without linking

Let `n` strands over the unit interval start and end at the points `0, …, n - 1` of the real
axis and stay in the open box. The vertical strand at `p` is raised to a height above all the
strands, except near its two ends, and lowered likewise. Each strand deforms to the straight one
without meeting the raised and lowered ones of other slots. If the difference of two strands has
a logarithm with equal end values, the first strand deforms to its raised vertical strand
without meeting the second strand or the lowered vertical strand of its slot.

## Main results

* `Braid.exists_squeeze`: a strictly increasing map that squeezes the line into an interval and
  fixes a smaller one.
* `Braid.exists_raised_data`: the height and the profile of the raised strands.
-/

open Set Complex Filter Topology

open scoped ContDiff

namespace Braid

/-- A combination of two numbers on one side of a third one is not the third one. -/
theorem convexComb_ne {c x y w : ℝ} (hc : c ∈ Icc (0:ℝ) 1)
    (h : x < w ∧ y < w ∨ w < x ∧ w < y) : (1 - c) * x + c * y ≠ w := by
  obtain ⟨c0, c1⟩ := hc
  rcases eq_or_lt_of_le c0 with rfl | c0
  · rcases h with h | h <;> intro e <;> linarith [h.1]
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> intro e <;>
      nlinarith [mul_lt_mul_of_pos_left h2 c0, mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 c1)]

/-- A continuous strictly increasing map that fixes an interval and sends the line into a larger
open interval. -/
theorem exists_squeeze {lo hi d : ℝ} (h : lo ≤ hi) (hd : 0 < d) :
    ∃ f : ℝ → ℝ, Continuous f ∧ StrictMono f ∧ (∀ x ∈ Icc lo hi, f x = x) ∧
      ∀ x, f x ∈ Ioo (lo - d) (hi + d) := by
  let g : ℝ → ℝ := fun y => d * y / (d + |y|)
  have hpos : ∀ y : ℝ, 0 < d + |y| := fun y => by positivity
  have hgb : ∀ y, |g y| < d := fun y => by
    rw [abs_div, abs_mul, abs_of_pos hd, abs_of_pos (hpos y), div_lt_iff₀ (hpos y)]
    nlinarith [abs_nonneg y]
  have hg : StrictMono g := fun y y' hy => by
    rw [div_lt_div_iff₀ (hpos y) (hpos y')]
    have h2 := mul_pos (mul_pos hd hd) (sub_pos.2 hy)
    rcases le_or_gt 0 y with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hy.le)]
      nlinarith
    · rcases le_or_gt 0 y' with h0' | h0'
      · rw [abs_of_neg h0, abs_of_nonneg h0']
        nlinarith [mul_nonneg (mul_nonneg hd.le (neg_nonneg.2 h0.le)) h0']
      · rw [abs_of_neg h0, abs_of_neg h0']
        nlinarith
  have hgc : Continuous g :=
    (continuous_const.mul continuous_id).div₀ (continuous_const.add continuous_abs)
      fun y => (hpos y).ne'
  let c : ℝ → ℝ := fun x => projIcc lo hi h x
  refine ⟨fun x => c x + g (x - c x), ?_, fun x y hxy => ?_, fun x hx => ?_, fun x => ?_⟩
  · have : Continuous c := continuous_subtype_val.comp continuous_projIcc
    exact this.add (hgc.comp (continuous_id.sub this))
  · have h1 : c x ≤ c y := monotone_projIcc h hxy.le
    have h2 : x - c x ≤ y - c y := by
      simp only [c, coe_projIcc]
      rcases le_total hi x with hx | hx <;> rcases le_total hi y with hy | hy <;>
        rcases le_total lo x with lx | lx <;> rcases le_total lo y with ly | ly <;>
          simp [hx, hy, lx, ly, h] <;> linarith
    rcases h1.lt_or_eq with h1 | h1
    · exact add_lt_add_of_lt_of_le h1 (hg.monotone h2)
    · show c x + g (x - c x) < c y + g (y - c y)
      rw [h1]
      exact (add_lt_add_iff_left _).2 (hg (sub_lt_sub_right hxy _))
  · simp [c, g, projIcc_of_mem h hx]
  · have h1 := abs_lt.1 (hgb (x - c x))
    have h2 : c x ∈ Icc lo hi := (projIcc lo hi h x).2
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

variable {n : ℕ}

/-- **The height and profile of the raised strands.** For `n` strands in the open box from the
points `0, …, n - 1` back to them there are a height `h` and a profile `b` such that the straight
strands deform linearly to the strands avoiding the raised and lowered vertical strands of other
slots, and, where the difference of two strands has a logarithm with equal end values, the first
strand deforms inside the box to its raised vertical strand avoiding the second strand and the
lowered vertical strand of its slot. -/
theorem exists_raised_data (z : Fin n → ℝ → ℂ) (hz : ∀ k, Continuous (z k))
    (h0 : ∀ k, z k 0 = (k.val : ℂ)) (h1 : ∀ k, z k 1 = (k.val : ℂ))
    (hbox : ∀ k, ∀ s ∈ Icc (0:ℝ) 1,
      -1 / 2 < (z k s).re ∧ (z k s).re < n - 1 / 2 ∧ |(z k s).im| < 1)
    (hlog : ∀ p q, p ≠ q → ∃ ℓ : ℝ → ℂ, Continuous ℓ ∧ ℓ 1 = ℓ 0 ∧
      exp (ℓ 0) = (p.val : ℂ) - q.val ∧ ∀ s ∈ Icc (0:ℝ) 1, exp (ℓ s) = z p s - z q s) :
    ∃ (h : ℝ) (b : ℝ → ℝ), 0 < h ∧ h < 1 ∧ ContDiff ℝ ∞ b ∧ (∀ s, b s ∈ Icc (0:ℝ) 1) ∧
      (∀ s, s ∉ Ioo (0:ℝ) 1 → b s = 0) ∧
      (∀ p q, p ≠ q → ∀ u ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1,
        (1 - u : ℝ) * z p s + (u : ℝ) * ((p.val : ℂ) + (h * b s : ℝ) * I) ≠
            (q.val : ℂ) + (-(h * b s) : ℝ) * I ∧
          (1 - u : ℝ) * z p s + (u : ℝ) * (p.val : ℂ) ≠ (q.val : ℂ) + (h * b s : ℝ) * I) ∧
      ∀ p q, p ≠ q → ∃ F : ℝ → ℝ → ℂ, Continuous (Function.uncurry F) ∧
        (∀ s ∈ Icc (0:ℝ) 1, F 0 s = z p s ∧ F 1 s = (p.val : ℂ) + (h * b s : ℝ) * I) ∧
        (∀ u ∈ Icc (0:ℝ) 1, F u 0 = (p.val : ℂ) ∧ F u 1 = (p.val : ℂ)) ∧
        ∀ u ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1,
          (-1 / 2 ≤ (F u s).re ∧ (F u s).re ≤ n - 1 / 2 ∧ |(F u s).im| ≤ 1) ∧
            F u s ≠ z q s ∧ F u s ≠ (q.val : ℂ) + (-(h * b s) : ℝ) * I := by
  rcases isEmpty_or_nonempty (Fin n) with he | he
  · exact ⟨1 / 2, fun _ => 0, by norm_num, by norm_num, contDiff_const,
      fun _ => ⟨le_rfl, zero_le_one⟩, fun _ _ => rfl, fun p => (he.false p).elim,
      fun p => (he.false p).elim⟩
  -- margins of the strands in the box
  obtain ⟨M, hM0, hM1, d, hd0, hd1, hmar⟩ : ∃ M, 0 ≤ M ∧ M < 1 ∧ ∃ d, 0 < d ∧ d ≤ 1 / 2 ∧
      ∀ k, ∀ s ∈ Icc (0:ℝ) 1, |(z k s).im| ≤ M ∧
        -1 / 2 + d ≤ (z k s).re ∧ (z k s).re ≤ n - 1 / 2 - d := by
    have hm : ∀ k, ∃ e, 0 < e ∧ ∀ s ∈ Icc (0:ℝ) 1, e ≤ 1 - |(z k s).im| ∧
        e ≤ (z k s).re + 1 / 2 ∧ e ≤ n - 1 / 2 - (z k s).re := by
      intro k
      have hpos : ∀ s ∈ Icc (0:ℝ) 1, 0 < min (1 - |(z k s).im|)
          (min ((z k s).re + 1 / 2) (n - 1 / 2 - (z k s).re)) := fun s hs => by
        obtain ⟨a1, a2, a3⟩ := hbox k s hs
        exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
      obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
        (by have := hz k; fun_prop : ContinuousOn (fun s => min (1 - |(z k s).im|)
          (min ((z k s).re + 1 / 2) (n - 1 / 2 - (z k s).re))) (Icc (0:ℝ) 1))
      refine ⟨_, hpos s₀ hs₀, fun s hs => ?_⟩
      have := hmin hs
      simp only [mem_ofPred_eq, le_min_iff] at this
      exact this
    choose e he0 he using hm
    let k₀ := Classical.arbitrary (Fin n)
    obtain ⟨k₁, -, hk₁⟩ := Finset.exists_min_image Finset.univ e ⟨k₀, Finset.mem_univ _⟩
    refine ⟨1 - min (e k₁) (1 / 2), by linarith [min_le_right (e k₁) (1 / 2)],
      by linarith [lt_min (he0 k₁) one_half_pos], min (e k₁) (1 / 2),
      lt_min (he0 k₁) one_half_pos, min_le_right _ _, fun k s hs => ?_⟩
    have := (min_le_left (e k₁) (1 / 2)).trans (hk₁ k (Finset.mem_univ _))
    obtain ⟨a1, a2, a3⟩ := he k s hs
    exact ⟨by linarith, by linarith, by linarith⟩
  set h₁ := (2 * M + 1) / 3 with hh₁
  set h := (M + 2) / 3 with hh
  have hMh₁ : M < h₁ := by rw [hh₁]; linarith
  have hh₁h : h₁ < h := by rw [hh₁, hh]; linarith
  have hh1 : h < 1 := by rw [hh]; linarith
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Fin.pos_iff_nonempty.2 he)
  obtain ⟨f, hfc, hf, hfid, hfr⟩ := exists_squeeze (lo := -1 / 2 + d) (hi := n - 1 / 2 - d)
    (by linarith) hd0
  obtain ⟨g, hgc, hg, hgid, hgr⟩ := exists_squeeze (lo := -M) (hi := M) (by linarith)
    (show 0 < h₁ - M by linarith)
  let S : ℂ → ℂ := fun w => (f w.re : ℂ) + (g w.im : ℂ) * I
  have hS : Continuous S := by fun_prop
  have hSre : ∀ w, (S w).re = f w.re := fun w => by simp [S]
  have hSim : ∀ w, (S w).im = g w.im := fun w => by simp [S]
  have hSinj : Function.Injective S := fun w w' e =>
    Complex.ext (hf.injective (by rw [← hSre, ← hSre, e]))
      (hg.injective (by rw [← hSim, ← hSim, e]))
  have hSz : ∀ k, ∀ s ∈ Icc (0:ℝ) 1, S (z k s) = z k s := fun k s hs => by
    obtain ⟨a1, a2, a3⟩ := hmar k s hs
    exact Complex.ext (by rw [hSre, hfid _ ⟨a2, a3⟩])
      (by rw [hSim, hgid _ (abs_le.1 a1)])
  have hfk : ∀ k : Fin n, f k.val = k.val := fun k => hfid _ <| by
    obtain ⟨-, a2, a3⟩ := hmar k 0 ⟨le_rfl, zero_le_one⟩
    rw [h0, natCast_re] at a2 a3
    exact ⟨a2, a3⟩
  have hSk : ∀ k : Fin n, S (k.val : ℂ) = k.val := fun k => by
    simp [S, hfk, hgid 0 ⟨by linarith, hM0⟩]
  choose ℓ hℓc hℓ1 hℓ0 hℓ using hlog
  -- the two ends
  have hev : ∀ e : ℝ, e = 0 ∨ e = 1 → ∀ᶠ s in 𝓝 e, (∀ k, |(z k s).re - k.val| < 1 / 4) ∧
      ∀ p q (hpq : p ≠ q), ∀ u ∈ Icc (0:ℝ) 1,
        (z q s).re + (exp ((1 - u : ℝ) * ℓ p q hpq s + (u : ℝ) * ℓ p q hpq 0)).re ≠ q.val := by
    intro e he'
    have hze : ∀ k, z k e = k.val := by rcases he' with rfl | rfl <;> assumption
    refine (eventually_all.2 fun k => ?_).and (eventually_all.2 fun p => eventually_all.2 fun q =>
      if hpq : p = q then Eventually.of_forall fun _ h => (h hpq).elim
      else Eventually.mono (?_ : ∀ᶠ s in 𝓝 e, ∀ u ∈ Icc (0:ℝ) 1, (z q s).re +
        (exp ((1 - u : ℝ) * ℓ p q hpq s + (u : ℝ) * ℓ p q hpq 0)).re ≠ q.val) fun _ h _ => h)
    · refine (isOpen_lt (f := fun s => |(z k s).re - k.val|) (g := fun _ => 1 / 4)
        (by have := hz k; fun_prop) continuous_const).mem_nhds ?_
      simp [hze k]
    · refine isCompact_Icc.eventually_forall_of_forall_eventually fun u _ => ?_
      have hc : Continuous fun x : ℝ × ℝ => (z q x.1).re +
          (exp ((1 - x.2 : ℝ) * ℓ p q hpq x.1 + (x.2 : ℝ) * ℓ p q hpq 0)).re := by
        have := hz q
        have := hℓc p q hpq
        fun_prop
      refine (isOpen_ne_fun hc continuous_const).mem_nhds ?_
      have hle : ℓ p q hpq e = ℓ p q hpq 0 := by
        rcases he' with rfl | rfl
        exacts [rfl, hℓ1 p q hpq]
      show (z q e).re + (exp ((1 - u : ℝ) * ℓ p q hpq e + (u : ℝ) * ℓ p q hpq 0)).re ≠ q.val
      rw [hle, ← add_mul, ← ofReal_add, sub_add_cancel, ofReal_one, one_mul, hℓ0, hze,
        sub_re, natCast_re, natCast_re, add_sub_cancel]
      exact fun hc' => hpq (Fin.ext (by exact_mod_cast hc'))
  obtain ⟨δ₀, hδ₀, hb₀⟩ := Metric.eventually_nhds_iff.1 (hev 0 (.inl rfl))
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.eventually_nhds_iff.1 (hev 1 (.inr rfl))
  set δ := min (min δ₀ δ₁) 1 / 2 with hδ
  have hδp : 0 < δ := by positivity
  have hend : ∀ s ∈ Icc (0:ℝ) 1, (s < δ ∨ 1 - δ < s) → (∀ k, |(z k s).re - k.val| < 1 / 4) ∧
      ∀ p q (hpq : p ≠ q), ∀ u ∈ Icc (0:ℝ) 1,
        (z q s).re + (exp ((1 - u : ℝ) * ℓ p q hpq s + (u : ℝ) * ℓ p q hpq 0)).re ≠ q.val := by
    intro s hs hs'
    have a1 := min_le_left (min δ₀ δ₁) (1:ℝ)
    have a2 := min_le_left δ₀ δ₁
    have a3 := min_le_right δ₀ δ₁
    rcases hs' with hs' | hs'
    · refine hb₀ ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1]
    · refine hb₁ ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.2]
  set b : ℝ → ℝ := fun s => Real.smoothTransition (s / δ) * Real.smoothTransition ((1 - s) / δ)
    with hb
  have hbI : ∀ s, b s ∈ Icc (0:ℝ) 1 := fun s =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hbmid : ∀ s, δ ≤ s → s ≤ 1 - δ → b s = 1 := fun s a1 a2 => by
    simp only [hb]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hδp).2 a1),
      Real.smoothTransition.one_of_one_le ((one_le_div hδp).2 (by linarith)), one_mul]
  have hbout : ∀ s, s ∉ Ioo (0:ℝ) 1 → b s = 0 := fun s hs => by
    simp only [mem_Ioo, not_and_or, not_lt] at hs
    simp only [hb]
    rcases hs with hs | hs
    · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs hδp.le),
        zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (show 1 - s ≤ 0 by linarith) hδp.le), mul_zero]
  have hsplit : ∀ s : ℝ, (s < δ ∨ 1 - δ < s) ∨ b s = 1 := fun s => by
    by_cases hs : s < δ ∨ 1 - δ < s
    · exact .inl hs
    · exact .inr (hbmid s (by linarith [not_lt.1 (not_or.1 hs).1]) (not_lt.1 (not_or.1 hs).2))
  have hgap : ∀ p q : Fin n, p.val < q.val → (p.val : ℝ) + 1 ≤ q.val := fun p q hlt => by
    exact_mod_cast hlt
  refine ⟨h, b, by linarith, hh1, by fun_prop, hbI, hbout, fun p q hpq u hu s hs => ?_,
    fun p q hpq => ?_⟩
  · have hne : p.val ≠ q.val := fun e => hpq (Fin.ext e)
    rcases hsplit s with hs' | hs'
    · have a := abs_lt.1 ((hend s hs hs').1 p)
      have key : ((z p s).re < q.val ∧ (p.val : ℝ) < q.val) ∨
          ((q.val : ℝ) < (z p s).re ∧ (q.val : ℝ) < p.val) := by
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact .inl ⟨by linarith [hgap _ _ hlt, a.2], by exact_mod_cast hlt⟩
        · exact .inr ⟨by linarith [hgap _ _ hlt, a.1], by exact_mod_cast hlt⟩
      constructor <;> intro e <;>
        exact convexComb_ne hu key (by simpa using congrArg Complex.re e)
    · have a := abs_le.1 (hmar p s hs).1
      constructor <;> intro e
      · exact convexComb_ne hu (x := (z p s).im) (y := h) (w := -h)
          (.inr ⟨by linarith [a.1], by linarith⟩) (by simpa [hs'] using congrArg Complex.im e)
      · exact convexComb_ne hu (x := (z p s).im) (y := 0) (w := h)
          (.inl ⟨by linarith [a.2], by linarith⟩) (by simpa [hs'] using congrArg Complex.im e)
  · -- the three phases of the deformation
    let α : ℝ → ℝ := fun u => min (3 * u) 1
    let β : ℝ → ℝ := fun u => projIcc (0:ℝ) 1 zero_le_one (3 * u - 1)
    let γ : ℝ → ℝ := fun u => max (3 * u - 2) 0
    let W : ℝ → ℝ → ℂ := fun u s => z q s +
      exp ((1 - α u : ℝ) * ℓ p q hpq s + (α u : ℝ) * ℓ p q hpq 0) +
      ((2 * M + 1) * β u * b s : ℝ) * I
    let F : ℝ → ℝ → ℂ := fun u s =>
      (1 - γ u : ℝ) * S (W u s) + (γ u : ℝ) * ((p.val : ℂ) + (h * b s : ℝ) * I)
    have hβc : Continuous β := continuous_subtype_val.comp continuous_projIcc |>.comp (by fun_prop)
    have hbc : Continuous b := by fun_prop
    have hFc : Continuous (Function.uncurry F) := by
      have := hz q
      have := hℓc p q hpq
      simp only [Function.uncurry_def, F, W, α, γ]
      fun_prop
    have hsum : ∀ (a : ℝ) (w : ℂ), (1 - a : ℝ) * w + (a : ℝ) * w = w := fun a w => by
      push_cast
      ring
    refine ⟨F, hFc, fun s hs => ⟨?_, ?_⟩, fun u hu => ?_, fun u hu s hs => ?_⟩
    · have e1 : α 0 = 0 := by simp [α]
      have e2 : β 0 = 0 := by simp [β, projIcc_of_le_left]
      have e3 : γ 0 = 0 := by simp [γ]
      simp only [F, W, e1, e2, e3]
      push_cast
      simp [hℓ p q hpq s hs, hSz p s hs]
    · have e3 : γ 1 = 1 := by norm_num [γ]
      simp [F, e3]
    · have e : ∀ e : ℝ, e = 0 ∨ e = 1 → F u e = p.val := by
        intro e he'
        have hze : ∀ k, z k e = k.val := by rcases he' with rfl | rfl <;> assumption
        have hbe : b e = 0 := hbout e (by rcases he' with rfl | rfl <;> simp)
        have hle : ℓ p q hpq e = ℓ p q hpq 0 := by
          rcases he' with rfl | rfl
          exacts [rfl, hℓ1 p q hpq]
        simp only [F, W, hze, hbe, hle, hsum, hℓ0, mul_zero, ofReal_zero, zero_mul, add_zero,
          add_sub_cancel, hSk]
      exact ⟨e 0 (.inl rfl), e 1 (.inr rfl)⟩
    have hαI : α u ∈ Icc (0:ℝ) 1 := ⟨le_min (by linarith [hu.1]) zero_le_one, min_le_right _ _⟩
    have hβI : β u ∈ Icc (0:ℝ) 1 := (projIcc _ _ _ _).2
    have hγI : γ u ∈ Icc (0:ℝ) 1 := ⟨le_max_right _ _, max_le (by linarith [hu.2]) zero_le_one⟩
    -- away from the last phase the vertical strand plays no part, and in it the point is high
    have hphase : γ u = 0 ∨ α u = 1 ∧ β u = 1 := by
      rcases le_or_gt (3 * u) 2 with h3 | h3
      · exact .inl (max_eq_right (by linarith))
      · refine .inr ⟨min_eq_right (by linarith), ?_⟩
        simp only [β, projIcc_of_right_le _ (by linarith : (1:ℝ) ≤ 3 * u - 1)]
    have hW : α u = 1 → W u s = z q s + ((p.val : ℂ) - q.val) +
        ((2 * M + 1) * β u * b s : ℝ) * I := fun e => by
      simp only [W, e]
      simp [hℓ0 p q hpq]
    have hWne : W u s ≠ z q s := by
      rcases le_or_gt (3 * u) 1 with h3 | h3
      · have e2 : β u = 0 := by
          simp only [β, projIcc_of_le_left _ (by linarith : 3 * u - 1 ≤ (0:ℝ))]
        simp only [W, e2]
        simp
      · rw [hW (min_eq_right h3.le)]
        intro e
        have e' := congrArg Complex.re e
        simp at e'
        exact hpq (Fin.ext (by exact_mod_cast sub_eq_zero.1 e'))
    have hFre : (F u s).re = (1 - γ u) * f (W u s).re + γ u * p.val := by
      simp [F, hSre]
    have hFim : (F u s).im = (1 - γ u) * g (W u s).im + γ u * (h * b s) := by
      simp [F, hSim]
    have hbs := hbI s
    have hpb : (p.val : ℝ) + 1 ≤ n := by exact_mod_cast p.isLt
    obtain ⟨hγ0, hγ1⟩ := hγI
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · have h' := (hfr (W u s).re).1
      have h'' := Nat.cast_nonneg (α := ℝ) p.val
      rw [hFre]
      nlinarith [mul_nonneg (sub_nonneg.2 hγ1) (sub_nonneg.2 h'.le), mul_nonneg hγ0 h'']
    · have h' := (hfr (W u s).re).2
      rw [hFre]
      nlinarith [mul_nonneg (sub_nonneg.2 hγ1) (sub_nonneg.2 h'.le),
        mul_nonneg hγ0 (sub_nonneg.2 hpb)]
    · obtain ⟨h', h''⟩ := hgr (W u s).im
      have hb1 : h * b s ≤ 1 := by nlinarith [hbs.1, hbs.2]
      have hb0 : -1 ≤ h * b s := by nlinarith [hbs.1, hbs.2]
      rw [hFim, abs_le]
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.2 hγ1) (show 0 ≤ g (W u s).im + 1 by linarith),
          mul_nonneg hγ0 (sub_nonneg.2 hb0)]
      · nlinarith [mul_nonneg (sub_nonneg.2 hγ1) (show 0 ≤ 1 - g (W u s).im by linarith),
          mul_nonneg hγ0 (sub_nonneg.2 hb1)]
    · -- the second strand is avoided
      rcases hphase with e3 | ⟨e1, e2⟩
      · simp only [F, e3, sub_zero, ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero]
        rw [← hSz q s hs]
        exact hSinj.ne hWne
      intro e
      rcases hsplit s with hs' | hs'
      · obtain ⟨a1, a2⟩ := abs_lt.1 ((hend s hs hs').1 q)
        have hWre : (W u s).re = (z q s).re + ((p.val : ℝ) - q.val) := by simp [hW e1]
        have hq := hfid (z q s).re ⟨(hmar q s hs).2.1, (hmar q s hs).2.2⟩
        refine convexComb_ne ⟨hγ0, hγ1⟩ ?_ (hFre ▸ congrArg Complex.re e)
        rw [hWre]
        rcases lt_or_gt_of_ne (fun e => hpq (Fin.ext e)) with hlt | hlt
        · have := hgap p q hlt
          exact .inl ⟨hq ▸ hf (by linarith), by linarith⟩
        · have := hgap q p hlt
          exact .inr ⟨hq ▸ hf (by linarith), by linarith⟩
      · obtain ⟨a1, a2⟩ := abs_le.1 (hmar q s hs).1
        have hWim : (W u s).im = (z q s).im + (2 * M + 1) := by simp [hW e1, e2, hs']
        have hM' := hgid M ⟨by linarith, le_rfl⟩
        have h' : g M < g ((z q s).im + (2 * M + 1)) := hg (by linarith)
        refine convexComb_ne ⟨hγ0, hγ1⟩ ?_ (hFim ▸ congrArg Complex.im e)
        rw [hWim, hs', mul_one]
        exact .inr ⟨by linarith, by linarith⟩
    · -- the lowered strand is avoided
      intro e
      rcases hsplit s with hs' | hs'
      · obtain ⟨hend1, hend2⟩ := hend s hs hs'
        have e' : (1 - γ u) * f (W u s).re + γ u * p.val = q.val := by
          rw [← hFre, e]
          simp
        rcases hphase with e3 | ⟨e1, e2⟩
        · refine hend2 p q hpq (α u) hαI (hf.injective ?_)
          rw [hfk, ← e', e3]
          simp [W]
        · obtain ⟨a1, a2⟩ := abs_lt.1 (hend1 q)
          have hWre : (W u s).re = (z q s).re + ((p.val : ℝ) - q.val) := by simp [hW e1]
          refine convexComb_ne ⟨hγ0, hγ1⟩ ?_ e'
          rw [hWre]
          rcases lt_or_gt_of_ne (fun e => hpq (Fin.ext e)) with hlt | hlt
          · have := hgap p q hlt
            exact .inl ⟨(hf (show _ < (q.val : ℝ) by linarith)).trans_eq (hfk q), by linarith⟩
          · have := hgap q p hlt
            exact .inr ⟨(hfk q).symm.trans_lt (hf (show (q.val : ℝ) < _ by linarith)), by linarith⟩
      · have e' : (1 - γ u) * g (W u s).im + γ u * h = -h := by
          have e' := congrArg Complex.im e
          rw [hFim] at e'
          simpa [hs'] using e'
        exact convexComb_ne ⟨hγ0, hγ1⟩ (.inr ⟨by linarith [(hgr (W u s).im).1], by linarith⟩) e'

end Braid
