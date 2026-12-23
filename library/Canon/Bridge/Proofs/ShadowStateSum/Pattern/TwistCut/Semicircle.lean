/-
Motions of the circle that keep its two halves.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

/-!
# Motions of the semicircles

A map of the circle that keeps both semicircles and their ends is the end of such motions from
the identity: the real parts move linearly.

## Main results

* `Canon.CraneYetter.exists_semicircleFamily`: the motion.
-/

open Set Function Metric
open unitInterval

noncomputable section

namespace Canon.CraneYetter

private abbrev Circ : Type := sphere (0 : ℂ) 1

theorem circle_re_mem (u : Circ) : (u : ℂ).re ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 ((Complex.abs_re_le_norm _).trans (mem_sphere_zero_iff_norm.1 u.2).le)

theorem circle_sq_im (u : Circ) : (u : ℂ).im ^ 2 = 1 - (u : ℂ).re ^ 2 := by
  have h := Complex.sq_norm (u : ℂ)
  rw [mem_sphere_zero_iff_norm.1 u.2, Complex.normSq_apply] at h
  nlinarith

theorem circle_abs_im (u : Circ) : √(1 - (u : ℂ).re ^ 2) = |(u : ℂ).im| := by
  rw [← circle_sq_im, Real.sqrt_sq_eq_abs]

/-- The point of a semicircle over a real part. -/
def semiPoint (b : Bool) (a : ℝ) : Circ :=
  ⟨⟨(projIcc (-1 : ℝ) 1 (by norm_num) a : ℝ),
      cond b 1 (-1) * √(1 - (projIcc (-1 : ℝ) 1 (by norm_num) a : ℝ) ^ 2)⟩, by
    obtain ⟨h1, h2⟩ := (projIcc (-1 : ℝ) 1 (by norm_num) a).2
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply,
      mul_mul_mul_comm, Real.mul_self_sqrt (by nlinarith)]
    cases b <;> simp <;> ring⟩

theorem continuous_semiPoint (b : Bool) : Continuous (semiPoint b) := by
  refine Continuous.subtype_mk ?_ _
  have hp : Continuous fun a => (projIcc (-1 : ℝ) 1 (by norm_num) a : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  have h : Continuous fun a => ((projIcc (-1 : ℝ) 1 (by norm_num) a : ℝ) : ℂ) +
      ((cond b 1 (-1) * √(1 - (projIcc (-1 : ℝ) 1 (by norm_num) a : ℝ) ^ 2) : ℝ) : ℂ) *
        Complex.I := by fun_prop
  exact h.congr fun a => Complex.ext (by simp) (by simp)

theorem semiPoint_re {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (b : Bool) :
    (semiPoint b a : ℂ).re = a ∧ (semiPoint b a : ℂ).im = cond b 1 (-1) * √(1 - a ^ 2) := by
  simp [semiPoint, projIcc_of_mem _ ha]

theorem eq_semiPoint (u : Circ) {b : Bool} (h : 0 ≤ cond b 1 (-1) * (u : ℂ).im) :
    u = semiPoint b (u : ℂ).re := by
  obtain ⟨h1, h2⟩ := semiPoint_re (circle_re_mem u) b
  refine Subtype.ext (Complex.ext h1.symm ?_)
  rw [h2, circle_abs_im]
  cases b <;> simp at h ⊢
  · rw [abs_of_nonpos h, neg_neg]
  · exact (abs_of_nonneg h).symm

/-- **A map of the circle keeping both semicircles and their ends** is the end of a motion by
such maps. -/
theorem exists_semicircleFamily (κ : Circ → Circ) (hc : Continuous κ) (hi : Injective κ)
    (hup : ∀ u : Circ, 0 ≤ (u : ℂ).im → 0 ≤ (κ u : ℂ).im)
    (hdown : ∀ u : Circ, (u : ℂ).im ≤ 0 → (κ u : ℂ).im ≤ 0)
    (hfix : ∀ u : Circ, (u : ℂ).im = 0 → κ u = u) :
    ∃ k : I → Circ ≃ₜ Circ, (Continuous fun q : I × Circ => k q.1 q.2) ∧
      (∀ u, k 0 u = u) ∧ (∀ u, k 1 u = κ u) ∧
      ∀ t (u : Circ), (0 ≤ (u : ℂ).im → 0 ≤ (k t u : ℂ).im) ∧
        ((u : ℂ).im ≤ 0 → (k t u : ℂ).im ≤ 0) ∧ ((u : ℂ).im = 0 → k t u = u) := by
  set g : I → Circ → ℝ := fun t u => (1 - (t : ℝ)) * (u : ℂ).re + (t : ℝ) * (κ u : ℂ).re with hg
  have hgm : ∀ t u, g t u ∈ Icc (-1 : ℝ) 1 := fun t u =>
    (convex_Icc (-1 : ℝ) 1) (circle_re_mem u) (circle_re_mem (κ u)) (by linarith [t.2.2])
      t.2.1 (by ring)
  -- along either semicircle the real part increases
  have hmono : ∀ b t, StrictMonoOn (fun a => g t (semiPoint b a)) (Icc (-1) 1) := by
    intro b t
    have hend : ∀ a ∈ Icc (-1 : ℝ) 1, a ^ 2 = 1 → κ (semiPoint b a) = semiPoint b a :=
      fun a ha h => hfix _ (by rw [(semiPoint_re ha b).2, h]; simp)
    have hside : ∀ a, 0 ≤ cond b 1 (-1) * (κ (semiPoint b a) : ℂ).im := fun a => by
      cases b
      · have := hdown (semiPoint false a) (by simp [semiPoint, Real.sqrt_nonneg])
        simp at this ⊢; linarith
      · have := hup (semiPoint true a) (by simp [semiPoint, Real.sqrt_nonneg])
        simp at this ⊢; linarith
    have hh : StrictMonoOn (fun a => (κ (semiPoint b a) : ℂ).re) (Icc (-1) 1) := by
      refine ContinuousOn.strictMonoOn_of_injOn_Icc (by norm_num) ?_ ?_ fun x hx y hy e => ?_
      · rw [hend (-1) (by norm_num) (by norm_num), hend 1 (by norm_num) (by norm_num),
          (semiPoint_re (by norm_num) b).1, (semiPoint_re (by norm_num) b).1]
        norm_num
      · exact (Complex.continuous_re.comp (continuous_subtype_val.comp
          (hc.comp (continuous_semiPoint b)))).continuousOn
      · have e' : κ (semiPoint b x) = κ (semiPoint b y) := by
          rw [eq_semiPoint _ (hside x), eq_semiPoint _ (hside y)]
          exact congrArg _ e
        have := congrArg (fun u : Circ => (u : ℂ).re) (hi e')
        simpa only [(semiPoint_re hx b).1, (semiPoint_re hy b).1] using this
    intro x hx y hy hxy
    have h1 := hh hx hy hxy
    have t0 := t.2.1
    have t1 := t.2.2
    simp only [hg, (semiPoint_re hx b).1, (semiPoint_re hy b).1] at h1 ⊢
    rcases t0.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · nlinarith
  have hend : ∀ t (u : Circ), (u : ℂ).im = 0 → g t u = (u : ℂ).re := fun t u h => by
    simp only [hg, hfix u h]; ring
  have hstrict : ∀ t (u : Circ), (u : ℂ).im ≠ 0 → g t u ^ 2 < 1 := by
    intro t u hu
    obtain ⟨b, hb⟩ : ∃ b : Bool, 0 ≤ cond b 1 (-1) * (u : ℂ).im := by
      rcases le_total 0 (u : ℂ).im with h | h
      exacts [⟨true, by simpa using h⟩, ⟨false, by simp; linarith⟩]
    have hlt : (u : ℂ).re ∈ Ioo (-1 : ℝ) 1 := by
      have : 0 < (u : ℂ).im ^ 2 := by positivity
      rw [circle_sq_im] at this
      constructor <;> nlinarith
    have e : ∀ a : ℝ, a ∈ Icc (-1 : ℝ) 1 → a ^ 2 = 1 → g t (semiPoint b a) = a := fun a ha h => by
      rw [hend t _ (by rw [(semiPoint_re ha b).2, h]; simp), (semiPoint_re ha b).1]
    have h1 := hmono b t (left_mem_Icc.2 (by norm_num)) (circle_re_mem u) hlt.1
    have h2 := hmono b t (circle_re_mem u) (right_mem_Icc.2 (by norm_num)) hlt.2
    simp only [← eq_semiPoint u hb, e (-1) (by norm_num) (by norm_num),
      e 1 (by norm_num) (by norm_num)] at h1 h2
    nlinarith
  set f : I → Circ → Circ := fun t u =>
    if 0 ≤ (u : ℂ).im then semiPoint true (g t u) else semiPoint false (g t u) with hf
  have hre : ∀ t u, (f t u : ℂ).re = g t u := fun t u => by
    simp only [hf]
    split_ifs <;> exact (semiPoint_re (hgm t u) _).1
  have hzero : ∀ t (u : Circ), (u : ℂ).im = 0 → f t u = u := fun t u h => by
    simp only [hf, h, le_refl, if_true, hend t u h]
    exact (eq_semiPoint u (by simp [h])).symm
  have hpos : ∀ t (u : Circ), 0 < (u : ℂ).im → 0 < (f t u : ℂ).im := fun t u h => by
    simp only [hf, if_pos h.le, (semiPoint_re (hgm t u) _).2, cond_true, one_mul]
    exact Real.sqrt_pos.2 (by linarith [hstrict t u h.ne'])
  have hneg : ∀ t (u : Circ), (u : ℂ).im < 0 → (f t u : ℂ).im < 0 := fun t u h => by
    simp only [hf, if_neg (not_le.2 h), (semiPoint_re (hgm t u) _).2, cond_false, neg_one_mul,
      Left.neg_neg_iff]
    exact Real.sqrt_pos.2 (by linarith [hstrict t u h.ne])
  have hkeep : ∀ t (u : Circ), (0 ≤ (u : ℂ).im → 0 ≤ (f t u : ℂ).im) ∧
      ((u : ℂ).im ≤ 0 → (f t u : ℂ).im ≤ 0) := fun t u => by
    rcases lt_trichotomy (u : ℂ).im 0 with h | h | h
    · exact ⟨fun h' => absurd h (not_lt.2 h'), fun _ => (hneg t u h).le⟩
    · rw [hzero t u h, h]; exact ⟨id, id⟩
    · exact ⟨fun _ => (hpos t u h).le, fun h' => absurd h (not_lt.2 h')⟩
  have hbij : ∀ t, Bijective (f t) := fun t => by
    refine ⟨fun u v e => ?_, fun w => ?_⟩
    · have eg : g t u = g t v := by rw [← hre, e, hre]
      obtain ⟨b, hu, hv⟩ : ∃ b : Bool,
          0 ≤ cond b 1 (-1) * (u : ℂ).im ∧ 0 ≤ cond b 1 (-1) * (v : ℂ).im := by
        rcases lt_or_ge (u : ℂ).im 0 with h | h
        · refine ⟨false, by simp; linarith, ?_⟩
          simp
          by_contra! h'
          linarith [hneg t u h, hpos t v h', congrArg (fun z : Circ => (z : ℂ).im) e]
        · refine ⟨true, by simpa using h, ?_⟩
          simp
          by_contra! h'
          linarith [(hkeep t u).1 h, hneg t v h', congrArg (fun z : Circ => (z : ℂ).im) e]
      rw [eq_semiPoint u hu, eq_semiPoint v hv] at eg ⊢
      rw [(hmono b t).injOn (circle_re_mem u) (circle_re_mem v) eg]
    · obtain ⟨b, hb⟩ : ∃ b : Bool, 0 ≤ cond b 1 (-1) * (w : ℂ).im := by
        rcases le_total 0 (w : ℂ).im with h | h
        exacts [⟨true, by simpa using h⟩, ⟨false, by simp; linarith⟩]
      have hc' : ContinuousOn (fun a => g t (semiPoint b a)) (Icc (-1) 1) := by
        have h1 := continuous_subtype_val.comp (continuous_semiPoint b)
        have h2 := continuous_subtype_val.comp (hc.comp (continuous_semiPoint b))
        exact ((continuous_const.mul (Complex.continuous_re.comp h1)).add
          (continuous_const.mul (Complex.continuous_re.comp h2))).continuousOn
      have e : ∀ a : ℝ, a ∈ Icc (-1 : ℝ) 1 → a ^ 2 = 1 → g t (semiPoint b a) = a :=
        fun a ha h => by
        rw [hend t _ (by rw [(semiPoint_re ha b).2, h]; simp), (semiPoint_re ha b).1]
      obtain ⟨a, ha, hga⟩ := intermediate_value_Icc (by norm_num) hc'
        (show (w : ℂ).re ∈ Icc (g t (semiPoint b (-1))) (g t (semiPoint b 1)) by
          rw [e (-1) (by norm_num) (by norm_num), e 1 (by norm_num) (by norm_num)]
          exact circle_re_mem w)
      refine ⟨semiPoint b a, ?_⟩
      obtain ⟨hk1, hk2⟩ := hkeep t (semiPoint b a)
      refine ((eq_semiPoint _ ?_).trans (congrArg (semiPoint b) ((hre t _).trans hga))).trans
        (eq_semiPoint w hb).symm
      cases b
      · simp only [cond_false, neg_one_mul, Left.nonneg_neg_iff]
        exact hk2 (by simp [semiPoint, Real.sqrt_nonneg])
      · simp only [cond_true, one_mul]
        exact hk1 (by simp [semiPoint, Real.sqrt_nonneg])
  have hcf : Continuous fun q : I × Circ => f q.1 q.2 := by
    have hgc : Continuous fun q : I × Circ => g q.1 q.2 := by
      simp only [hg]; fun_prop
    refine Continuous.if_le ((continuous_semiPoint true).comp hgc)
      ((continuous_semiPoint false).comp hgc) continuous_const
      (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)) fun q hq => ?_
    have h0 : (q.2 : ℂ).im = 0 := hq.symm
    obtain ⟨h1, h2⟩ := semiPoint_re (hgm q.1 q.2) true
    obtain ⟨h3, h4⟩ := semiPoint_re (hgm q.1 q.2) false
    refine Subtype.ext (Complex.ext (h1.trans h3.symm) ?_)
    rw [h2, h4, hend q.1 q.2 h0, circle_abs_im, h0]
    simp
  refine ⟨fun t => Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hbij t))
    (hcf.comp (continuous_const.prodMk continuous_id)), hcf, fun u => ?_, fun u => ?_,
    fun t u => ⟨(hkeep t u).1, (hkeep t u).2, hzero t u⟩⟩
  · show f 0 u = u
    have h0 : g 0 u = (u : ℂ).re := by simp [hg]
    rcases le_or_gt 0 (u : ℂ).im with h | h
    · simp only [hf, h0, if_pos h]; exact (eq_semiPoint u (by simpa using h)).symm
    · simp only [hf, h0, if_neg (not_le.2 h)]
      exact (eq_semiPoint u (by simp; linarith)).symm
  · show f 1 u = κ u
    have h1 : g 1 u = (κ u : ℂ).re := by simp [hg]
    rcases le_or_gt 0 (u : ℂ).im with h | h
    · simp only [hf, h1, if_pos h]; exact (eq_semiPoint _ (by simpa using hup u h)).symm
    · simp only [hf, h1, if_neg (not_le.2 h)]
      exact (eq_semiPoint _ (by simpa using hdown u h.le)).symm

end Canon.CraneYetter

end
