/-
A tangle of hooks with one straight strand of each in a band.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Delta.Member
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.PlacedTangle

/-!
# Hooks with one strand of each in a band

The tangle of `n` bottom components is drawn as `n` hooks, lifted off the plane where their
horizontal places change.  In a band the rising legs are equally spaced neighbouring strands, to
the right of the falling ones.

## Main definitions

* `FiniteTypeFoundations.hookTangle`.

## Main results

* `FiniteTypeFoundations.hookTangle_lines`: the band.
-/

open Set Filter Topology TangleB
open Real (smoothTransition)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- The step from the end of a leg to its place in the band. -/
def hookStep (t : ℝ) : ℝ := smoothTransition (20 * t - 2)

/-- The passage between the two legs. -/
def hookArch (t : ℝ) : ℝ := smoothTransition ((20 * t - 7) / 6)

/-- The lift of the rising leg off the plane. -/
def hookRise (t : ℝ) : ℝ :=
  smoothTransition (20 * t - 1) - smoothTransition (20 * t - 3) + smoothTransition (20 * t - 6)

/-- The hook with the number `i` of `n`, in the box of width `2 * (n + 1)` and height one. -/
def hook (n i : ℕ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (2 * (i : ℝ) + 5 / 2 + (((n : ℝ) + i + 2) / 2 - (2 * (i : ℝ) + 5 / 2)) * hookStep t +
      (((i : ℝ) + 1) / 2 - ((n : ℝ) + i + 2) / 2) * hookArch t +
      (2 * (i : ℝ) + 3 / 2 - ((i : ℝ) + 1) / 2) * (1 - hookStep (1 - t)),
    ((i : ℝ) + 1) / ((n : ℝ) + 1) * (hookRise t * hookRise (1 - t)), 3 * t * (1 - t))

theorem contDiff_hook (n i : ℕ) : ContDiff ℝ ∞ (hook n i) := by
  have hS : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun t => smoothTransition (f t) :=
    fun hf => smoothTransition.contDiff.comp hf
  have h1 : ContDiff ℝ ∞ hookStep := hS (by fun_prop)
  have h2 : ContDiff ℝ ∞ hookArch := hS (by fun_prop)
  have h3 : ContDiff ℝ ∞ hookRise :=
    ((hS (by fun_prop)).sub (hS (by fun_prop))).add (hS (by fun_prop))
  have hr : ContDiff ℝ ∞ fun t : ℝ => 1 - t := contDiff_const.sub contDiff_id
  exact (((contDiff_const.add (contDiff_const.mul h1)).add (contDiff_const.mul h2)).add
    (contDiff_const.mul (contDiff_const.sub (h1.comp hr)))).prodMk
      ((contDiff_const.mul (h3.mul (h3.comp hr))).prodMk (by fun_prop))

theorem hookStep_of_le {t : ℝ} (h : 20 * t ≤ 2) : hookStep t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem hookStep_of_ge {t : ℝ} (h : 3 ≤ 20 * t) : hookStep t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem hookArch_of_le {t : ℝ} (h : 20 * t ≤ 7) : hookArch t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem hookArch_one_sub (t : ℝ) : hookArch (1 - t) = 1 - hookArch t := by
  rw [hookArch, hookArch, show (20 * (1 - t) - 7) / 6 = 1 - (20 * t - 7) / 6 by ring,
    Real.smoothTransition_one_sub]

theorem hookRise_of_ge {t : ℝ} (h : 7 ≤ 20 * t) : hookRise t = 1 := by
  rw [hookRise, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith)]
  ring

theorem hookRise_mem (t : ℝ) : hookRise t ∈ Icc (0 : ℝ) 1 := by
  have a0 := smoothTransition.nonneg (20 * t - 1)
  have a1 := smoothTransition.le_one (20 * t - 1)
  have b0 := smoothTransition.nonneg (20 * t - 3)
  have b1 := smoothTransition.le_one (20 * t - 3)
  have c0 := smoothTransition.nonneg (20 * t - 6)
  have c1 := smoothTransition.le_one (20 * t - 6)
  simp only [hookRise, mem_Icc]
  rcases le_or_gt (20 * t) 4 with h | h
  · rw [smoothTransition.zero_of_nonpos (x := 20 * t - 6) (by linarith)]
    rcases le_or_gt (20 * t) 3 with h' | h'
    · rw [smoothTransition.zero_of_nonpos (x := 20 * t - 3) (by linarith)]
      constructor <;> linarith
    · rw [smoothTransition.one_of_one_le (x := 20 * t - 1) (by linarith)]
      constructor <;> linarith
  · rw [smoothTransition.one_of_one_le (x := 20 * t - 1) (by linarith),
      smoothTransition.one_of_one_le (x := 20 * t - 3) (by linarith)]
    constructor <;> linarith

/-- A leg is in the plane only at its end and in the band. -/
theorem cases_of_hookRise_eq_zero {t : ℝ} (h : hookRise t = 0) :
    20 * t ≤ 1 ∨ (4 ≤ 20 * t ∧ 20 * t ≤ 6) := by
  by_contra hn
  simp only [not_or, not_and, not_le] at hn
  obtain ⟨h1, h2⟩ := hn
  simp only [hookRise] at h
  rcases le_or_gt (20 * t) 3 with h3 | h3
  · rw [smoothTransition.zero_of_nonpos (x := 20 * t - 3) (by linarith),
      smoothTransition.zero_of_nonpos (x := 20 * t - 6) (by linarith)] at h
    linarith [smoothTransition.pos_of_pos (x := 20 * t - 1) (by linarith)]
  rcases lt_or_ge (20 * t) 4 with h4 | h4
  · rw [smoothTransition.one_of_one_le (x := 20 * t - 1) (by linarith),
      smoothTransition.zero_of_nonpos (x := 20 * t - 6) (by linarith)] at h
    linarith [smoothTransition.lt_one_of_lt_one (x := 20 * t - 3) (by linarith)]
  · rw [smoothTransition.one_of_one_le (x := 20 * t - 1) (by linarith),
      smoothTransition.one_of_one_le (x := 20 * t - 3) (by linarith)] at h
    linarith [smoothTransition.pos_of_pos (x := 20 * t - 6) (by linarith [h2 h4])]

/-- The places of the two legs. -/
theorem hook_fst {n i : ℕ} {t : ℝ} (ht : t ≤ 1 / 2) :
    (hook n i t).1 = (1 - hookStep t) * (2 * (i : ℝ) + 5 / 2) +
        hookStep t * (((n : ℝ) + i + 2) / 2) +
        (((i : ℝ) + 1) / 2 - ((n : ℝ) + i + 2) / 2) * hookArch t ∧
      (hook n i (1 - t)).1 = (1 - hookStep t) * (2 * (i : ℝ) + 3 / 2) +
        hookStep t * (((i : ℝ) + 1) / 2) -
        (((i : ℝ) + 1) / 2 - ((n : ℝ) + i + 2) / 2) * hookArch t := by
  constructor
  · simp only [hook]
    rw [hookStep_of_ge (t := 1 - t) (by linarith)]
    ring
  · simp only [hook, sub_sub_cancel, hookArch_one_sub]
    rw [hookStep_of_ge (t := 1 - t) (by linarith)]
    ring

theorem hookArch_lt {t : ℝ} (ht : t < 1 / 2) : hookArch t < 1 / 2 :=
  Real.smoothTransition_lt_half (by linarith)

/-- The rising leg stays to the right of the falling one. -/
theorem hook_fst_lt {n i : ℕ} {t : ℝ} (ht : t < 1 / 2) :
    (hook n i (1 - t)).1 < (hook n i t).1 := by
  rw [(hook_fst ht.le).1, (hook_fst ht.le).2]
  have h1 := smoothTransition.le_one (20 * t - 2)
  have h0 := smoothTransition.nonneg (20 * t - 2)
  have hn := n.cast_nonneg (α := ℝ)
  rcases le_or_gt 3 (20 * t) with h | h
  · rw [hookStep_of_ge h]
    nlinarith [hookArch_lt ht]
  · rw [hookArch_of_le (by linarith)]
    simp only [hookStep]
    nlinarith

theorem hook_mem {n i : ℕ} (hi : i < n) {t : ℝ} :
    0 < (hook n i t).1 ∧ (hook n i t).1 < 2 * ((n : ℝ) + 1) ∧
      |(hook n i t).2.1| < 1 := by
  have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  have hi0 := i.cast_nonneg (α := ℝ)
  have key : ∀ u ≤ (1 / 2 : ℝ), (0 < (hook n i u).1 ∧ (hook n i u).1 < 2 * ((n : ℝ) + 1)) ∧
      (0 < (hook n i (1 - u)).1 ∧ (hook n i (1 - u)).1 < 2 * ((n : ℝ) + 1)) := by
    intro u hu
    rw [(hook_fst hu).1, (hook_fst hu).2]
    have s1 : hookStep u ≤ 1 := smoothTransition.le_one _
    have s0 : 0 ≤ hookStep u := smoothTransition.nonneg _
    have a0 : 0 ≤ hookArch u := smoothTransition.nonneg _
    have a1 : hookArch u ≤ 1 / 2 := by
      rcases hu.lt_or_eq with h | rfl
      · exact (hookArch_lt h).le
      · rw [hookArch, show (20 * (1 / 2 : ℝ) - 7) / 6 = 1 / 2 by norm_num,
          Real.smoothTransition_half]
    rcases le_or_gt 3 (20 * u) with h | h
    · rw [hookStep_of_ge h]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
    · rw [hookArch_of_le (by linarith)]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rcases le_total t (1 / 2) with h | h
    · exact (key t h).1.1
    · simpa using (key (1 - t) (by linarith)).2.1
  · rcases le_total t (1 / 2) with h | h
    · exact (key t h).1.2
    · simpa using (key (1 - t) (by linarith)).2.2
  · obtain ⟨g0, g1⟩ := hookRise_mem t
    obtain ⟨f0, f1⟩ := hookRise_mem (1 - t)
    have hd : ((i : ℝ) + 1) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    simp only [hook]
    rw [abs_of_nonneg (by positivity)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity)
      (mul_le_one₀ g1 f0 f1)) hd

/-- In the band a leg is vertical and in the plane. -/
theorem hook_band {n i : ℕ} {t : ℝ} (h0 : 4 ≤ 20 * t) (h1 : 20 * t ≤ 6) :
    hook n i t = (((n : ℝ) + i + 2) / 2, 0, 3 * t * (1 - t)) ∧
      hook n i (1 - t) = (((i : ℝ) + 1) / 2, 0, 3 * t * (1 - t)) := by
  have hr : hookRise t = 0 := by
    rw [hookRise, smoothTransition.one_of_one_le (x := 20 * t - 1) (by linarith),
      smoothTransition.one_of_one_le (x := 20 * t - 3) (by linarith),
      smoothTransition.zero_of_nonpos (x := 20 * t - 6) (by linarith)]
    ring
  refine ⟨Prod.ext ?_ (Prod.ext (by simp [hook, hr]) rfl),
    Prod.ext ?_ (Prod.ext (by simp [hook, hr]) (by simp [hook]; ring))⟩
  · rw [(hook_fst (by linarith)).1, hookStep_of_ge (by linarith), hookArch_of_le (by linarith)]
    ring
  · rw [(hook_fst (by linarith)).2, hookStep_of_ge (by linarith), hookArch_of_le (by linarith)]
    ring

/-- Near its ends a hook is vertical. -/
theorem hook_end {n i : ℕ} {t : ℝ} (h : 20 * t ≤ 1) :
    hook n i t = (2 * (i : ℝ) + 5 / 2, 0, 3 * t * (1 - t)) ∧
      hook n i (1 - t) = (2 * (i : ℝ) + 3 / 2, 0, 3 * t * (1 - t)) := by
  have hr : hookRise t = 0 := by
    rw [hookRise, smoothTransition.zero_of_nonpos (x := 20 * t - 1) (by linarith),
      smoothTransition.zero_of_nonpos (x := 20 * t - 3) (by linarith),
      smoothTransition.zero_of_nonpos (x := 20 * t - 6) (by linarith)]
    ring
  refine ⟨Prod.ext ?_ (Prod.ext (by simp [hook, hr]) rfl),
    Prod.ext ?_ (Prod.ext (by simp [hook, hr]) (by simp [hook]; ring))⟩
  · rw [(hook_fst (by linarith)).1, hookStep_of_le (by linarith), hookArch_of_le (by linarith)]
    ring
  · rw [(hook_fst (by linarith)).2, hookStep_of_le (by linarith), hookArch_of_le (by linarith)]
    ring

theorem hook_injective {n i j : ℕ} (hi : i < n) (hj : j < n) {t u : ℝ}
    (e : hook n i t = hook n j u) : i = j ∧ t = u := by
  have ez := congrArg (fun q => q.2.2) e
  simp only [hook] at ez
  have hu : u = t ∨ u = 1 - t := by
    have : (u - t) * (u - (1 - t)) = 0 := by linear_combination (1 / 3 : ℝ) * ez
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (sub_eq_zero.1 h)
  have hij : i = j := by
    have ey := congrArg (fun q => q.2.1) e
    have hb : hookRise u * hookRise (1 - u) = hookRise t * hookRise (1 - t) := by
      rcases hu with rfl | rfl <;> simp [mul_comm]
    simp only [hook, hb] at ey
    by_cases h0 : hookRise t * hookRise (1 - t) = 0
    swap
    · have := mul_right_cancel₀ h0 ey
      field_simp at this
      exact_mod_cast (show (i : ℝ) = j by linarith)
    by_contra hne
    -- a point of the plane: the places differ
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hcast : (i : ℝ) ≠ j := by exact_mod_cast hne
    have hodd : (2 : ℝ) * i + 1 ≠ 2 * j ∧ (2 : ℝ) * j + 1 ≠ 2 * i := by
      constructor <;> intro h
      · have : (2 * i + 1 : ℕ) = 2 * j := by exact_mod_cast h
        omega
      · have : (2 * j + 1 : ℕ) = 2 * i := by exact_mod_cast h
        omega
    have hz : ∀ s ≤ (1 / 2 : ℝ), hookRise s * hookRise (1 - s) = 0 → ∀ a b : Bool,
        (hook n i (if a then s else 1 - s)).1 ≠ (hook n j (if b then s else 1 - s)).1 := by
      intro s hs h a b
      rw [hookRise_of_ge (t := 1 - s) (by linarith), mul_one] at h
      rcases cases_of_hookRise_eq_zero h with h' | ⟨h', h''⟩
      · cases a <;> cases b <;>
          simp only [Bool.false_eq_true, if_false, if_true, (hook_end (n := n) h').1,
            (hook_end (n := n) h').2] <;> intro e'
        · exact hcast (by linarith)
        · exact hodd.2 (by linarith)
        · exact hodd.1 (by linarith)
        · exact hcast (by linarith)
      · cases a <;> cases b <;>
          simp only [Bool.false_eq_true, if_false, if_true, (hook_band (n := n) h' h'').1,
            (hook_band (n := n) h' h'').2] <;> intro e'
        · exact hcast (by linarith)
        · linarith
        · linarith
        · exact hcast (by linarith)
    rcases le_total t (1 / 2) with h | h
    · rcases hu with rfl | rfl
      · exact hz u h h0 true true (congrArg Prod.fst e)
      · exact hz t h h0 true false (congrArg Prod.fst e)
    · have h0' : hookRise (1 - t) * hookRise (1 - (1 - t)) = 0 := by
        rw [sub_sub_cancel, mul_comm, h0]
      rcases hu with rfl | rfl
      · exact hz (1 - u) (by linarith) h0' false false (by simpa using congrArg Prod.fst e)
      · exact hz (1 - t) (by linarith) h0' false true (by simpa using congrArg Prod.fst e)
  refine ⟨hij, ?_⟩
  subst hij
  rcases hu with rfl | rfl
  · rfl
  · rcases lt_trichotomy t (1 / 2) with h | h | h
    · exact absurd (congrArg Prod.fst e) (hook_fst_lt h).ne'
    · rw [h]; norm_num
    · have := hook_fst_lt (n := n) (i := i) (t := 1 - t) (by linarith)
      rw [sub_sub_cancel] at this
      exact absurd (congrArg Prod.fst e) this.ne

/-- The velocity of a hook is nowhere horizontal, except at the top, where it moves sideways. -/
theorem deriv_hook (n i : ℕ) (t : ℝ) :
    (deriv (hook n i) t).2.2 = 3 * (1 - 2 * t) ∧
      ((deriv (hook n i) t).2.2 = 0 → (deriv (hook n i) t).1 ≠ 0) := by
  obtain ⟨dx, -, dz⟩ :=
    hasDerivAt_coords ((contDiff_hook n i).differentiable (by simp) t).hasDerivAt
  have e : (deriv (hook n i) t).2.2 = 3 * (1 - 2 * t) := by
    refine dz.unique ?_
    show HasDerivAt (fun t : ℝ => 3 * t * (1 - t)) (3 * (1 - 2 * t)) t
    exact (((hasDerivAt_id' t).const_mul 3).mul ((hasDerivAt_id' t).const_sub 1)).congr_deriv
      (by ring)
  refine ⟨e, fun h => ?_⟩
  obtain rfl : t = 1 / 2 := by linarith [e.symm.trans h]
  have hev : (fun t => (hook n i t).1) =ᶠ[𝓝 (1 / 2)] fun t => ((n : ℝ) + i + 2) / 2 +
      (((i : ℝ) + 1) / 2 - ((n : ℝ) + i + 2) / 2) * smoothTransition ((20 * t - 7) / 6) := by
    filter_upwards [Icc_mem_nhds (show (7 / 20 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 13 / 20 by norm_num)] with u hu
    simp only [hook, hookArch]
    rw [hookStep_of_ge (t := u) (by linarith [hu.1]),
      hookStep_of_ge (t := 1 - u) (by linarith [hu.2])]
    ring
  have harg : HasDerivAt (fun t : ℝ => (20 * t - 7) / 6) (20 / 6) (1 / 2) :=
    ((((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 20).sub_const 7).div_const 6).congr_deriv (by ring)
  have hM := (Real.smoothTransition_hasDerivAt_half).comp_of_eq (1 / 2 : ℝ) harg (by norm_num)
  rw [dx.unique (((hM.const_mul _).const_add _).congr_of_eventuallyEq hev)]
  have hn := n.cast_nonneg (α := ℝ)
  refine mul_ne_zero (fun h => ?_) (by norm_num)
  linarith

theorem deriv_hook_ne_smul (n i : ℕ) (t x : ℝ) :
    ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) ≠ x • deriv (hook n i) t := by
  intro e
  have h1 := congrArg (fun v => v.1) e
  have h2 := congrArg (fun v => v.2.1) e
  have h3 := congrArg (fun v => v.2.2) e
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 h3
  have hx : x ≠ 0 := fun h => by rw [h, zero_mul] at h2; norm_num at h2
  exact (deriv_hook n i t).2 ((mul_eq_zero.1 h3.symm).resolve_left hx)
    ((mul_eq_zero.1 h1.symm).resolve_left hx)

/-- **The tangle of `n` hooks.** -/
def hookTangle (n : ℕ) : FramedTangleB (0 + n) 0 where
  width := 2 * ((n : ℝ) + 1)
  height := 1
  width_pos := by positivity
  height_pos := one_pos
  arc i := hook n i
  circle := fun j => j.elim0
  arc_contDiff i := contDiff_hook n i
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero i t _ h := deriv_hook_ne_smul n i t 0 (by
    rw [zero_smul]
    exact absurd (congrArg (fun v : ℝ × ℝ × ℝ => v.1) h) ((deriv_hook n i t).2 (by rw [h]; rfl)))
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective i i' t _ t' _ e := by
    obtain ⟨h1, h2⟩ := hook_injective (by omega) (by omega) e
    exact ⟨Fin.ext h1, h2⟩
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_openBox i t ht := by
    obtain ⟨h1, h2, h3⟩ := hook_mem (n := n) (i := i) (by omega) (t := t)
    refine ⟨h1, h2, (abs_lt.1 h3).1, (abs_lt.1 h3).2, ?_, ?_⟩ <;>
      simp only [hook] <;> nlinarith [ht.1, ht.2, sq_nonneg (t - 1 / 2)]
  circle_mem_openBox := fun j => j.elim0
  arc_zero_mem i := by
    obtain ⟨h1, h2, -⟩ := hook_mem (n := n) (i := i) (by omega) (t := (0 : ℝ))
    refine ⟨h1, h2, ?_, Or.inl (by simp [hook])⟩
    rw [(hook_end (by norm_num)).1]
  arc_one_mem i := by
    obtain ⟨h1, h2, -⟩ := hook_mem (n := n) (i := i) (by omega) (t := (1 : ℝ))
    refine ⟨h1, h2, ?_, Or.inl (by simp [hook])⟩
    rw [show (1 : ℝ) = 1 - 0 by norm_num, (hook_end (by norm_num)).2]
  arcFrame _ _ := (0, -1, 0)
  circleFrame := fun j => j.elim0
  arcFrame_not_tangent i t _ x := deriv_hook_ne_smul n i t x
  arcFrame_zero _ := rfl
  arcFrame_one _ := rfl
  arcFrame_contDiff _ := contDiff_const
  circleFrame_not_tangent := fun j => j.elim0
  circleFrame_periodic := fun j => j.elim0
  circleFrame_contDiff := fun j => j.elim0

theorem isBlackboard_hookTangle (n : ℕ) : (hookTangle n).IsBlackboard :=
  ⟨fun _ _ _ => rfl, fun j => j.elim0⟩

theorem hasVerticalEnds_hookTangle (n : ℕ) : (hookTangle n).toTangleB.HasVerticalEnds := by
  intro i
  refine ⟨1 / 40, by norm_num, fun t ht => ?_⟩
  obtain ⟨dx, dy, -⟩ :=
    hasDerivAt_coords ((contDiff_hook n i).differentiable (by simp) t).hasDerivAt
  show (deriv (hook n i) t).1 = 0 ∧ (deriv (hook n i) t).2.1 = 0
  rcases ht with ht | ht
  · have hev : hook n i =ᶠ[𝓝 t] fun u => (2 * ((i : ℕ) : ℝ) + 5 / 2, 0, 3 * u * (1 - u)) := by
      filter_upwards [Iio_mem_nhds (show t < 1 / 20 by linarith [ht.2])] with u hu
      exact (hook_end (by linarith [hu.out])).1
    exact ⟨dx.unique ((hasDerivAt_const t _).congr_of_eventuallyEq (hev.fun_comp Prod.fst)),
      dy.unique ((hasDerivAt_const t _).congr_of_eventuallyEq
        (hev.fun_comp fun q => q.2.1))⟩
  · have hev : hook n i =ᶠ[𝓝 t] fun u => (2 * ((i : ℕ) : ℝ) + 3 / 2, 0, 3 * u * (1 - u)) := by
      filter_upwards [Ioi_mem_nhds (show 19 / 20 < t by linarith [ht.1])] with u hu
      have := (hook_end (n := n) (i := i) (t := 1 - u) (by linarith [hu.out])).2
      rw [sub_sub_cancel] at this
      rw [this]
      simp
      ring
    exact ⟨dx.unique ((hasDerivAt_const t _).congr_of_eventuallyEq (hev.fun_comp Prod.fst)),
      dy.unique ((hasDerivAt_const t _).congr_of_eventuallyEq
        (hev.fun_comp fun q => q.2.1))⟩

theorem hasStandardEnds_hookTangle (n : ℕ) : HasStandardEnds (g := 0) (f := n) (hookTangle n) := by
  rintro (a | a) b
  · exact a.elim0
  obtain ⟨e1, e2⟩ := coe_endPoint_zero (g := 0) (f := n) (Sum.inr a) b
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hE : (hookTangle n).endPoint (finSumFinEquiv (Sum.inr a), b) =
      (if b then 2 * ((a : ℕ) : ℝ) + 3 / 2 else 2 * ((a : ℕ) : ℝ) + 5 / 2, 0, 0) := by
    show hook n _ _ = _
    rw [show ((finSumFinEquiv (Sum.inr a : Fin 0 ⊕ Fin n) : Fin (0 + n)) : ℕ) = a by simp]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      rw [(hook_end (by norm_num)).1]
      norm_num
    · simp only [if_true]
      rw [show (1 : ℝ) = 1 - 0 by norm_num, (hook_end (by norm_num)).2]
      norm_num
  rw [hE]
  ext j
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, e1]
    cases b <;> simp [boxToCube, hookTangle, ArcIndex.endX, ArcIndex.rightEnd, pairPoint] <;>
      field_simp <;> ring
  · simp [boxToCube, (abs_endPoint_zero_lt (Sum.inr a : ArcIndex 0 n) b).2.1]
  · simp only [Fin.reduceFinMk, Fin.isValue, e2]
    simp [boxToCube, hookTangle, ArcIndex.isTop]

/-- In the band the velocity of a hook is vertical. -/
theorem deriv_hook_band {n i : ℕ} {t : ℝ} (h0 : 4 < 20 * t) (h1 : 20 * t < 6) :
    deriv (hook n i) t = (0, 0, 3 * (1 - 2 * t)) ∧
      deriv (hook n i) (1 - t) = (0, 0, -(3 * (1 - 2 * t))) := by
  have hpar : ∀ (x u : ℝ), HasDerivAt (fun u : ℝ => (x, (0 : ℝ), 3 * u * (1 - u)))
      (0, 0, 3 * (1 - 2 * u)) u := fun x u =>
    (hasDerivAt_const u x).prodMk ((hasDerivAt_const u (0 : ℝ)).prodMk
      ((((hasDerivAt_id' u).const_mul 3).mul ((hasDerivAt_id' u).const_sub 1)).congr_deriv
        (by ring)))
  constructor
  · refine ((hpar (((n : ℝ) + i + 2) / 2) t).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioo_mem_nhds (show 1 / 5 < t by linarith) (show t < 3 / 10 by linarith)]
      with u hu
    exact (hook_band (by linarith [hu.1]) (by linarith [hu.2])).1
  · have h2 := ((hpar (((i : ℝ) + 1) / 2) (1 - t)).congr_of_eventuallyEq (f₁ := hook n i) ?_).deriv
    · rw [h2]
      simp
      ring
    · filter_upwards [Ioo_mem_nhds (show 7 / 10 < 1 - t by linarith)
        (show 1 - t < 4 / 5 by linarith)] with u hu
      have := (hook_band (n := n) (i := i) (t := 1 - u) (by linarith [hu.2])
        (by linarith [hu.1])).2
      rw [sub_sub_cancel] at this
      rw [this]
      simp
      ring

/-- The parameters over the band. -/
theorem band_of_hook {t : ℝ} (ht : t ≤ 1 / 2) (hz : |3 * t * (1 - t) - 9 / 16| < 1 / 20) :
    4 < 20 * t ∧ 20 * t < 6 := by
  obtain ⟨z0, z1⟩ := abs_lt.1 hz
  constructor <;> nlinarith

/-- **The band of the hooks**: the rising legs, equally spaced, right of the falling ones. -/
theorem hookTangle_lines (n : ℕ) (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))
    (hq : |q.1.2.2 - 9 / 16| < 1 / 20) :
    q ∈ (hookTangle n).toTangleB.orientedCarrier ↔
      ∃ i : Fin (List.replicate n true ++ List.ofFn (fun _ : Fin n => false) ++ []).length,
        ∃ k : ℝ, 0 < k ∧ q =
          ((windowPlace (1 / 2) (List.replicate n true).length
            (List.ofFn fun _ : Fin n => false).length i, (0 : ℝ), q.1.2.2),
          ((0 : ℝ), (0 : ℝ),
            if (List.replicate n true ++ List.ofFn (fun _ : Fin n => false) ++ [])[i]
            then -k else k)) := by
  have hlen : ∀ i : Fin (List.replicate n true ++ List.ofFn (fun _ : Fin n => false) ++ []).length,
      (i : ℕ) < n + n := fun i => i.2.trans_eq (by simp)
  constructor
  · rintro (⟨i, t, -, k, hk, rfl⟩ | ⟨j, -⟩)
    swap
    · exact j.elim0
    have hi : (i : ℕ) < n := by omega
    rcases le_total t (1 / 2) with ht | ht
    · obtain ⟨h0, h1⟩ := band_of_hook ht (by simpa [hookTangle, hook] using hq)
      refine ⟨⟨n + i, by simp; omega⟩, k * (3 * (1 - 2 * t)),
        mul_pos hk (by linarith), Prod.ext ?_ ?_⟩
      · show hook n i t = (_, 0, (hook n i t).2.2)
        rw [(hook_band h0.le h1.le).1]
        simp [windowPlace, not_le.2 hi]
        ring
      · show k • deriv (hook n i) t = _
        rw [(deriv_hook_band h0 h1).1]
        simp
    · obtain ⟨h0, h1⟩ := band_of_hook (t := 1 - t) (by linarith) (by
        have hq' := hq
        simp [hookTangle, hook] at hq'
        rwa [sub_sub_cancel, show 3 * (1 - t) * t = 3 * t * (1 - t) by ring])
      refine ⟨⟨i, by simp; omega⟩, k * (3 * (1 - 2 * (1 - t))),
        mul_pos hk (by linarith), Prod.ext ?_ ?_⟩
      · show hook n i t = (_, 0, (hook n i t).2.2)
        have e := (hook_band (n := n) (i := i) h0.le h1.le).2
        rw [sub_sub_cancel] at e
        rw [e]
        simp [windowPlace, not_le.2 hi, show ¬ n + n ≤ (i : ℕ) by omega]
        ring
      · show k • deriv (hook n i) t = _
        have e := (deriv_hook_band (n := n) (i := i) h0 h1).2
        rw [sub_sub_cancel] at e
        rw [e]
        simp [hi]
  · rintro ⟨i, k, hk, e⟩
    obtain ⟨z0, z1⟩ := abs_lt.1 hq
    obtain ⟨t, ⟨ht0, ht1⟩, htz⟩ := intermediate_value_Icc (show (1 / 5 : ℝ) ≤ 3 / 10 by norm_num)
      (f := fun t : ℝ => 3 * t * (1 - t)) (by fun_prop)
      (show q.1.2.2 ∈ Icc _ _ by constructor <;> norm_num <;> linarith)
    simp only at htz
    have ht0' : 4 < 20 * t := by
      rcases ht0.lt_or_eq with h | h
      · linarith
      · subst h; norm_num at htz; linarith
    have ht1' : 20 * t < 6 := by
      rcases ht1.lt_or_eq with h | h
      · linarith
      · subst h; norm_num at htz; linarith
    have hpos : 0 < 3 * (1 - 2 * t) := by linarith
    rcases lt_or_ge (i : ℕ) n with hi | hi
    · refine Or.inl ⟨⟨i, by omega⟩, 1 - t, ⟨by linarith, by linarith⟩, k / (3 * (1 - 2 * t)),
        div_pos hk hpos, ?_⟩
      rw [e]
      refine Prod.ext ?_ ?_
      · show _ = hook n i (1 - t)
        rw [(hook_band ht0'.le ht1'.le).2, htz]
        simp [windowPlace, not_le.2 hi, show ¬ n + n ≤ (i : ℕ) by omega]
        ring
      · show _ = _ • deriv (hook n i) (1 - t)
        rw [(deriv_hook_band ht0' ht1').2]
        simp [hi]
        field_simp
        rw [div_self (by linarith : (1 : ℝ) - 2 * t ≠ 0)]
    · obtain ⟨j, hj⟩ : ∃ j, (i : ℕ) = n + j := ⟨i - n, by omega⟩
      have hjn : j < n := by have := hlen i; omega
      refine Or.inl ⟨⟨j, by omega⟩, t, ⟨by linarith, by linarith⟩, k / (3 * (1 - 2 * t)),
        div_pos hk hpos, ?_⟩
      rw [e]
      refine Prod.ext ?_ ?_
      · show _ = hook n j t
        rw [(hook_band ht0'.le ht1'.le).1, htz]
        simp [windowPlace, hj, not_le.2 hjn]
        ring
      · show _ = _ • deriv (hook n j) t
        rw [(deriv_hook_band ht0' ht1').1]
        simp [hj]
        field_simp
        rw [div_self (by linarith : (1 : ℝ) - 2 * t ≠ 0)]

end FiniteTypeFoundations

end
