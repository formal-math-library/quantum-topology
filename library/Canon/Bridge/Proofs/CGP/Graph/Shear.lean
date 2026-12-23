import Canon.Lemmas.Analysis.PointPush
import Canon.RibbonGraph.Boundary
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Lagrange

/-!
# Changes of parameter of the square along horizontal lines

A coupon of a diagram has its ribbons attached at any increasing positions of its bases, crossing
them in any direction. A change of parameter `(u, v) ↦ (g (u, v), v)` of the square moves given
places of the two bases to these positions and the vertical direction to these directions.

## Main results

* `RibbonGraphB.exists_baseShear`: such a change of parameter with given values and slopes.
* `RibbonGraphB.bijOn_shear`: it is a bijection of the square.
-/

noncomputable section

open Set
open scoped ContDiff

namespace RibbonGraphB

/-- A smooth function on the line with given values at finitely many places of `(0, 1)` that
vanishes at `0` and `1`. -/
theorem exists_contDiff_apply_eq {n : ℕ} (u k : Fin n → ℝ) (hu : Function.Injective u)
    (hmem : ∀ i, u i ∈ Ioo (0 : ℝ) 1) :
    ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ s 0 = 0 ∧ s 1 = 0 ∧ ∀ i, s (u i) = k i := by
  classical
  let node : Option (Option (Fin n)) → ℝ := fun
    | none => 0
    | some none => 1
    | some (some i) => u i
  let value : Option (Option (Fin n)) → ℝ := fun
    | none => 0
    | some none => 0
    | some (some i) => k i
  have hinj : Function.Injective node := by
    rintro (_ | _ | i) (_ | _ | j) h <;> simp only [node] at h
    all_goals first
      | rfl
      | exact absurd h (hmem _).1.ne
      | exact absurd h (hmem _).1.ne'
      | exact absurd h (hmem _).2.ne
      | exact absurd h (hmem _).2.ne'
      | exact congrArg (fun x => some (some x)) (hu h)
      | norm_num at h
  let P := Lagrange.interpolate Finset.univ node value
  have h : ∀ a, P.eval (node a) = value a := fun a =>
    Lagrange.eval_interpolate_at_node value hinj.injOn (Finset.mem_univ a)
  exact ⟨fun x => P.eval x, by simp only [Polynomial.eval_eq_sum_range]; fun_prop, h none, h (some none), fun i => h (some (some i))⟩

/-- A smooth function with given derivative one at `0`, small everywhere and zero near `±1`. -/
theorem exists_contDiff_slope {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ β 0 = 0 ∧ HasDerivAt β 1 0 ∧ (∀ v, |β v| ≤ ε) ∧
      ∀ c : ℝ, |c| = 1 → β c = 0 ∧ HasDerivAt β 0 c := by
  let R : ℝ := min ε (1 / 2)
  have hR : 0 < R := lt_min hε (by norm_num)
  let f : ContDiffBump (0 : ℝ) := ⟨R / 2, R, by linarith, by linarith⟩
  refine ⟨fun v => f v * v, f.contDiff.mul contDiff_id, mul_zero _, ?_, fun v => ?_, fun c hc => ?_⟩
  · refine (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [f.eventuallyEq_one] with v hv
    show f v * v = v
    rw [hv, Pi.one_apply, one_mul]
  · show |f v * v| ≤ ε
    rcases lt_or_ge |v| R with h | h
    · rw [abs_mul, abs_of_nonneg f.nonneg]
      calc f v * |v| ≤ 1 * |v| := mul_le_mul_of_nonneg_right f.le_one (abs_nonneg v)
        _ ≤ ε := by linarith [min_le_left ε (1 / 2)]
    · rw [f.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero]), zero_mul, abs_zero]
      exact hε.le
  · have hlt : R < |c| := by rw [hc]; linarith [min_le_right ε (1 / 2)]
    have hev : (fun v => f v * v) =ᶠ[nhds c] fun _ => 0 := by
      filter_upwards [(continuous_abs.continuousAt (x := c)).eventually_const_lt hlt] with v hv
      rw [f.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hv.le), zero_mul]
    exact ⟨hev.self_of_nhds, (hasDerivAt_const c (0 : ℝ)).congr_of_eventuallyEq hev⟩

/-- **A change of parameter with given values and slopes on the two bases.** -/
theorem exists_baseShear {n : Bool → ℕ} (u x k : ∀ b, Fin (n b) → ℝ)
    (hu : ∀ b, StrictMono (u b)) (hx : ∀ b, StrictMono (x b))
    (hu' : ∀ b i, u b i ∈ Ioo (0 : ℝ) 1) (hx' : ∀ b i, x b i ∈ Ioo (0 : ℝ) 1) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ v, g (0, v) = 0 ∧ g (1, v) = 1) ∧
      (∀ p ∈ unitSquare, 0 < fderiv ℝ g p (1, 0)) ∧
      ∀ b i, g (u b i, level b) = x b i ∧ fderiv ℝ g (u b i, level b) (0, 1) = k b i := by
  choose h hh hhd hh0 hh1 hhu using fun b => SmoothReparam.exists_contDiff_deriv_pos_apply_eq
    (a := 0) (b := 1) (hu b) (hx b) (fun i => (hu' b i).1) (fun i => (hu' b i).2)
    (fun i => (hx' b i).1) fun i => (hx' b i).2
  choose s hs hs0 hs1 hsu using fun b =>
    exists_contDiff_apply_eq (u b) (k b) (hu b).injective (hu' b)
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → Continuous (deriv f) := fun hf =>
    hf.continuous_deriv (by simp)
  have hne : (Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.2 zero_le_one
  obtain ⟨a, -, ha⟩ := isCompact_Icc.exists_isMinOn hne
    ((continuous_const.min ((hd (hh false)).min (hd (hh true)))).continuousOn (s := Icc (0 : ℝ) 1)
      : ContinuousOn (fun t => min (1 : ℝ) (min (deriv (h false) t) (deriv (h true) t))) _)
  obtain ⟨a', -, ha'⟩ := isCompact_Icc.exists_isMaxOn hne
    (((hd (hs false)).abs.add (hd (hs true)).abs).continuousOn (s := Icc (0 : ℝ) 1)
      : ContinuousOn (fun t => |deriv (s false) t| + |deriv (s true) t|) _)
  set m := min (1 : ℝ) (min (deriv (h false) a) (deriv (h true) a))
  set K := |deriv (s false) a'| + |deriv (s true) a'|
  have hm : 0 < m := lt_min one_pos (lt_min (hhd false a) (hhd true a))
  have hK : 0 ≤ K := by positivity
  obtain ⟨β, hβ, hβ0, hβ0', hβε, hβc⟩ := exists_contDiff_slope
    (ε := m / (K + 1)) (div_pos hm (by linarith))
  set χ : Bool → ℝ → ℝ := fun b v =>
    if b then Real.smoothTransition (4 * v - 2) else 1 - Real.smoothTransition (4 * v - 1)
  have hχ : ∀ b, ContDiff ℝ ∞ (χ b) := by
    intro b
    cases b <;> simp only [χ, Bool.false_eq_true, ↓reduceIte]
    · exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const))
    · exact Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hχn : ∀ b v, 0 ≤ χ b v := by
    intro b v
    cases b <;> simp only [χ, Bool.false_eq_true, ↓reduceIte]
    · linarith [Real.smoothTransition.le_one (4 * v - 1)]
    · exact Real.smoothTransition.nonneg _
  have hχsum : ∀ v, χ false v + χ true v ≤ 1 := by
    intro v
    simp only [χ, Bool.false_eq_true, ↓reduceIte]
    rcases le_or_gt v (1 / 2) with hv | hv
    · rw [Real.smoothTransition.zero_of_nonpos (x := 4 * v - 2) (by linarith)]
      linarith [Real.smoothTransition.nonneg (4 * v - 1)]
    · rw [Real.smoothTransition.one_of_one_le (x := 4 * v - 1) (by linarith)]
      linarith [Real.smoothTransition.le_one (4 * v - 2)]
  have hχe : ∀ b b', (χ b) =ᶠ[nhds (level b')] fun _ => if b = b' then 1 else 0 := by
    intro b b'
    cases b <;> cases b' <;> simp only [χ, level, Bool.false_eq_true, ↓reduceIte, reduceCtorEq]
    · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with v hv
      rw [Real.smoothTransition.zero_of_nonpos (x := 4 * v - 1) (by linarith [mem_Iio.1 hv]),
        sub_zero]
    · filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with v hv
      rw [Real.smoothTransition.one_of_one_le (x := 4 * v - 1) (by linarith [mem_Ioi.1 hv]),
        sub_self]
    · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with v hv
      exact Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.1 hv])
    · filter_upwards [Ioi_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num)] with v hv
      exact Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.1 hv])
  set g : ℝ × ℝ → ℝ := fun p => p.1 + χ false p.2 * (h false p.1 - p.1) +
    χ true p.2 * (h true p.1 - p.1) + β p.2 * s false p.1 + β (p.2 - 1) * s true p.1
  have hg : ContDiff ℝ ∞ g := by
    have := hh false; have := hh true; have := hs false; have := hs true
    have := hχ false; have := hχ true
    fun_prop
  have hgu : ∀ p : ℝ × ℝ, fderiv ℝ g p (1, 0) = 1 + χ false p.2 * (deriv (h false) p.1 - 1) +
      χ true p.2 * (deriv (h true) p.1 - 1) + β p.2 * deriv (s false) p.1 +
      β (p.2 - 1) * deriv (s true) p.1 := by
    intro p
    have hc : HasDerivAt (fun u : ℝ => (u, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2)
    have hg' : HasFDerivAt g (fderiv ℝ g p) (p.1, p.2) := (hg.differentiable (by simp) p).hasFDerivAt
    have e : HasDerivAt (fun u => g (u, p.2)) (fderiv ℝ g p (1, 0)) p.1 :=
      HasFDerivAt.comp_hasDerivAt (l := g) p.1 hg' hc
    refine e.unique ?_
    have D : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → HasDerivAt f (deriv f p.1) p.1 := fun hf =>
      (hf.differentiable (by simp) p.1).hasDerivAt
    exact (((((hasDerivAt_id p.1)).add
      (((D (hh false)).sub (hasDerivAt_id p.1)).const_mul (χ false p.2))).add
      (((D (hh true)).sub (hasDerivAt_id p.1)).const_mul (χ true p.2))).add
      ((D (hs false)).const_mul (β p.2))).add ((D (hs true)).const_mul (β (p.2 - 1)))
  refine ⟨g, hg, fun v => ?_, fun p hp => ?_, fun b i => ?_⟩
  · simp [g, hh0 _ 0 le_rfl, hh1 _ 1 le_rfl, hs0, hs1]
  · rw [hgu]
    have h1 := ha hp.1
    have h2 := ha' hp.1
    simp only [mem_ofPred_eq] at h1 h2
    have b1 : m ≤ deriv (h false) p.1 := h1.trans ((min_le_right _ _).trans (min_le_left _ _))
    have b2 : m ≤ deriv (h true) p.1 := h1.trans ((min_le_right _ _).trans (min_le_right _ _))
    have b3 : m ≤ 1 := min_le_left _ _
    have c1 := mul_le_mul_of_nonneg_left b1 (hχn false p.2)
    have c2 := mul_le_mul_of_nonneg_left b2 (hχn true p.2)
    have c3 := mul_le_mul_of_nonneg_left b3 (sub_nonneg.2 (hχsum p.2))
    set ε := m / (K + 1)
    have hε : 0 ≤ ε := (div_pos hm (by linarith)).le
    have e1 : |β p.2 * deriv (s false) p.1| ≤ ε * |deriv (s false) p.1| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hβε _) (abs_nonneg _)
    have e2 : |β (p.2 - 1) * deriv (s true) p.1| ≤ ε * |deriv (s true) p.1| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hβε _) (abs_nonneg _)
    have e3 : ε * |deriv (s false) p.1| + ε * |deriv (s true) p.1| ≤ ε * K := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left h2 hε
    have e4 : ε * K < m := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    linarith [neg_abs_le (β p.2 * deriv (s false) p.1),
      neg_abs_le (β (p.2 - 1) * deriv (s true) p.1)]
  · have hcv : ∀ c, HasDerivAt (χ c) 0 (level b) := fun c =>
      (hasDerivAt_const _ _).congr_of_eventuallyEq (hχe c b)
    have hc : HasDerivAt (fun v : ℝ => (u b i, v)) ((0 : ℝ), (1 : ℝ)) (level b) :=
      HasDerivAt.prodMk (hasDerivAt_const (level b) (u b i)) (hasDerivAt_id (level b))
    have hg' : HasFDerivAt g (fderiv ℝ g (u b i, level b)) (u b i, level b) :=
      (hg.differentiable (by simp) _).hasFDerivAt
    have e : HasDerivAt (fun v => g (u b i, v)) (fderiv ℝ g (u b i, level b) (0, 1)) (level b) :=
      HasFDerivAt.comp_hasDerivAt (l := g) (level b) hg' hc
    cases b
    · refine ⟨?_, e.unique ?_⟩
      · simp only [g, (hχe _ false).self_of_nhds]
        simp [level, hhu, hβ0, (hβc (-1) (by norm_num)).1]
      · have hb := (hβc (-1) (by norm_num)).2
        have := (((((hasDerivAt_const (level false) (u false i))).add
          ((hcv false).mul_const (h false (u false i) - u false i))).add
          ((hcv true).mul_const (h true (u false i) - u false i))).add
          ((show HasDerivAt β 1 (level false) by simpa [level] using hβ0').mul_const
            (s false (u false i)))).add
          ((HasDerivAt.comp_sub_const (x := level false) (a := 1)
            (show HasDerivAt β 0 (level false - 1) by simpa [level] using hb)).mul_const
              (s true (u false i)))
        refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)).congr_deriv ?_
        · simp [g]
        · simp [hsu]
    · refine ⟨?_, e.unique ?_⟩
      · simp only [g, (hχe _ true).self_of_nhds]
        simp [level, hhu, hβ0, (hβc 1 (by norm_num)).1]
      · have hb := (hβc 1 (by norm_num)).2
        have := (((((hasDerivAt_const (level true) (u true i))).add
          ((hcv false).mul_const (h false (u true i) - u true i))).add
          ((hcv true).mul_const (h true (u true i) - u true i))).add
          ((show HasDerivAt β 0 (level true) by simpa [level] using hb).mul_const
            (s false (u true i)))).add
          ((HasDerivAt.comp_sub_const (x := level true) (a := 1)
            (show HasDerivAt β 1 (level true - 1) by simpa [level] using hβ0')).mul_const
              (s true (u true i)))
        refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)).congr_deriv ?_
        · simp [g]
        · simp [hsu]

/-- The map `(u, v) ↦ (g (u, v), v)`. -/
def shear (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (g p, p.2)

/-- A shear of a smooth function is smooth. -/
theorem contDiff_shear {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (shear g) :=
  hg.prodMk contDiff_snd

/-- The differential of a shear. -/
theorem fderiv_shear_apply {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (p v : ℝ × ℝ) :
    fderiv ℝ (shear g) p v = (fderiv ℝ g p v, v.2) := by
  have h : HasFDerivAt (shear g) ((fderiv ℝ g p).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    ((hg.differentiable (by simp)) p).hasFDerivAt.prodMk hasFDerivAt_snd
  rw [h.fderiv]
  rfl

/-- A shear with positive horizontal derivative has injective differential. -/
theorem injective_fderiv_shear {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {p : ℝ × ℝ}
    (hp : 0 < fderiv ℝ g p (1, 0)) : Function.Injective (fderiv ℝ (shear g) p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_shear_apply hg] at hv
  obtain ⟨h1, h2 : v.2 = 0⟩ := Prod.mk_eq_zero.1 hv
  have e : v = v.1 • ((1 : ℝ), (0 : ℝ)) := Prod.ext (by simp) (by simp [h2])
  rw [e, map_smul, smul_eq_mul, mul_eq_zero, or_iff_left hp.ne'] at h1
  rw [e, h1, zero_smul]

/-- **A shear with positive horizontal derivative fixing the vertical sides is a bijection of the
square.** -/
theorem bijOn_shear {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (h01 : ∀ v, g (0, v) = 0 ∧ g (1, v) = 1)
    (hpos : ∀ p ∈ unitSquare, 0 < fderiv ℝ g p (1, 0)) :
    BijOn (shear g) unitSquare unitSquare := by
  have hmono : ∀ v ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun u => g (u, v)) (Icc 0 1) := by
    intro v hv
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hg.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn fun u hu => ?_
    have hu' : u ∈ Icc (0 : ℝ) 1 := interior_subset hu
    have hc : HasDerivAt (fun u : ℝ => (u, v)) ((1 : ℝ), (0 : ℝ)) u :=
      HasDerivAt.prodMk (hasDerivAt_id u) (hasDerivAt_const u v)
    have hg' : HasFDerivAt g (fderiv ℝ g (u, v)) (u, v) := (hg.differentiable (by simp) _).hasFDerivAt
    have e : HasDerivAt (fun u => g (u, v)) (fderiv ℝ g (u, v) (1, 0)) u :=
      HasFDerivAt.comp_hasDerivAt (l := g) u hg' hc
    rw [e.deriv]
    exact hpos _ ⟨hu', hv⟩
  refine ⟨fun p hp => ⟨⟨?_, ?_⟩, hp.2⟩, fun p hp q hq hpq => ?_, fun q hq => ?_⟩
  · exact (h01 p.2).1 ▸ (hmono _ hp.2).monotoneOn (left_mem_Icc.2 zero_le_one) hp.1 hp.1.1
  · exact (h01 p.2).2 ▸ (hmono _ hp.2).monotoneOn hp.1 (right_mem_Icc.2 zero_le_one) hp.1.2
  · obtain ⟨h1, h2 : p.2 = q.2⟩ := Prod.mk.inj hpq
    refine Prod.ext ((hmono _ hp.2).injOn hp.1 hq.1 ?_) h2
    show g (p.1, p.2) = g (q.1, p.2)
    rw [Prod.mk.eta, h1, h2]
  · obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc (zero_le_one' ℝ)
      (f := fun u => g (u, q.2))
      (hg.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (show q.1 ∈ Icc (g (0, q.2)) (g (1, q.2)) by rw [(h01 q.2).1, (h01 q.2).2]; exact hq.1)
    exact ⟨(u, q.2), ⟨hu, hq.2⟩, Prod.ext hu' rfl⟩

end RibbonGraphB

end
