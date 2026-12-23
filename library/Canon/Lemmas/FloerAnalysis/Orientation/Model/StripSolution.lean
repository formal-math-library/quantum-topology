/-
Solutions of a scalar Cauchy-Riemann equation on the strip as series of modes.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Model.StripInverse

/-!
# Series solutions on the strip

## Main results

* `FloerAnalysis.Orientation.Coefficient.exists_solution`: the equation
  `-i ∂ξ/∂s + ∂ξ/∂t + a ξ = h` has a decaying solution, real on both edges, for every decaying `h`.
* `FloerAnalysis.Orientation.Coefficient.exists_eq_zeroMode`: for `h = 0` every solution depends
  on the time alone.
-/

open Set Filter MeasureTheory HeegaardFloer
open scoped ContDiff Topology ComplexConjugate Real

noncomputable section

namespace FloerAnalysis.Orientation

theorem IsRapid.add {f g : ℝ × ℝ → ℂ} (hf : IsRapid f) (hg : IsRapid g) :
    IsRapid fun p => f p + g p :=
  fun m => (hf m).add (hg m)

theorem IsRapid.clm {f : ℝ × ℝ → ℂ} (L : ℂ →L[ℝ] ℂ) (hf : IsRapid f) : IsRapid fun p => L (f p) :=
  fun m => (hf m).clm_comp L

theorem IsRapid.const_mul {f : ℝ × ℝ → ℂ} (c : ℂ) (hf : IsRapid f) : IsRapid fun p => c * f p :=
  hf.clm (ContinuousLinearMap.mul ℝ ℂ c)

theorem IsRapid.ofReal_mul {f : ℝ × ℝ → ℂ} {b : ℝ × ℝ → ℝ}
    (hb : HasBoundedDeriv b HeegaardFloer.strip) (hf : IsRapid f) :
    IsRapid fun p => (b p : ℂ) * f p := by
  intro m
  refine ((hf m).bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hb).congr fun p _ => ?_
  exact (Complex.real_smul).symm

theorem isRapid_modeOperator (A : Coefficient) {f : ℝ × ℝ → ℂ} (hf : IsRapid f) :
    IsRapid (modeOperator A.toFun f) :=
  ((hf.dsWithin.const_mul (-Complex.I)).add hf.dtWithin).add
    (hf.ofReal_mul (hasBoundedDeriv_comp_snd A.smooth A.bounded))

theorem modeOperator_add (a : ℝ → ℝ) {f g : ℝ × ℝ → ℂ} (hf : IsRapid f) (hg : IsRapid g)
    {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    modeOperator a (fun q => f q + g q) p = modeOperator a f p + modeOperator a g p := by
  simp only [modeOperator, dsWithin, dtWithin,
    fderivWithin_fun_add (uniqueDiffOn_strip p hp) (hf.differentiableOn p hp)
      (hg.differentiableOn p hp), add_apply]
  ring

/-- Coefficients of a difference. -/
theorem modeCoeff_sub {u v : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 1))
    (hv : ContinuousOn v (Icc 0 1)) (n : ℤ) :
    modeCoeff n (fun s => u s - v s) = modeCoeff n u - modeCoeff n v := by
  have hc : ContinuousOn (fun s => conj (stripMode n s)) (Icc 0 1) :=
    (Complex.continuous_conj.comp (continuous_stripMode n)).continuousOn
  simp only [modeCoeff, sub_mul, Complex.sub_re]
  exact intervalIntegral.integral_sub
    ((Complex.continuous_re.comp_continuousOn (hu.mul hc)).intervalIntegrable_of_Icc zero_le_one)
    ((Complex.continuous_re.comp_continuousOn (hv.mul hc)).intervalIntegrable_of_Icc zero_le_one)

/-- A function of the time on the left edge, carried to the strip, decays like the function. -/
theorem isRapid_edge {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {f : ℝ × ℝ → ℂ} (hf : IsRapid f) :
    IsRapid fun p => f (s, p.2) := by
  intro m
  induction m generalizing f with
  | zero =>
    obtain ⟨δ, hδ, C, -, hC⟩ := hf.exists_bound
    exact isDecaying_zero_of_bound
      (hf.continuousOn.comp (continuous_const.prodMk continuous_snd).continuousOn
        fun p _ => mem_strip hs) hδ fun p _ => hC (s, p.2) (mem_strip hs)
  | succ m ih =>
    have hL : ∀ p : ℝ × ℝ, HasFDerivWithinAt (fun q : ℝ × ℝ => f (s, q.2))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (dtWithin f (s, p.2)))
          HeegaardFloer.strip p := by
      intro p
      have h := (hasDerivAt_time hf.differentiableOn hs p.2).hasFDerivAt.comp p
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      exact (h.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)).hasFDerivWithinAt
    refine IsDecaying.succ ((ih hf).mono (Nat.zero_le m)) (fun p _ => (hL p).differentiableWithinAt) ?_
    refine ((ih hf.dtWithin).clm_comp (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ
      (ContinuousLinearMap.snd ℝ ℝ ℝ))).congr fun p hp => ?_
    exact (hL p).fderivWithin (uniqueDiffOn_strip p hp)

/-- A smooth function across the strip has bounded derivatives there. -/
theorem hasBoundedDeriv_comp_fst {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) :
    HasBoundedDeriv (fun p : ℝ × ℝ => b p.1) HeegaardFloer.strip := by
  refine ⟨(hb.comp contDiff_fst).contDiffOn, fun n => ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((hb.of_le (m := ((n : ℕ) : WithTop ℕ∞)) (by exact_mod_cast le_top)).continuous_iteratedDeriv'
      n).continuousOn
  refine ⟨C * ∏ _i : Fin n, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖, fun p hp => ?_⟩
  rw [iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_strip
    ((show ContDiff ℝ ∞ fun p : ℝ × ℝ => b p.1 from hb.comp contDiff_fst).contDiffAt.of_le
      (by exact_mod_cast le_top)) hp,
    show (fun p : ℝ × ℝ => b p.1) = b ∘ ContinuousLinearMap.fst ℝ ℝ ℝ from rfl,
    (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_right hb p (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hC _ hp.1

/-- A product across and along the strip, read on an edge. -/
theorem modeOperator_edge (a : ℝ → ℝ) {φ : ℝ → ℝ} {φ' s : ℝ} {F : ℝ × ℝ → ℂ}
    (hF : DifferentiableOn ℝ F HeegaardFloer.strip) (hφ : HasDerivAt φ φ' s) (hφ0 : φ s = 0)
    {t : ℝ} (hs : (s, t) ∈ HeegaardFloer.strip) :
    modeOperator a (fun p => (φ p.1 : ℂ) * F p) (s, t) = -Complex.I * (φ' * F (s, t)) := by
  have h1 : HasFDerivWithinAt (fun p : ℝ × ℝ => (φ p.1 : ℂ))
      (Complex.ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight φ'))
        HeegaardFloer.strip (s, t) := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp (s, t)
      (hφ.hasFDerivAt.comp (s, t) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt)
    exact (h.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)).hasFDerivWithinAt
  have h2 := (h1.mul (hF _ hs).hasFDerivWithinAt).fderivWithin (uniqueDiffOn_strip _ hs)
  simp only [modeOperator, dsWithin, dtWithin]
  rw [show (fun p : ℝ × ℝ => (φ p.1 : ℂ) * F p) = (fun p : ℝ × ℝ => (φ p.1 : ℂ)) * F from rfl, h2]
  simp [hφ0]
  ring

/-- An unknown that makes the imaginary part of the equation vanish on the edges. -/
theorem exists_edge_correction (a : ℝ → ℝ) {h : ℝ × ℝ → ℂ} (hh : IsRapid h) :
    ∃ u : ℝ × ℝ → ℂ, IsRapid u ∧ (∀ t, (u (0, t)).im = 0 ∧ (u (1, t)).im = 0) ∧
      ∀ t, (modeOperator a u (0, t)).im = (h (0, t)).im ∧
        (modeOperator a u (1, t)).im = (h (1, t)).im := by
  set φ : ℝ → ℝ := fun s => s * (1 - s) * (1 - s) with hφ
  set ψ : ℝ → ℝ := fun s => s * s * (s - 1) with hψ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set L : ℂ →L[ℝ] ℂ := -(Complex.ofRealCLM.comp Complex.imCLM)
  set α : ℝ × ℝ → ℂ := fun p => L (h (0, p.2))
  set β : ℝ × ℝ → ℂ := fun p => L (h (1, p.2))
  have hα : IsRapid α := (isRapid_edge h0 hh).clm L
  have hβ : IsRapid β := (isRapid_edge h1 hh).clm L
  set u₁ := fun p : ℝ × ℝ => (φ p.1 : ℂ) * α p
  set u₂ := fun p : ℝ × ℝ => (ψ p.1 : ℂ) * β p
  have hu₁ : IsRapid u₁ := hα.ofReal_mul (hasBoundedDeriv_comp_fst (by fun_prop))
  have hu₂ : IsRapid u₂ := hβ.ofReal_mul (hasBoundedDeriv_comp_fst (by fun_prop))
  have dφ : ∀ s, HasDerivAt φ ((1 - s) * (1 - s) - 2 * s * (1 - s)) s := fun s =>
    (((hasDerivAt_id s).mul ((hasDerivAt_id s).const_sub 1)).mul
      ((hasDerivAt_id s).const_sub 1)).congr_deriv (by simp only [id, Pi.mul_apply]; ring)
  have dψ : ∀ s, HasDerivAt ψ (2 * s * (s - 1) + s * s) s := fun s =>
    (((hasDerivAt_id s).mul (hasDerivAt_id s)).mul
      ((hasDerivAt_id s).sub_const 1)).congr_deriv (by simp only [id, Pi.mul_apply]; ring)
  refine ⟨fun p => u₁ p + u₂ p, hu₁.add hu₂, fun t => ⟨by simp [u₁, u₂, hφ, hψ],
    by simp [u₁, u₂, hφ, hψ]⟩, fun t => ⟨?_, ?_⟩⟩
  · rw [modeOperator_add a hu₁ hu₂ (mem_strip h0),
      modeOperator_edge a hα.differentiableOn (dφ 0) (by simp [hφ]) (mem_strip h0),
      modeOperator_edge a hβ.differentiableOn (dψ 0) (by simp [hψ]) (mem_strip h0)]
    simp [α, L]
  · rw [modeOperator_add a hu₁ hu₂ (mem_strip h1),
      modeOperator_edge a hα.differentiableOn (dφ 1) (by simp [hφ]) (mem_strip h1),
      modeOperator_edge a hβ.differentiableOn (dψ 1) (by simp [hψ]) (mem_strip h1)]
    simp [β, L]

namespace Coefficient

variable (A : Coefficient)

/-- The series of modes with time dependent coefficients. -/
def modeSeries (c : ℤ → ℝ → ℝ) (p : ℝ × ℝ) : ℂ := ∑' n, (c n p.2 : ℂ) * stripMode n p.1

theorem norm_modeTerm (x : ℝ) (n : ℤ) (s : ℝ) : ‖(x : ℂ) * stripMode n s‖ = |x| := by
  rw [norm_mul, norm_stripMode, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem summable_modeTerm {b : ℤ → ℝ} (hb : Summable fun n => |b n|) (s : ℝ) :
    Summable fun n => (b n : ℂ) * stripMode n s :=
  Summable.of_norm (hb.congr fun n => (norm_modeTerm _ n s).symm)

/-- The series may be differentiated term by term. -/
theorem hasFDerivAt_modeSeries {c c' : ℤ → ℝ → ℝ} (hd : ∀ n t, HasDerivAt (c n) (c' n t) t)
    {C : ℝ} (hc : ∀ n t, |c n t| ≤ C / (|(n : ℝ)| + 1) ^ 3)
    (hc' : ∀ n t, |c' n t| ≤ C / (|(n : ℝ)| + 1) ^ 3) (p : ℝ × ℝ) :
    HasFDerivAt (modeSeries c)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (Complex.I * modeSeries (fun n t => π * n * c n t) p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (modeSeries c' p)) p := by
  set u := fun n : ℤ => (π + 1) * |C| * (1 / (|(n : ℝ)| + 1) ^ 2) with hu'
  have hu : Summable u := summable_modeWeight.mul_left _
  set w := fun n : ℤ => C / (|(n : ℝ)| + 1) ^ 3
  have hN : ∀ n : ℤ, 1 ≤ |(n : ℝ)| + 1 := fun n => by simp
  have hw : ∀ n : ℤ, w n + π * |(n : ℝ)| * w n ≤ u n := fun n => by
    have h0 : 0 ≤ C / (|(n : ℝ)| + 1) ^ 3 := (abs_nonneg _).trans (hc n 0)
    have h3 : C / (|(n : ℝ)| + 1) ^ 3 ≤ |C| / (|(n : ℝ)| + 1) ^ 3 := by gcongr; exact le_abs_self C
    calc w n + π * |(n : ℝ)| * w n = (1 + π * |(n : ℝ)|) * w n := by ring
      _ ≤ ((π + 1) * (|(n : ℝ)| + 1)) * (|C| / (|(n : ℝ)| + 1) ^ 3) :=
        mul_le_mul (by nlinarith [Real.pi_pos, abs_nonneg (n : ℝ)]) h3 h0 (by positivity)
      _ = u n := by simp only [hu']; field_simp
  have hw0 : ∀ n, 0 ≤ w n := fun n => (abs_nonneg _).trans (hc n 0)
  have hsum : Summable w := hu.of_nonneg_of_le hw0 fun n =>
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (hw0 n))).trans (hw n)
  have hsum₁ : Summable fun n => |π * n * c n p.2| := hu.of_nonneg_of_le (fun _ => abs_nonneg _)
    fun n => by
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
      exact (mul_le_mul_of_nonneg_left (hc n _) (by positivity)).trans
        ((le_add_of_nonneg_left (hw0 n)).trans (hw n))
  set X := fun (n : ℤ) (q : ℝ × ℝ) => ((π * n * c n q.2 : ℝ) : ℂ) * stripMode n q.1
  set Y := fun (n : ℤ) (q : ℝ × ℝ) => (c' n q.2 : ℂ) * stripMode n q.1
  set f' := fun (n : ℤ) (q : ℝ × ℝ) => (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Complex.I * X n q) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Y n q)
  have hterm : ∀ n q, HasFDerivAt (fun r : ℝ × ℝ => (c n r.2 : ℂ) * stripMode n r.1) (f' n q) q :=
    fun n q => by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp q ((hd n q.2).hasFDerivAt.comp q
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)).mul
      ((hasDerivAt_stripMode n q.1).hasFDerivAt.comp q (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [f', X, Y]
    ring
  have hbound : ∀ n q, ‖f' n q‖ ≤ u n := fun n q => by
    refine (norm_add_le _ _).trans (le_trans ?_ (hw n))
    rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply,
      norm_mul, Complex.norm_I, one_mul, norm_modeTerm, norm_modeTerm, abs_mul, abs_mul,
      abs_of_pos Real.pi_pos, add_comm]
    refine add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (ContinuousLinearMap.norm_snd_le ..)).trans
      (hc' n _)) ((mul_le_of_le_one_left (by positivity) (ContinuousLinearMap.norm_fst_le ..)).trans ?_)
    exact mul_le_mul_of_nonneg_left (hc n _) (by positivity)
  have h := hasFDerivAt_tsum hu hterm hbound (x₀ := p)
    (summable_modeTerm (hsum.of_nonneg_of_le (fun _ => abs_nonneg _) fun n => hc n p.2) p.1) p
  refine h.congr_fderiv ?_
  have hX : Summable fun n => Complex.I * X n p :=
    (summable_modeTerm hsum₁ p.1).mul_left Complex.I
  have hY : Summable fun n => Y n p :=
    summable_modeTerm (hsum.of_nonneg_of_le (fun _ => abs_nonneg _) fun n => hc' n p.2) p.1
  set F := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.fst ℝ ℝ ℝ)
  set G := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.snd ℝ ℝ ℝ)
  show ∑' n, (F (Complex.I * X n p) + G (Y n p)) = _
  rw [Summable.tsum_add (F.summable hX) (G.summable hY), ← F.map_tsum hX, ← G.map_tsum hY,
    tsum_mul_left]
  rfl

/-- Series of modes are linear in their coefficients. -/
theorem tsum_modeTerm_combine {X Y : ℤ → ℝ} {Z : ℕ → ℤ → ℝ} (r : ℕ → ℝ) (m : ℕ)
    (hX : Summable fun n => |X n|) (hY : Summable fun n => |Y n|)
    (hZ : ∀ i, Summable fun n => |Z i n|) (s : ℝ) :
    (∑' n, (X n : ℂ) * stripMode n s) + (∑' n, (Y n : ℂ) * stripMode n s) +
        ∑ i ∈ Finset.range m, (r i : ℂ) * ∑' n, (Z i n : ℂ) * stripMode n s =
      ∑' n, ((X n + Y n + ∑ i ∈ Finset.range m, r i * Z i n : ℝ) : ℂ) * stripMode n s := by
  have hX' := summable_modeTerm hX s
  have hY' := summable_modeTerm hY s
  have hZ' : ∀ i : ℕ, Summable fun n => (r i : ℂ) * ((Z i n : ℂ) * stripMode n s) := fun i =>
    (summable_modeTerm (hZ i) s).mul_left _
  simp only [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun i _ => hZ' i, ← Summable.tsum_add hX' hY',
    ← Summable.tsum_add (hX'.add hY') (summable_sum fun i _ => hZ' i)]
  refine tsum_congr fun n => ?_
  push_cast
  rw [add_mul, add_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A continuous map is the series of its coefficients when these are summable. -/
theorem tsum_coeffAt_eq {g : ℝ × ℝ → ℂ} (hg : ContinuousOn g HeegaardFloer.strip) {t : ℝ}
    (hsum : Summable fun n => |coeffAt n g t|) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∑' n, (coeffAt n g t : ℂ) * stripMode n s) = g (s, t) := by
  have hcont : Continuous fun x => ∑' n, (coeffAt n g t : ℂ) * stripMode n x :=
    continuous_tsum (fun n => by fun_prop) hsum fun n x => (norm_modeTerm _ n x).le
  have hk := continuousOn_slice hg t
  refine sub_eq_zero.1 (eqOn_zero_of_modeCoeff_eq_zero (hcont.continuousOn.sub hk) (fun n => ?_) hs)
  refine (modeCoeff_sub hcont.continuousOn hk n).trans ?_
  rw [modeCoeff_tsum hsum]
  exact sub_self _

/-- A right hand side with real values on the edges has a solution. -/
theorem exists_solution_of_real {h : ℝ × ℝ → ℂ} (hh : IsRapid h)
    (hedge : ∀ t, (h (0, t)).im = 0 ∧ (h (1, t)).im = 0) :
    ∃ ξ : ℝ × ℝ → ℂ, IsRapid ξ ∧ (∀ t, (ξ (0, t)).im = 0 ∧ (ξ (1, t)).im = 0) ∧
      EqOn (modeOperator A.toFun ξ) h HeegaardFloer.strip := by
  obtain ⟨c, hc, hode, hb⟩ := A.exists_mode_bounds (g := fun n => coeffAt n h)
    (fun n => contDiff_coeffAt hh n) fun k => by
      obtain ⟨δ, hδ, C, hC0, hC⟩ := exists_coeffAt_bound (hh.iterate k)
        (im_iterate_eq_zero hh hedge k)
      exact ⟨δ, hδ, C, hC0, fun n t => by rw [iteratedDeriv_coeffAt hh n k]; exact hC n t⟩
  set Ξ : ℕ → ℝ × ℝ → ℂ := fun k => modeSeries fun n => iteratedDeriv k (c n)
  set DS : ℕ → ℝ × ℝ → ℂ := fun k => modeSeries fun n t => π * n * iteratedDeriv k (c n) t
  choose δ hδ C hC0 hC using hb
  have hcubic : ∀ k n t, |iteratedDeriv k (c n) t| ≤ C k / (|(n : ℝ)| + 1) ^ 3 := fun k n t =>
    (hC k n t).trans (mul_le_of_le_one_right (div_nonneg (hC0 k) (by positivity))
      (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t, hδ k])))
  have hdiff : ∀ k p, HasFDerivAt (Ξ k) ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (Complex.I * DS k p) + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Ξ (k + 1) p)) p :=
    fun k p => hasFDerivAt_modeSeries
      (fun n t => by
        rw [iteratedDeriv_succ]
        exact ((hc n).differentiable_iteratedDeriv k
          (by exact_mod_cast WithTop.coe_lt_top _) t).hasDerivAt)
      (C := C k + C (k + 1))
      (fun n t => (hcubic k n t).trans (by gcongr; linarith [hC0 (k + 1)]))
      (fun n t => (hcubic (k + 1) n t).trans (by gcongr; linarith [hC0 k])) p
  have hfd : ∀ k, ∀ p ∈ HeegaardFloer.strip, fderivWithin ℝ (Ξ k) HeegaardFloer.strip p =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Complex.I * DS k p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Ξ (k + 1) p) := fun k p hp =>
    (hdiff k p).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_strip p hp)
  have hsum3 : ∀ k t, Summable fun n => |iteratedDeriv k (c n) t| := fun k t =>
    (summable_modeWeight.mul_left (C k)).of_nonneg_of_le (fun _ => abs_nonneg _) fun n =>
      (hcubic k n t).trans (by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (hC0 k) (by positivity)
          (pow_le_pow_right₀ (by simp) (by norm_num)))
  have hsum2 : ∀ k t, Summable fun n : ℤ => |π * n * iteratedDeriv k (c n) t| := fun k t =>
    (summable_modeWeight.mul_left (π * C k)).of_nonneg_of_le (fun _ => abs_nonneg _) fun n => by
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (show |(n : ℝ)| ≤ |(n : ℝ)| + 1 by linarith)
        Real.pi_pos.le) (hcubic k n t) (abs_nonneg _) (by positivity)).trans_eq ?_
      field_simp
  -- the differentiated equation
  have heq : ∀ k, ∀ p ∈ HeegaardFloer.strip, DS k p + Ξ (k + 1) p +
      ∑ i ∈ Finset.range (k + 1), ((k.choose i * iteratedDeriv i A.toFun p.2 : ℝ) : ℂ) * Ξ (k - i) p =
        dtWithin^[k] h p := by
    rintro k ⟨s, t⟩ hp
    set b := fun n : ℤ => π * n * iteratedDeriv k (c n) t + iteratedDeriv (k + 1) (c n) t +
      ∑ i ∈ Finset.range (k + 1),
        k.choose i * iteratedDeriv i A.toFun t * iteratedDeriv (k - i) (c n) t with hbdef
    have hbg : ∀ n, b n = coeffAt n (dtWithin^[k] h) t := fun n => by
      have hle : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
      have s1 : ContDiffAt ℝ k (deriv (c n)) t :=
        ((contDiff_infty_iff_deriv.1 (hc n)).2).contDiffAt.of_le hle
      have s2 : ContDiffAt ℝ k (c n) t := (hc n).contDiffAt.of_le hle
      have s3 : ContDiffAt ℝ k A.toFun t := A.smooth.contDiffAt.of_le hle
      have e : coeffAt n h = fun t => deriv (c n) t + π * n * c n t + A.toFun t * c n t := by
        funext t
        rw [(hode n t).deriv]
        ring
      rw [← iteratedDeriv_coeffAt hh n k, e,
        iteratedDeriv_fun_add (s1.add (contDiffAt_const.mul s2)) (s3.mul s2),
        iteratedDeriv_fun_add s1 (contDiffAt_const.mul s2), iteratedDeriv_const_mul _ s2,
        iteratedDeriv_fun_mul s3 s2, ← iteratedDeriv_succ']
      simp only [hbdef]
      ring
    have hb2 : Summable fun n => |coeffAt n (dtWithin^[k] h) t| := by
      obtain ⟨ε, hε, B, hB0, hB⟩ := exists_coeffAt_bound (hh.iterate k)
        (im_iterate_eq_zero hh hedge k)
      exact (summable_modeWeight.mul_left B).of_nonneg_of_le (fun _ => abs_nonneg _) fun n => by
        refine (hB n t).trans (le_of_le_of_eq (mul_le_of_le_one_right (div_nonneg hB0 (by positivity))
          (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t]))) ?_)
        ring
    rw [← tsum_coeffAt_eq (hh.iterate k).continuousOn hb2 hp.1]
    refine (tsum_modeTerm_combine (fun i => (k.choose i : ℝ) * iteratedDeriv i A.toFun t) (k + 1)
      (hsum2 k t) (hsum3 (k + 1) t) (fun i => hsum3 (k - i) t) s).trans (tsum_congr fun n => ?_)
    rw [← hbg n]
  -- decay with all derivatives
  have hdec0 : ∀ k, IsDecaying 0 (Ξ k) := fun k => by
    refine isDecaying_zero_of_bound (fun p _ => (hdiff k p).continuousAt.continuousWithinAt)
      (δ := δ k) (hδ k) (C := ∑' n : ℤ, C k * (1 / (|(n : ℝ)| + 1) ^ 2)) fun p _ => ?_
    refine (norm_tsum_le_tsum_norm ?_).trans ?_
    · simpa only [norm_modeTerm] using hsum3 k p.2
    · rw [← tsum_mul_right]
      refine Summable.tsum_le_tsum (fun n => ?_) (by simpa only [norm_modeTerm] using hsum3 k p.2)
        ((summable_modeWeight.mul_left _).mul_right _)
      rw [norm_modeTerm, mul_one_div]
      refine (hC k n p.2).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
      exact div_le_div_of_nonneg_left (hC0 k) (by positivity)
        (pow_le_pow_right₀ (by simp) (by norm_num))
  have hsmi : ∀ i, ContDiff ℝ ∞ (iteratedDeriv i A.toFun) := fun i => by
    induction i with
    | zero => simpa using A.smooth
    | succ i ih =>
      rw [iteratedDeriv_succ]
      exact (contDiff_infty_iff_deriv.1 ih).2
  have hdec : ∀ m k, IsDecaying m (Ξ k) := fun m => by
    induction m with
    | zero => exact hdec0
    | succ m ih =>
      intro k
      refine IsDecaying.succ (hdec0 k) (fun p _ => (hdiff k p).differentiableAt.differentiableWithinAt) ?_
      have hb : ∀ i, HasBoundedDeriv
          (fun p : ℝ × ℝ => k.choose i * iteratedDeriv i A.toFun p.2) HeegaardFloer.strip := fun i => by
        refine hasBoundedDeriv_comp_snd (b := fun t => (k.choose i : ℝ) * iteratedDeriv i A.toFun t)
          (contDiff_const.mul (hsmi i)) fun j => ?_
        obtain ⟨B, hB⟩ := A.bounded (j + i)
        refine ⟨k.choose i * B, fun t => ?_⟩
        rw [iteratedDeriv_const_mul_field, abs_mul, Nat.abs_cast,
          show iteratedDeriv j (iteratedDeriv i A.toFun) = iteratedDeriv (j + i) A.toFun by
            simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]]
        exact mul_le_mul_of_nonneg_left (hB t) (Nat.cast_nonneg _)
      have hDS : IsDecaying m fun p => Complex.I * DS k p := by
        have hsum := IsDecaying.sum (Finset.range (k + 1)) fun i _ =>
          (ih (k - i)).bilinear (ContinuousLinearMap.lsmul ℝ ℝ) (hb i)
        refine ((((hh.iterate k) m).add ((ih (k + 1)).clm_comp (-ContinuousLinearMap.id ℝ ℂ))).add
          (hsum.clm_comp (-ContinuousLinearMap.id ℝ ℂ))).clm_comp
            (ContinuousLinearMap.mul ℝ ℂ Complex.I) |>.congr fun p hp => ?_
        simp only
        rw [← heq k p hp]
        simp [Complex.real_smul]
        ring
      exact ((hDS.clm_comp (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ
          (ContinuousLinearMap.fst ℝ ℝ ℝ))).add ((ih (k + 1)).clm_comp
            (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.snd ℝ ℝ ℝ)))).congr
        fun p hp => hfd k p hp
  refine ⟨Ξ 0, fun m => hdec m 0, fun t => ?_, fun p hp => ?_⟩
  · have hz : ∀ x : ℝ, (∀ n, (stripMode n x).im = 0) → (Ξ 0 (x, t)).im = 0 := fun x hx => by
      simp only [Ξ, modeSeries]
      rw [Complex.im_tsum (summable_modeTerm (hsum3 0 t) x)]
      simp [hx]
    exact ⟨hz 0 im_stripMode_left, hz 1 im_stripMode_right⟩
  · have := heq 0 p hp
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
      one_mul, iteratedDeriv_zero, Nat.sub_zero, Function.iterate_zero_apply] at this
    rw [← this]
    simp [modeOperator, dsWithin, dtWithin, hfd 0 p hp, ← mul_assoc]

/-- Every decaying right hand side has a solution. -/
theorem exists_solution {h : ℝ × ℝ → ℂ} (hh : IsRapid h) :
    ∃ ξ : ℝ × ℝ → ℂ, IsRapid ξ ∧ (∀ t, (ξ (0, t)).im = 0 ∧ (ξ (1, t)).im = 0) ∧
      EqOn (modeOperator A.toFun ξ) h HeegaardFloer.strip := by
  obtain ⟨u, hu, hu0, hum⟩ := exists_edge_correction A.toFun hh
  have h' : IsRapid fun p => h p + -1 * modeOperator A.toFun u p :=
    hh.add ((isRapid_modeOperator A hu).const_mul _)
  obtain ⟨v, hv, hv0, hveq⟩ := A.exists_solution_of_real h' fun t =>
    ⟨by simp [(hum t).1], by simp [(hum t).2]⟩
  refine ⟨fun p => u p + v p, hu.add hv, fun t => ⟨by simp [(hu0 t).1, (hv0 t).1],
    by simp [(hu0 t).2, (hv0 t).2]⟩, fun p hp => ?_⟩
  rw [modeOperator_add A.toFun hu hv hp, hveq hp]
  ring

/-- A solution of the homogeneous equation depends on the time alone. -/
theorem exists_eq_zeroMode {f : ℝ × ℝ → ℂ} (hf : IsRapid f)
    (hf0 : ∀ t, (f (0, t)).im = 0 ∧ (f (1, t)).im = 0)
    (heq : EqOn (modeOperator A.toFun f) 0 HeegaardFloer.strip) :
    ∃ c : ℝ → ℝ, (∀ t, HasDerivAt c (-(A.toFun t * c t)) t) ∧ (∃ C, ∀ t, |c t| ≤ C) ∧
      EqOn f (fun p => (c p.2 : ℂ)) HeegaardFloer.strip := by
  obtain ⟨δ, hδ, C, hC0, hC⟩ := hf.exists_bound
  have hbd : ∀ n t, |coeffAt n f t| ≤ C := fun n t =>
    abs_modeCoeff_le_sup (fun s hs => (hC _ (mem_strip hs)).trans
      (mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])))) n
  have hode : ∀ n t, HasDerivAt (coeffAt n f) (-((π * n + A.toFun t) * coeffAt n f t)) t := fun n t => by
    refine (hasDerivAt_coeffAt hf n t).congr_deriv ?_
    have hslice := fun {g : ℝ × ℝ → ℂ} (hg : ContinuousOn g HeegaardFloer.strip) =>
      continuousOn_slice hg t
    have e : EqOn (fun s => dtWithin f (s, t))
        (fun s => (fun x => -(A.toFun t : ℂ) * f (x, t)) s - -Complex.I * dsWithin f (s, t))
        (Icc 0 1) := fun s hs => by
      have := heq (mem_strip (t := t) hs)
      simp only [modeOperator, Pi.zero_apply] at this
      simp only
      linear_combination this
    have e2 : modeCoeff n (fun s => dtWithin f (s, t)) =
        modeCoeff n (fun s => (fun x => -(A.toFun t : ℂ) * f (x, t)) s -
          -Complex.I * dsWithin f (s, t)) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le zero_le_one] at hs
      exact congrArg (fun z : ℂ => (z * conj (stripMode n s)).re) (e hs)
    have e3 : modeCoeff n (fun x => -(A.toFun t : ℂ) * f (x, t)) = -(A.toFun t * coeffAt n f t) := by
      simp only [coeffAt, modeCoeff, neg_mul, Complex.neg_re, mul_assoc, Complex.re_ofReal_mul,
        intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    show modeCoeff n (fun s => dtWithin f (s, t)) = _
    rw [e2, modeCoeff_sub (u := fun x => -(A.toFun t : ℂ) * f (x, t))
        (v := fun x => -Complex.I * dsWithin f (x, t))
        (continuousOn_const.mul (hslice hf.continuousOn))
        (continuousOn_const.mul (hslice hf.dsWithin.continuousOn)) n, e3,
      modeCoeff_ds (hslice hf.continuousOn) (hslice hf.dsWithin.continuousOn)
        (fun s hs => hasDerivWithinAt_across hf.differentiableOn hs t) (hf0 t).1 (hf0 t).2]
    show _ = -((π * n + A.toFun t) * modeCoeff n fun s => f (s, t))
    simp only [coeffAt]
    ring
  have hz : ∀ n, n ≠ 0 → coeffAt n f = 0 := fun n hn =>
    eq_zero_of_modeEquation (A.continuous_shift n) (A.shift_sign hn)
      (by positivity) (hode n) (hbd n)
  refine ⟨coeffAt 0 f, fun t => (hode 0 t).congr_deriv (by simp), ⟨C, hbd 0⟩, ?_⟩
  rintro ⟨s, t⟩ hp
  refine sub_eq_zero.1 (eqOn_zero_of_modeCoeff_eq_zero
    (f := fun x => f (x, t) - ((coeffAt 0 f t : ℝ) : ℂ) * stripMode 0 x)
    ((continuousOn_slice hf.continuousOn t).sub (by fun_prop)) (fun n => ?_) hp.1 |>.trans
      (by simp) |> fun e => by simpa using e)
  rw [modeCoeff_sub (continuousOn_slice hf.continuousOn t) (by fun_prop)]
  have h0 : modeCoeff n (fun x => ((coeffAt 0 f t : ℝ) : ℂ) * stripMode 0 x) =
      coeffAt 0 f t * modeCoeff n (stripMode 0) := by
    simp only [modeCoeff, mul_assoc, Complex.re_ofReal_mul, intervalIntegral.integral_const_mul]
  rw [h0, modeCoeff_stripMode]
  split_ifs with hn
  · subst hn
    simp [coeffAt]
  · simpa [coeffAt] using congrFun (hz n (Ne.symm hn)) t

end Coefficient

end FloerAnalysis.Orientation
