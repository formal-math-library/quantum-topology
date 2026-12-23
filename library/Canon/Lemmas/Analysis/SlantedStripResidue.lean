/-
The residue theorem on a strip in any direction, with poles of any order.
-/
import Canon.Lemmas.Analysis.QuasiPeriodicLineIntegral
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus
import Mathlib.Data.Real.Sign
import Mathlib.MeasureTheory.Group.Integral

/-!
# The residue theorem on slanted strips

A function meromorphic at finitely many interior points of a closed strip, differentiable at its
other points and small at both ends, has as difference of its integrals along the two edges the
sum of its residues: for a horizontal strip, and for the strip swept by the real translates in
`[0, L]` of a line of any direction that is not real.

## Main results

* `Complex.integral_inv_pow_add`: a higher pole has integral `0` on a line.
* `Complex.integral_sub_eq_sum_residues_of_meromorphic`: horizontal strips.
* `Complex.integral_sub_eq_sum_residues_slanted`: slanted strips.
-/

noncomputable section

open Filter Topology Set MeasureTheory TopologicalRecursion

namespace Complex

variable {F : ℂ → ℂ}

/-- A pole of order at least two is integrable on a line avoiding it, with integral `0`. -/
theorem integral_inv_pow_add {w : ℂ} (hw : w.im ≠ 0) (m : ℕ) :
    Integrable (fun x : ℝ => (((x : ℂ) + w) ^ (m + 2))⁻¹) ∧
      ∫ x : ℝ, (((x : ℂ) + w) ^ (m + 2))⁻¹ = 0 := by
  have hne : ∀ x : ℝ, (x : ℂ) + w ≠ 0 := fun x h => hw (by simpa using congrArg Complex.im h)
  have hle : ∀ x : ℝ, |w.im| ≤ ‖(x : ℂ) + w‖ := fun x => by
    simpa using abs_im_le_norm ((x : ℂ) + w)
  have hint : Integrable (fun x : ℝ => (((x : ℂ) + w) ^ (m + 2))⁻¹) := by
    refine ((integrable_and_integral_sq_inv_add hw).1.norm.const_mul (|w.im| ^ m)⁻¹).mono'
      (Continuous.aestronglyMeasurable (Continuous.inv₀ (by fun_prop)
        fun x => pow_ne_zero _ (hne x))) (ae_of_all _ fun x => ?_)
    rw [pow_add, mul_inv, norm_mul, norm_inv, norm_pow]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    gcongr
    exact hle x
  refine ⟨hint, ?_⟩
  have hderiv : ∀ x : ℝ, HasDerivAt
      (fun x : ℝ => -(((m : ℂ) + 1)⁻¹ * (((x : ℂ) + w) ^ (m + 1))⁻¹))
      (((x : ℂ) + w) ^ (m + 2))⁻¹ x := fun x => by
    have h := (((((hasDerivAt_id x).ofReal_comp.add_const w).pow (m + 1)).inv
      (pow_ne_zero _ (hne x))).const_mul (((m : ℂ) + 1)⁻¹)).neg
    simp only [id_eq] at h
    refine (h.congr_of_eventuallyEq (.of_forall fun y => rfl)).congr_deriv ?_
    have h1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have h2 := hne x
    simp only [Pi.pow_apply, Nat.add_sub_cancel, Complex.ofReal_one, mul_one, Nat.cast_add,
      Nat.cast_one]
    field_simp
    ring
  have hlim : ∀ l : Filter ℝ, Tendsto (fun x : ℝ => |x|) l atTop →
      Tendsto (fun x : ℝ => -(((m : ℂ) + 1)⁻¹ * (((x : ℂ) + w) ^ (m + 1))⁻¹)) l (𝓝 0) :=
      fun l hl => by
    have h1 : Tendsto (fun x : ℝ => ‖(x : ℂ) + w‖) l atTop := by
      refine tendsto_atTop_mono (fun x => ?_) (tendsto_atTop_add_const_right l (-|w.re|) hl)
      calc |x| + -|w.re| ≤ |x + w.re| := by
            simpa [sub_eq_add_neg] using abs_sub_abs_le_abs_sub x (-w.re)
        _ ≤ ‖(x : ℂ) + w‖ := by simpa using abs_re_le_norm ((x : ℂ) + w)
    have h2 : Tendsto (fun x : ℝ => (((x : ℂ) + w) ^ (m + 1))⁻¹) l (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact ((tendsto_pow_atTop (Nat.succ_ne_zero m)).comp h1).inv_tendsto_atTop.congr
        fun x => by simp
    simpa using (h2.const_mul ((m : ℂ) + 1)⁻¹).neg
  rw [integral_of_hasDerivAt_of_tendsto hderiv hint (hlim _ tendsto_abs_atBot_atTop)
    (hlim _ tendsto_abs_atTop_atTop), sub_zero]

/-- **The residue theorem on a horizontal strip, poles of any order.** -/
theorem integral_sub_eq_sum_residues_of_meromorphic {a b : ℝ} (hab : a ≤ b) (S : Finset ℂ)
    (hS : ∀ c ∈ S, a < c.im ∧ c.im < b)
    (hd : ∀ z : ℂ, a ≤ z.im → z.im ≤ b → z ∉ S → DifferentiableAt ℂ F z)
    (hm : ∀ c ∈ S, MeromorphicAt F c)
    (hend : ∀ ε > 0, ∃ R, ∀ z : ℂ, a ≤ z.im → z.im ≤ b → R ≤ |z.re| → ‖F z‖ ≤ ε)
    (hint : Integrable fun x : ℝ => F (x + a * I) - F (x + b * I)) :
    ∫ x : ℝ, (F (x + a * I) - F (x + b * I)) = 2 * Real.pi * I * ∑ c ∈ S, residue F c := by
  classical
  choose N coef h hh he using fun c (hc : c ∈ S) => exists_eq_sum_add_analyticAt (hm c hc)
  set P : ℂ → ℂ := fun z => ∑ c ∈ S.attach, ∑ k ∈ Finset.Ico 1 (N c.1 c.2),
    coef c.1 c.2 k * ((z - c.1) ^ (k + 1))⁻¹
  have hPd : ∀ z : ℂ, z ∉ S → DifferentiableAt ℂ P z := fun z hz =>
    DifferentiableAt.fun_sum fun c _ => DifferentiableAt.fun_sum fun k _ =>
      (((differentiableAt_id.sub_const c.1).pow _).inv
        (pow_ne_zero _ (sub_ne_zero.2 fun h : z = c.1 => hz (h ▸ c.2)))).const_mul _
  have hPline : ∀ v : ℝ, (∀ c ∈ S, v ≠ c.im) →
      Integrable (fun x : ℝ => P (x + v * I)) ∧ ∫ x : ℝ, P (x + v * I) = 0 := by
    intro v hv
    have h1 : ∀ c : S, ∀ k ∈ Finset.Ico 1 (N c.1 c.2),
        Integrable (fun x : ℝ => coef c.1 c.2 k * (((x : ℂ) + v * I - c.1) ^ (k + 1))⁻¹) ∧
          ∫ x : ℝ, coef c.1 c.2 k * (((x : ℂ) + v * I - c.1) ^ (k + 1))⁻¹ = 0 := fun c k hk => by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := (Finset.mem_Ico.1 hk).1; omega⟩
      have h := integral_inv_pow_add (w := v * I - c.1)
        (by simpa [sub_ne_zero] using hv c.1 c.2) m
      simp only [add_sub_assoc]
      exact ⟨h.1.const_mul _, by rw [MeasureTheory.integral_const_mul, h.2, mul_zero]⟩
    refine ⟨integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun k hk => (h1 c k hk).1, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun c _ =>
      integrable_finsetSum _ fun k hk => (h1 c k hk).1]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun k hk => (h1 c k hk).1]
    exact Finset.sum_eq_zero fun k hk => (h1 c k hk).2
  obtain ⟨ha1, ha2⟩ := hPline a fun c hc => (hS c hc).1.ne
  obtain ⟨hb1, hb2⟩ := hPline b fun c hc => (hS c hc).2.ne'
  have hres : ∀ c ∈ S,
      Tendsto (fun z => (z - c) * (F z - P z)) (𝓝[≠] c) (𝓝 (residue F c)) := by
    intro c hc
    set Q : ℂ → ℂ := fun z => ∑ e ∈ S.attach.erase ⟨c, hc⟩, ∑ k ∈ Finset.Ico 1 (N e.1 e.2),
      coef e.1 e.2 k * ((z - e.1) ^ (k + 1))⁻¹ with hQ
    have hQc : ContinuousAt Q c := tendsto_finsetSum _ fun e he => tendsto_finsetSum _ fun k _ =>
      continuousAt_const.mul (((continuousAt_id.sub continuousAt_const).pow _).inv₀
        (pow_ne_zero _ (sub_ne_zero.2 fun h : c = e.1 =>
          (Finset.ne_of_mem_erase he) (Subtype.ext h.symm))))
    obtain ⟨v, hv⟩ : ∃ v, v = if 0 < N c hc then coef c hc 0 else 0 := ⟨_, rfl⟩
    have hval : residue F c = v := by
      have hr := residue_mul_pow_of_eq_sum_add (hh c hc) (he c hc) (j := 0)
      simpa [hv] using hr
    have hsub : Tendsto (fun z : ℂ => z - c) (𝓝[≠] c) (𝓝 0) := by
      have h0 : Continuous fun z : ℂ => z - c := by fun_prop
      simpa using (h0.tendsto c).mono_left nhdsWithin_le_nhds
    have hlim := (hsub.mul ((((hh c hc).continuousAt.sub hQc).tendsto).mono_left
      nhdsWithin_le_nhds)).const_add v
    rw [zero_mul, add_zero, ← hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [he c hc, self_mem_nhdsWithin] with z hz (hzc : z ≠ c)
    have hne : z - c ≠ 0 := sub_ne_zero.2 hzc
    have hsplit : ∑ k ∈ Finset.range (N c hc), coef c hc k * ((z - c) ^ (k + 1))⁻¹ =
        v / (z - c) +
          ∑ k ∈ Finset.Ico 1 (N c hc), coef c hc k * ((z - c) ^ (k + 1))⁻¹ := by
      rcases Nat.eq_zero_or_pos (N c hc) with h0 | h0
      · simp [hv, h0]
      · rw [hv, if_pos h0, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot h0]
        simp [div_eq_mul_inv]
    have hP : P z = (∑ k ∈ Finset.Ico 1 (N c hc), coef c hc k * ((z - c) ^ (k + 1))⁻¹) + Q z :=
      (Finset.add_sum_erase S.attach (fun e : S => ∑ k ∈ Finset.Ico 1 (N e.1 e.2),
        coef e.1 e.2 k * ((z - e.1) ^ (k + 1))⁻¹) (Finset.mem_attach _ ⟨c, hc⟩)).symm
    simp only [Pi.sub_apply]
    rw [hz, hsplit, hP, hval]
    field_simp
    ring
  have hend' : ∀ ε > 0, ∃ R, ∀ z : ℂ, a ≤ z.im → z.im ≤ b → R ≤ |z.re| →
      ‖F z - P z‖ ≤ ε := by
    intro ε hε
    obtain ⟨R, hR⟩ := hend (ε / 2) (half_pos hε)
    set C : ℝ := ∑ c ∈ S.attach, ∑ k ∈ Finset.Ico 1 (N c.1 c.2), ‖coef c.1 c.2 k‖
    refine ⟨max R ((∑ c ∈ S, |c.re|) + 1 + 2 * C / ε), fun z h1 h2 h3 => ?_⟩
    have hC : 0 ≤ C := Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun k _ => norm_nonneg _
    have hbig : ∀ c ∈ S, 1 + 2 * C / ε ≤ ‖z - c‖ := by
      intro c hc
      have h4 := Finset.single_le_sum (f := fun e : ℂ => |e.re|) (fun e _ => abs_nonneg _) hc
      calc 1 + 2 * C / ε ≤ |z.re| - |c.re| := by
            have := (le_max_right _ _).trans h3
            linarith
        _ ≤ |z.re - c.re| := abs_sub_abs_le_abs_sub _ _
        _ ≤ ‖z - c‖ := by simpa using abs_re_le_norm (z - c)
    have hP : ‖P z‖ ≤ ε / 2 := by
      have h0 : 0 < 1 + 2 * C / ε := by positivity
      calc ‖P z‖ ≤ ∑ c ∈ S.attach, ∑ k ∈ Finset.Ico 1 (N c.1 c.2),
            ‖coef c.1 c.2 k‖ / (1 + 2 * C / ε) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun k _ => by
                rw [norm_mul, norm_inv, norm_pow, ← div_eq_mul_inv]
                refine div_le_div_of_nonneg_left (norm_nonneg _) h0 ((hbig c.1 c.2).trans ?_)
                refine le_self_pow₀ ?_ (Nat.succ_ne_zero k)
                have : 0 ≤ 2 * C / ε := by positivity
                linarith [hbig c.1 c.2]))
        _ = C / (1 + 2 * C / ε) := by simp only [← Finset.sum_div]; rfl
        _ ≤ ε / 2 := by
            rw [div_le_iff₀ h0]
            have : ε / 2 * (2 * C / ε) = C := by field_simp
            nlinarith
    linarith [norm_sub_le (F z) (P z), hR z h1 h2 ((le_max_left _ _).trans h3)]
  have hF := integral_sub_eq_sum_residues (F := fun z => F z - P z) hab S (residue F) hS
    (fun z h1 h2 h3 => (hd z h1 h2 h3).sub (hPd z h3)) hres hend'
    ((hint.sub (ha1.sub hb1)).congr (ae_of_all _ fun x => by simp only [Pi.sub_apply]; ring))
  rw [← hF]
  have e : ∀ x : ℝ, F (x + a * I) - P (x + a * I) - (F (x + b * I) - P (x + b * I)) =
      F (x + a * I) - F (x + b * I) - (P (x + a * I) - P (x + b * I)) := fun x => by ring
  simp only [e]
  rw [integral_sub hint (ha1.sub' hb1), integral_sub ha1 hb1, ha2, hb2, sub_zero, sub_zero]

/-- **The residue theorem on a slanted strip.** On the strip of the points `a + t + ω v`,
`0 ≤ t ≤ L`, the difference of the integrals along the edges `t = 0` and `t = L`, in the direction
`ω`, is `-sign (im ω) 2πi` times the sum of the residues. -/
theorem integral_sub_eq_sum_residues_slanted {a ω : ℂ} (hω : ω.im ≠ 0) {L : ℝ} (hL : 0 < L)
    (S : Finset ℂ) (hS : ∀ c ∈ S, ∃ t v : ℝ, 0 < t ∧ t < L ∧ c = a + t + ω * v)
    (hd : ∀ t ∈ Icc 0 L, ∀ v : ℝ, a + t + ω * v ∉ S → DifferentiableAt ℂ F (a + t + ω * v))
    (hm : ∀ c ∈ S, MeromorphicAt F c)
    (hend : ∀ ε > 0, ∃ R, ∀ t ∈ Icc 0 L, ∀ v : ℝ, R ≤ |v| → ‖F (a + t + ω * v)‖ ≤ ε)
    (h0 : Integrable fun u : ℝ => F (a + ω * u))
    (hL' : Integrable fun u : ℝ => F (a + L + ω * u)) :
    ω * ((∫ u : ℝ, F (a + ω * u)) - ∫ u : ℝ, F (a + L + ω * u)) =
      -(Real.sign ω.im : ℂ) * (2 * Real.pi * I * ∑ c ∈ S, residue F c) := by
  classical
  have hω0 : ω ≠ 0 := fun h => hω (by simp [h])
  set G : ℂ → ℂ := fun ζ => F (a + ω * ζ)
  set ξ : ℂ := (L : ℂ) / ω with hξ
  have hξi : ξ.im = -(L * ω.im) / normSq ω := by simp [hξ, div_im, neg_div]
  have hξ0 : ξ.im ≠ 0 := by
    rw [hξi]
    exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero hL.ne' hω)) (normSq_pos.2 hω0).ne'
  have hωξ : ω * ξ = L := mul_div_cancel₀ _ hω0
  -- the coordinates `(t, v)` of the horizontal strip's point `ζ`
  set vOf : ℂ → ℝ := fun ζ => ζ.re - ζ.im / ξ.im * ξ.re
  set tOf : ℂ → ℝ := fun ζ => ζ.im / ξ.im * L
  have hpt : ∀ ζ : ℂ, a + ω * ζ = a + (tOf ζ : ℂ) + ω * (vOf ζ : ℂ) := fun ζ => by
    have h : ζ = ((vOf ζ : ℝ) : ℂ) + ((ζ.im / ξ.im : ℝ) : ℂ) * ξ := by
      apply Complex.ext <;> simp [vOf, div_mul_cancel₀ _ hξ0]
    conv_lhs => rw [h]
    rw [mul_add, mul_left_comm, hωξ]
    simp only [tOf]
    push_cast
    ring
  have himξ : ∀ t v : ℝ, (((v : ℂ) + (t : ℂ) / ω)).im = t / L * ξ.im := fun t v => by
    rw [hξi]
    simp [div_im]
    field_simp
  set S' : Finset ℂ := S.image fun c => (c - a) / ω
  have hback : ∀ c : ℂ, a + ω * ((c - a) / ω) = c := fun c => by
    rw [mul_div_cancel₀ _ hω0]; ring
  have hmemS' : ∀ ζ, a + ω * ζ ∈ S → ζ ∈ S' := fun ζ h =>
    Finset.mem_image.2 ⟨_, h, by field_simp; ring⟩
  have hres : ∀ c ∈ S, residue G ((c - a) / ω) = residue F c / ω := fun c hc => by
    have h := residue_comp_mul_deriv (f := F) (ψ := fun ζ => a + ω * ζ) (b := (c - a) / ω)
      (by fun_prop) (hback c) (by simpa using hω0) (hm c hc)
    have hG : MeromorphicAt G ((c - a) / ω) :=
      MeromorphicAt.comp_analyticAt (f := F) (g := fun ζ => a + ω * ζ)
        (by rw [hback c]; exact hm c hc) (by fun_prop)
    have h' : residue (fun ζ => G ζ * ω) ((c - a) / ω) = residue F c := by simpa using h
    rw [residue_mul_const hG] at h'
    exact eq_div_of_mul_eq hω0 h'
  have hsum : ω * ∑ ζ ∈ S', residue G ζ = ∑ c ∈ S, residue F c := by
    rw [Finset.sum_image fun x _ y _ h => by simpa [hω0] using h,
      Finset.sum_congr rfl hres, ← Finset.sum_div, mul_div_cancel₀ _ hω0]
  have hmem : ∀ lo hi : ℝ, (∀ y, lo ≤ y → y ≤ hi → y / ξ.im ∈ Icc (0 : ℝ) 1) →
      ∀ ζ : ℂ, lo ≤ ζ.im → ζ.im ≤ hi → tOf ζ ∈ Icc 0 L := fun lo hi h ζ h1 h2 => by
    obtain ⟨h3, h4⟩ := h _ h1 h2
    exact ⟨mul_nonneg h3 hL.le, mul_le_of_le_one_left hL.le h4⟩
  have hmain : ∀ lo hi : ℝ, lo ≤ hi → (∀ y, lo ≤ y → y ≤ hi → y / ξ.im ∈ Icc (0 : ℝ) 1) →
      (∀ r : ℝ, 0 < r → r < 1 → lo < r * ξ.im ∧ r * ξ.im < hi) →
      Integrable (fun x : ℝ => G (x + lo * I) - G (x + hi * I)) →
      ∫ x : ℝ, (G (x + lo * I) - G (x + hi * I)) =
        2 * Real.pi * I * ∑ ζ ∈ S', residue G ζ := by
    intro lo hi hle hfrac hopen hint
    refine integral_sub_eq_sum_residues_of_meromorphic hle S' ?_ ?_ ?_ ?_ hint
    · intro ζ hζ
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hζ
      obtain ⟨t, v, ht0, htL, rfl⟩ := hS c hc
      rw [show (a + t + ω * v - a) / ω = (v : ℂ) + (t : ℂ) / ω by field_simp; ring, himξ]
      exact hopen _ (div_pos ht0 hL) ((div_lt_one hL).2 htL)
    · intro ζ h1 h2 h3
      have hn : a + (tOf ζ : ℂ) + ω * (vOf ζ : ℂ) ∉ S := fun h => h3 (hmemS' ζ (hpt ζ ▸ h))
      have h4 := hd _ (hmem lo hi hfrac ζ h1 h2) _ hn
      rw [← hpt] at h4
      exact h4.comp ζ (by fun_prop)
    · intro ζ hζ
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hζ
      exact MeromorphicAt.comp_analyticAt (f := F) (g := fun ζ => a + ω * ζ)
        (by rw [hback c]; exact hm c hc) (by fun_prop)
    · intro ε hε
      obtain ⟨R, hR⟩ := hend ε hε
      refine ⟨R + |ξ.re|, fun ζ h1 h2 h3 => ?_⟩
      simp only [G, hpt ζ]
      refine hR _ (hmem lo hi hfrac ζ h1 h2) _ ?_
      obtain ⟨h4, h5⟩ := hfrac _ h1 h2
      have : |ζ.im / ξ.im * ξ.re| ≤ |ξ.re| := by
        rw [abs_mul, abs_of_nonneg h4]
        exact mul_le_of_le_one_left (abs_nonneg _) h5
      calc R ≤ |ζ.re| - |ζ.im / ξ.im * ξ.re| := by linarith
        _ ≤ |vOf ζ| := abs_sub_abs_le_abs_sub _ _
  have hG0 : (fun x : ℝ => G (x + (0 : ℝ) * I)) = fun x : ℝ => F (a + ω * x) := by
    simp [G]
  have hG1 : (fun x : ℝ => G (x + ξ.im * I)) =
      fun x : ℝ => F (a + L + ω * ((x - ξ.re : ℝ) : ℂ)) := by
    funext x
    simp only [G]
    congr 1
    conv_rhs => rw [← hωξ]
    push_cast
    linear_combination ω * re_add_im ξ
  have hi0 : Integrable fun x : ℝ => G (x + (0 : ℝ) * I) := hG0 ▸ h0
  have hi1 : Integrable fun x : ℝ => G (x + ξ.im * I) := hG1 ▸ hL'.comp_sub_right ξ.re
  have e1 : ∫ x : ℝ, G (x + ξ.im * I) = ∫ u : ℝ, F (a + L + ω * u) := by
    rw [hG1]
    exact integral_sub_right_eq_self (fun u : ℝ => F (a + L + ω * u)) ξ.re
  have e0 : ∫ x : ℝ, G (x + (0 : ℝ) * I) = ∫ u : ℝ, F (a + ω * u) := by rw [hG0]
  rcases lt_or_gt_of_ne hω with hneg | hpos
  · have hξp : 0 < ξ.im := by
      rw [hξi]; exact div_pos (neg_pos.2 (mul_neg_of_pos_of_neg hL hneg)) (normSq_pos.2 hω0)
    have h := hmain 0 ξ.im hξp.le
      (fun y h1 h2 => ⟨div_nonneg h1 hξp.le, (div_le_one hξp).2 h2⟩)
      (fun r h1 h2 => ⟨mul_pos h1 hξp, mul_lt_of_lt_one_left hξp h2⟩) (hi0.sub hi1)
    rw [integral_sub hi0 hi1, e0, e1] at h
    rw [Real.sign_of_neg hneg, h, ← hsum]
    push_cast
    ring
  · have hξn : ξ.im < 0 := by
      rw [hξi]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hL hpos)) (normSq_pos.2 hω0)
    have h := hmain ξ.im 0 hξn.le
      (fun y h1 h2 => ⟨div_nonneg_of_nonpos h2 hξn.le, (div_le_one_of_neg hξn).2 h1⟩)
      (fun r h1 h2 => ⟨by nlinarith, mul_neg_of_pos_of_neg h1 hξn⟩) (hi1.sub hi0)
    rw [integral_sub hi1 hi0, e0, e1] at h
    rw [Real.sign_of_pos hpos, ← hsum]
    push_cast
    linear_combination (-ω) * h

end Complex

end
