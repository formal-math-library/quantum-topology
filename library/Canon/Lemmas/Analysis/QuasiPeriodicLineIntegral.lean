/-
Line integrals of quasi-periodic functions as finite sums of residues.
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The residue theorem on horizontal strips

For a function on a horizontal strip with finitely many simple poles, the difference of the
integrals along the two edges is `2πi` times the sum of the residues, as soon as the function
decays at both ends of the strip.

## Main results

* `Complex.stripBoundaryIntegral_eq_sum_residues`: the residue theorem on a rectangle.
* `Complex.integral_sub_eq_sum_residues`: the residue theorem on a strip.
* `Complex.integral_sub_eq_sum_residues_of_double`: the same with poles of order two allowed.
* `Complex.tendsto_sub_mul_div_of_simple_zero`: the residue at a simple zero of a denominator.
-/

noncomputable section

open Filter Topology Set MeasureTheory intervalIntegral

namespace Complex

variable {F : ℂ → ℂ} {a b T : ℝ}

/-- The closed rectangle `[-T, T] × [a, b]`. -/
def centredRect (a b T : ℝ) : Set ℂ := Icc (-T) T ×ℂ Icc a b

/-- The counterclockwise integral over the boundary of the rectangle `[-T, T] × [a, b]`. -/
def stripBoundaryIntegral (F : ℂ → ℂ) (a b T : ℝ) : ℂ :=
  (∫ x in (-T)..T, F (x + a * I)) - (∫ x in (-T)..T, F (x + b * I)) +
    I * (∫ y in a..b, F (T + y * I)) - I * ∫ y in a..b, F (-T + y * I)

/-- Membership in the closed rectangle, by the two coordinates. -/
theorem mem_centredRect {z : ℂ} :
    z ∈ centredRect a b T ↔ (-T ≤ z.re ∧ z.re ≤ T) ∧ a ≤ z.im ∧ z.im ≤ b :=
  Iff.rfl

/-- A point of a horizontal edge of the rectangle. -/
theorem horizontal_mem_centredRect {x c : ℝ} (hT : 0 ≤ T) (hx : x ∈ uIcc (-T) T)
    (hc : c ∈ Icc a b) : (x : ℂ) + c * I ∈ centredRect a b T := by
  rw [uIcc_of_le (by linarith)] at hx
  simp [mem_centredRect, hx.1, hx.2, hc.1, hc.2]

/-- A point of a vertical edge of the rectangle. -/
theorem vertical_mem_centredRect {x y : ℝ} (hab : a ≤ b) (hy : y ∈ uIcc a b)
    (hx : x ∈ Icc (-T) T) : (x : ℂ) + y * I ∈ centredRect a b T := by
  rw [uIcc_of_le hab] at hy
  simp [mem_centredRect, hx.1, hx.2, hy.1, hy.2]

/-- The integral of the reciprocal along a segment on which a branch of the logarithm lives. -/
theorem integral_inv_of_log {γ : ℝ → ℂ} {u : ℂ} {p q : ℝ}
    (hγ : ∀ t, HasDerivAt γ u t) (h : ∀ t ∈ uIcc p q, γ t ∈ slitPlane) :
    ∫ t in p..q, u / γ t = log (γ q) - log (γ p) := by
  refine integral_eq_sub_of_hasDerivAt (f := fun t => log (γ t)) (fun t ht => ?_) ?_
  · exact (hγ t).clog_real (h t ht)
  · refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.div (fun t ht => (hγ t).continuousAt.continuousWithinAt)
      fun t ht => slitPlane_ne_zero (h t ht)

/-- The boundary integral of `1 / (z - c)` around an interior point `c` is `2πi`. -/
theorem stripBoundaryIntegral_inv_sub {c : ℂ} (ha : a < c.im) (hb : c.im < b)
    (hl : -T < c.re) (hr : c.re < T) :
    stripBoundaryIntegral (fun z => (z - c)⁻¹) a b T = 2 * Real.pi * I := by
  have hab : a ≤ b := by linarith
  have hd : ∀ v : ℝ, ∀ t : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ) + v * I - c) 1 t := fun v t => by
    simpa using ((hasDerivAt_id t).ofReal_comp.add_const (v * I)).sub_const c
  have hv : ∀ v : ℝ, ∀ t : ℝ, HasDerivAt (fun y : ℝ => (v : ℂ) + y * I - c) I t := fun v t => by
    simpa using (((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (v : ℂ)).sub_const c
  have hw : ∀ v : ℝ, ∀ t : ℝ,
      HasDerivAt (fun y : ℝ => c - ((v : ℂ) + y * I)) (-I) t := fun v t => by
    simpa using (((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (v : ℂ)).const_sub c
  have e1 := integral_inv_of_log (p := -T) (q := T) (hd a) fun t _ =>
    Or.inr (by simp [sub_ne_zero, ha.ne])
  have e2 := integral_inv_of_log (p := -T) (q := T) (hd b) fun t _ =>
    Or.inr (by simp [sub_ne_zero, hb.ne'])
  have e3 := integral_inv_of_log (p := a) (q := b) (hv T) fun t _ =>
    Or.inl (by simp [hr])
  have e4 := integral_inv_of_log (p := a) (q := b) (hw (-T)) fun t _ =>
    Or.inl (by simp; linarith)
  have hI : ∀ w : ℂ, I * w⁻¹ = I / w := fun w => (div_eq_mul_inv I w).symm
  have hneg : ∀ y : ℝ, I * ((-T : ℂ) + y * I - c)⁻¹ =
      (-I) / (c - (((-T : ℝ) : ℂ) + y * I)) := fun y => by
    rw [hI, neg_div, ← div_neg, neg_sub, ofReal_neg]
  simp only [stripBoundaryIntegral, ← intervalIntegral.integral_const_mul, hI]
  simp only [← hI, hneg]
  simp only [one_div] at e1 e2
  rw [e1, e2, show (∫ y in a..b, I * ((T : ℂ) + y * I - c)⁻¹) = _ by
    simpa only [hI] using e3, e4]
  have hpos : ∀ w : ℂ, 0 < w.im → log w - log (-w) = Real.pi * I := fun w hw => by
    simp only [log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hw]; push_cast; ring
  have hnegim : ∀ w : ℂ, w.im < 0 → log (-w) - log w = Real.pi * I := fun w hw => by
    simp only [log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hw]; push_cast; ring
  have hA := hnegim (((-T : ℝ) : ℂ) + a * I - c) (by simp; linarith)
  have hB := hpos (((-T : ℝ) : ℂ) + b * I - c) (by simp; linarith)
  rw [neg_sub] at hA hB
  linear_combination hA + hB

/-- Functions that agree on the boundary have one boundary integral. -/
theorem stripBoundaryIntegral_congr {G : ℂ → ℂ} (hab : a ≤ b) (hT : 0 ≤ T)
    (h : ∀ z ∈ centredRect a b T, z.re = T ∨ z.re = -T ∨ z.im = a ∨ z.im = b → F z = G z) :
    stripBoundaryIntegral F a b T = stripBoundaryIntegral G a b T := by
  simp only [stripBoundaryIntegral]
  congr 1
  · congr 1
    · congr 1
      · exact integral_congr fun x hx => h _
          (horizontal_mem_centredRect hT hx ⟨le_rfl, hab⟩) (by simp)
      · exact integral_congr fun x hx => h _
          (horizontal_mem_centredRect hT hx ⟨hab, le_rfl⟩) (by simp)
    · congr 1
      exact integral_congr fun y hy => h _
        (vertical_mem_centredRect hab hy ⟨by linarith, le_rfl⟩) (by simp)
  · congr 1
    exact integral_congr fun y hy => h _
      (by simpa using vertical_mem_centredRect hab hy ⟨le_refl (-T), by linarith⟩) (by simp)

/-- Subtracting a multiple of `1 / (z - c)` lowers the boundary integral by that multiple of
`2πi`. -/
theorem stripBoundaryIntegral_sub_pole {c r : ℂ} (ha : a < c.im) (hb : c.im < b)
    (hl : -T < c.re) (hr : c.re < T)
    (hF : ∀ z ∈ centredRect a b T,
      z.re = T ∨ z.re = -T ∨ z.im = a ∨ z.im = b → ContinuousAt F z) :
    stripBoundaryIntegral (fun z => F z - r * (z - c)⁻¹) a b T =
      stripBoundaryIntegral F a b T - r * (2 * Real.pi * I) := by
  have hab : a ≤ b := by linarith
  have hT : 0 ≤ T := by linarith
  have hne : ∀ z : ℂ, z.re = T ∨ z.re = -T ∨ z.im = a ∨ z.im = b → z - c ≠ 0 := by
    intro z hz h
    rw [sub_eq_zero] at h
    subst h
    rcases hz with h | h | h | h <;> linarith
  have key : ∀ (p q : ℝ) (γ : ℝ → ℂ), Continuous γ →
      (∀ t ∈ uIcc p q, γ t ∈ centredRect a b T ∧
        ((γ t).re = T ∨ (γ t).re = -T ∨ (γ t).im = a ∨ (γ t).im = b)) →
      ∫ t in p..q, (F (γ t) - r * (γ t - c)⁻¹) =
        (∫ t in p..q, F (γ t)) - r * ∫ t in p..q, (γ t - c)⁻¹ := by
    intro p q γ hγ hm
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · exact ContinuousOn.intervalIntegrable fun t ht =>
        ((hF _ (hm t ht).1 (hm t ht).2).comp hγ.continuousAt).continuousWithinAt
    · exact ContinuousOn.intervalIntegrable fun t ht => (continuousWithinAt_const.mul
        (((hγ.sub continuous_const).continuousAt.inv₀
          (hne _ (hm t ht).2)).continuousWithinAt))
  rw [← stripBoundaryIntegral_inv_sub ha hb hl hr]
  simp only [stripBoundaryIntegral]
  rw [key (-T) T (fun x => (x : ℂ) + a * I) (by fun_prop)
      fun x hx => ⟨horizontal_mem_centredRect hT hx ⟨le_rfl, hab⟩, by simp⟩,
    key (-T) T (fun x => (x : ℂ) + b * I) (by fun_prop)
      fun x hx => ⟨horizontal_mem_centredRect hT hx ⟨hab, le_rfl⟩, by simp⟩,
    key a b (fun y => (T : ℂ) + y * I) (by fun_prop)
      fun y hy => ⟨vertical_mem_centredRect hab hy ⟨by linarith, le_rfl⟩, by simp⟩,
    key a b (fun y => (-T : ℂ) + y * I) (by fun_prop)
      fun y hy => ⟨by simpa using vertical_mem_centredRect hab hy ⟨le_refl (-T), by linarith⟩,
        by simp⟩]
  ring

/-- The residue theorem on a rectangle: if `F` is holomorphic on the rectangle outside a finite
set `S` of interior points and `(z - c) * F z` tends to `r c` at each `c` in `S`, its boundary
integral is `2πi ∑ r c`. -/
theorem stripBoundaryIntegral_eq_sum_residues (hab : a ≤ b) (hT : 0 ≤ T) (S : Finset ℂ)
    (r : ℂ → ℂ) (hS : ∀ c ∈ S, a < c.im ∧ c.im < b ∧ -T < c.re ∧ c.re < T)
    (hd : ∀ z ∈ centredRect a b T, z ∉ S → DifferentiableAt ℂ F z)
    (hr : ∀ c ∈ S, Tendsto (fun z => (z - c) * F z) (𝓝[≠] c) (𝓝 (r c))) :
    stripBoundaryIntegral F a b T = 2 * Real.pi * I * ∑ c ∈ S, r c := by
  classical
  induction S using Finset.induction generalizing F with
  | empty =>
    have e : uIcc ((-T : ℂ) + a * I).re ((T : ℂ) + b * I).re ×ℂ
        uIcc ((-T : ℂ) + a * I).im ((T : ℂ) + b * I).im = centredRect a b T := by
      simp [centredRect, uIcc_of_le hab, uIcc_of_le (neg_le_self hT)]
    have h0 := integral_boundary_rect_eq_zero_of_differentiableOn F ((-T : ℂ) + a * I)
      ((T : ℂ) + b * I)
      (by rw [e]; exact fun z hz => (hd z hz (Finset.notMem_empty z)).differentiableWithinAt)
    simpa [stripBoundaryIntegral] using h0
  | insert c S hc ih =>
    obtain ⟨ha, hb, hl, hrr⟩ := hS c (Finset.mem_insert_self c S)
    have hS' : ∀ e ∈ S, a < e.im ∧ e.im < b ∧ -T < e.re ∧ e.re < T :=
      fun e he => hS e (Finset.mem_insert_of_mem he)
    set H : ℂ → ℂ := fun z => F z - r c * (z - c)⁻¹
    set K : ℂ → ℂ := Function.update H c (limUnder (𝓝[≠] c) H)
    have hHd : ∀ z ∈ centredRect a b T, z ≠ c → z ∉ S → DifferentiableAt ℂ H z :=
      fun z hz hzc hzS => (hd z hz (by simp [hzc, hzS])).sub
        (((differentiableAt_id.sub_const c).inv (sub_ne_zero.2 hzc)).const_mul _)
    have hKH : ∀ z, z ≠ c → K =ᶠ[𝓝 z] H := fun z hz => by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact Function.update_of_ne hw _ _
    have hKc : DifferentiableAt ℂ K c := by
      set U : Set ℂ := (Ioo (-T) T ×ℂ Ioo a b) ∩ ((S : Set ℂ))ᶜ
      have hU : U ∈ 𝓝 c := inter_mem
        ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds ⟨⟨hl, hrr⟩, ha, hb⟩)
        (S.finite_toSet.isClosed.isOpen_compl.mem_nhds hc)
      refine (Complex.differentiableOn_update_limUnder_of_isLittleO hU ?_ ?_).differentiableAt hU
      · intro z hz
        refine (hHd z ⟨Ioo_subset_Icc_self hz.1.1.1, Ioo_subset_Icc_self hz.1.1.2⟩
          (by simpa using hz.2) hz.1.2).differentiableWithinAt
      · refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 ?_
        · filter_upwards [self_mem_nhdsWithin] with z hz h
          exact absurd (inv_eq_zero.1 h) (sub_ne_zero.2 hz)
        · have hsub : Tendsto (fun z : ℂ => z - c) (𝓝[≠] c) (𝓝 0) := by
            have h0 : Continuous fun z : ℂ => z - c := by fun_prop
            simpa using (h0.tendsto c).mono_left nhdsWithin_le_nhds
          have h1 := ((hr c (Finset.mem_insert_self c S)).sub_const (r c)).sub
            (hsub.mul_const (H c))
          rw [sub_self, zero_mul, sub_zero] at h1
          refine h1.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hz
          have hzc : z - c ≠ 0 := sub_ne_zero.2 hz
          simp only [H]
          field_simp
    have hKd : ∀ z ∈ centredRect a b T, z ∉ S → DifferentiableAt ℂ K z := fun z hz hzS => by
      rcases eq_or_ne z c with rfl | hzc
      · exact hKc
      · exact (hHd z hz hzc hzS).congr_of_eventuallyEq (hKH z hzc)
    have hKr : ∀ e ∈ S, Tendsto (fun z => (z - e) * K z) (𝓝[≠] e) (𝓝 (r e)) := by
      intro e he
      have hec : e ≠ c := fun h => hc (h ▸ he)
      have hz : Tendsto (fun z : ℂ => (z - e) * (r c * (z - c)⁻¹)) (𝓝[≠] e) (𝓝 0) := by
        have : ContinuousAt (fun z : ℂ => (z - e) * (r c * (z - c)⁻¹)) e :=
          (continuousAt_id.sub continuousAt_const).mul (continuousAt_const.mul
            ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.2 hec)))
        simpa using this.tendsto.mono_left nhdsWithin_le_nhds
      have h1 := (hr e (Finset.mem_insert_of_mem he)).sub hz
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [(hKH e hec).filter_mono nhdsWithin_le_nhds] with z hz
      rw [hz]; simp only [H]; ring
    have hedge : ∀ z ∈ centredRect a b T,
        z.re = T ∨ z.re = -T ∨ z.im = a ∨ z.im = b → z ∉ insert c S := by
      intro z _ hz h
      obtain ⟨h1, h2, h3, h4⟩ := hS z h
      rcases hz with h | h | h | h <;> linarith
    have e1 : stripBoundaryIntegral K a b T = stripBoundaryIntegral H a b T :=
      stripBoundaryIntegral_congr hab hT fun z hz hzb => Function.update_of_ne
        (fun h : z = c => hedge z hz hzb (h ▸ Finset.mem_insert_self c S)) _ _
    have e2 : stripBoundaryIntegral H a b T = stripBoundaryIntegral F a b T -
        r c * (2 * Real.pi * I) :=
      stripBoundaryIntegral_sub_pole ha hb hl hrr
        fun z hz hzb => (hd z hz (hedge z hz hzb)).continuousAt
    rw [Finset.sum_insert hc]
    linear_combination ih hS' hKd hKr - e1 - e2

/-- The residue theorem on a strip: for a function holomorphic on the closed strip outside
finitely many interior points and small at both ends, the integral of the difference of its values
on the lower and the upper edge is `2πi` times the sum of the residues. -/
theorem integral_sub_eq_sum_residues (hab : a ≤ b) (S : Finset ℂ) (r : ℂ → ℂ)
    (hS : ∀ c ∈ S, a < c.im ∧ c.im < b)
    (hd : ∀ z : ℂ, a ≤ z.im → z.im ≤ b → z ∉ S → DifferentiableAt ℂ F z)
    (hr : ∀ c ∈ S, Tendsto (fun z => (z - c) * F z) (𝓝[≠] c) (𝓝 (r c)))
    (hend : ∀ ε > 0, ∃ R, ∀ z : ℂ, a ≤ z.im → z.im ≤ b → R ≤ |z.re| → ‖F z‖ ≤ ε)
    (hint : Integrable fun x : ℝ => F (x + a * I) - F (x + b * I)) :
    ∫ x : ℝ, (F (x + a * I) - F (x + b * I)) = 2 * Real.pi * I * ∑ c ∈ S, r c := by
  have hvert : ∀ s : ℝ, |s| = 1 →
      Tendsto (fun T : ℝ => ∫ y in a..b, F (((s * T : ℝ) : ℂ) + y * I)) atTop (𝓝 0) := by
    intro s hs
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR⟩ := hend (ε / (b - a + 1)) (div_pos hε (by linarith))
    refine ⟨max R 0, fun T hT => ?_⟩
    rw [dist_zero_right]
    refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
      fun y hy => hR _ ?_ ?_ ?_) ?_
    · rw [uIoc_of_le hab] at hy; simp [hy.1.le]
    · rw [uIoc_of_le hab] at hy; simp [hy.2]
    · rw [show ((((s * T : ℝ) : ℂ) + y * I)).re = s * T by simp, abs_mul, hs, one_mul]
      exact (le_trans (le_max_left R 0) hT).trans (le_abs_self T)
    · rw [abs_of_nonneg (by linarith : 0 ≤ b - a), div_mul_eq_mul_div,
        div_lt_iff₀ (by linarith)]
      nlinarith
  have hlim : Tendsto (fun T : ℝ => ∫ x in (-T)..T, (F (x + a * I) - F (x + b * I))) atTop
      (𝓝 (∫ x : ℝ, (F (x + a * I) - F (x + b * I)))) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hlim2 : Tendsto (fun T : ℝ => ∫ x in (-T)..T, (F (x + a * I) - F (x + b * I))) atTop
      (𝓝 (2 * Real.pi * I * ∑ c ∈ S, r c)) := by
    have hv1 := (hvert 1 (by simp)).const_mul I
    have hv2 := (hvert (-1) (by simp)).const_mul I
    have h := (tendsto_const_nhds (x := 2 * Real.pi * I * ∑ c ∈ S, r c)).sub (hv1.sub hv2)
    rw [mul_zero, sub_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (∑ c ∈ S, |c.re|), eventually_ge_atTop (0 : ℝ)]
      with T hT hT0
    have hin : ∀ c ∈ S, a < c.im ∧ c.im < b ∧ -T < c.re ∧ c.re < T := fun c hc => by
      have h1 : |c.re| < T :=
        lt_of_le_of_lt (Finset.single_le_sum (f := fun e : ℂ => |e.re|) (fun e _ => abs_nonneg _) hc) hT
      exact ⟨(hS c hc).1, (hS c hc).2, (abs_lt.1 h1).1, (abs_lt.1 h1).2⟩
    have hc : ∀ v ∈ ({a, b} : Set ℝ), IntervalIntegrable (fun x : ℝ => F (x + v * I))
        volume (-T) T := by
      intro v hv
      refine ContinuousOn.intervalIntegrable fun x _ => ?_
      refine ((hd _ ?_ ?_ ?_).continuousAt.comp
        (by fun_prop : ContinuousAt (fun x : ℝ => (x : ℂ) + v * I) x)).continuousWithinAt
      · rcases hv with rfl | rfl <;> simp [hab]
      · rcases hv with rfl | rfl <;> simp [hab]
      · intro hm
        have := hS _ hm
        rcases hv with rfl | rfl <;> simp at this
    rw [intervalIntegral.integral_sub (hc a (Or.inl rfl)) (hc b (Or.inr rfl)),
      ← stripBoundaryIntegral_eq_sum_residues hab hT0 S r hin
        (fun z hz => hd z hz.2.1 hz.2.2) hr]
    simp [stripBoundaryIntegral]
  exact tendsto_nhds_unique hlim hlim2

/-- The integral of `1 / (x + w) ^ 2` over the real line vanishes for `w` off the real line. -/
theorem integrable_and_integral_sq_inv_add {w : ℂ} (hw : w.im ≠ 0) :
    Integrable (fun x : ℝ => (((x : ℂ) + w) ^ 2)⁻¹) ∧
      ∫ x : ℝ, (((x : ℂ) + w) ^ 2)⁻¹ = 0 := by
  have hne : ∀ x : ℝ, (x : ℂ) + w ≠ 0 := fun x h => hw (by simpa using congrArg Complex.im h)
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun x : ℝ => -((x : ℂ) + w)⁻¹) (((x : ℂ) + w) ^ 2)⁻¹ x := fun x => by
    have h := (((hasDerivAt_id x).ofReal_comp.add_const w).inv (hne x)).neg
    simp only [id_eq] at h
    convert h using 1
    all_goals first | rfl | simp [neg_div]
  have hint : Integrable (fun x : ℝ => (((x : ℂ) + w) ^ 2)⁻¹) := by
    refine Integrable.mono'
      ((((integrable_inv_one_add_sq).comp_div (abs_ne_zero.2 hw)).comp_add_right w.re).div_const
        (w.im ^ 2))
      (Continuous.aestronglyMeasurable (Continuous.inv₀ (by fun_prop)
        fun x => pow_ne_zero 2 (hne x))) (ae_of_all _ fun x => le_of_eq ?_)
    rw [norm_inv, norm_pow, Complex.sq_norm, normSq_apply]
    simp only [add_re, ofReal_re, add_im, ofReal_im, zero_add, div_pow, sq_abs]
    field_simp
    ring
  refine ⟨hint, ?_⟩
  have hlim : ∀ l : Filter ℝ, Tendsto (fun x : ℝ => |x|) l atTop →
      Tendsto (fun x : ℝ => -((x : ℂ) + w)⁻¹) l (𝓝 0) := fun l hl => by
    have h1 : Tendsto (fun x : ℝ => ‖(x : ℂ) + w‖) l atTop := by
      refine tendsto_atTop_mono (fun x => ?_) (tendsto_atTop_add_const_right l (-|w.re|) hl)
      calc |x| + -|w.re| ≤ |x + w.re| := by
            simpa [sub_eq_add_neg] using abs_sub_abs_le_abs_sub x (-w.re)
        _ ≤ ‖(x : ℂ) + w‖ := by simpa using abs_re_le_norm ((x : ℂ) + w)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact h1.inv_tendsto_atTop.congr fun x => by simp
  rw [integral_of_hasDerivAt_of_tendsto hderiv hint (hlim _ tendsto_abs_atBot_atTop)
    (hlim _ tendsto_abs_atTop_atTop), sub_zero]

/-- The residue theorem on a strip with poles of order at most two: `p c / (z - c) ^ 2` is the
leading part at `c` and `r c` the residue. -/
theorem integral_sub_eq_sum_residues_of_double (hab : a ≤ b) (S : Finset ℂ) (p r : ℂ → ℂ)
    (hS : ∀ c ∈ S, a < c.im ∧ c.im < b)
    (hd : ∀ z : ℂ, a ≤ z.im → z.im ≤ b → z ∉ S → DifferentiableAt ℂ F z)
    (hr : ∀ c ∈ S, Tendsto (fun z => (z - c) * (F z - p c / (z - c) ^ 2)) (𝓝[≠] c) (𝓝 (r c)))
    (hend : ∀ ε > 0, ∃ R, ∀ z : ℂ, a ≤ z.im → z.im ≤ b → R ≤ |z.re| → ‖F z‖ ≤ ε)
    (hint : Integrable fun x : ℝ => F (x + a * I) - F (x + b * I)) :
    ∫ x : ℝ, (F (x + a * I) - F (x + b * I)) = 2 * Real.pi * I * ∑ c ∈ S, r c := by
  classical
  set P : ℂ → ℂ := fun z => ∑ c ∈ S, p c / (z - c) ^ 2
  have hPd : ∀ z : ℂ, z ∉ S → DifferentiableAt ℂ P z := fun z hz =>
    DifferentiableAt.fun_sum fun c hc => (differentiableAt_const _).div
      ((differentiableAt_id.sub_const c).pow 2)
      (pow_ne_zero 2 (sub_ne_zero.2 fun h : z = c => hz (h ▸ hc)))
  have hPline : ∀ v : ℝ, (∀ c ∈ S, v ≠ c.im) →
      Integrable (fun x : ℝ => P (x + v * I)) ∧ ∫ x : ℝ, P (x + v * I) = 0 := by
    intro v hv
    have h1 : ∀ c ∈ S, Integrable (fun x : ℝ => p c / ((x : ℂ) + v * I - c) ^ 2) ∧
        ∫ x : ℝ, p c / ((x : ℂ) + v * I - c) ^ 2 = 0 := fun c hc => by
      have h := integrable_and_integral_sq_inv_add (w := v * I - c)
        (by simpa [sub_ne_zero] using hv c hc)
      simp only [div_eq_mul_inv, add_sub_assoc]
      exact ⟨h.1.const_mul _, by rw [MeasureTheory.integral_const_mul, h.2, mul_zero]⟩
    refine ⟨integrable_finsetSum S fun c hc => (h1 c hc).1, ?_⟩
    rw [MeasureTheory.integral_finsetSum S fun c hc => (h1 c hc).1]
    exact Finset.sum_eq_zero fun c hc => (h1 c hc).2
  obtain ⟨ha1, ha2⟩ := hPline a fun c hc => (hS c hc).1.ne
  obtain ⟨hb1, hb2⟩ := hPline b fun c hc => (hS c hc).2.ne'
  have hres : ∀ c ∈ S,
      Tendsto (fun z => (z - c) * (F z - P z)) (𝓝[≠] c) (𝓝 (r c)) := by
    intro c hc
    have hz : ContinuousAt (fun z => (z - c) * ∑ e ∈ S.erase c, p e / (z - e) ^ 2) c :=
      (continuousAt_id.sub continuousAt_const).mul (tendsto_finsetSum _ fun e he =>
        continuousAt_const.div ((continuousAt_id.sub continuousAt_const).pow 2)
          (pow_ne_zero 2 (sub_ne_zero.2 (Finset.ne_of_mem_erase he).symm)))
    have h1 := (hr c hc).sub (hz.tendsto.mono_left nhdsWithin_le_nhds)
    simp only [sub_self, zero_mul, sub_zero] at h1
    refine h1.congr fun z => ?_
    simp only [P, ← Finset.add_sum_erase S _ hc]
    ring
  have hend' : ∀ ε > 0, ∃ R, ∀ z : ℂ, a ≤ z.im → z.im ≤ b → R ≤ |z.re| →
      ‖F z - P z‖ ≤ ε := by
    intro ε hε
    obtain ⟨R, hR⟩ := hend (ε / 2) (half_pos hε)
    set C : ℝ := ∑ c ∈ S, ‖p c‖
    refine ⟨max R ((∑ c ∈ S, |c.re|) + 1 + 2 * C / ε), fun z h1 h2 h3 => ?_⟩
    have hC : 0 ≤ C := Finset.sum_nonneg fun c _ => norm_nonneg _
    have hbig : ∀ c ∈ S, 1 + 2 * C / ε ≤ ‖z - c‖ := by
      intro c hc
      have h4 := Finset.single_le_sum (f := fun e : ℂ => |e.re|)
        (fun e _ => abs_nonneg _) hc
      calc 1 + 2 * C / ε ≤ |z.re| - |c.re| := by
            have := (le_max_right _ _).trans h3
            linarith
        _ ≤ |z.re - c.re| := abs_sub_abs_le_abs_sub _ _
        _ ≤ ‖z - c‖ := by simpa using abs_re_le_norm (z - c)
    have hP : ‖P z‖ ≤ ε / 2 := by
      calc ‖P z‖ ≤ ∑ c ∈ S, ‖p c / (z - c) ^ 2‖ := norm_sum_le _ _
        _ ≤ ∑ c ∈ S, ‖p c‖ / (1 + 2 * C / ε) := Finset.sum_le_sum fun c hc => by
            rw [norm_div, norm_pow]
            have h0 : 0 < 1 + 2 * C / ε := by positivity
            refine div_le_div_of_nonneg_left (norm_nonneg _) h0 ?_
            nlinarith [hbig c hc, div_nonneg (mul_nonneg two_pos.le hC) hε.le]
        _ ≤ ε / 2 := by
            rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
            have : ε / 2 * (2 * C / ε) = C := by field_simp
            nlinarith
    linarith [norm_sub_le (F z) (P z), hR z h1 h2 ((le_max_left _ _).trans h3)]
  have h := integral_sub_eq_sum_residues (F := fun z => F z - P z) hab S r hS
    (fun z h1 h2 h3 => (hd z h1 h2 h3).sub (hPd z h3)) hres hend'
    ((hint.sub (ha1.sub hb1)).congr (ae_of_all _ fun x => by simp only [Pi.sub_apply]; ring))
  rw [← h]
  have e : ∀ x : ℝ, F (x + a * I) - P (x + a * I) - (F (x + b * I) - P (x + b * I)) =
      F (x + a * I) - F (x + b * I) - (P (x + a * I) - P (x + b * I)) := fun x => by ring
  simp only [e]
  rw [integral_sub hint (ha1.sub' hb1), integral_sub ha1 hb1, ha2, hb2, sub_zero, sub_zero]

/-- At a simple zero `c` of `D` the residue of `g / D` is `g c / D' c`. -/
theorem tendsto_sub_mul_div_of_simple_zero {g D : ℂ → ℂ} {c v : ℂ} (hg : ContinuousAt g c)
    (hD : HasDerivAt D v c) (h0 : D c = 0) (hv : v ≠ 0) :
    Tendsto (fun z => (z - c) * (g z / D z)) (𝓝[≠] c) (𝓝 (g c / v)) := by
  have hs := hasDerivAt_iff_tendsto_slope.1 hD
  refine ((hg.tendsto.mono_left nhdsWithin_le_nhds).div hs hv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [Pi.div_apply, slope_def_field, h0, sub_zero, div_div_eq_mul_div]
  ring

/-- Where the denominator does not vanish and the numerator has a limit, the residue is `0`. -/
theorem tendsto_sub_mul_zero_of_tendsto {g : ℂ → ℂ} {c v : ℂ}
    (hg : Tendsto g (𝓝[≠] c) (𝓝 v)) :
    Tendsto (fun z => (z - c) * g z) (𝓝[≠] c) (𝓝 0) := by
  have h0 : Continuous fun z : ℂ => z - c := by fun_prop
  simpa using ((h0.tendsto c).mono_left nhdsWithin_le_nhds).mul hg

end Complex
