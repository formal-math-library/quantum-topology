import Canon.CobordismLow.DimensionTwo.Proofs.OneVariable.Jets
import Canon.Lemmas.Analysis.SmoothWave
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.CobordismLow.Plateau

/-!
# The standard hump

The standard dip is one outside `[-2, 3]`, falls to minus one and rises again.  The hump, minus
the dip, is joined to the constant minus one through functions which are minus one outside
`[-4, 4]` and are valid with the label minus one: a pair with negative label is born in them.  So
a negative function times the negated path becomes positive on a window.

## Main definitions

* `CobordismLow.DimensionTwo.standardDip`: the dip.
* `CobordismLow.DimensionTwo.humpPath`: the path to the hump.

## Main results

* `CobordismLow.DimensionTwo.isValidAt_humpPath`.
-/

open Set Filter Real
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.DimensionTwo

/-- A valid labelled function stays valid under an increasing affine change of the variable. -/
theorem IsValidAt.comp_affine {f g : ℝ → ℝ} {a b u : ℝ} (h : IsValidAt f g (a * u + b))
    (ha : 0 < a) (hf : ContDiff ℝ 2 f) :
    IsValidAt (fun x ↦ f (a * x + b)) (fun x ↦ g (a * x + b)) u := by
  have hf₁ : Differentiable ℝ f := hf.differentiable (by simp)
  have hf₂ : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hl : ∀ x, HasDerivAt (fun x ↦ a * x + b) a x := fun x ↦ by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have e₁ : deriv (fun x ↦ f (a * x + b)) = fun x ↦ deriv f (a * x + b) * a :=
    funext fun x ↦ ((hf₁ _).hasDerivAt.comp x (hl x)).deriv
  have e₂ : deriv (fun x ↦ deriv f (a * x + b) * a) u = deriv (deriv f) (a * u + b) * a * a :=
    (((hf₂ _).hasDerivAt.comp u (hl u)).mul_const a).deriv
  unfold IsValidAt
  rw [e₁, e₂]
  rcases h with h | h | ⟨h, h'⟩ | h
  · exact .inl h
  · exact .inr (.inl (mul_pos h ha))
  · exact .inr (.inr (.inl ⟨mul_neg_of_neg_of_pos h ha, h'⟩))
  · exact .inr (.inr (.inr (by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_pos (mul_pos h ha) ha)))

/-- One outside `[-2, 3]`, minus one on `[-1, 2]`. -/
def standardDip (u : ℝ) : ℝ :=
  -1 + 2 * smoothTransition (-u - 1) + 2 * smoothTransition (u - 2)

/-- The standard dip is smooth. -/
theorem contDiff_standardDip : ContDiff ℝ ∞ standardDip :=
  (contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp
    (contDiff_id.neg.sub contDiff_const)))).add
      (contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

/-- The dip is one outside `[-2, 3]`. -/
theorem standardDip_of_outside {u : ℝ} (h : u ≤ -2 ∨ 3 ≤ u) : standardDip u = 1 := by
  unfold standardDip
  rcases h with h | h
  · rw [smoothTransition.one_of_one_le (by linarith),
      smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · rw [smoothTransition.one_of_one_le (show 1 ≤ u - 2 by linarith),
      smoothTransition.zero_of_nonpos (by linarith)]
    norm_num

/-- The dip is minus one on `[-1, 2]`. -/
theorem standardDip_of_inside {u : ℝ} (h₁ : -1 ≤ u) (h₂ : u ≤ 2) : standardDip u = -1 := by
  unfold standardDip
  rw [smoothTransition.zero_of_nonpos (show -u - 1 ≤ 0 by linarith),
    smoothTransition.zero_of_nonpos (show u - 2 ≤ 0 by linarith)]
  norm_num

/-- The derivative of the dip. -/
theorem deriv_standardDip (u : ℝ) :
    deriv standardDip u = -2 * deriv smoothTransition (-u - 1) +
      2 * deriv smoothTransition (u - 2) := by
  have hd : ∀ y, HasDerivAt smoothTransition (deriv smoothTransition y) y := fun y ↦
    (smoothTransition.contDiff (n := 1)).differentiable one_ne_zero y |>.hasDerivAt
  have h := (((hd (-u - 1)).comp u ((hasDerivAt_id u).neg.sub_const 1)).const_mul 2).const_add (-1)
  have h' := h.add (((hd (u - 2)).comp u ((hasDerivAt_id u).sub_const 2)).const_mul 2)
  refine h'.deriv.trans ?_
  ring

/-- The dip does not increase up to `2`. -/
theorem deriv_standardDip_nonpos {u : ℝ} (h : u ≤ 2) : deriv standardDip u ≤ 0 := by
  rw [deriv_standardDip, deriv_smoothTransition_of_nonpos (show u - 2 ≤ 0 by linarith)]
  linarith [(smoothTransition.monotone.deriv_nonneg : 0 ≤ deriv smoothTransition (-u - 1))]

/-- The dip does not decrease from `-1` on. -/
theorem deriv_standardDip_nonneg {u : ℝ} (h : -1 ≤ u) : 0 ≤ deriv standardDip u := by
  rw [deriv_standardDip, deriv_smoothTransition_of_nonpos (show -u - 1 ≤ 0 by linarith)]
  linarith [(smoothTransition.monotone.deriv_nonneg : 0 ≤ deriv smoothTransition (u - 2))]

/-- The dip has simple zeros. -/
theorem deriv_standardDip_ne_zero {u : ℝ} (h : standardDip u = 0) :
    deriv standardDip u ≠ 0 := by
  have h₁ : -2 < u := not_le.1 fun hu ↦ by simp [standardDip_of_outside (.inl hu)] at h
  have h₂ : u < 3 := not_le.1 fun hu ↦ by simp [standardDip_of_outside (.inr hu)] at h
  rw [deriv_standardDip]
  rcases lt_or_ge u (-1) with hu | hu
  · have := deriv_smoothTransition_pos (show 0 < -u - 1 by linarith) (by linarith)
    rw [deriv_smoothTransition_of_nonpos (show u - 2 ≤ 0 by linarith)]
    intro h0
    linarith
  · have hu' : 2 < u := not_le.1 fun h' ↦ by simp [standardDip_of_inside hu h'] at h
    have := deriv_smoothTransition_pos (show 0 < u - 2 by linarith) (by linarith)
    rw [deriv_smoothTransition_of_nonpos (show -u - 1 ≤ 0 by linarith)]
    intro h0
    linarith

/-- The bump in the variable: one on `[-3, 3]`, zero outside `[-4, 4]`. -/
def gadgetCutoff (u : ℝ) : ℝ := plateau (-4) (-3) 3 4 u

/-- The cut-off is zero outside `[-4, 4]`. -/
theorem gadgetCutoff_eq_zero {u : ℝ} (h : 4 ≤ |u|) : gadgetCutoff u = 0 :=
  plateau_eq_zero (by norm_num) (by norm_num) fun hu ↦ h.not_gt (abs_lt.2 ⟨hu.1, hu.2⟩)

/-- The cut-off is one on `[-3, 3]`. -/
theorem gadgetCutoff_eq_one {u : ℝ} (h : |u| ≤ 3) : gadgetCutoff u = 1 :=
  plateau_eq_one (by norm_num) (by norm_num) (abs_le.1 h)

/-- The cut-off takes values in the unit interval. -/
theorem gadgetCutoff_mem (u : ℝ) : gadgetCutoff u ∈ Icc (0 : ℝ) 1 :=
  plateau_mem_Icc

/-- The cut-off is smooth. -/
theorem contDiff_gadgetCutoff : ContDiff ℝ ∞ gadgetCutoff :=
  contDiff_plateau

/-- The progress of the `i`-th of three steps. -/
def gadgetStep (i : ℕ) (θ : ℝ) : ℝ := smoothTransition (3 * θ - i)

/-- The path from the constant minus one to minus the dip. -/
def humpPath (θ u : ℝ) : ℝ :=
  -1 + gadgetCutoff u * gadgetStep 0 θ * ((1 - gadgetStep 2 θ) *
    (3 * gadgetStep 1 θ - 1 - u ^ 4 - u ^ 2) -
    gadgetStep 2 θ * standardDip u + 1)

variable {θ u : ℝ}

/-- A step has not begun. -/
theorem gadgetStep_eq_zero {i : ℕ} (h : 3 * θ ≤ i) : gadgetStep i θ = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- A step is over. -/
theorem gadgetStep_eq_one {i : ℕ} (h : i + 1 ≤ 3 * θ) : gadgetStep i θ = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- A step takes values in the unit interval. -/
theorem gadgetStep_mem (i : ℕ) (θ : ℝ) : gadgetStep i θ ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The path to the hump is smooth. -/
theorem contDiff_humpPath : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ humpPath q.1 q.2 := by
  have hs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ gadgetStep i q.1 := fun i ↦
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have hk := contDiff_gadgetCutoff.comp (contDiff_snd (E := ℝ) (F := ℝ))
  have hw := contDiff_standardDip.comp (contDiff_snd (E := ℝ) (F := ℝ))
  unfold humpPath
  fun_prop

/-- The hump path is minus one outside `[-4, 4]`. -/
theorem humpPath_of_outside (θ : ℝ) (h : 4 ≤ |u|) : humpPath θ u = -1 := by
  simp [humpPath, gadgetCutoff_eq_zero h]

/-- The hump path starts at the constant minus one. -/
theorem humpPath_of_nonpos (h : θ ≤ 0) : humpPath θ = fun _ ↦ -1 := by
  funext u
  simp [humpPath, gadgetStep_eq_zero (i := 0) (by push_cast; linarith : 3 * θ ≤ ((0 : ℕ) : ℝ))]

/-- Where the dip is one or the cut-off is one, cutting off changes nothing. -/
theorem gadgetCutoff_mul_dip (u : ℝ) :
    gadgetCutoff u * (standardDip u - 1) = standardDip u - 1 := by
  rcases le_total |u| 3 with h | h
  · rw [gadgetCutoff_eq_one h, one_mul]
  · have : u ≤ -2 ∨ 3 ≤ u := (le_abs.1 h).symm.imp (fun h ↦ by linarith) fun h ↦ h
    simp [standardDip_of_outside this]

/-- The hump path ends at minus the dip. -/
theorem humpPath_of_one_le (h : 1 ≤ θ) : humpPath θ = fun u ↦ -standardDip u := by
  funext u
  rw [humpPath, gadgetStep_eq_one (i := 0) (by push_cast; linarith),
    gadgetStep_eq_one (i := 2) (by push_cast; linarith)]
  linear_combination -gadgetCutoff_mul_dip u

/-- The path to the hump is valid everywhere, with the label minus one. -/
theorem isValidAt_humpPath (θ u : ℝ) : IsValidAt (humpPath θ) (fun _ ↦ -1) u := by
  obtain ⟨hs₀, hs₀'⟩ := gadgetStep_mem 0 θ
  obtain ⟨hs₁, hs₁'⟩ := gadgetStep_mem 1 θ
  obtain ⟨hs₂, hs₂'⟩ := gadgetStep_mem 2 θ
  rcases le_or_gt 3 |u| with hu | hu
  · refine isValidAt_of_ne_zero (ne_of_lt ?_)
    have hW : standardDip u = 1 :=
      standardDip_of_outside ((le_abs.1 hu).symm.imp (fun h ↦ by linarith) fun h ↦ h)
    have h9 : 9 ≤ u ^ 2 := by nlinarith [sq_abs u]
    have hneg : (1 - gadgetStep 2 θ) * (3 * gadgetStep 1 θ - 1 - u ^ 4 - u ^ 2) -
        gadgetStep 2 θ * standardDip u + 1 ≤ 0 := by
      rw [hW]
      nlinarith [mul_nonneg (sub_nonneg.2 hs₂') (sub_nonneg.2
        (show 3 * gadgetStep 1 θ - 1 - u ^ 4 - u ^ 2
        ≤ -7 by nlinarith))]
    have hk := gadgetCutoff_mem u
    unfold humpPath
    nlinarith [mul_nonneg hk.1 hs₀, mul_le_one₀ hk.2 hs₀ hs₀']
  rcases le_or_gt (3 * θ) 1 with h | h
  · refine isValidAt_of_ne_zero (ne_of_lt ?_)
    rw [humpPath, gadgetCutoff_eq_one hu.le, gadgetStep_eq_zero (i := 1) (by push_cast; linarith),
      gadgetStep_eq_zero (i := 2) (by push_cast; linarith)]
    nlinarith [mul_nonneg hs₀ (add_nonneg (pow_nonneg (sq_nonneg u) 2) (sq_nonneg u))]
  have hnear : ∀ᶠ x in 𝓝 u, gadgetCutoff x = 1 :=
    (continuous_abs.tendsto u).eventually (gt_mem_nhds hu) |>.mono fun x hx ↦
      gadgetCutoff_eq_one hx.le
  have e : humpPath θ =ᶠ[𝓝 u]
      fun x ↦ (1 - gadgetStep 2 θ) *
        (3 * gadgetStep 1 θ - 1 - x ^ 4 - x ^ 2) - gadgetStep 2 θ * standardDip x :=
    hnear.mono fun x hx ↦ by
      rw [humpPath, hx, gadgetStep_eq_one (i := 0) (by push_cast; linarith)]
      ring
  have hW : Differentiable ℝ standardDip := contDiff_standardDip.differentiable (by simp)
  have d₁ : deriv (fun x ↦ (1 - gadgetStep 2 θ) * (3 * gadgetStep 1 θ - 1 - x ^ 4 - x ^ 2) -
      gadgetStep 2 θ * standardDip x) = fun x ↦ (1 - gadgetStep 2 θ) * (-(4 * x ^ 3) - 2 * x) -
        gadgetStep 2 θ * deriv standardDip x := funext fun x ↦ by
    refine ((((((hasDerivAt_pow 4 x).const_sub (3 * gadgetStep 1 θ - 1)).sub
      (hasDerivAt_pow 2 x))).const_mul (1 - gadgetStep 2 θ)).sub
        ((hW x).hasDerivAt.const_mul (gadgetStep 2 θ))).deriv.trans ?_
    push_cast
    ring
  unfold IsValidAt
  rw [e.eq_of_nhds, e.deriv_eq, e.deriv.deriv_eq, d₁]
  rcases le_or_gt (3 * θ) 2 with h' | h'
  · refine .inr (.inr (.inr (mul_pos_of_neg_of_neg (by norm_num) ?_)))
    rw [gadgetStep_eq_zero (i := 2) (by push_cast; linarith)]
    simp only [sub_zero, one_mul, zero_mul]
    have : HasDerivAt (fun x : ℝ ↦ -(4 * x ^ 3) - 2 * x) (-(12 * u ^ 2) - 2) u := by
      refine (((hasDerivAt_pow 3 u).const_mul 4).neg.sub
        ((hasDerivAt_id u).const_mul 2)).congr_deriv ?_
      push_cast
      ring
    rw [this.deriv]
    nlinarith [sq_nonneg u]
  rw [gadgetStep_eq_one (i := 1) (by push_cast; linarith)]
  set m := gadgetStep 2 θ
  rcases lt_trichotomy ((1 - m) * (-(4 * u ^ 3) - 2 * u) - m * deriv standardDip u) 0 with
    hb | hb | hb
  · exact .inr (.inr (.inl ⟨hb, by norm_num⟩))
  · refine .inl fun ha ↦ ?_
    rcases eq_or_lt_of_le hs₂' with hm | hm
    · rw [hm] at ha hb
      exact deriv_standardDip_ne_zero (by linarith) (by linarith)
    · rcases lt_trichotomy u 0 with hu' | rfl | hu'
      · have := deriv_standardDip_nonpos (show u ≤ 2 by linarith)
        nlinarith [mul_pos (sub_pos.2 hm) (show 0 < -(4 * u ^ 3) - 2 * u by nlinarith),
          mul_nonpos_of_nonneg_of_nonpos hs₂ this]
      · rw [standardDip_of_inside (by norm_num) (by norm_num)] at ha
        nlinarith
      · have := deriv_standardDip_nonneg (show -1 ≤ u by linarith)
        nlinarith [mul_pos (sub_pos.2 hm) (show 0 < 4 * u ^ 3 + 2 * u by positivity),
          mul_nonneg hs₂ this]
  · exact .inr (.inl hb)

end CobordismLow.DimensionTwo
