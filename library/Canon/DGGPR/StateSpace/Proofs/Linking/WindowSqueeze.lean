/-
The window of a finger squeezed onto its core.
-/
import Canon.DGGPR.Proofs.Spanning.Finger.Push
import Canon.DGGPR.Proofs.StateSpace.Lift.Collapse

/-!
# Squeezing a window onto the core

For a small height `η` a change of height `φ` is fixed once and for all.  For every
neighbourhood of the core of a finger, the segment under the middle of its arch, a compactly
supported diffeomorphism of space after `φ` carries everything below `shortTop` into that
neighbourhood or below height `4 η`, and carries the arch into itself with the direction across
it.  So the finger and the cap under it are seen in every neighbourhood of the core.

## Main definitions

* `FieldTheoryResults.DGGPR.shortTop`, `moveTop`, `longTop`: three heights on the legs.

## Main results

* `FieldTheoryResults.DGGPR.exists_windowSqueeze`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric
open DGGPR.Finger

noncomputable section

namespace FieldTheoryResults.DGGPR

/-- A height on the legs above `5`. -/
def shortTop : ℝ :=
  rise (89 / 100)

/-- A height on the legs above `shortTop`. -/
def moveTop : ℝ :=
  rise (179 / 200)

/-- A height on the legs above `moveTop`, up to which the legs are vertical. -/
def longTop : ℝ :=
  rise (9 / 10)

theorem five_le_shortTop : 5 ≤ shortTop :=
  five_le_rise (by norm_num)

theorem shortTop_lt_moveTop : shortTop < moveTop :=
  strictMono_rise (by norm_num)

theorem moveTop_lt_longTop : moveTop < longTop :=
  strictMono_rise (by norm_num)

/-- The points of the core of a finger. -/
def core : Set E3 :=
  (fun t : ℝ => (!₂[0, 0, t] : E3)) '' Icc 0 (2 / 3)

theorem isCompact_core : IsCompact core :=
  isCompact_Icc.image (by fun_prop)

/-- A change of height as a diffeomorphism of the line. -/
theorem exists_lineDiffeomorph {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfd : ∀ t, 0 < deriv f t)
    {a b : ℝ} (hfix : ∀ t, t ≤ a ∨ b ≤ t → f t = t) :
    ∃ φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, ⇑φ = f := by
  refine ⟨SmoothReparam.diffeomorph f hf hfd ?_ ?_, rfl⟩
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_ge_atTop b] with t ht using (hfix t (Or.inr ht)).symm
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_le_atBot a] with t ht using (hfix t (Or.inl ht)).symm

/-- The inverse of an increasing change of height is increasing. -/
theorem deriv_symm_pos {φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ} (hd : ∀ t, 0 < deriv φ t) (t : ℝ) :
    0 < deriv φ.symm t := by
  rw [(HasDerivAt.of_local_left_inverse φ.symm.continuous.continuousAt
    ((φ.contMDiff.contDiff.differentiable (by simp) _).hasDerivAt) (hd (φ.symm t)).ne'
    (Eventually.of_forall φ.apply_symm_apply)).deriv]
  exact inv_pos.2 (hd (φ.symm t))

/-- The coordinates in which the arch is the axis of the second coordinate. -/
theorem exists_axisCoordinates :
    ∃ T : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3,
      (∀ q : E3, T q = straighten.trans (vertical rise)
        !₂[q 0, q 1, (1 + q 1 ^ 2) / 2 + q 2]) ∧
      (∀ b, T !₂[0, b, 0] = arch b) ∧
      ∀ b, fderiv ℝ T !₂[0, b, 0] acrossDir = acrossDir := by
  obtain ⟨T, hT⟩ := exists_columnDiffeomorph (A := fun y => (1 + y ^ 2) / 2) (B := fun _ => 1)
    (by fun_prop) contDiff_const fun _ => one_pos
  have hT' : ∀ q : E3, T q = !₂[q 0, q 1, (1 + q 1 ^ 2) / 2 + q 2] := fun q => by
    rw [hT]
    simp
  have harch : ∀ b, straighten.trans (vertical rise) (T !₂[0, b, 0]) = arch b := fun b => by
    have e : T !₂[0, b, 0] = roundArch b := by
      rw [hT', roundArch_eq]
      ext i; fin_cases i <;> simp
    rw [e]
    show vertical rise (straighten (roundArch b)) = arch b
    rfl
  refine ⟨T.trans (straighten.trans (vertical rise)), fun q => ?_, harch, fun b => ?_⟩
  · show straighten.trans (vertical rise) (T q) = _
    rw [hT']
  · have hd : ∀ (f : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (x : E3), DifferentiableAt ℝ f x := fun f x =>
      f.contDiff.differentiable (by simp) x
    have hTd : fderiv ℝ T !₂[0, b, 0] acrossDir = acrossDir := by
      have h1 : HasDerivAt (fun s : ℝ => (!₂[0, b, 0] : E3) + s • acrossDir) acrossDir 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const acrossDir).const_add (!₂[0, b, 0] : E3)
      refine ((hd T !₂[0, b, 0]).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)).unique
        ((((hasDerivAt_id (0 : ℝ)).smul_const acrossDir).const_add
          (T !₂[0, b, 0])).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_) |>.congr_deriv
            (one_smul ℝ acrossDir))
      show T (!₂[0, b, 0] + s • acrossDir) = T !₂[0, b, 0] + s • acrossDir
      rw [hT', hT']
      ext i; fin_cases i <;> simp [acrossDir]
    have e : T !₂[0, b, 0] = roundArch b := by
      rw [hT', roundArch_eq]
      ext i; fin_cases i <;> simp
    rw [Diffeomorph.coe_trans, fderiv_comp _ (hd _ _) (hd _ _), ContinuousLinearMap.comp_apply,
      hTd, Diffeomorph.coe_trans, fderiv_comp _ (hd _ _) (hd _ _), ContinuousLinearMap.comp_apply,
      e, show fderiv ℝ straighten (roundArch b) acrossDir = acrossDir from
        fderiv_straighten_single (by simp [roundArch])]
    exact fderiv_vertical_acrossDir _ _

/-- The points over the middle of the arch, in the coordinates in which it is an axis. -/
theorem axis_eq_core {T : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3}
    (hT : ∀ q : E3, T q = straighten.trans (vertical rise)
      !₂[q 0, q 1, (1 + q 1 ^ 2) / 2 + q 2])
    {w : ℝ} (hw : w ≤ 0) : T !₂[0, 0, w] = !₂[0, 0, rise (1 / 2 + w)] := by
  rw [hT]
  show vertical rise (straighten _) = _
  obtain ⟨K, -, hKh, hK⟩ := exists_support_straighten
  rw [show (1 + (!₂[(0 : ℝ), 0, w] : E3) 1 ^ 2) / 2 + (!₂[(0 : ℝ), 0, w] : E3) 2 = 1 / 2 + w by
    simp]
  rw [hK _ fun h => by
    have := (hKh _ h).1
    simp at this
    linarith]
  simp [vertical_apply]

/-- **Sliding along the arch**: for a neighbourhood `N` of the core a diffeomorphism with compact
support between the heights `3 / 5` and `moveTop` keeps the arch and the direction across it and
carries the core and the arch up to height `1` into `N`. -/
theorem exists_archSlide {N : Set E3} (hN : IsOpen N) (hcore : core ⊆ N) :
    ∃ (S : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (K : Set E3), IsCompact K ∧
      (∀ p ∈ K, p 2 ∈ Icc (3 / 5) moveTop) ∧ (∀ p ∉ K, S p = p) ∧
      (∀ b, (∃ b', S (arch b) = arch b') ∧ fderiv ℝ S (arch b) acrossDir = acrossDir) ∧
      (∀ p ∈ core, S p ∈ N) ∧ ∀ b : ℝ, b ^ 2 ≤ 1 / 2 → S (arch b) ∈ N := by
  obtain ⟨T, hT, harch, hacross⟩ := exists_axisCoordinates
  -- a short piece about the middle goes into `N`
  obtain ⟨d, hd, hdN⟩ := ((isCompact_singleton (x := (0 : ℝ))).prod
    (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 0))).exists_cthickening_subset_open
      (hN.preimage (show Continuous fun z : ℝ × ℝ => T !₂[0, z.1, z.2] from
        T.continuous.comp (by fun_prop))) (by
      rintro ⟨s, w⟩ ⟨rfl, hw⟩
      refine hcore ⟨rise (1 / 2 + w), ⟨?_, ?_⟩, (axis_eq_core hT hw.2).symm⟩
      · exact (rise_of_le (by norm_num : (0 : ℝ) ≤ 3 / 10)).symm.trans_le
          (strictMono_rise.monotone (by linarith [hw.1]))
      · refine (strictMono_rise.monotone (show 1 / 2 + w ≤ 1 / 2 by linarith [hw.2])).trans_eq ?_
        rw [rise_of_mem ⟨by norm_num, by norm_num⟩]
        norm_num)
  have hnear : ∀ s w : ℝ, |s| ≤ d → w ∈ Icc (-1 / 2 : ℝ) 0 → T !₂[0, s, w] ∈ N := fun s w hs hw =>
    hdN (mem_cthickening_of_dist_le (s, w) (0, w) d _ ⟨rfl, hw⟩ (by
      simp [Prod.dist_eq, hs]))
  set r := min d (1 / 2)
  obtain ⟨f, hf, hfd, hffix, hfc⟩ := exists_lineContract (d := r) (a := 4 / 5) (b := 17 / 20)
    (lt_min hd (by norm_num)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)) (by norm_num)
  obtain ⟨χ, hχs, hχ, hχ1, hχ0, -⟩ := Canon.exists_plateau (a' := -1 / 40) (a := -1 / 80)
    (b := 1 / 80) (b' := 1 / 40) (by norm_num) (by norm_num)
  set ρ : E3 → ℝ := fun q => χ (q 0) * χ (q 2) with hρ
  have hsmall : ∀ t, χ t ≠ 0 → |t| ≤ 1 / 40 := fun t ht => by
    by_contra! h
    refine ht (hχ0 t ?_)
    rcases lt_abs.1 h with h | h <;> [right; left] <;> linarith
  set B : Set E3 := {q | |q 0| ≤ 1 / 40 ∧ |q 1| ≤ 17 / 20 ∧ |q 2| ≤ 1 / 40}
  have hB : IsCompact B := by
    convert isCompact_box ![-(1 / 40), -(17 / 20), -(1 / 40)] ![1 / 40, 17 / 20, 1 / 40] using 1
    ext p
    simp [B, Fin.forall_fin_succ, abs_le]
  obtain ⟨S, hS, -, hSK⟩ := exists_blend T 1 (ρ := ρ) (by fun_prop)
    (fun q => ⟨mul_nonneg (hχ _).1 (hχ _).1, mul_le_one₀ (hχ _).2 (hχ _).1 (hχ _).2⟩)
    (fun q s => by simp [hρ]) hf hfd hB fun q hq hfq =>
      ⟨hsmall _ (left_ne_zero_of_mul hq),
        (not_le.1 fun h => hfq (hffix _ h)).le, hsmall _ (right_ne_zero_of_mul hq)⟩
  have hlow : ∀ t ≤ (3 / 10 : ℝ), rise t = t := fun t => rise_of_le
  refine ⟨S, T '' B, hB.image T.continuous, ?_, hSK, fun b => ?_, ?_, fun b hb => ?_⟩
  · rintro _ ⟨q, ⟨-, h1, h2⟩, rfl⟩
    rw [hT, show straighten.trans (vertical rise) !₂[q 0, q 1, (1 + q 1 ^ 2) / 2 + q 2] 2 =
      rise ((1 + q 1 ^ 2) / 2 + q 2) by simp [vertical_apply, straighten_apply_two]]
    obtain ⟨h2l, h2r⟩ := abs_le.1 h2
    have hsq : q 1 ^ 2 ≤ (17 / 20) ^ 2 := (sq_abs (q 1)).symm.trans_le (by gcongr)
    constructor
    · refine le_trans ?_ (strictMono_rise.monotone
        (show 23 / 50 ≤ (1 + q 1 ^ 2) / 2 + q 2 by nlinarith [sq_nonneg (q 1)]))
      rw [rise_of_mem ⟨by norm_num, by norm_num⟩]
      norm_num
    · exact strictMono_rise.monotone (by linarith)
  · rw [← harch]
    set q : E3 := !₂[0, b, 0]
    set w : E3 → E3 := fun q => q + (ρ q * (f (q 1) - q 1)) • EuclideanSpace.single 1 1
    have hρq : ρ q = 1 := by simp [hρ, q, hχ1 0 ⟨by norm_num, by norm_num⟩]
    have hwq : w q = !₂[0, f b, 0] := by
      ext i; fin_cases i <;> simp [w, hρq, q]
    refine ⟨⟨f b, by rw [hS, show q + _ = w q from rfl, hwq, harch]⟩, ?_⟩
    have hd : ∀ (g : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (x : E3), DifferentiableAt ℝ g x := fun g x =>
      g.contDiff.differentiable (by simp) x
    have hev : (fun s : ℝ => w (q + s • acrossDir)) =ᶠ[𝓝 0] fun s => w q + s • acrossDir := by
      filter_upwards [Icc_mem_nhds (show (-1 / 80 : ℝ) < 0 by norm_num)
        (show (0 : ℝ) < 1 / 80 by norm_num)] with s hs
      ext i
      fin_cases i <;> simp [w, q, hρ, acrossDir, hχ1 s hs, hχ1 0 ⟨by norm_num, by norm_num⟩]
    have h1 : HasDerivAt (fun s : ℝ => q + s • acrossDir) acrossDir 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const acrossDir).const_add q
    have hwd : DifferentiableAt ℝ w q := by
      have : ContDiff ℝ ∞ w := by fun_prop
      exact this.differentiable (by simp) q
    have hwa : fderiv ℝ w q acrossDir = acrossDir :=
      (hwd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)).unique
        ((((hasDerivAt_id (0 : ℝ)).smul_const acrossDir).const_add (w q)).congr_of_eventuallyEq
          hev |>.congr_deriv (one_smul ℝ acrossDir))
    have hc := fderiv_comp q (hd S _) (hd T q)
    rw [show (⇑S ∘ ⇑T) = ⇑T ∘ w from funext hS, fderiv_comp q (hd T _) hwd] at hc
    have := DFunLike.congr_fun hc acrossDir
    simp only [ContinuousLinearMap.comp_apply, hwa] at this
    rw [show fderiv ℝ T q acrossDir = acrossDir from hacross b, hwq, hacross (f b)] at this
    exact this.symm
  · rintro _ ⟨t, ht, rfl⟩
    set u := rise.symm t - 1 / 2
    have hu : u ∈ Icc (-1 / 2 : ℝ) 0 := by
      have h0 : rise.symm t ≥ 0 := strictMono_rise.le_iff_le.1 (by
        rw [rise.apply_symm_apply, hlow 0 (by norm_num)]; exact ht.1)
      have h1 : rise.symm t ≤ 1 / 2 := strictMono_rise.le_iff_le.1 (by
        rw [rise.apply_symm_apply, rise_of_mem ⟨by norm_num, by norm_num⟩]
        linarith [ht.2])
      constructor <;> simp only [u] <;> linarith
    have e : T !₂[0, 0, u] = !₂[0, 0, t] := by
      rw [axis_eq_core hT hu.2]
      simp [u]
    show S !₂[0, 0, t] ∈ N
    rw [← e, hS]
    refine (congrArg (fun z => T z ∈ N) ?_).mpr (hnear (ρ !₂[0, 0, u] * f 0) u ?_ hu)
    · ext i; fin_cases i <;> simp
    · have h0 : |f 0| ≤ r := hfc 0 (by norm_num)
      have hb := hχ u
      have h1 : χ (0 : ℝ) = 1 := hχ1 0 ⟨by norm_num, by norm_num⟩
      rw [show ρ !₂[0, 0, u] = χ u by simp [hρ, h1], abs_mul, abs_of_nonneg hb.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hb.2).trans (h0.trans (min_le_left _ _))
  · have hb' : |b| ≤ 4 / 5 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    rw [← harch, hS]
    refine (congrArg (fun z => T z ∈ N) ?_).mpr
      (hnear (f b) 0 ((hfc b hb').trans (min_le_left _ _)) ⟨by norm_num, le_rfl⟩)
    have h1 : χ (0 : ℝ) = 1 := hχ1 0 ⟨by norm_num, by norm_num⟩
    ext i; fin_cases i <;> simp [hρ, h1]

/-- A leg after a vertical squeeze of its heights above `19 / 20` is a part of the arch. -/
theorem exists_arch_eq_vertical (φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hm : StrictMono φ)
    (hfix : ∀ t, t ≤ 19 / 20 ∨ moveTop ≤ t → φ t = t) (b : ℝ) :
    ∃ b', vertical φ (arch b) = arch b' := by
  set h := arch b 2 with hh
  by_cases hout : h ≤ 19 / 20 ∨ moveTop ≤ h
  · exact ⟨b, by ext i; fin_cases i <;> simp [vertical_apply, hfix h hout, ← hh]⟩
  simp only [not_or, not_le] at hout
  obtain ⟨h1, h2⟩ := hout
  have hlo : rise (7 / 10) = 14 / 15 := by
    rw [rise_of_mem ⟨by norm_num, by norm_num⟩]; norm_num
  rw [hh, arch_apply_two] at h1 h2
  have hb1 : 7 / 10 < (1 + b ^ 2) / 2 := strictMono_rise.lt_iff_lt.1 (by rw [hlo]; linarith)
  have hb2 : (1 + b ^ 2) / 2 < 179 / 200 := strictMono_rise.lt_iff_lt.1 h2
  set s : ℝ := if 0 ≤ b then 1 else -1
  have hs : |s| = 1 := by simp only [s]; split_ifs <;> simp
  have hsb : 0 ≤ s * b := by simp only [s]; split_ifs with h <;> linarith
  rw [arch_eq_leg hs hsb (by linarith) (by linarith)]
  set u := φ (rise ((1 + b ^ 2) / 2))
  have hu1 : 19 / 20 < u := by
    have := hm h1
    rwa [hfix _ (Or.inl le_rfl)] at this
  have hu2 : u < moveTop := by
    have := hm h2
    rwa [hfix _ (Or.inr le_rfl)] at this
  set t := rise.symm u
  have ht : 7 / 10 < t ∧ t < 179 / 200 := ⟨strictMono_rise.lt_iff_lt.1 (by
      rw [rise.apply_symm_apply, hlo]; linarith),
    strictMono_rise.lt_iff_lt.1 (by rw [rise.apply_symm_apply]; exact hu2)⟩
  have hsq : (s * √(2 * t - 1)) ^ 2 = 2 * t - 1 := by
    rw [mul_pow, ← sq_abs s, hs, one_pow, one_mul, Real.sq_sqrt (by linarith [ht.1])]
  refine ⟨s * √(2 * t - 1), ?_⟩
  rw [arch_eq_leg hs (by rw [← mul_assoc, ← abs_mul_abs_self, hs, one_mul, one_mul]; positivity)
    (by linarith [hsq]) (by linarith [hsq]), hsq,
    show (1 + (2 * t - 1)) / 2 = t by ring, rise.apply_symm_apply]
  ext i; fin_cases i <;> simp [vertical_apply, u]

/-- **The squeeze of a window onto its core.** -/
theorem exists_windowSqueeze {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    ∃ φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, (∀ t, 0 < deriv φ t) ∧
      (∀ t ∉ Ioo (η / 4) moveTop, φ t = t) ∧ (∀ t ≤ shortTop, φ t ≤ η / 2) ∧
      ∀ N : Set E3, IsOpen N → core ⊆ N →
        ∃ (R : ℝ) (A : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (K : Set E3), IsCompact K ∧
          (∀ p ∈ K, p 2 ∈ Icc (η / 4) moveTop ∧ ‖planePart p‖ ≤ R) ∧ (∀ p ∉ K, A p = p) ∧
          (∀ b, arch b 2 ≤ longTop → ‖planePart (arch b)‖ ≤ R) ∧
          (∀ p : E3, p 2 ≤ shortTop → A (vertical φ p) ∈ N ∨ A (vertical φ p) 2 < 4 * η) ∧
          (∀ p : E3, p 2 ≤ η → A (vertical φ p) 2 ≤ η) ∧
          ∀ b, (∃ b', A (vertical φ (arch b)) = arch b') ∧
            fderiv ℝ (⇑A ∘ vertical φ) (arch b) acrossDir = acrossDir := by
  have h5 := five_le_shortTop
  have hsm := shortTop_lt_moveTop
  obtain ⟨f₁, hf₁, hfd₁, hfix₁, hfc₁⟩ := exists_lineSqueeze (a := 19 / 20) (d := 1) (c := shortTop)
    (b := moveTop) (by norm_num) (by linarith) hsm
  obtain ⟨φ₁, rfl⟩ := exists_lineDiffeomorph hf₁ hfd₁ hfix₁
  obtain ⟨f₂, hf₂, hfd₂, hfix₂, hfc₂⟩ := exists_lineSqueeze (a := η / 4) (d := η / 2) (c := 1)
    (b := 2) (by linarith) (by linarith) (by norm_num)
  obtain ⟨φ₂, rfl⟩ := exists_lineDiffeomorph hf₂ hfd₂ hfix₂
  have hm₁ : StrictMono φ₁ := strictMono_of_deriv_pos hfd₁
  have hm₂ : StrictMono φ₂ := strictMono_of_deriv_pos hfd₂
  have hD : ∀ (f : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (s : ℝ), HasDerivAt f (deriv f s) s := fun f s =>
    (f.contMDiff.contDiff.differentiable (by simp) s).hasDerivAt
  refine ⟨φ₁.trans φ₂, fun t => ?_, fun t ht => ?_, fun t ht => hfc₂ _ (hfc₁ t ht), ?_⟩
  · rw [show deriv (φ₁.trans φ₂) t = deriv φ₂ (φ₁ t) * deriv φ₁ t from
      ((hD φ₂ _).comp t (hD φ₁ t)).deriv]
    exact mul_pos (hfd₂ _) (hfd₁ _)
  · show φ₂ (φ₁ t) = t
    simp only [mem_Ioo, not_and_or, not_lt] at ht
    rcases ht with h | h
    · rw [hfix₁ t (Or.inl (by linarith)), hfix₂ t (Or.inl h)]
    · rw [hfix₁ t (Or.inr h), hfix₂ t (Or.inr (by linarith))]
  intro N hN hNc
  obtain ⟨S, KS, hKS, hKSh, hSfix, hSarch, hScore, hSN⟩ := exists_archSlide hN hNc
  -- the arch up to `longTop` has bounded plane part
  obtain ⟨R₀, hR₀, hR₀b⟩ : ∃ R₀ > (0 : ℝ),
      ∀ b, arch b 2 ≤ longTop → ‖planePart (arch b)‖ < R₀ := by
    obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image
      (planePart.continuous.comp contDiff_arch.continuous)).isBounded.exists_norm_le
    refine ⟨|M| + 1, by positivity, fun b hb => lt_of_le_of_lt ((hM _ ⟨b, ?_, rfl⟩).trans
      (le_abs_self M)) (lt_add_one _)⟩
    have : (1 + b ^ 2) / 2 ≤ 9 / 10 := strictMono_rise.le_iff_le.1 (by
      rw [← arch_apply_two]; exact hb)
    rw [mem_Icc]
    constructor <;> nlinarith
  -- outside the disc the heights of the second squeeze stay, inside they are given back
  obtain ⟨β, hβs, hβ, hβ1, hβ0, -⟩ := Canon.exists_plateau (a' := -2) (a := -1) (b := R₀ ^ 2)
    (b' := (R₀ + 1) ^ 2) (by norm_num) (by nlinarith)
  set ρ : E3 → ℝ := fun q => β (‖planePart q‖ ^ 2) with hρ
  have hg2 : ∀ t, t ≤ η / 4 ∨ 2 ≤ t → φ₂.symm t = t := fun t ht => by
    conv_lhs => rw [← hfix₂ t ht]
    exact φ₂.symm_apply_apply t
  have hgd : ∀ t, 0 < deriv φ₂.symm t := fun t => by
    have h := (hD φ₂ (φ₂.symm t)).comp t (hD φ₂.symm t)
    rw [show (⇑φ₂ ∘ ⇑φ₂.symm) = id from funext φ₂.apply_symm_apply] at h
    exact (pos_iff_pos_of_mul_pos ((h.unique (hasDerivAt_id t)).symm ▸ one_pos)).1 (hfd₂ _)
  set B : Set E3 := {q | ‖planePart q‖ ≤ R₀ + 1 ∧ q 2 ∈ Icc (η / 4) 2}
  have hB : IsCompact B := by
    refine (isCompact_box ![-(R₀ + 1), -(R₀ + 1), η / 4] ![R₀ + 1, R₀ + 1, 2]).of_isClosed_subset
      ?_ fun p hp i => ?_
    · exact (isClosed_le planePart.continuous.norm continuous_const).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
    · have h0 := (PiLp.norm_apply_le (planePart p) 0).trans hp.1
      have h1 := (PiLp.norm_apply_le (planePart p) 1).trans hp.1
      simp only [Real.norm_eq_abs, planePart_apply_zero, planePart_apply_one, abs_le] at h0 h1
      fin_cases i <;> constructor <;> simp <;> linarith [hp.2.1, hp.2.2]
  obtain ⟨U, hU, -, hUK⟩ := exists_blend (Diffeomorph.refl (𝓡 3) E3 ∞) 2 (ρ := ρ)
    (hβs.comp (planePart.contDiff.norm_sq ℝ))
    (fun q => hβ _) (fun q s => by simp [hρ, map_add, map_smul, show planePart
      (EuclideanSpace.single 2 1 : E3) = 0 by ext i; fin_cases i <;> simp])
    φ₂.symm.contMDiff.contDiff hgd hB fun q hq hfq => by
      refine ⟨not_lt.1 fun h => hq (hβ0 _ (Or.inr (by
        nlinarith [norm_nonneg (planePart q)]))), ?_⟩
      by_contra hh
      simp only [mem_Icc, not_and_or, not_le] at hh
      exact hfq (hg2 _ (hh.imp le_of_lt le_of_lt))
  have hUz : ∀ p : E3, U p =
      p + (ρ p * (φ₂.symm (p 2) - p 2)) • EuclideanSpace.single 2 1 := hU
  have hUoff : ∀ p ∉ B, U p = p := fun p hp => hUK p fun ⟨q, hq, e⟩ => hp (e ▸ hq)
  have hU2 : ∀ p : E3, U (vertical φ₂ p) 2 = φ₂ (p 2) + ρ p * (p 2 - φ₂ (p 2)) := fun p => by
    have hρv : ρ (vertical φ₂ p) = ρ p := by simp [hρ]
    rw [hUz, hρv]
    simp [vertical_apply]
  have hUplane : ∀ p : E3, planePart (U p) = planePart p := fun p => by
    rw [hUz]
    ext i; fin_cases i <;> simp
  -- the collapse
  have hN' : IsOpen (S ⁻¹' N) := hN.preimage S.continuous
  obtain ⟨Γ, KΓ, hKΓ, hKΓh, hΓfix, -, hΓarch, hΓmain⟩ := exists_collapse hN'
    (fun h hh => hScore _ ⟨h, hh, rfl⟩) hSN (R₀ + 1) (η := 4 * η) (by positivity) (by linarith)
  set A := U.trans (Γ.trans S) with hA
  set K := B ∪ (KΓ ∪ KS)
  have hK : IsCompact K := hB.union (hKΓ.union hKS)
  obtain ⟨M, hM⟩ := (hK.image planePart.continuous).isBounded.exists_norm_le
  have hKh : ∀ p ∈ K, p 2 ∈ Icc (η / 4) moveTop := by
    rintro p (hp | hp | hp)
    · exact ⟨hp.2.1, hp.2.2.trans (by linarith)⟩
    · exact ⟨le_trans (by linarith) (hKΓh p hp).1, (hKΓh p hp).2.trans (by linarith)⟩
    · exact ⟨le_trans (by linarith) (hKSh p hp).1, (hKSh p hp).2⟩
  have hQ : ∀ p, A (vertical (φ₁.trans φ₂) p) = S (Γ (U (vertical φ₂ (vertical φ₁ p)))) :=
      fun p => by
    have e : vertical (φ₁.trans φ₂) p = vertical φ₂ (vertical φ₁ p) := by
      ext i; fin_cases i <;> simp [vertical_apply]
    rw [e]
    rfl
  have hSlow : ∀ p : E3, p 2 < 3 / 5 → S p = p := fun p hp => hSfix p fun h => by
    linarith [(hKSh p h).1]
  refine ⟨max M R₀, A, K, hK, fun p hp => ⟨hKh p hp, (hM _ ⟨p, hp, rfl⟩).trans (le_max_left _ _)⟩,
    fun p hp => ?_, fun b hb => (hR₀b b hb).le.trans (le_max_right _ _), fun p hp => ?_,
    fun p hp => ?_, fun b => ?_⟩
  · simp only [K, mem_union, not_or] at hp
    simp [A, hUoff p hp.1, hΓfix p hp.2.1, hSfix p hp.2.2]
  · rw [hQ]
    set p₁ := vertical φ₁ p
    have h1 : p₁ 2 ≤ 1 := by simp [p₁, vertical_apply, hfc₁ _ hp]
    have hz : φ₂ (p₁ 2) ≤ η / 2 := hfc₂ _ h1
    set x := U (vertical φ₂ p₁)
    have hρ01 := hβ (‖planePart p₁‖ ^ 2)
    have hx1 : x 2 ≤ 1 := by
      rw [show x 2 = _ from hU2 p₁]
      show φ₂ (p₁ 2) + β _ * _ ≤ 1
      nlinarith [hρ01.1, hρ01.2]
    rcases le_or_gt ‖planePart x‖ (R₀ + 1) with hd | hd
    · rcases hΓmain x hd hx1 with h | h
      · exact Or.inl h
      · refine Or.inr ?_
        rw [hSlow _ (by linarith)]
        exact h
    · have hρ0 : ρ p₁ = 0 := by
        have e : planePart x = planePart p₁ := by
          simp only [x]
          rw [hUplane, planePart_vertical]
        rw [e] at hd
        exact hβ0 _ (Or.inr (by nlinarith [norm_nonneg (planePart p₁)]))
      have hx : x 2 = φ₂ (p₁ 2) := by rw [show x 2 = _ from hU2 p₁, hρ0]; ring
      refine Or.inr ?_
      rw [hΓfix x fun h => by linarith [(hKΓh x h).1], hSlow x (by linarith), hx]
      linarith
  · rw [hQ]
    have e : vertical φ₁ p = p := by
      ext i; fin_cases i <;>
        simp [vertical_apply, hfix₁ _ (Or.inl (show p 2 ≤ 19 / 20 by linarith))]
    rw [e]
    set x := U (vertical φ₂ p)
    have hx : x 2 ≤ η := by
      rw [show x 2 = _ from hU2 p]
      have h2 : φ₂ (p 2) ≤ η / 2 := hfc₂ _ (by linarith)
      show φ₂ (p 2) + β _ * _ ≤ η
      nlinarith [(hβ (‖planePart p‖ ^ 2)).1, (hβ (‖planePart p‖ ^ 2)).2]
    rwa [hΓfix x fun h => by linarith [(hKΓh x h).1], hSlow x (by linarith)]
  · obtain ⟨b₁, hb₁⟩ := exists_arch_eq_vertical φ₁ hm₁ hfix₁ b
    -- near a point of the arch the second squeeze is given back
    have hid : ∀ᶠ p in 𝓝 (arch b₁), U (vertical φ₂ p) = p := by
      by_cases hr : arch b₁ 2 ≤ longTop
      · have hc : Continuous fun p : E3 => ‖planePart p‖ := planePart.continuous.norm
        filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds (hR₀b b₁ hr))] with p hp
        have h1 : ρ p = 1 := hβ1 _ ⟨by nlinarith [sq_nonneg ‖planePart p‖],
          pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hp) 2⟩
        refine ext_planePart ((hUplane _).trans (planePart_vertical _ _)) ?_
        rw [hU2, h1]
        ring
      · have hgt : 2 < arch b₁ 2 := by linarith [moveTop_lt_longTop]
        filter_upwards
          [((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt).eventually
          (Ioi_mem_nhds hgt)] with p hp
        refine ext_planePart ((hUplane _).trans (planePart_vertical _ _)) ?_
        rw [hU2, hfix₂ (p 2) (Or.inr (le_of_lt (show 2 < p 2 from hp)))]
        ring
    set g₂ : E3 → E3 := fun p => U (vertical φ₂ p)
    have hgb : g₂ (arch b₁) = arch b₁ := hid.self_of_nhds
    have hΓb : Γ (arch b₁) = arch b₁ := (hΓarch b₁).self_of_nhds
    have hall : A (vertical (φ₁.trans φ₂) (arch b)) = S (arch b₁) := by
      rw [hQ, hb₁, show U (vertical φ₂ (arch b₁)) = arch b₁ from hgb, hΓb]
    obtain ⟨⟨b', hb'⟩, hSd⟩ := hSarch b₁
    refine ⟨⟨b', hall.trans hb'⟩, ?_⟩
    have hd : ∀ (g : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (x : E3), DifferentiableAt ℝ g x := fun g x =>
      g.contDiff.differentiable (by simp) x
    have hloc : (⇑A ∘ vertical (φ₁.trans φ₂)) =ᶠ[𝓝 (arch b)] ⇑S ∘ vertical φ₁ := by
      have hv : Tendsto (vertical φ₁) (𝓝 (arch b)) (𝓝 (arch b₁)) :=
        hb₁ ▸ (vertical φ₁).continuous.continuousAt
      filter_upwards [hv.eventually hid, hv.eventually (hΓarch b₁)] with p h1 h2
      show A (vertical (φ₁.trans φ₂) p) = S (vertical φ₁ p)
      rw [hQ, h1, h2]
    rw [hloc.fderiv_eq, fderiv_comp _ (hd _ _) (hd _ _), ContinuousLinearMap.comp_apply,
      fderiv_vertical_acrossDir, hb₁]
    exact hSd

end FieldTheoryResults.DGGPR

end
