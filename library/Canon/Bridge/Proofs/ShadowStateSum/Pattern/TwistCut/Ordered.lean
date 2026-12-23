/-
Motions of four discs in which one strand passes below the other three.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.Bottom

/-!
# One strand below three

Paths of four points of the plane in which the first three keep their order from the left and the
last is below each of them whenever it is on its vertical are homotopic with fixed ends: lowering
the last and raising the others keeps this, and where the last is below all three the condition is
convex.  So their disc motions have ends isotopic translating small discs.

## Main definitions

* `Canon.CraneYetter.IsBelowThree`: the condition on a position;
* `Canon.CraneYetter.slotCentre`: the centres of the slots in thousandths.

## Main results

* `Canon.CraneYetter.smallIsotopic_of_belowThree`: the ends are isotopic.
-/

open Set Function unitInterval
open BordismPresentation.GenusZero

noncomputable section

namespace Canon.CraneYetter

/-- The centre of a slot in the plane of the bottoms, in thousandths. -/
def slotCentre (m : Fin 4) : ℂ :=
  ⟨1000 * (strandPlace m).1, 1000 * (strandPlace m).2⟩

/-- The first three points are in order from the left, and the last is below each of them that is
on its vertical. -/
structure IsBelowThree (c : Fin 4 → ℂ) : Prop where
  order₀ : (c 0).re < (c 1).re
  order₁ : (c 1).re < (c 2).re
  below : ∀ i ≠ 3, (c 3).re = (c i).re → (c 3).im < (c i).im

theorem IsBelowThree.injective {c : Fin 4 → ℂ} (h : IsBelowThree c) : Injective c := by
  intro i j e
  have h1 := congrArg Complex.re e
  have h2 := congrArg Complex.im e
  have := h.order₀
  have := h.order₁
  by_contra hne
  rcases eq_or_ne i 3 with rfl | hi
  · exact (h.below j (Ne.symm hne) h1).ne h2
  rcases eq_or_ne j 3 with rfl | hj
  · exact (h.below i hi h1.symm).ne h2.symm
  fin_cases i <;> fin_cases j <;> simp at hne hi hj h1 <;> linarith

theorem slotCentre_injective : Injective fun m => (slotCentre m).re := by
  intro i j e
  fin_cases i <;> fin_cases j <;> simp [slotCentre, strandPlace] at e ⊢ <;> norm_num at e

/-- The sign of the push of a point. -/
private def pushSign (i : Fin 4) : ℝ :=
  if i = 3 then -1 else 1

/-- The push at a time: none at the ends, all in the middle third. -/
private def pushShare (t : ℝ) : ℝ :=
  min (unitClamp (3 * t)) (unitClamp (3 - 3 * t))

/-- A path with the last point pushed down and the others up, held at the ends. -/
private def pushed (c : I → Fin 4 → ℂ) (α : ℝ) (t : I) (i : Fin 4) : ℂ :=
  c (projIcc 0 1 zero_le_one ((1 - α) * t + α * (3 * t - 1))) i +
    ((α * pushShare t * (3000 * pushSign i) : ℝ) : ℂ) * Complex.I

/-- The middle path of the homotopy. -/
private def mixed (c c' : I → Fin 4 → ℂ) (u t : I) (i : Fin 4) : ℂ :=
  ((1 - unitClamp (3 * u - 1) : ℝ) : ℂ) *
      pushed c (min (unitClamp (3 * u)) (unitClamp (3 - 3 * u))) t i +
    ((unitClamp (3 * u - 1) : ℝ) : ℂ) *
      pushed c' (min (unitClamp (3 * u)) (unitClamp (3 - 3 * u))) t i

private theorem pushShare_ends : pushShare 0 = 0 ∧ pushShare 1 = 0 := by
  simp [pushShare, unitClamp_of_nonpos, unitClamp_of_one_le]

private theorem pushShare_mem (t : ℝ) : pushShare t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min (unitClamp_mem _).1 (unitClamp_mem _).1,
    (min_le_left _ _).trans (unitClamp_mem _).2⟩

private theorem share_mem (u : ℝ) :
    min (unitClamp (3 * u)) (unitClamp (3 - 3 * u)) ∈ Icc (0 : ℝ) 1 :=
  pushShare_mem u

variable {c c' : I → Fin 4 → ℂ}

private theorem isBelowThree_pushed (h : ∀ t, IsBelowThree (c t)) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (t : I) : IsBelowThree (pushed c α t) := by
  obtain ⟨h0, h1, h2⟩ := h (projIcc 0 1 zero_le_one ((1 - α) * t + α * (3 * t - 1)))
  refine ⟨by simpa [pushed] using h0, by simpa [pushed] using h1, fun i hi e => ?_⟩
  have hlt := h2 i hi (by simpa [pushed] using e)
  have hsign : 0 ≤ α * pushShare t * 3000 :=
    mul_nonneg (mul_nonneg hα.1 (pushShare_mem _).1) (by norm_num)
  simp [pushed, pushSign, hi]
  linarith

/-- **One strand below three.** Motions along two such paths with the same ends have ends isotopic
translating small discs. -/
theorem smallIsotopic_of_belowThree {F F' : I → ℂ ≃ₜ ℂ} {d d' : ℝ}
    (hF : IsDiscMotion 20000 d c F) (hF' : IsDiscMotion 20000 d' c' F') (hd : 0 < d)
    (hd' : 0 < d') (hc : Continuous c) (hc' : Continuous c') (h : ∀ t, IsBelowThree (c t))
    (h' : ∀ t, IsBelowThree (c' t)) (hb : ∀ t i, ‖c t i‖ ≤ 2500) (hb' : ∀ t i, ‖c' t i‖ ≤ 2500)
    {perm : Equiv.Perm (Fin 4)} (h0 : ∀ i, c 0 i = slotCentre i ∧ c' 0 i = slotCentre i)
    (h1 : ∀ i, c 1 i = slotCentre (perm i) ∧ c' 1 i = slotCentre (perm i)) :
    SmallIsotopic slotCentre 20000 (F 1) (F' 1) := by
  have ends : ∀ c₀ : I → Fin 4 → ℂ, ∀ α ∈ Icc (0 : ℝ) 1, ∀ i,
      pushed c₀ α 0 i = c₀ 0 i ∧ pushed c₀ α 1 i = c₀ 1 i := fun c₀ α hα i => by
    constructor
    · simp only [pushed, show ((0 : I) : ℝ) = 0 from rfl, pushShare_ends.1]
      rw [projIcc_of_le_left _ (by linarith [hα.1])]
      simp
    · simp only [pushed, show ((1 : I) : ℝ) = 1 from rfl, pushShare_ends.2]
      rw [projIcc_of_right_le _ (by linarith [hα.1])]
      simp
  have hleft : ∀ t, mixed c c' 0 t = c t := fun t => by
    funext i
    simp [mixed, pushed, unitClamp_of_nonpos, unitClamp_of_one_le,
      show (1 : ℝ) ≤ 3 by norm_num, projIcc_val]
  have hright : ∀ t, mixed c c' 1 t = c' t := fun t => by
    funext i
    simp [mixed, pushed, unitClamp_of_nonpos, unitClamp_of_one_le,
      show (1 : ℝ) ≤ 3 - 1 by norm_num, projIcc_val]
  have hgood : ∀ u t, IsBelowThree (mixed c c' u t) := by
    intro u t
    rcases le_or_gt (3 * (u : ℝ) - 1) 0 with e | e
    · have : mixed c c' u t = pushed c (min (unitClamp (3 * u)) (unitClamp (3 - 3 * u))) t := by
        funext i; simp [mixed, unitClamp_of_nonpos e]
      rw [this]; exact isBelowThree_pushed h (share_mem _) t
    rcases le_or_gt 1 (3 * (u : ℝ) - 1) with e' | e'
    · have : mixed c c' u t = pushed c' (min (unitClamp (3 * u)) (unitClamp (3 - 3 * u))) t := by
        funext i; simp [mixed, unitClamp_of_one_le e']
      rw [this]; exact isBelowThree_pushed h' (share_mem _) t
    set μ := unitClamp (3 * (u : ℝ) - 1)
    obtain ⟨μ0, μ1⟩ : μ ∈ Icc (0 : ℝ) 1 := unitClamp_mem _
    have eα : min (unitClamp (3 * (u : ℝ))) (unitClamp (3 - 3 * u)) = 1 := by
      rw [unitClamp_of_one_le (by linarith), unitClamp_of_one_le (by linarith), min_self]
    set τ := projIcc (0 : ℝ) 1 zero_le_one (3 * (t : ℝ) - 1)
    have em : ∀ i, mixed c c' u t i = ((1 - μ : ℝ) : ℂ) * c τ i + (μ : ℂ) * c' τ i +
        ((pushShare t * (3000 * pushSign i) : ℝ) : ℂ) * Complex.I := fun i => by
      simp only [mixed, pushed, eα, τ, μ, sub_self, zero_mul, zero_add, one_mul]
      push_cast
      ring
    obtain ⟨a0, a1, a2⟩ := h τ
    obtain ⟨b0, b1, b2⟩ := h' τ
    have lt : ∀ {x y x' y' : ℝ}, x < y → x' < y' →
        (1 - μ) * x + μ * x' < (1 - μ) * y + μ * y' := fun {x y x' y'} e₁ e₂ => by
      rcases μ0.eq_or_lt with e₀ | e₀
      · rw [← e₀]; linarith
      · have := mul_lt_mul_of_pos_left e₂ e₀
        have := mul_le_mul_of_nonneg_left e₁.le (sub_nonneg.2 μ1)
        linarith
    refine ⟨by simpa [em] using lt a0 b0, by simpa [em] using lt a1 b1, fun i hi hre => ?_⟩
    simp only [em, pushSign, hi, if_false, if_true, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
      add_zero, mul_one]
    rcases le_or_gt (3 * (t : ℝ) - 1) 0 with ht | ht
    · exfalso
      have hτ : τ = 0 := projIcc_of_le_left _ ht
      simp [em, hτ, h0] at hre
      exact hi (slotCentre_injective
        (show (slotCentre i).re = (slotCentre 3).re by linarith))
    rcases le_or_gt 1 (3 * (t : ℝ) - 1) with ht' | ht'
    · exfalso
      have hτ : τ = 1 := projIcc_of_right_le _ ht'
      simp [em, hτ, h1] at hre
      exact hi (perm.injective (slotCentre_injective
        (show (slotCentre (perm i)).re = (slotCentre (perm 3)).re by linarith)))
    have es : pushShare t = 1 := by
      rw [pushShare, unitClamp_of_one_le (by linarith), unitClamp_of_one_le (by linarith),
        min_self]
    rw [es]
    have bd : ∀ k, |(c τ k).im| ≤ 2500 ∧ |(c' τ k).im| ≤ 2500 := fun k =>
      ⟨(Complex.abs_im_le_norm _).trans (hb τ k), (Complex.abs_im_le_norm _).trans (hb' τ k)⟩
    obtain ⟨⟨-, p3⟩, ⟨-, q3⟩⟩ := And.intro (abs_le.1 (bd 3).1) (abs_le.1 (bd 3).2)
    obtain ⟨⟨p, -⟩, ⟨q, -⟩⟩ := And.intro (abs_le.1 (bd i).1) (abs_le.1 (bd i).2)
    nlinarith [mul_le_mul_of_nonneg_left p3 (sub_nonneg.2 μ1), mul_le_mul_of_nonneg_left q3 μ0,
      mul_le_mul_of_nonneg_left p (sub_nonneg.2 μ1), mul_le_mul_of_nonneg_left q μ0]
  have hnorm : ∀ (c₀ : I → Fin 4 → ℂ), (∀ t i, ‖c₀ t i‖ ≤ 2500) → ∀ α ∈ Icc (0 : ℝ) 1, ∀ t i,
      ‖pushed c₀ α t i‖ ≤ 6000 := fun c₀ hb₀ α hα t i => by
    refine (norm_add_le _ _).trans ?_
    have hsign : |pushSign i| = 1 := by rw [pushSign]; split_ifs <;> simp
    have h3 := pushShare_mem (t : ℝ)
    have := mul_le_one₀ hα.2 h3.1 h3.2
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_mul, hsign, abs_of_nonneg hα.1, abs_of_nonneg h3.1,
      abs_of_pos (by norm_num : (0 : ℝ) < 3000)]
    linarith [hb₀ (projIcc 0 1 zero_le_one ((1 - α) * t + α * (3 * t - 1))) i]
  refine IsDiscMotion.smallIsotopic_of_homotopy (α := 1) (β := perm) (fun u t => mixed c c' u t) ?_
    (fun u t => (hgood u t).injective) (fun u t i => ?_) (fun u i => ?_) (fun u i => ?_)
    ?_ ?_ hd hd'
  · refine continuous_pi fun i => ?_
    have hcc : ∀ c₀ : I → Fin 4 → ℂ, Continuous c₀ → Continuous fun q : I × I =>
        pushed c₀ (min (unitClamp (3 * q.1)) (unitClamp (3 - 3 * q.1))) q.2 i := fun c₀ h₀ => by
      unfold pushed pushShare
      exact ((continuous_apply i).comp (h₀.comp (continuous_projIcc.comp (by fun_prop)))).add
        (by fun_prop)
    exact ((by fun_prop : Continuous fun q : I × I =>
      ((1 - unitClamp (3 * q.1 - 1) : ℝ) : ℂ)).mul (hcc c hc)).add
      ((by fun_prop : Continuous fun q : I × I =>
        ((unitClamp (3 * q.1 - 1) : ℝ) : ℂ)).mul (hcc c' hc'))
  · refine lt_of_le_of_lt (norm_add_le _ _) ?_
    obtain ⟨μ0, μ1⟩ := unitClamp_mem (3 * (u : ℝ) - 1)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg μ0, abs_of_nonneg (sub_nonneg.2 μ1)]
    nlinarith [mul_le_mul_of_nonneg_left (hnorm c hb _ (share_mem u) t i) (sub_nonneg.2 μ1),
      mul_le_mul_of_nonneg_left (hnorm c' hb' _ (share_mem u) t i) μ0]
  · simp only [mixed, ends _ _ (share_mem u), (h0 i).1, (h0 i).2, Equiv.Perm.one_apply]
    push_cast; ring
  · simp only [mixed, ends _ _ (share_mem u), (h1 i).1, (h1 i).2]
    push_cast; ring
  · rwa [show (fun t => mixed c c' 0 t) = c from funext hleft]
  · rwa [show (fun t => mixed c c' 1 t) = c' from funext hright]

end Canon.CraneYetter

end
