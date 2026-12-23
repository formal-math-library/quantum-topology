/-
The loop of swung arcs and paths in a space of positions.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.TurnedGraphs
import Canon.Lemmas.Lasagna.DiffeoIsotopy.FamilyIsotopy

/-!
# The loop of swung arcs

The arc is raised, swung to the other side at height one, lowered to height minus one when half
the turn is over, swung back and raised again.  The loop never points against the direction of
the full turn.  A piece of a path in a space of positions is isotopic to the straight one.

## Main results

* `FloerLinks.Sweep.swingLoop`: the loop, with `one_le_norm_swingLoop` and
  `swingLoop_ne_opposite`.
* `FloerLinks.Sweep.isIsotopic_alongTo_comp`: pieces of paths of positions.
-/

noncomputable section

open Knot Set
open FloerLinks.SphereLoops
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

/-- The real part: one, then minus one from `1 / 3` to `2 / 3`, then one again. -/
def loopRe (t : ℝ) : ℝ :=
  1 - 2 * Real.smoothTransition (6 * t - 1) + 2 * Real.smoothTransition (6 * t - 4)

/-- The imaginary part: raised to one, and lowered through zero halfway in the turn. -/
def loopIm (t : ℝ) : ℝ :=
  Real.smoothTransition (9 * t) - 2 * Link.Isotopy.profile t + Real.smoothTransition (9 * t - 8)

/-- The loop of swings. -/
def swingLoop (t : ℝ) : ℂ := ⟨loopRe t, loopIm t⟩

open Real.smoothTransition (zero_of_nonpos one_of_one_le)

/-- Until `1 / 6` the real part is one. -/
theorem loopRe_of_le {t : ℝ} (ht : t ≤ 1 / 6) : loopRe t = 1 := by
  simp [loopRe, zero_of_nonpos (show 6 * t - 1 ≤ 0 by linarith),
    zero_of_nonpos (show 6 * t - 4 ≤ 0 by linarith)]

/-- From `5 / 6` on it is one again. -/
theorem loopRe_of_ge {t : ℝ} (ht : 5 / 6 ≤ t) : loopRe t = 1 := by
  simp [loopRe, one_of_one_le (show 1 ≤ 6 * t - 1 by linarith),
    one_of_one_le (show 1 ≤ 6 * t - 4 by linarith)]

/-- In the middle third it is minus one. -/
theorem loopRe_of_mem {t : ℝ} (ht : t ∈ Icc (1 / 3 : ℝ) (2 / 3)) : loopRe t = -1 := by
  simp [loopRe, one_of_one_le (show 1 ≤ 6 * t - 1 by linarith [ht.1]),
    zero_of_nonpos (show 6 * t - 4 ≤ 0 by linarith [ht.2])]
  norm_num

/-- While the arc is swung over, the height is one. -/
theorem loopIm_of_mem {t : ℝ} (ht : t ∈ Icc (1 / 9 : ℝ) (1 / 3)) : loopIm t = 1 := by
  simp [loopIm, one_of_one_le (show 1 ≤ 9 * t by linarith [ht.1]),
    Link.Isotopy.profile_of_le ht.2, zero_of_nonpos (show 9 * t - 8 ≤ 0 by linarith [ht.2])]

/-- While it is swung back, the height is minus one. -/
theorem loopIm_of_mem' {t : ℝ} (ht : t ∈ Icc (2 / 3 : ℝ) (8 / 9)) : loopIm t = -1 := by
  simp [loopIm, one_of_one_le (show 1 ≤ 9 * t by linarith [ht.1]),
    Link.Isotopy.profile_of_ge ht.1, zero_of_nonpos (show 9 * t - 8 ≤ 0 by linarith [ht.2])]
  norm_num

/-- In the middle third the height falls with the turn. -/
theorem loopIm_of_middle {t : ℝ} (ht : t ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    loopIm t = 1 - 2 * Link.Isotopy.profile t := by
  simp [loopIm, one_of_one_le (show 1 ≤ 9 * t by linarith [ht.1]),
    zero_of_nonpos (show 9 * t - 8 ≤ 0 by linarith [ht.2])]

/-- The loop starts at one. -/
theorem swingLoop_zero : swingLoop 0 = 1 := by
  refine Complex.ext (loopRe_of_le (by norm_num)) ?_
  simp [swingLoop, loopIm, zero_of_nonpos (le_refl (0 : ℝ)),
    Link.Isotopy.profile_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num),
    zero_of_nonpos (show -(8 : ℝ) ≤ 0 by norm_num)]

/-- The loop ends at one. -/
theorem swingLoop_one : swingLoop 1 = 1 := by
  refine Complex.ext (loopRe_of_ge (by norm_num)) ?_
  simp [swingLoop, loopIm, one_of_one_le (show (1 : ℝ) ≤ 9 by norm_num),
    Link.Isotopy.profile_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num),
    one_of_one_le (show (1 : ℝ) ≤ 9 - 8 by norm_num)]
  norm_num

/-- The loop is smooth. -/
theorem contDiff_swingLoop : ContDiff ℝ ∞ swingLoop := by
  have hs : ∀ p q : ℝ, ContDiff ℝ ∞ fun t => Real.smoothTransition (p * t - q) := fun p q =>
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have h9 : ContDiff ℝ ∞ fun t => Real.smoothTransition (9 * t) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    (((contDiff_const.sub (contDiff_const.mul (hs 6 1))).add
      (contDiff_const.mul (hs 6 4))).prodMk
      ((h9.sub (contDiff_const.mul Link.Isotopy.contDiff_profile)).add (hs 9 8)))

/-- The loop stays outside the open unit disc. -/
theorem one_le_norm_swingLoop (t : ℝ) : 1 ≤ ‖swingLoop t‖ := by
  have h : |loopRe t| = 1 ∨ |loopIm t| = 1 := by
    rcases le_total t (1 / 6) with h1 | h1
    · exact .inl (by simp [loopRe_of_le h1])
    rcases le_total t (1 / 3) with h2 | h2
    · exact .inr (by simp [loopIm_of_mem ⟨by linarith, h2⟩])
    rcases le_total t (2 / 3) with h3 | h3
    · exact .inl (by simp [loopRe_of_mem ⟨h2, h3⟩])
    rcases le_total t (5 / 6) with h4 | h4
    · exact .inr (by simp [loopIm_of_mem' ⟨h3, by linarith⟩])
    · exact .inl (by simp [loopRe_of_ge h4])
  rcases h with h | h
  · exact h ▸ Complex.abs_re_le_norm (swingLoop t)
  · exact h ▸ Complex.abs_im_le_norm (swingLoop t)

/-- **The loop never points against the full turn.** -/
theorem swingLoop_ne_opposite (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    swingLoop t ≠ -(s • turnDirection t) := by
  intro e
  have hre : loopRe t = -(s * (turnDirection t).re) := by
    simpa [swingLoop] using congrArg Complex.re e
  have him : loopIm t = -(s * (turnDirection t).im) := by
    simpa [swingLoop] using congrArg Complex.im e
  rcases le_total t (1 / 3) with h | h
  · rw [turnDirection_of_le h] at hre him
    simp only [Complex.one_re, Complex.one_im, mul_one, mul_zero, neg_zero] at hre him
    rcases le_total t (1 / 6) with h' | h'
    · linarith [loopRe_of_le h']
    · linarith [loopIm_of_mem ⟨by linarith, h⟩]
  rcases le_total (2 / 3) t with h₂ | h₂
  · rw [turnDirection_of_ge h₂] at hre him
    simp only [Complex.one_re, Complex.one_im, mul_one, mul_zero, neg_zero] at hre him
    rcases le_total (5 / 6) t with h' | h'
    · linarith [loopRe_of_ge h']
    · linarith [loopIm_of_mem' ⟨h₂, by linarith⟩]
  rw [loopRe_of_mem ⟨h, h₂⟩] at hre
  rw [loopIm_of_middle ⟨h, h₂⟩] at him
  obtain ⟨hp0, hp1⟩ := Link.Isotopy.profile_mem_Icc t
  set p := Link.Isotopy.profile t
  have hre' : (turnDirection t).re = Real.cos (2 * Real.pi * p) := rfl
  have him' : (turnDirection t).im = Real.sin (2 * Real.pi * p) := rfl
  have hcos : 0 < Real.cos (2 * Real.pi * p) := by
    rw [← hre']
    nlinarith
  rcases lt_trichotomy p (1 / 2) with hp | hp | hp
  · have : 0 ≤ Real.sin (2 * Real.pi * p) := Real.sin_nonneg_of_nonneg_of_le_pi
      (by positivity) (by nlinarith [Real.pi_pos])
    rw [him'] at him
    nlinarith
  · rw [hp, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi] at hcos
    linarith
  · have hsin : Real.sin (2 * Real.pi * p) = -Real.sin (2 * Real.pi * (1 - p)) := by
      rw [show 2 * Real.pi * (1 - p) = 2 * Real.pi - 2 * Real.pi * p by ring, Real.sin_two_pi_sub,
        neg_neg]
    have : 0 ≤ Real.sin (2 * Real.pi * (1 - p)) := Real.sin_nonneg_of_nonneg_of_le_pi
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    rw [him', hsin] at him
    nlinarith

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Q : V → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- **A piece of a path of positions** is isotopic to the straight piece between its ends. -/
theorem isIsotopic_alongTo_comp (hQ : Link.IsLinkFamily Q) {w : ℝ → V} (hw : ContDiff ℝ ∞ w)
    {x y : ℝ} (hx : Q (w x) = L) (hy : Q (w y) = L') :
    (Link.Isotopy.alongTo hQ hx hy).IsIsotopic
      (Link.Isotopy.alongTo (Link.IsLinkFamily.comp hQ hw) (a := x) (b := y) hx hy) := by
  refine Link.Isotopy.isIsotopic_of_paths hQ (η := 1 / 3) (a := w x) (b := w y) (by norm_num)
    (w := fun t => w x + Link.Isotopy.profile t • (w y - w x))
    (w' := fun t => w (x + Link.Isotopy.profile t • (y - x)))
    (contDiff_const.add (Link.Isotopy.contDiff_profile.smul contDiff_const))
    (hw.comp (contDiff_const.add (Link.Isotopy.contDiff_profile.smul contDiff_const)))
    (fun t ht => by simp [Link.Isotopy.profile_of_le ht])
    (fun t ht => by simp [Link.Isotopy.profile_of_le ht])
    (fun t ht => by simp [Link.Isotopy.profile_of_ge (show 2 / 3 ≤ t by linarith)])
    (fun t ht => by simp [Link.Isotopy.profile_of_ge (show 2 / 3 ≤ t by linarith)])
    (fun t => rfl) (fun t => rfl)

/-- **The straight piece** is isotopic to a piece of a path of positions with the same ends. -/
theorem isIsotopic_comp_alongTo (hQ : Link.IsLinkFamily Q) {w : ℝ → V} (hw : ContDiff ℝ ∞ w)
    {x y : ℝ} (hx : Q (w x) = L) (hy : Q (w y) = L') :
    (Link.Isotopy.alongTo (Link.IsLinkFamily.comp hQ hw) (a := x) (b := y) hx hy).IsIsotopic
      (Link.Isotopy.alongTo hQ hx hy) := by
  obtain ⟨F, h₀, h₁, hF⟩ := isIsotopic_alongTo_comp hQ hw hx hy
  refine ⟨fun u => F (1 - u), by simp only [sub_zero, h₁], by simp only [sub_self, h₀],
    fun j => ?_⟩
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) ∞ fun p : ℝ × ℝ × ℝ => ((1 : ℝ) - p.1, p.2) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  exact (hF j).comp hc

end FloerLinks.Sweep
