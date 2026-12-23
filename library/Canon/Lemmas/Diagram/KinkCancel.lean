/-
Two opposite kinks on a straight spot of a diagram cancel without a first Reidemeister move.
-/
import Canon.Lemmas.Diagram.FlatSpot
import Canon.Lemmas.Diagram.LiftedHomotopy

/-!
# Cancellation of two opposite kinks

Two standard kinks inserted one after the other into a knot, with opposite turning senses and the
same passage (both first above, or both first below), can be removed together by isotopies of the
plane and second and third Reidemeister moves: this is Whitney's trick, the step of the framed
Reidemeister theorem that shows that the kinks of the four types act on the classes of diagrams by
the powers of one permutation.

The two kinks are inserted on a spot where the diagram runs along a line at constant speed, at
the same distance before and after the middle of the spot and with the same size.  The arc with
the two kinks is then symmetric under the reflection in the middle point, so that the total
turning of its tangent vanishes, as it does for the straight arc; Whitney's trick for diagrams
(`Diagram.RegularHomotopy.framedReidemeisterEquivalent_of_eq_off_arc`) applies.

## Main results

* `Diagram.KinkCancel.integral_turning_eq_zero_of_symm`: the tangent of an arc which is symmetric
  under a point reflection has total turning zero.
* `Diagram.KinkCancel.doubleKink_flat`, `Diagram.KinkCancel.doubleKink_flat_symm`: the curve with
  two kinks on a straight spot in the coordinates of the line, and its symmetry.
* `Diagram.KinkCancel.framedReidemeisterEquivalent_of_isKinkedAt_of_flat`: two opposite kinks on
  a straight spot cancel.
* `Diagram.KinkCancel.exists_doubleKink_of_flat`: the two kinks exist, with one admissible size.
* `Diagram.KinkCancel.exists_curled_cancel_of_flat`: for a knot diagram with a straight spot, in
  terms of the relation `Diagram.PlaneDiagram.Curled`.
* `Diagram.KinkCancel.exists_curled_cancel`: for every knot diagram, after an isotopy of the plane
  that makes a straight spot (`Diagram.PlaneDiagram.exists_numberedIsotopic_flat`).
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter intervalIntegral

namespace Diagram

namespace KinkCancel

variable {n : ℕ}

/-- The total turning of the tangent of a plane arc which is symmetric under the reflection in a
point `q` of the plane, with the parameter reflected in `c`, vanishes on parameter intervals
symmetric about `c`: the two halves turn in opposite senses. -/
theorem integral_turning_eq_zero_of_symm {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c w w' : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hw0 : 0 ≤ w) (hw : w < w')
    (hsym : ∀ t ∈ Ioo (c - w') (c + w'), γ (2 * c - t) = (2 : ℝ) • q - γ t) :
    ∫ t in (c - w)..(c + w), planeDet (deriv γ t) (deriv (deriv γ) t) / ‖deriv γ t‖ ^ 2 = 0 := by
  have hopen : ∀ t ∈ Ioo (c - w') (c + w'), Ioo (c - w') (c + w') ∈ 𝓝 t := fun t ht =>
    isOpen_Ioo.mem_nhds ht
  have h1 : ∀ t ∈ Ioo (c - w') (c + w'), deriv γ (2 * c - t) = deriv γ t := by
    intro t ht
    have e : γ =ᶠ[𝓝 t] fun s => (2 : ℝ) • q - γ (2 * c - s) := by
      filter_upwards [hopen t ht] with s hs
      rw [hsym s hs]
      simp
    rw [e.deriv_eq, deriv_const_sub, deriv_comp_const_sub, neg_neg]
  have h2 : ∀ t ∈ Ioo (c - w') (c + w'), deriv (deriv γ) (2 * c - t) = -deriv (deriv γ) t := by
    intro t ht
    have e : deriv γ =ᶠ[𝓝 t] fun s => deriv γ (2 * c - s) := by
      filter_upwards [hopen t ht] with s hs
      rw [h1 s hs]
    rw [e.deriv_eq, deriv_comp_const_sub, neg_neg]
  have h3 : ∫ t in (c - w)..(c + w), planeDet (deriv γ (2 * c - t))
        (deriv (deriv γ) (2 * c - t)) / ‖deriv γ (2 * c - t)‖ ^ 2 =
      ∫ t in (c - w)..(c + w), planeDet (deriv γ t) (deriv (deriv γ) t) / ‖deriv γ t‖ ^ 2 := by
    rw [intervalIntegral.integral_comp_sub_left
      (fun t => planeDet (deriv γ t) (deriv (deriv γ) t) / ‖deriv γ t‖ ^ 2) (2 * c)]
    congr 1 <;> ring
  have h4 : ∫ t in (c - w)..(c + w), planeDet (deriv γ (2 * c - t))
        (deriv (deriv γ) (2 * c - t)) / ‖deriv γ (2 * c - t)‖ ^ 2 =
      ∫ t in (c - w)..(c + w),
        -(planeDet (deriv γ t) (deriv (deriv γ) t) / ‖deriv γ t‖ ^ 2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    have ht' : t ∈ Ioo (c - w') (c + w') := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [h1 t ht', h2 t ht', planeDet, PiLp.neg_apply]
    ring
  rw [intervalIntegral.integral_neg] at h4
  linarith [h3, h4]

/-- The velocity of a plane curve on an open set of parameters where it runs along a line at
constant speed. -/
theorem deriv_eq_of_affine {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} (hs : IsOpen s)
    {p v : EuclideanSpace ℝ (Fin 2)} {l₀ : ℝ} (h : ∀ t ∈ s, γ t = p + (t - l₀) • v) {t : ℝ}
    (ht : t ∈ s) : deriv γ t = v := by
  have e : γ =ᶠ[𝓝 t] fun t => p + (t - l₀) • v := by
    filter_upwards [hs.mem_nhds ht] with s hs' using h s hs'
  rw [e.deriv_eq]
  have h1 : HasDerivAt (fun t : ℝ => p + (t - l₀) • v) v t := by
    have h2 := (((hasDerivAt_id t).sub_const l₀).smul_const v).const_add p
    simpa using h2
  exact h1.deriv

/-- The acceleration of a plane curve vanishes on an open set of parameters where it runs along a
line at constant speed. -/
theorem deriv_deriv_eq_zero_of_affine {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ}
    (hs : IsOpen s) {p v : EuclideanSpace ℝ (Fin 2)} {l₀ : ℝ}
    (h : ∀ t ∈ s, γ t = p + (t - l₀) • v) {t : ℝ} (ht : t ∈ s) : deriv (deriv γ) t = 0 := by
  have e : deriv γ =ᶠ[𝓝 t] fun _ => v := by
    filter_upwards [hs.mem_nhds ht] with s hs' using deriv_eq_of_affine hs h hs'
  rw [e.deriv_eq, deriv_const]

/-- The tangent of a plane arc which runs along a line at constant speed does not turn. -/
theorem integral_turning_eq_zero_of_affine {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b a' b' : ℝ}
    (ha : a' < a) (hab : a ≤ b) (hb : b < b') {p v : EuclideanSpace ℝ (Fin 2)} {l₀ : ℝ}
    (h : ∀ t ∈ Ioo a' b', γ t = p + (t - l₀) • v) :
    ∫ t in a..b, planeDet (deriv γ t) (deriv (deriv γ) t) / ‖deriv γ t‖ ^ 2 = 0 := by
  rw [← intervalIntegral.integral_zero (a := a) (b := b) (μ := volume)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  have ht' : t ∈ Ioo a' b' := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simp [deriv_deriv_eq_zero_of_affine isOpen_Ioo h ht', planeDet]

/-- **Two kinks on a straight spot.**  Let the plane curve `P₀` run along a line at constant
speed for the parameters within `δ` of `l₀`, let `P₁` be `P₀` with the profile of a kink of size
`ε` and side `h` inserted at `l`, and `P₂` be `P₁` with the profile of a kink of size `ε` and
side `h'` inserted at `l'`, the two places being at least `10 ε` apart.  Then near `l₀` the curve
`P₂` is given by the two profiles in the coordinates of the line. -/
theorem doubleKink_flat {P₀ P₁ P₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {l₀ l l' ε h h' δ : ℝ}
    {p v : EuclideanSpace ℝ (Fin 2)} (hε : 0 < ε) (hδ : δ ≤ Real.pi / 2) (hl : |l - l₀| < δ)
    (hl' : |l' - l₀| + 7 * ε ≤ δ) (hll' : 10 * ε ≤ |l' - l|)
    (hflat : ∀ t, |t - l₀| ≤ δ → P₀ t = p + (t - l₀) • v)
    (h₁ : ∀ t, P₁ t = P₀ (t + -(3 * Real.sin (t - l) * kinkBell ε (t - l))) +
      (ε * h * kinkBell ε (t - l)) •
        (!₂[-(deriv P₀ l 1), deriv P₀ l 0] : EuclideanSpace ℝ (Fin 2)))
    (h₂ : ∀ t, P₂ t = P₁ (t + -(3 * Real.sin (t - l') * kinkBell ε (t - l'))) +
      (ε * h' * kinkBell ε (t - l')) •
        (!₂[-(deriv P₁ l' 1), deriv P₁ l' 0] : EuclideanSpace ℝ (Fin 2)))
    {t : ℝ} (ht : |t - l₀| ≤ δ - 12 * ε) :
    P₂ t = p + (t - l₀ - 3 * Real.sin (t - l) * kinkBell ε (t - l) -
        3 * Real.sin (t - l') * kinkBell ε (t - l')) • v +
      (ε * h * kinkBell ε (t - l) + ε * h' * kinkBell ε (t - l')) •
        (!₂[-(v 1), v 0] : EuclideanSpace ℝ (Fin 2)) := by
  have hpi := Real.pi_pos
  -- the velocity of the plain arc at the first kink
  have hd0 : deriv P₀ l = v :=
    deriv_eq_of_affine (s := Ioo (l₀ - δ) (l₀ + δ)) isOpen_Ioo
      (fun t ht => hflat t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      ⟨by linarith [(abs_lt.1 hl).1], by linarith [(abs_lt.1 hl).2]⟩
  -- the size of the shift along the curve
  have hshift : ∀ y : ℝ, |y| ≤ Real.pi → kinkBell ε y ≠ 0 →
      |3 * Real.sin y * kinkBell ε y| ≤ 6 * ε := by
    intro y hy h0
    have h1 := abs_lt_of_kinkBell_ne_zero hε h0 hy
    rw [abs_mul, abs_mul, abs_of_nonneg (kinkBell_nonneg ε y),
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h3 := Real.abs_sin_le_abs (x := y)
    have h4 := kinkBell_le_one ε y
    have h5 := kinkBell_nonneg ε y
    have h7 : |Real.sin y| * kinkBell ε y ≤ |y| * 1 := mul_le_mul h3 h4 h5 (abs_nonneg y)
    linarith
  -- the arc with one kink
  have hP₁ : ∀ s, |s - l₀| ≤ δ - 6 * ε →
      P₁ s = p + (s - l₀ - 3 * Real.sin (s - l) * kinkBell ε (s - l)) • v +
        (ε * h * kinkBell ε (s - l)) • (!₂[-(v 1), v 0] : EuclideanSpace ℝ (Fin 2)) := by
    intro s hs
    rw [h₁ s, hd0]
    have hsl : |s - l| ≤ Real.pi := by
      have := abs_sub_le s l₀ l
      rw [abs_sub_comm l₀ l] at this
      linarith
    by_cases h0 : kinkBell ε (s - l) = 0
    · rw [h0, hflat _ (by simpa using (by linarith : |s - l₀| ≤ δ))]
      simp
    · have h6 := hshift _ hsl h0
      rw [hflat _ (by
        have := abs_add_le (s - l₀) (-(3 * Real.sin (s - l) * kinkBell ε (s - l)))
        rw [abs_neg] at this
        have e : s + -(3 * Real.sin (s - l) * kinkBell ε (s - l)) - l₀ =
          (s - l₀) + -(3 * Real.sin (s - l) * kinkBell ε (s - l)) := by ring
        rw [e]
        linarith)]
      rw [show s + -(3 * Real.sin (s - l) * kinkBell ε (s - l)) - l₀ =
        s - l₀ - 3 * Real.sin (s - l) * kinkBell ε (s - l) by ring]
  -- the velocity of the arc with one kink at the second kink
  have hd1 : deriv P₁ l' = v := by
    refine deriv_eq_of_affine (s := Ioo (l' - ε) (l' + ε)) (p := p) (l₀ := l₀) isOpen_Ioo
      (fun s hs => ?_) ⟨by linarith, by linarith⟩
    have hs1 : |s - l'| < ε := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hs0 : |s - l₀| ≤ δ - 6 * ε := by
      have := abs_sub_le s l' l₀
      linarith
    rw [hP₁ s hs0]
    have hB : kinkBell ε (s - l) = 0 := by
      apply kinkBell_eq_zero hε
      · have := abs_sub_le l' s l
        rw [abs_sub_comm l' s] at this
        linarith
      · have := abs_sub_le s l₀ l
        rw [abs_sub_comm l₀ l] at this
        linarith
    rw [hB]
    simp
  rw [h₂ t, hd1]
  have htl' : |t - l'| ≤ Real.pi := by
    have := abs_sub_le t l₀ l'
    rw [abs_sub_comm l₀ l'] at this
    linarith
  by_cases h0 : kinkBell ε (t - l') = 0
  · rw [h0, show t + -(3 * Real.sin (t - l') * 0) = t by ring, hP₁ t (by linarith)]
    simp
  · have h6 := hshift _ htl' h0
    have h5 := abs_lt_of_kinkBell_ne_zero hε h0 htl'
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = t + -(3 * Real.sin (t - l') * kinkBell ε (t - l')) := ⟨_, rfl⟩
    have hsl' : |s - l'| ≤ 8 * ε := by
      have := abs_add_le (t - l') (-(3 * Real.sin (t - l') * kinkBell ε (t - l')))
      rw [abs_neg] at this
      have e : s - l' = (t - l') + -(3 * Real.sin (t - l') * kinkBell ε (t - l')) := by
        rw [hs]
        ring
      rw [e]
      linarith
    have hs0 : |s - l₀| ≤ δ - 6 * ε := by
      have := abs_add_le (t - l₀) (-(3 * Real.sin (t - l') * kinkBell ε (t - l')))
      rw [abs_neg] at this
      have e : s - l₀ = (t - l₀) + -(3 * Real.sin (t - l') * kinkBell ε (t - l')) := by
        rw [hs]
        ring
      rw [e]
      linarith
    have hBs : kinkBell ε (s - l) = 0 := by
      apply kinkBell_eq_zero hε
      · have := abs_sub_le l' s l
        rw [abs_sub_comm l' s] at this
        linarith
      · have := abs_sub_le s l₀ l
        rw [abs_sub_comm l₀ l] at this
        linarith
    have hBt : kinkBell ε (t - l) = 0 := by
      apply kinkBell_eq_zero hε
      · have := abs_sub_le l' t l
        rw [abs_sub_comm l' t] at this
        linarith
      · have := abs_sub_le t l₀ l
        rw [abs_sub_comm l₀ l] at this
        linarith
    rw [← hs, hP₁ s hs0, hBs, hBt, hs]
    simp only [mul_zero, sub_zero, zero_smul, add_zero, zero_add]
    rw [show t + -(3 * Real.sin (t - l') * kinkBell ε (t - l')) - l₀ =
      t - l₀ - 3 * Real.sin (t - l') * kinkBell ε (t - l') by ring]

/-- **Two opposite kinks on a straight spot are symmetric.**  If the two kinks of
`doubleKink_flat` lie on opposite sides of the line, at the same distance `d` before and after
`l₀`, then the curve with the two kinks is symmetric near `l₀` under the reflection in the point
`p` of parameter `l₀`. -/
theorem doubleKink_flat_symm {P₀ P₁ P₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {l₀ d ε h δ : ℝ}
    {p v : EuclideanSpace ℝ (Fin 2)} (hε : 0 < ε) (hδ : δ ≤ Real.pi / 2) (hd : 5 * ε ≤ d)
    (hdδ : d + 7 * ε ≤ δ) (hflat : ∀ t, |t - l₀| ≤ δ → P₀ t = p + (t - l₀) • v)
    (h₁ : ∀ t, P₁ t = P₀ (t + -(3 * Real.sin (t - (l₀ - d)) * kinkBell ε (t - (l₀ - d)))) +
      (ε * h * kinkBell ε (t - (l₀ - d))) •
        (!₂[-(deriv P₀ (l₀ - d) 1), deriv P₀ (l₀ - d) 0] : EuclideanSpace ℝ (Fin 2)))
    (h₂ : ∀ t, P₂ t = P₁ (t + -(3 * Real.sin (t - (l₀ + d)) * kinkBell ε (t - (l₀ + d)))) +
      (ε * -h * kinkBell ε (t - (l₀ + d))) •
        (!₂[-(deriv P₁ (l₀ + d) 1), deriv P₁ (l₀ + d) 0] : EuclideanSpace ℝ (Fin 2)))
    {t : ℝ} (ht : |t - l₀| ≤ δ - 12 * ε) : P₂ (2 * l₀ - t) = (2 : ℝ) • p - P₂ t := by
  have hd0 : 0 < d := by linarith
  have key : ∀ s, |s - l₀| ≤ δ - 12 * ε → P₂ s = _ := fun s hs =>
    doubleKink_flat hε hδ (by rw [show l₀ - d - l₀ = -d by ring, abs_neg, abs_of_pos hd0]; linarith)
      (by rw [show l₀ + d - l₀ = d by ring, abs_of_pos hd0]; linarith)
      (by rw [show l₀ + d - (l₀ - d) = 2 * d by ring, abs_of_pos (by linarith)]; linarith)
      hflat h₁ h₂ hs
  have ht' : |2 * l₀ - t - l₀| ≤ δ - 12 * ε := by
    rw [show 2 * l₀ - t - l₀ = -(t - l₀) by ring, abs_neg]
    exact ht
  rw [key t ht, key (2 * l₀ - t) ht']
  rw [show 2 * l₀ - t - (l₀ - d) = -(t - (l₀ + d)) by ring,
    show 2 * l₀ - t - (l₀ + d) = -(t - (l₀ - d)) by ring, kinkBell_neg, kinkBell_neg,
    Real.sin_neg, Real.sin_neg]
  module

/-- The shift of a point of a kink of size `ε` along the curve is at most `6 ε`. -/
theorem abs_three_mul_sin_mul_kinkBell_le {ε : ℝ} (hε : 0 < ε) {y : ℝ} (hy : |y| ≤ Real.pi) :
    |3 * Real.sin y * kinkBell ε y| ≤ 6 * ε := by
  by_cases h0 : kinkBell ε y = 0
  · rw [h0]
    simp only [mul_zero, abs_zero]
    linarith
  · have h1 := abs_lt_of_kinkBell_ne_zero hε h0 hy
    rw [abs_mul, abs_mul, abs_of_nonneg (kinkBell_nonneg ε y),
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h3 := Real.abs_sin_le_abs (x := y)
    have h4 := kinkBell_le_one ε y
    have h5 := kinkBell_nonneg ε y
    have h7 : |Real.sin y| * kinkBell ε y ≤ |y| * 1 := mul_le_mul h3 h4 h5 (abs_nonneg y)
    linarith

/-- The quarter turn of a vector of the plane has the same length. -/
theorem norm_quarterTurn (v : EuclideanSpace ℝ (Fin 2)) :
    ‖(!₂[-(v 1), v 0] : EuclideanSpace ℝ (Fin 2))‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_two]
  ring

open PlaneDiagram in
/-- **Two opposite kinks on a straight spot cancel.**  Let the `i`-th curve of the diagram `D₀`
run along a line at constant speed for the parameters within `W` of `l₀`, and let no other point
of `D₀` come within `W ‖v‖` of the point `p` of parameter `l₀`.  Let `D₁` be `D₀` with a kink of
size `ε` and side `h` inserted at `l₀ - d`, and `D₂` be `D₁` with a kink of size `ε` and side
`-h` inserted at `l₀ + d`, and suppose that the first passage through the double point is the
overcrossing for both kinks, or the undercrossing for both.  Then `D₀` and `D₂` are related by
isotopies of the plane and second and third Reidemeister moves. -/
theorem framedReidemeisterEquivalent_of_isKinkedAt_of_flat {D₀ D₁ D₂ : PlaneDiagram n}
    (i : Fin n) {l₀ W d ε h ρ₁ ρ₂ s₁ t₁ s₂ t₂ : ℝ} {p v : EuclideanSpace ℝ (Fin 2)} {fo : Prop}
    (hv : v ≠ 0) (hW : W ≤ Real.pi / 2) (hε : 0 < ε) (hd : 5 * ε ≤ d)
    (hdW : d + (17 + |h|) * ε < W)
    (hflat : ∀ t, |t - l₀| ≤ W → D₀ i t = p + (t - l₀) • v)
    (hfar : ∀ j t, dist (D₀ j t) p < W * ‖v‖ →
      j = i ∧ ∃ k : ℤ, |t + k * (2 * Real.pi) - l₀| < W)
    (h₁ : ∀ t, D₁ i t = D₀ i (t + -(3 * Real.sin (t - (l₀ - d)) * kinkBell ε (t - (l₀ - d)))) +
      (ε * h * kinkBell ε (t - (l₀ - d))) •
        (!₂[-(deriv (D₀ i) (l₀ - d) 1), deriv (D₀ i) (l₀ - d) 0] : EuclideanSpace ℝ (Fin 2)))
    (h₂ : ∀ t, D₂ i t = D₁ i (t + -(3 * Real.sin (t - (l₀ + d)) * kinkBell ε (t - (l₀ + d)))) +
      (ε * -h * kinkBell ε (t - (l₀ + d))) •
        (!₂[-(deriv (D₁ i) (l₀ + d) 1), deriv (D₁ i) (l₀ + d) 0] : EuclideanSpace ℝ (Fin 2)))
    (hk₁ : D₀.IsKinkedAt D₁ i (l₀ - d) (2 * ε) ρ₁ s₁ t₁)
    (hk₂ : D₁.IsKinkedAt D₂ i (l₀ + d) (2 * ε) ρ₂ s₂ t₂)
    (ho₁ : D₁.IsOver i s₁ ↔ fo) (ho₂ : D₂.IsOver i s₂ ↔ fo) :
    D₀.FramedReidemeisterEquivalent D₂ := by
  have hpi := Real.pi_pos
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hν : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hh0 := abs_nonneg h
  have hd0 : 0 < d := by linarith
  have hhε : 0 ≤ |h| * ε := by positivity
  -- the radius of the region, in the parameter
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = d + (16 + |h|) * ε := ⟨_, rfl⟩
  have hwW : w + ε < W := by rw [hw]; linarith
  have hflat' : ∀ t ∈ Ioo (l₀ - W) (l₀ + W), D₀ i t = p + (t - l₀) • v := fun t ht =>
    hflat t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hdist : ∀ t, |t - l₀| ≤ W → dist (D₀ i t) p = |t - l₀| * ‖v‖ := by
    intro t ht
    rw [hflat t ht, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have hDp : ∀ (E : PlaneDiagram n) j t (k : ℤ), E j (t + k * (2 * Real.pi)) = E j t :=
    fun E j t k => (E.periodic j).int_mul k t
  -- the formula for the diagram with two kinks
  have hform : ∀ t, |t - l₀| ≤ W - 12 * ε → D₂ i t = _ := fun t ht =>
    doubleKink_flat hε hW
      (by rw [show l₀ - d - l₀ = -d by ring, abs_neg, abs_of_pos hd0]; linarith)
      (by rw [show l₀ + d - l₀ = d by ring, abs_of_pos hd0]; linarith)
      (by rw [show l₀ + d - (l₀ - d) = 2 * d by ring, abs_of_pos (by linarith)]; linarith)
      hflat h₁ h₂ ht
  -- the windows of the two kinks lie in the core of the arc
  have hwin₁ : ∀ j t, InArc i (l₀ - d - 2 * ε) (l₀ - d + 2 * ε) j t →
      j = i ∧ ∃ k : ℤ, t + k * (2 * Real.pi) ∈ Ioo (l₀ - (d + 2 * ε)) (l₀ + (d + 2 * ε)) := by
    rintro j t ⟨hj, k, hk⟩
    exact ⟨hj, k, by linarith [hk.1], by linarith [hk.2]⟩
  have hwin₂ : ∀ j t, InArc i (l₀ + d - 2 * ε) (l₀ + d + 2 * ε) j t →
      j = i ∧ ∃ k : ℤ, t + k * (2 * Real.pi) ∈ Ioo (l₀ - (d + 2 * ε)) (l₀ + (d + 2 * ε)) := by
    rintro j t ⟨hj, k, hk⟩
    exact ⟨hj, k, by linarith [hk.1], by linarith [hk.2]⟩
  -- a parameter of the arc outside a window is outside it on the circle
  have hnot : ∀ {c : ℝ} {t : ℝ}, t ∈ Ioo (l₀ - w) (l₀ + w) → l₀ - w ≤ c - 2 * ε →
      c + 2 * ε ≤ l₀ + w → t ∉ Ioo (c - 2 * ε) (c + 2 * ε) →
      ¬ InArc i (c - 2 * ε) (c + 2 * ε) i t := by
    rintro c t ht hc1 hc2 htc ⟨-, k, hk⟩
    exact RegularHomotopy.add_mul_notMem_Ioo h2π (by linarith [ht.1]) (by linarith [ht.2]) htc k hk
  have hsub₁ : l₀ - w ≤ l₀ - d - 2 * ε ∧ l₀ - d + 2 * ε ≤ l₀ + w := by
    rw [hw]
    constructor <;> linarith
  have hsub₂ : l₀ - w ≤ l₀ + d - 2 * ε ∧ l₀ + d + 2 * ε ≤ l₀ + w := by
    rw [hw]
    constructor <;> linarith
  refine RegularHomotopy.framedReidemeisterEquivalent_of_eq_off_arc i
    (A := l₀ - (w + ε)) (a' := l₀ - w) (a := l₀ - (d + 3 * ε)) (a₁ := l₀ - (d + 2 * ε))
    (b₁ := l₀ + (d + 2 * ε)) (b := l₀ + (d + 3 * ε)) (b' := l₀ + w) (B := l₀ + (w + ε))
    (U := Metric.ball p (w * ‖v‖)) (C := p) (fo := fo)
    (by linarith) (by rw [hw]; linarith) (by linarith) (by linarith) (by linarith)
    (by rw [hw]; linarith) (by linarith) (by linarith) (convex_ball p _) Metric.isOpen_ball
    (Metric.mem_ball_self (by rw [hw]; positivity)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- off the arc
    intro j t hjt
    have e₂ := hk₂.eq_off j t (fun hc => by
      obtain ⟨hj, k, hk⟩ := hwin₂ j t hc
      exact hjt hj k hk)
    have e₁ := hk₁.eq_off j t (fun hc => by
      obtain ⟨hj, k, hk⟩ := hwin₁ j t hc
      exact hjt hj k hk)
    exact ⟨e₂.1.trans e₁.1, e₂.2.trans e₁.2⟩
  · -- only the arc lies in the region
    intro j t hjt
    rw [Metric.mem_ball] at hjt
    obtain ⟨hj, k, hk⟩ := hfar j t (lt_of_lt_of_le hjt (by nlinarith))
    refine ⟨hj, k, ?_⟩
    rw [hj] at hjt
    rw [← hDp D₀ i t k, hdist _ hk.le] at hjt
    have h1 : |t + k * (2 * Real.pi) - l₀| < w := lt_of_mul_lt_mul_right hjt hν.le
    exact ⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩
  · -- the arc of the plain diagram has no crossing
    intro s hs j t hst
    have hsW : |s - l₀| < W := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨hj, k, hk⟩ := hfar j t (by
      rw [← hst, hdist s hsW.le]
      exact mul_lt_mul_of_pos_right hsW hν)
    refine ⟨hj.symm, k, ?_⟩
    rw [hj, ← hDp D₀ i t k, hflat s hsW.le, hflat _ hk.le] at hst
    have h1 : (s - l₀) • v = (t + k * (2 * Real.pi) - l₀) • v := add_left_cancel hst
    have h2 := smul_left_injective ℝ hv h1
    linarith
  · -- the crossings of the arc with two kinks
    intro s t hs hst ht hDst
    have hs' : s ∈ Ioo (l₀ - w) (l₀ + w) := ⟨hs, by linarith⟩
    have ht' : t ∈ Ioo (l₀ - w) (l₀ + w) := ⟨by linarith, ht⟩
    by_cases hs2 : s ∈ Ioo (l₀ + d - 2 * ε) (l₀ + d + 2 * ε)
    · by_cases ht2 : t ∈ Ioo (l₀ + d - 2 * ε) (l₀ + d + 2 * ε)
      · have hmem : (s, t) ∈ D₂.arcSelfMeet i (l₀ + d - 2 * ε) (l₀ + d + 2 * ε) :=
          ⟨⟨hs2.1.le, hs2.2.le⟩, ⟨ht2.1.le, ht2.2.le⟩, hst, hDst⟩
        rw [hk₂.selfMeet] at hmem
        rw [(Prod.mk.inj hmem).1]
        exact ho₂
      · exact absurd hDst (hk₂.disjoint s hs2 i t (hnot ht' hsub₂.1 hsub₂.2 ht2))
    · by_cases ht2 : t ∈ Ioo (l₀ + d - 2 * ε) (l₀ + d + 2 * ε)
      · exact absurd hDst.symm (hk₂.disjoint t ht2 i s (hnot hs' hsub₂.1 hsub₂.2 hs2))
      · have es := hk₂.eq_off i s (hnot hs' hsub₂.1 hsub₂.2 hs2)
        have et := hk₂.eq_off i t (hnot ht' hsub₂.1 hsub₂.2 ht2)
        rw [es.1, et.1] at hDst
        rw [es.2]
        by_cases hs1 : s ∈ Ioo (l₀ - d - 2 * ε) (l₀ - d + 2 * ε)
        · by_cases ht1 : t ∈ Ioo (l₀ - d - 2 * ε) (l₀ - d + 2 * ε)
          · have hmem : (s, t) ∈ D₁.arcSelfMeet i (l₀ - d - 2 * ε) (l₀ - d + 2 * ε) :=
              ⟨⟨hs1.1.le, hs1.2.le⟩, ⟨ht1.1.le, ht1.2.le⟩, hst, hDst⟩
            rw [hk₁.selfMeet] at hmem
            rw [(Prod.mk.inj hmem).1]
            exact ho₁
          · exact absurd hDst (hk₁.disjoint s hs1 i t (hnot ht' hsub₁.1 hsub₁.2 ht1))
        · by_cases ht1 : t ∈ Ioo (l₀ - d - 2 * ε) (l₀ - d + 2 * ε)
          · exact absurd hDst.symm (hk₁.disjoint t ht1 i s (hnot hs' hsub₁.1 hsub₁.2 hs1))
          · exfalso
            rw [(hk₁.eq_off i s (hnot hs' hsub₁.1 hsub₁.2 hs1)).1,
              (hk₁.eq_off i t (hnot ht' hsub₁.1 hsub₁.2 ht1)).1,
              hflat' s ⟨by linarith [hs'.1], by linarith [hs'.2]⟩,
              hflat' t ⟨by linarith [ht'.1], by linarith [ht'.2]⟩] at hDst
            have h2 := smul_left_injective ℝ hv (add_left_cancel hDst)
            linarith
  · -- the plain arc lies in the region
    intro t ht
    have htW : |t - l₀| ≤ d + 3 * ε := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [Metric.mem_ball, hdist t (by linarith)]
    exact mul_lt_mul_of_pos_right (by rw [hw]; linarith) hν
  · -- the arc with two kinks lies in the region
    intro t ht
    have htW : |t - l₀| ≤ d + 3 * ε := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hb1 : |t - (l₀ - d)| ≤ Real.pi := by
      have := abs_add_le (t - l₀) d
      rw [abs_of_pos hd0] at this
      rw [show t - (l₀ - d) = t - l₀ + d by ring]
      linarith
    have hb2 : |t - (l₀ + d)| ≤ Real.pi := by
      have := abs_sub (t - l₀) d
      rw [abs_of_pos hd0] at this
      rw [show t - (l₀ + d) = t - l₀ - d by ring]
      linarith
    have hF := abs_three_mul_sin_mul_kinkBell_le hε hb1
    have hF' := abs_three_mul_sin_mul_kinkBell_le hε hb2
    have hB1 := kinkBell_nonneg ε (t - (l₀ - d))
    have hB1' := kinkBell_le_one ε (t - (l₀ - d))
    have hB2 := kinkBell_nonneg ε (t - (l₀ + d))
    have hB2' := kinkBell_le_one ε (t - (l₀ + d))
    rw [Metric.mem_ball, hform t (by linarith), dist_eq_norm, add_assoc, add_sub_cancel_left]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_smul, norm_smul, norm_quarterTurn, Real.norm_eq_abs, Real.norm_eq_abs, ← add_mul]
    refine mul_lt_mul_of_pos_right ?_ hν
    have e1 : |t - l₀ - 3 * Real.sin (t - (l₀ - d)) * kinkBell ε (t - (l₀ - d)) -
        3 * Real.sin (t - (l₀ + d)) * kinkBell ε (t - (l₀ + d))| ≤ d + 15 * ε := by
      refine (abs_sub _ _).trans ?_
      have := abs_sub (t - l₀) (3 * Real.sin (t - (l₀ - d)) * kinkBell ε (t - (l₀ - d)))
      linarith
    have e2 : |ε * h * kinkBell ε (t - (l₀ - d)) + ε * -h * kinkBell ε (t - (l₀ + d))| ≤
        |h| * ε := by
      rw [show ε * h * kinkBell ε (t - (l₀ - d)) + ε * -h * kinkBell ε (t - (l₀ + d)) =
        h * (ε * (kinkBell ε (t - (l₀ - d)) - kinkBell ε (t - (l₀ + d)))) by ring, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ hh0
      rw [abs_le]
      constructor <;> nlinarith
    rw [hw]
    linarith
  · -- the plain arc comes in
    intro t ht
    have htW : t ∈ Ioo (l₀ - W) (l₀ + W) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [deriv_eq_of_affine isOpen_Ioo hflat' htW, hflat' t htW, add_sub_cancel_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    have : t - l₀ < 0 := by linarith [ht.2]
    nlinarith [sq_pos_of_pos hν]
  · -- the plain arc goes out
    intro t ht
    have htW : t ∈ Ioo (l₀ - W) (l₀ + W) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [deriv_eq_of_affine isOpen_Ioo hflat' htW, hflat' t htW, add_sub_cancel_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    have : 0 < t - l₀ := by linarith [ht.1]
    nlinarith [sq_pos_of_pos hν]
  · -- the two arcs turn by the same angle
    rw [integral_turning_eq_zero_of_affine (a' := l₀ - W) (b' := l₀ + W) (by linarith)
      (by linarith) (by linarith) hflat']
    have hsym := integral_turning_eq_zero_of_symm (γ := D₂ i) (c := l₀) (w := d + 3 * ε)
      (w' := W - 12 * ε) (q := p) (by linarith) (by linarith) (fun t ht =>
        doubleKink_flat_symm hε hW hd (by linarith) hflat h₁ h₂
          (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    exact hsym

/-- The diagram of a link with a kink, on the kinked component: the point is moved back along
the diagram and sideways by the quarter turn of the velocity of the diagram at the kink. -/
theorem apply_eq_of_kinkedCurve {D D' : PlaneDiagram n}
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf K) (hD' : D'.IsProjectionOf K') {i : Fin n} {l ε h μ : ℝ}
    (hK : ∀ t, K' i t = kinkedCurve (K i) l ε h μ t) (t : ℝ) :
    D' i t = D i (t + -(3 * Real.sin (t - l) * kinkBell ε (t - l))) +
      (ε * h * kinkBell ε (t - l)) •
        (!₂[-(deriv (D i) l 1), deriv (D i) l 0] : EuclideanSpace ℝ (Fin 2)) := by
  have h1 := hD.apply_kinked hD' hK (t - l)
  rw [show l + (t - l) = t by ring, kinkShift,
    show l + (t - l + -(3 * Real.sin (t - l) * kinkBell ε (t - l))) =
      t + -(3 * Real.sin (t - l) * kinkBell ε (t - l)) by ring] at h1
  exact h1

open PlaneDiagram in
/-- **Two opposite kinks on a straight spot: existence and cancellation.**  Let `D₀` be the
diagram of the link `K₀`, and suppose that the `i`-th curve of `D₀` runs along a line at constant
speed near the parameter `l₀`, through a point `p` that is not a crossing.  Then for all nonzero
`h` and `μ` there are two places on the straight spot and a size `ε`, admissible for the kink
with the parameters `h`, `μ` at the first place of `K₀` and for the kink with the parameters
`-h`, `μ` at the second place of the kinked link, such that the diagram of the link with the two
kinks is related to `D₀` by isotopies of the plane and second and third Reidemeister moves. -/
theorem exists_doubleKink_of_flat {D₀ : PlaneDiagram n}
    {K₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD₀ : D₀.IsProjectionOf K₀) (i : Fin n) {l₀ δ : ℝ} {p v : EuclideanSpace ℝ (Fin 2)}
    (hδ : 0 < δ) (hv : v ≠ 0) (hflat : ∀ t, |t - l₀| ≤ δ → D₀ i t = p + (t - l₀) • v)
    (hp : ∀ j t, D₀ j t = p → j = i ∧ ∃ k : ℤ, t - l₀ = k * (2 * Real.pi))
    {h μ : ℝ} (hh : h ≠ 0) (hμ : μ ≠ 0) :
    ∃ (l l' ε : ℝ)
      (K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D₁ D₂ : PlaneDiagram n),
      IsKinkSize K₀ i l ε h μ ∧ (∀ t, K₁ i t = kinkedCurve (K₀ i) l ε h μ t) ∧
      D₁.IsProjectionOf K₁ ∧ IsKinkSize K₁ i l' ε (-h) μ ∧
      (∀ t, K₂ i t = kinkedCurve (K₁ i) l' ε (-h) μ t) ∧ D₂.IsProjectionOf K₂ ∧
      D₀.FramedReidemeisterEquivalent D₂ := by
  have hpi := Real.pi_pos
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hν : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hpl : D₀ i l₀ = p := by simpa using hflat l₀ (by simpa using hδ.le)
  obtain ⟨ρN, hρN, hN'⟩ := D₀.exists_forall_dist_lt_imp (i := i) (l := l₀)
    (fun j t hjt => hp j t (hjt.trans hpl)) hδ
  have hN : ∀ j t, dist (D₀ j t) p < ρN →
      j = i ∧ ∃ k : ℤ, |t + k * (2 * Real.pi) - l₀| < δ := by
    intro j t hjt
    obtain ⟨hj, m, hm⟩ := hN' j t (hpl ▸ hjt)
    refine ⟨hj, -m, ?_⟩
    rw [show t + ((-m : ℤ) : ℝ) * (2 * Real.pi) - l₀ = t - l₀ - m * (2 * Real.pi) by
      push_cast; ring]
    exact hm
  -- the half width of the part of the straight spot that is used
  obtain ⟨W, hW0, hWδ, hWπ, hWρ⟩ :
      ∃ W : ℝ, 0 < W ∧ W ≤ δ ∧ W ≤ Real.pi / 2 ∧ W * ‖v‖ ≤ ρN := by
    refine ⟨min (min δ (Real.pi / 2)) (ρN / ‖v‖), by positivity, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · calc min (min δ (Real.pi / 2)) (ρN / ‖v‖) * ‖v‖
          ≤ ρN / ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) hν.le
        _ = ρN := div_mul_cancel₀ _ hν.ne'
  have hflatW : ∀ t, |t - l₀| ≤ W → D₀ i t = p + (t - l₀) • v := fun t ht =>
    hflat t (ht.trans hWδ)
  have hDp : ∀ (E : PlaneDiagram n) j t (k : ℤ), E j (t + k * (2 * Real.pi)) = E j t :=
    fun E j t k => (E.periodic j).int_mul k t
  have hdist : ∀ s t, |s - l₀| ≤ W → |t - l₀| ≤ W →
      dist (D₀ i s) (D₀ i t) = |s - t| * ‖v‖ := by
    intro s t hs ht
    rw [hflatW s hs, hflatW t ht, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
      Real.norm_eq_abs, show s - l₀ - (t - l₀) = s - t by ring]
  have hl₀W : |l₀ - l₀| ≤ W := by simpa using hW0.le
  have hpl₀ : D₀ i l₀ = p := by simpa using hflatW l₀ hl₀W
  have hfar : ∀ j t, dist (D₀ j t) p < W * ‖v‖ →
      j = i ∧ ∃ k : ℤ, |t + k * (2 * Real.pi) - l₀| < W := by
    intro j t hjt
    obtain ⟨hj, k, hk⟩ := hN j t (lt_of_lt_of_le hjt hWρ)
    refine ⟨hj, k, ?_⟩
    rw [hj, ← hDp D₀ i t k, hflat _ hk.le, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs] at hjt
    exact lt_of_mul_lt_mul_right hjt hν.le
  -- the constants of the charts
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ Icc (l₀ - W) (l₀ + W), ‖deriv (K₀ i) x‖ ≤ M :=
    isCompact_Icc.exists_bound_of_continuousOn
      ((K₀.contDiff i).continuous_deriv (by simp)).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM l₀ ⟨by linarith, by linarith⟩)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 8 * M + |h| * M + 2 * |μ| := ⟨_, rfl⟩
  have hh0 := abs_nonneg h
  have hc0 : 0 < c := by
    have := abs_pos.2 hμ
    rw [hc]
    positivity
  obtain ⟨ε, hε0, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * (18 + |h|) * ε ≤ W ∧
      8 * c * ε ≤ W * ‖v‖ := by
    refine ⟨min (W / (2 * (18 + |h|))) (W * ‖v‖ / (8 * c)), by positivity, ?_, ?_⟩
    · calc 2 * (18 + |h|) * min (W / (2 * (18 + |h|))) (W * ‖v‖ / (8 * c))
          ≤ 2 * (18 + |h|) * (W / (2 * (18 + |h|))) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ = W := by field_simp
    · calc 8 * c * min (W / (2 * (18 + |h|))) (W * ‖v‖ / (8 * c))
          ≤ 8 * c * (W * ‖v‖ / (8 * c)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = W * ‖v‖ := by field_simp
  have hhε : 0 ≤ |h| * ε := by positivity
  have hε36 : 36 * ε ≤ W := by nlinarith
  have hWν : 0 < W * ‖v‖ := by positivity
  -- the velocity of the link over the straight spot
  have hvel : ∀ x ∈ Ioo (l₀ - W) (l₀ + W), vertProj (deriv (K₀ i) x) = v := by
    intro x hx
    rw [RegularHomotopy.vertProj_deriv_eq hD₀ i x]
    exact deriv_eq_of_affine isOpen_Ioo
      (fun t ht => hflatW t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)) hx
  have hhoriz : ∀ x ∈ Ioo (l₀ - W) (l₀ + W), ∀ y ∈ Ioo (l₀ - W) (l₀ + W),
      0 < horizInner (deriv (K₀ i) x) (deriv (K₀ i) y) := by
    intro x hx y hy
    have ex := hvel x hx
    have ey := hvel y hy
    have e0 : deriv (K₀ i) x 0 = v 0 := by rw [← ex]; rfl
    have e1 : deriv (K₀ i) x 1 = v 1 := by rw [← ex]; rfl
    have e0' : deriv (K₀ i) y 0 = v 0 := by rw [← ey]; rfl
    have e1' : deriv (K₀ i) y 1 = v 1 := by rw [← ey]; rfl
    unfold horizInner
    rw [e0, e1, e0', e1']
    have h1 : ‖v‖ ^ 2 = v 0 * v 0 + v 1 * v 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
      ring
    rw [← h1]
    positivity
  -- the points of the plain diagram near a point of the straight spot
  have hfar₀ : ∀ x, |x - l₀| ≤ W / 2 → ∀ j t, dist (D₀ j t) (D₀ i x) ≤ W * ‖v‖ / 8 →
      j = i ∧ ∃ k : ℤ, |t + k * (2 * Real.pi) - x| < W / 4 := by
    intro x hx j t hjt
    have h1 : dist (D₀ j t) p < W * ‖v‖ := by
      have h2 := dist_triangle (D₀ j t) (D₀ i x) p
      have h3 : dist (D₀ i x) p = |x - l₀| * ‖v‖ := by
        rw [← hpl₀, hdist x l₀ (by linarith) hl₀W]
      have h4 : |x - l₀| * ‖v‖ ≤ W / 2 * ‖v‖ := mul_le_mul_of_nonneg_right hx hν.le
      nlinarith
    obtain ⟨hj, k, hk⟩ := hfar j t h1
    refine ⟨hj, k, ?_⟩
    rw [hj, ← hDp D₀ i t k, hdist _ x hk.le (by linarith)] at hjt
    have h5 : |t + k * (2 * Real.pi) - x| ≤ W / 8 := by
      by_contra hcon
      rw [not_le] at hcon
      have := mul_lt_mul_of_pos_right hcon hν
      linarith
    linarith
  have hfar₁ : ∀ x, |x - l₀| ≤ W / 2 → ∀ j t,
      (j ≠ i ∨ ∀ m : ℤ, W / 4 ≤ |t - x - m * (2 * Real.pi)|) →
      W * ‖v‖ / 8 < dist (D₀ j t) (D₀ i x) := by
    intro x hx j t hjt
    by_contra hcon
    obtain ⟨hj, k, hk⟩ := hfar₀ x hx j t (not_lt.1 hcon)
    rcases hjt with hjt | hjt
    · exact hjt hj
    · have h1 := hjt (-k)
      rw [show t - x - ((-k : ℤ) : ℝ) * (2 * Real.pi) = t + k * (2 * Real.pi) - x by
        push_cast; ring] at h1
      linarith
  have hlW : |l₀ - W / 2 - l₀| ≤ W / 2 := by
    rw [show l₀ - W / 2 - l₀ = -(W / 2) by ring, abs_neg, abs_of_pos (by linarith)]
  have hl'W : |l₀ + W / 2 - l₀| ≤ W / 2 := by
    rw [show l₀ + W / 2 - l₀ = W / 2 by ring, abs_of_pos (by linarith)]
  -- the first kink
  have hr₀ : W / 4 ≤ Real.pi / 2 := by linarith
  have hc₁ : ∀ x ∈ Icc (l₀ - W / 2 - W / 4) (l₀ - W / 2 + W / 4),
      0 < horizInner (deriv (K₀ i) x) (deriv (K₀ i) (l₀ - W / 2)) := fun x hx =>
    hhoriz x ⟨by linarith [hx.1], by linarith [hx.2]⟩ _ ⟨by linarith, by linarith⟩
  have hM₁ : ∀ x ∈ Icc (l₀ - W / 2 - W / 4) (l₀ - W / 2 + W / 4), ‖deriv (K₀ i) x‖ ≤ M :=
    fun x hx => hM x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hf₁ : ∀ j t, (j ≠ i ∨ ∀ m : ℤ, W / 4 ≤ |t - (l₀ - W / 2) - m * (2 * Real.pi)|) →
      W * ‖v‖ / 8 < dist (vertProj (K₀ j t)) (vertProj (K₀ i (l₀ - W / 2))) := by
    intro j t hjt
    rw [← hD₀.1, ← hD₀.1]
    exact hfar₁ _ hlW j t hjt
  have hε₁ : 8 * ε ≤ W / 4 := by linarith
  have hε₂ : (8 * M + |h| * M + 2 * |μ|) * ε ≤ W * ‖v‖ / 8 := by
    rw [← hc]
    linarith
  have hε₃ : (8 * M + |h| * M + 2 * |μ|) * ε < W * ‖v‖ / 4 := by linarith
  have hs₁ : IsKinkSize K₀ i (l₀ - W / 2) ε h μ :=
    ⟨W / 4, W * ‖v‖ / 8, M, hr₀, hc₁, hM₁, hf₁, hε0, hε₁, hε₂⟩
  obtain ⟨K₁, D₁, x₁, hK₁, -, hD₁, -, -, hk₁, -, ho₁⟩ :=
    exists_kink_diagram hD₀ i hr₀ hc₁ hM₁ hf₁ hε0 hε₁ hε₂ hε₃ hh hμ
  -- the once kinked link near the second place
  have hKfun : K₁ i = kinkedCurve (K₀ i) (l₀ - W / 2) ε h μ := funext hK₁
  have hγ : Differentiable ℝ (K₀ i) := (K₀.contDiff i).differentiable (by simp)
  have hderiv : ∀ x ∈ Icc (l₀ + W / 2 - W / 4) (l₀ + W / 2 + W / 4),
      deriv (K₁ i) x = deriv (K₀ i) x := by
    intro x hx
    rw [hKfun]
    refine deriv_kinkedCurve_of_eq_zero hγ h μ (kinkBell_eq_zero hε0 ?_ ?_)
    · rw [abs_of_pos (by linarith [hx.1])]
      linarith [hx.1]
    · rw [abs_of_pos (by linarith [hx.1])]
      linarith [hx.2]
  have hl'mem : l₀ + W / 2 ∈ Icc (l₀ + W / 2 - W / 4) (l₀ + W / 2 + W / 4) :=
    ⟨by linarith, by linarith⟩
  have hc₂ : ∀ x ∈ Icc (l₀ + W / 2 - W / 4) (l₀ + W / 2 + W / 4),
      0 < horizInner (deriv (K₁ i) x) (deriv (K₁ i) (l₀ + W / 2)) := by
    intro x hx
    rw [hderiv x hx, hderiv _ hl'mem]
    exact hhoriz x ⟨by linarith [hx.1], by linarith [hx.2]⟩ _ ⟨by linarith, by linarith⟩
  have hM₂ : ∀ x ∈ Icc (l₀ + W / 2 - W / 4) (l₀ + W / 2 + W / 4), ‖deriv (K₁ i) x‖ ≤ M := by
    intro x hx
    rw [hderiv x hx]
    exact hM x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hnot : ¬ InArc i (l₀ - W / 2 - 2 * ε) (l₀ - W / 2 + 2 * ε) i (l₀ + W / 2) := by
    rintro ⟨-, k, hk⟩
    exact RegularHomotopy.add_mul_notMem_Ioo h2π (by linarith) (by linarith)
      (fun hmem => by linarith [hmem.2]) k hk
  have hD₁l' : D₁ i (l₀ + W / 2) = D₀ i (l₀ + W / 2) := (hk₁.eq_off i _ hnot).1
  have hf₂ : ∀ j t, (j ≠ i ∨ ∀ m : ℤ, W / 4 ≤ |t - (l₀ + W / 2) - m * (2 * Real.pi)|) →
      W * ‖v‖ / 8 < dist (vertProj (K₁ j t)) (vertProj (K₁ i (l₀ + W / 2))) := by
    intro j t hjt
    rw [← hD₁.1, ← hD₁.1, hD₁l']
    by_cases harc : InArc i (l₀ - W / 2 - 2 * ε) (l₀ - W / 2 + 2 * ε) j t
    · obtain ⟨hj, k, hk⟩ := harc
      have h1 := (hk₁.mem_ball _ ⟨hk.1.le, hk.2.le⟩).1
      rw [Metric.mem_ball, hDp] at h1
      rw [hj]
      have h2 := dist_triangle (D₀ i (l₀ - W / 2)) (D₁ i t) (D₀ i (l₀ + W / 2))
      rw [hdist _ _ (by linarith) (by linarith), dist_comm (D₀ i (l₀ - W / 2))] at h2
      rw [show l₀ - W / 2 - (l₀ + W / 2) = -W by ring, abs_neg, abs_of_pos hW0] at h2
      linarith
    · rw [(hk₁.eq_off j t harc).1]
      exact hfar₁ _ hl'W j t hjt
  have hε₂' : (8 * M + |-h| * M + 2 * |μ|) * ε ≤ W * ‖v‖ / 8 := by rwa [abs_neg]
  have hε₃' : (8 * M + |-h| * M + 2 * |μ|) * ε < W * ‖v‖ / 4 := by rwa [abs_neg]
  have hs₂ : IsKinkSize K₁ i (l₀ + W / 2) ε (-h) μ :=
    ⟨W / 4, W * ‖v‖ / 8, M, hr₀, hc₂, hM₂, hf₂, hε0, hε₁, hε₂'⟩
  obtain ⟨K₂, D₂, x₂, hK₂, -, hD₂, -, -, hk₂, -, ho₂⟩ :=
    exists_kink_diagram hD₁ i hr₀ hc₂ hM₂ hf₂ hε0 hε₁ hε₂' hε₃' (neg_ne_zero.2 hh) hμ
  refine ⟨l₀ - W / 2, l₀ + W / 2, ε, K₁, K₂, D₁, D₂, hs₁, hK₁, hD₁, hs₂, hK₂, hD₂, ?_⟩
  exact framedReidemeisterEquivalent_of_isKinkedAt_of_flat i (fo := μ < 0) hv hWπ hε0
    (by linarith) (by nlinarith) hflatW hfar (apply_eq_of_kinkedCurve hD₀ hD₁ hK₁)
    (apply_eq_of_kinkedCurve hD₁ hD₂ hK₂) hk₁ hk₂ ho₁ ho₂

open PlaneDiagram in
/-- **Two opposite standard kinks cancel on a straight spot.**  Let the knot diagram `D₀` run
along a line at constant speed near the parameter `l₀`, through a point `p` that is not a
crossing.  Then for every turning sense and every choice of the first passage there are a diagram
`D₁`, which is `D₀` with a standard kink of this type, and a diagram `D₂`, which is `D₁` with a
standard kink of the opposite turning sense and the same first passage, such that `D₂` is related
to `D₀` by isotopies of the plane and second and third Reidemeister moves. -/
theorem exists_curled_cancel_of_flat (ccw fo : Bool) {D₀ : PlaneDiagram 1} {l₀ δ : ℝ}
    {p v : EuclideanSpace ℝ (Fin 2)} (hδ : 0 < δ) (hv : v ≠ 0)
    (hflat : ∀ t, |t - l₀| ≤ δ → D₀ 0 t = p + (t - l₀) • v)
    (hp : ∀ j t, D₀ j t = p → j = 0 ∧ ∃ k : ℤ, t - l₀ = k * (2 * Real.pi)) :
    ∃ D₁ D₂ : PlaneDiagram 1, D₀.Curled (ccw, fo) D₁ ∧ D₁.Curled (!ccw, fo) D₂ ∧
      D₀.FramedReidemeisterEquivalent D₂ := by
  obtain ⟨K₀, hD₀⟩ := D₀.exists_isProjectionOf
  have hh : (if ccw = true then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
  have hμ : (if fo = true then (-1 : ℝ) else 1) ≠ 0 := by split_ifs <;> norm_num
  obtain ⟨l, l', ε, K₁, K₂, D₁, D₂, hs₁, hK₁, hD₁, hs₂, hK₂, hD₂, hfre⟩ :=
    exists_doubleKink_of_flat hD₀ 0 hδ hv hflat hp hh hμ
  have e : (if (!ccw) = true then (1 : ℝ) else -1) = -(if ccw = true then (1 : ℝ) else -1) := by
    cases ccw <;> simp
  refine ⟨D₁, D₂, ⟨K₀, K₁, l, ε, hD₀, hD₁, hs₁, hK₁⟩, ⟨K₁, K₂, l', ε, hD₁, hD₂, ?_, ?_⟩, hfre⟩
  · rw [e]
    exact hs₂
  · rw [e]
    exact hK₂

open PlaneDiagram in
/-- **Two opposite standard kinks cancel.**  For every knot diagram `D`, every turning sense and
every choice of the first passage there are a diagram `D₀` plane isotopic to `D`, a diagram `D₁`
which is `D₀` with a standard kink of this type, and a diagram `D₂` which is `D₁` with a standard
kink of the opposite turning sense and the same first passage, such that `D₂` is related to `D₀`
by isotopies of the plane and second and third Reidemeister moves. -/
theorem exists_curled_cancel (ccw fo : Bool) (D : PlaneDiagram 1) :
    ∃ D₀ D₁ D₂ : PlaneDiagram 1, D.FramedReidemeisterEquivalent D₀ ∧ D₀.Curled (ccw, fo) D₁ ∧
      D₁.Curled (!ccw, fo) D₂ ∧ D₂.FramedReidemeisterEquivalent D₀ := by
  obtain ⟨D₀, l₀, δ, p, v, hiso, hδ, hv, hflat, hp⟩ := D.exists_numberedIsotopic_flat 0
  obtain ⟨D₁, D₂, h1, h2, h3⟩ := exists_curled_cancel_of_flat ccw fo hδ hv hflat hp
  exact ⟨D₀, D₁, D₂, Relation.EqvGen.rel _ _ (Or.inl hiso.planeIsotopic), h1, h2,
    Relation.EqvGen.symm _ _ h3⟩

end KinkCancel

end Diagram
