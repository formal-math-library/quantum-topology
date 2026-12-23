/-
The Gauss linking integral of a tilted circle and a level circle whose projections cross twice.
-/
import Canon.Lemmas.Analysis.GaussLinking.Symmetry
import Canon.Lemmas.Analysis.GaussLinking.VerticalTranslate

/-!
# The Gauss linking integral of a tilted circle and a level circle

A round circle of the plane, lifted to the height `k sin θ + h` over its point of angle `θ`, is
a *tilted circle* of space; for `k = 0` it is a level circle.  Two plane circles with centres on
the horizontal axis that cross do so at two points, mirror images of each other in the axis.  A
tilted circle passes above a level circle at one of them and below it at the other when the
tilt is large enough, and the two curves are then linked once: their Gauss linking integral is
`4π`.  A tilted circle and a copy of it lifted vertically are not linked.

## Main definitions and results

* `GaussLinking.tiltedCircle a R k h`: the tilted circle.
* `GaussLinking.cos_sin_of_circles_meet`: the meeting points of two plane circles.
* `GaussLinking.tiltedCircle_ne`: a tilted circle and a level circle that do not meet.
* `GaussLinking.gaussLinking_tiltedCircle`: their Gauss linking integral is `4π`.
* `GaussLinking.gaussLinking_tiltedCircle_add`: a tilted circle and its lifted copy have Gauss
  linking integral `0`.
-/

open Real Set

noncomputable section

namespace GaussLinking

/-- The circle of centre `(a, 0)` and radius `R` of the plane, run through once in the period
`1`, lifted to the height `k sin θ + h` over its point of angle `θ`. -/
def tiltedCircle (a R k h : ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  (a + R * cos (2 * π * s), R * sin (2 * π * s), k * sin (2 * π * s) + h)

/-- The velocity of a tilted circle. -/
theorem hasDerivAt_tiltedCircle (a R k h s : ℝ) :
    HasDerivAt (tiltedCircle a R k h)
      (-(R * sin (2 * π * s) * (2 * π)), R * cos (2 * π * s) * (2 * π),
        k * cos (2 * π * s) * (2 * π)) s := by
  have h0 : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * π)
  have h1 : HasDerivAt (fun s : ℝ => a + R * cos (2 * π * s))
      (-(R * sin (2 * π * s) * (2 * π))) s :=
    ((h0.cos.const_mul R).const_add a).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ => R * sin (2 * π * s)) (R * cos (2 * π * s) * (2 * π)) s :=
    (h0.sin.const_mul R).congr_deriv (by ring)
  have h3 : HasDerivAt (fun s : ℝ => k * sin (2 * π * s) + h)
      (k * cos (2 * π * s) * (2 * π)) s :=
    ((h0.sin.const_mul k).add_const h).congr_deriv (by ring)
  exact h1.prodMk (h2.prodMk h3)

/-- A tilted circle is a curve of class `C²`. -/
theorem contDiff_tiltedCircle (a R k h : ℝ) : ContDiff ℝ 2 (tiltedCircle a R k h) := by
  unfold tiltedCircle
  fun_prop

/-- A tilted circle has period `1`. -/
theorem periodic_tiltedCircle (a R k h : ℝ) : Function.Periodic (tiltedCircle a R k h) 1 := by
  intro s
  simp only [tiltedCircle, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

/-- Where the plane circles of centres `(a, 0)`, `(b, 0)` and radii `R`, `ρ` meet, given one
meeting point with the cosines `cA`, `cB` and the sines `sA`, `sB` of its angles on the two
circles: every meeting point has the same cosines, and its sines are `sA`, `sB` or their
opposites. -/
theorem cos_sin_of_circles_meet {a b R ρ cA sA cB sB : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (hab : a < b) (hA1 : cA ^ 2 + sA ^ 2 = 1) (hB1 : cB ^ 2 + sB ^ 2 = 1)
    (hx : a + R * cA = b + ρ * cB) (hy : R * sA = ρ * sB) {α β : ℝ}
    (h1 : a + R * cos α = b + ρ * cos β) (h2 : R * sin α = ρ * sin β) :
    cos α = cA ∧ cos β = cB ∧ (sin α = sA ∧ sin β = sB ∨ sin α = -sA ∧ sin β = -sB) := by
  have pα := cos_sq_add_sin_sq α
  have pβ := cos_sq_add_sin_sq β
  have e1 : 2 * (a - b) * R * (cos α - cA) = 0 := by
    linear_combination (a - b + R * cos α + ρ * cos β) * h1 + (R * sin α + ρ * sin β) * h2 +
      ρ ^ 2 * pβ - R ^ 2 * pα - (a - b + R * cA + ρ * cB) * hx - (R * sA + ρ * sB) * hy -
      ρ ^ 2 * hB1 + R ^ 2 * hA1
  have hcα : cos α = cA := by
    have h3 : cos α - cA = 0 := by
      rcases mul_eq_zero.1 e1 with h | h
      · rcases mul_eq_zero.1 h with h | h
        · rcases mul_eq_zero.1 h with h | h
          · norm_num at h
          · linarith
        · linarith
      · exact h
    linarith
  have hcβ : cos β = cB := by
    have h3 : ρ * (cos β - cB) = 0 := by rw [hcα] at h1; linarith
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · linarith
  refine ⟨hcα, hcβ, ?_⟩
  have h4 : (sin α - sA) * (sin α + sA) = 0 := by rw [hcα] at pα; linarith
  rcases mul_eq_zero.1 h4 with h | h
  · have hs : sin α = sA := by linarith
    refine Or.inl ⟨hs, ?_⟩
    have h5 : ρ * (sin β - sB) = 0 := by rw [hs] at h2; linarith
    rcases mul_eq_zero.1 h5 with h | h
    · linarith
    · linarith
  · have hs : sin α = -sA := by linarith
    refine Or.inr ⟨hs, ?_⟩
    have h5 : ρ * (sin β + sB) = 0 := by rw [hs] at h2; linarith
    rcases mul_eq_zero.1 h5 with h | h
    · linarith
    · linarith

/-- A tilted circle and a level circle whose projections cross do not meet when the tilt is
large: with the notation of `GaussLinking.cos_sin_of_circles_meet`, when `|h₁ - h₂| < k sA`. -/
theorem tiltedCircle_ne {a b R ρ k h₁ h₂ cA sA cB sB : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (hab : a < b) (hA1 : cA ^ 2 + sA ^ 2 = 1) (hB1 : cB ^ 2 + sB ^ 2 = 1)
    (hx : a + R * cA = b + ρ * cB) (hy : R * sA = ρ * sB) (hk : |h₁ - h₂| < k * sA) (s t : ℝ) :
    tiltedCircle a R k h₁ s ≠ tiltedCircle b ρ 0 h₂ t := by
  intro h
  have h1 : a + R * cos (2 * π * s) = b + ρ * cos (2 * π * t) := congrArg Prod.fst h
  have h2 : R * sin (2 * π * s) = ρ * sin (2 * π * t) :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have h3 : k * sin (2 * π * s) + h₁ = 0 * sin (2 * π * t) + h₂ :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  obtain ⟨-, -, ⟨hs, -⟩ | ⟨hs, -⟩⟩ := cos_sin_of_circles_meet hR hρ hab hA1 hB1 hx hy h1 h2
  · rw [hs, zero_mul, zero_add] at h3
    have := neg_abs_le (h₁ - h₂)
    linarith
  · rw [hs, zero_mul, zero_add] at h3
    have := le_abs_self (h₁ - h₂)
    linarith

/-- A parameter `s` in `[0, 1]` whose angle `2πs` has the cosine `c` and a positive sine is
`arccos c / (2π)`. -/
theorem eq_arccos_div_of_sin_pos {s c : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hc : cos (2 * π * s) = c)
    (hpos : 0 < sin (2 * π * s)) : s = arccos c / (2 * π) := by
  have hpi := pi_pos
  have h0 : 0 ≤ 2 * π * s := by have := hs.1; positivity
  have h1 : 2 * π * s ≤ π := by
    by_contra hlt
    push Not at hlt
    have h2 : sin (2 * π * s - 2 * π) ≤ 0 :=
      sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [hs.2]) (by linarith)
    rw [sin_sub_two_pi] at h2
    linarith
  rw [← hc, arccos_cos h0 h1]
  field_simp

/-- A parameter `s` in `[0, 1]` whose angle `2πs` has the cosine `c` and a negative sine is
`1 - arccos c / (2π)`. -/
theorem eq_one_sub_arccos_div_of_sin_neg {s c : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hc : cos (2 * π * s) = c) (hneg : sin (2 * π * s) < 0) : s = 1 - arccos c / (2 * π) := by
  have hpi := pi_pos
  have h0 : 2 * π * s ≤ 2 * π := by nlinarith [hs.2]
  have h1 : π ≤ 2 * π * s := by
    by_contra hlt
    push Not at hlt
    have h2 : 0 ≤ sin (2 * π * s) :=
      sin_nonneg_of_nonneg_of_le_pi (by have := hs.1; positivity) hlt.le
    linarith
  have h3 : arccos c = 2 * π - 2 * π * s := by
    rw [← hc, ← cos_two_pi_sub, arccos_cos (by linarith) (by linarith)]
  rw [h3]
  field_simp
  ring

/-- **The Gauss linking integral of a tilted circle and a level circle.**  Let the plane circles
of centres `(a, 0)`, `(b, 0)` with `a < b` and of radii `R`, `ρ` meet at a point of the upper
half plane whose angles on the two circles have the cosines `cA`, `cB` and the sines `sA`, `sB`.
Lift the first circle to the height `k sin θ + h₁` over its point of angle `θ` and the second to
the constant height `h₂`.  If `|h₁ - h₂| < k sA`, so that the first curve passes above the second
at the meeting point of the upper half plane and below it at the other one, the Gauss linking
integral of the two curves is `4π`. -/
theorem gaussLinking_tiltedCircle {a b R ρ k h₁ h₂ cA sA cB sB : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (hab : a < b) (hA1 : cA ^ 2 + sA ^ 2 = 1) (hB1 : cB ^ 2 + sB ^ 2 = 1) (hsA : 0 < sA)
    (hsB : 0 < sB) (hx : a + R * cA = b + ρ * cB) (hy : R * sA = ρ * sB)
    (hk : |h₁ - h₂| < k * sA) :
    gaussLinking 1 (tiltedCircle a R k h₁) (tiltedCircle b ρ 0 h₂) = 4 * π := by
  have hpi := pi_pos
  have hcA : -1 < cA ∧ cA < 1 := by constructor <;> nlinarith
  have hcB : -1 < cB ∧ cB < 1 := by constructor <;> nlinarith
  set σ := arccos cA / (2 * π) with hσ
  set τ := arccos cB / (2 * π) with hτ
  have e2σ : 2 * π * σ = arccos cA := by rw [hσ]; field_simp
  have e2τ : 2 * π * τ = arccos cB := by rw [hτ]; field_simp
  have sinA : sin (arccos cA) = sA := by
    rw [sin_arccos, show 1 - cA ^ 2 = sA ^ 2 by linarith, sqrt_sq hsA.le]
  have sinB : sin (arccos cB) = sB := by
    rw [sin_arccos, show 1 - cB ^ 2 = sB ^ 2 by linarith, sqrt_sq hsB.le]
  have cosA : cos (arccos cA) = cA := cos_arccos hcA.1.le hcA.2.le
  have cosB : cos (arccos cB) = cB := cos_arccos hcB.1.le hcB.2.le
  have hσ0 : 0 < σ := div_pos (arccos_pos.2 hcA.2) (by positivity)
  have hτ0 : 0 < τ := div_pos (arccos_pos.2 hcB.2) (by positivity)
  have hσ1 : σ < 1 / 2 := by
    rw [hσ, div_lt_iff₀ (by positivity)]
    have := arccos_lt_pi.2 hcA.1
    linarith
  have hτ1 : τ < 1 / 2 := by
    rw [hτ, div_lt_iff₀ (by positivity)]
    have := arccos_lt_pi.2 hcB.1
    linarith
  have e2σ' : 2 * π * (1 - σ) = 2 * π - arccos cA := by rw [mul_sub, mul_one, e2σ]
  have e2τ' : 2 * π * (1 - τ) = 2 * π - arccos cB := by rw [mul_sub, mul_one, e2τ]
  have hne := tiltedCircle_ne hR hρ hab hA1 hB1 hx hy hk
  have hC : ∀ p ∈ ({(σ, τ), (1 - σ, 1 - τ)} : Finset (ℝ × ℝ)),
      p ∈ Ioo (0 : ℝ) (0 + 1) ×ˢ Ioo (0 : ℝ) (0 + 1) := by
    intro p hp
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨⟨hσ0, by linarith⟩, ⟨hτ0, by linarith⟩⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hCz : ∀ p ∈ ({(σ, τ), (1 - σ, 1 - τ)} : Finset (ℝ × ℝ)),
      planeDistSq (tiltedCircle a R k h₁) (tiltedCircle b ρ 0 h₂) p = 0 := by
    intro p hp
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [planeDistSq_eq_zero_iff]
    rcases hp with rfl | rfl
    · simp only [tiltedCircle, e2σ, e2τ, cosA, cosB, sinA, sinB]
      exact ⟨hx, hy⟩
    · simp only [tiltedCircle, e2σ', e2τ', cos_two_pi_sub, sin_two_pi_sub, cosA, cosB, sinA,
        sinB]
      exact ⟨hx, by linarith⟩
  have hzero : ∀ p ∈ Icc (0 : ℝ) (0 + 1) ×ˢ Icc (0 : ℝ) (0 + 1),
      planeDistSq (tiltedCircle a R k h₁) (tiltedCircle b ρ 0 h₂) p = 0 →
        p ∈ ({(σ, τ), (1 - σ, 1 - τ)} : Finset (ℝ × ℝ)) := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩ hp
    rw [zero_add] at hs ht
    rw [planeDistSq_eq_zero_iff] at hp
    obtain ⟨h1, h2⟩ := hp
    obtain ⟨hcs, hct, ⟨hss, hst⟩ | ⟨hss, hst⟩⟩ :=
      cos_sin_of_circles_meet hR hρ hab hA1 hB1 hx hy h1 h2
    · rw [Finset.mem_insert]
      refine Or.inl (Prod.ext ?_ ?_)
      · exact eq_arccos_div_of_sin_pos hs hcs (by rw [hss]; exact hsA)
      · exact eq_arccos_div_of_sin_pos ht hct (by rw [hst]; exact hsB)
    · rw [Finset.mem_insert, Finset.mem_singleton]
      refine Or.inr (Prod.ext ?_ ?_)
      · exact eq_one_sub_arccos_div_of_sin_neg hs hcs (by rw [hss]; linarith)
      · exact eq_one_sub_arccos_div_of_sin_neg ht hct (by rw [hst]; linarith)
  have hdet : ∀ s t, crossDet (tiltedCircle a R k h₁) (tiltedCircle b ρ 0 h₂) (s, t) =
      (2 * π) ^ 2 * R * ρ *
        (cos (2 * π * s) * sin (2 * π * t) - sin (2 * π * s) * cos (2 * π * t)) := by
    intro s t
    simp only [crossDet, (hasDerivAt_tiltedCircle a R k h₁ s).deriv,
      (hasDerivAt_tiltedCircle b ρ 0 h₂ t).deriv]
    ring
  have hpos : 0 < cA * sB - sA * cB := by
    have e : ρ * (cA * sB - sA * cB) = sA * (b - a) := by
      linear_combination -cA * hy + sA * hx
    have h3 : 0 < ρ * (cA * sB - sA * cB) := by rw [e]; exact mul_pos hsA (by linarith)
    exact (mul_pos_iff_of_pos_left hρ).1 h3
  have hd1 : 0 < crossDet (tiltedCircle a R k h₁) (tiltedCircle b ρ 0 h₂) (σ, τ) := by
    rw [hdet, e2σ, e2τ, cosA, cosB, sinA, sinB]
    positivity
  have hd2 : crossDet (tiltedCircle a R k h₁) (tiltedCircle b ρ 0 h₂) (1 - σ, 1 - τ) < 0 := by
    rw [hdet, e2σ', e2τ', cos_two_pi_sub, sin_two_pi_sub, cos_two_pi_sub, sin_two_pi_sub, cosA,
      cosB, sinA, sinB]
    have h3 : 0 < (2 * π) ^ 2 * R * ρ := by positivity
    nlinarith
  have htrans : ∀ p ∈ ({(σ, τ), (1 - σ, 1 - τ)} : Finset (ℝ × ℝ)),
      crossDet (tiltedCircle a R k h₁) (tiltedCircle b ρ 0 h₂) p ≠ 0 := by
    intro p hp
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hd1.ne'
    · exact hd2.ne
  have hh1 : 0 < heightDiff (tiltedCircle a R k h₁) (tiltedCircle b ρ 0 h₂) (σ, τ) := by
    simp only [heightDiff, tiltedCircle, e2σ, sinA]
    have := neg_abs_le (h₁ - h₂)
    linarith
  have hh2 : ¬ 0 < heightDiff (tiltedCircle a R k h₁) (tiltedCircle b ρ 0 h₂)
      (1 - σ, 1 - τ) := by
    simp only [heightDiff, tiltedCircle, e2σ', sin_two_pi_sub, sinA]
    have := le_abs_self (h₁ - h₂)
    linarith
  have hpne : ((σ, τ) : ℝ × ℝ) ≠ (1 - σ, 1 - τ) := by
    intro h
    have := congrArg Prod.fst h
    simp only at this
    linarith
  rw [gaussLinking_eq_sum_over one_pos (contDiff_tiltedCircle a R k h₁)
    (contDiff_tiltedCircle b ρ 0 h₂) (periodic_tiltedCircle a R k h₁)
    (periodic_tiltedCircle b ρ 0 h₂) hne hC hCz hzero htrans,
    Finset.sum_filter, Finset.sum_pair hpne, if_pos hh1, if_neg hh2, add_zero, sign_pos hd1]
  simp

/-- **A tilted circle and its lifted copy are not linked**: the Gauss linking integral of a
tilted circle lifted by `u > 0` and the tilted circle itself is `0`. -/
theorem gaussLinking_tiltedCircle_add {a R k h u : ℝ} (hR : 0 < R) (hu : 0 < u) :
    gaussLinking 1 (tiltedCircle a R k (h + u)) (tiltedCircle a R k h) = 0 := by
  have e : tiltedCircle a R k (h + u) = fun t => tiltedCircle a R k h t + (0, 0, u) := by
    funext t
    simp only [tiltedCircle, Prod.mk_add_mk, add_zero]
    rw [add_assoc]
  have hsin : ∀ s t, planeDistSq (tiltedCircle a R k h) (tiltedCircle a R k h) (s, t) = 0 →
      sin (2 * π * s) = sin (2 * π * t) := by
    intro s t hp
    rw [planeDistSq_eq_zero_iff] at hp
    have h2 : R * sin (2 * π * s) = R * sin (2 * π * t) := hp.2
    exact mul_left_cancel₀ hR.ne' h2
  have hne : ∀ s t, tiltedCircle a R k h s + ((0 : ℝ), (0 : ℝ), u) ≠ tiltedCircle a R k h t := by
    intro s t heq
    have h2 : R * sin (2 * π * s) + 0 = R * sin (2 * π * t) :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) heq
    have h3 : k * sin (2 * π * s) + h + u = k * sin (2 * π * t) + h :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) heq
    have h4 : sin (2 * π * s) = sin (2 * π * t) := by
      rw [add_zero] at h2
      exact mul_left_cancel₀ hR.ne' h2
    rw [h4] at h3
    linarith
  rw [e, gaussLinking_symm zero_le_one
    (((contDiff_tiltedCircle a R k h).add contDiff_const).of_le (by norm_num))
    ((contDiff_tiltedCircle a R k h).of_le (by norm_num)) hne,
    gaussLinking_add_vertical_eq_sum one_pos (contDiff_tiltedCircle a R k h)
      (periodic_tiltedCircle a R k h) ∅ (by simp) (fun s t hp hpos => ?_) (by simp) (by simp) hu
      (by simp)]
  · simp
  · exfalso
    have h4 := hsin s t hp
    simp only [heightDiff, tiltedCircle, h4, sub_self, lt_self_iff_false] at hpos

end GaussLinking
