/-
The Gauss linking integral of a tilted ellipse and a level circle whose projections cross twice.
-/
import Canon.Lemmas.Analysis.GaussLinking.TiltedCircle

/-!
# The Gauss linking integral of a tilted ellipse and a level circle

An ellipse of the plane with horizontal and vertical axes, lifted to the height `k sin θ + h`
over its point of angle `θ`, is a *tilted ellipse* of space; with equal semi-axes it is a tilted
circle.  Let such an ellipse and a round circle, both centred on the horizontal axis, cross at
exactly two points, mirror images of each other in the axis.  When the tilt is large enough the
ellipse passes above the level circle at one of them and below it at the other, and the two
curves are linked once: their Gauss linking integral is `4π` or `-4π`, according to the sense in
which the ellipse crosses the circle at the upper meeting point.  A tilted ellipse and a copy of
it lifted vertically are not linked.

## Main definitions and results

* `GaussLinking.tiltedEllipse a P Q k h`: the tilted ellipse.
* `GaussLinking.cos_sin_of_ellipse_circle_meet`: the meeting points of an ellipse and a circle.
* `GaussLinking.tiltedEllipse_ne`: a tilted ellipse and a level circle that do not meet.
* `GaussLinking.gaussLinking_tiltedEllipse`: their Gauss linking integral.
* `GaussLinking.gaussLinking_tiltedEllipse_add`: a tilted ellipse and its lifted copy have Gauss
  linking integral `0`.
-/

open Real Set

noncomputable section

namespace GaussLinking

/-- The ellipse of centre `(a, 0)` and semi-axes `P` (horizontal) and `Q` (vertical) of the
plane, run through once in the period `1`, lifted to the height `k sin θ + h` over its point of
angle `θ`. -/
def tiltedEllipse (a P Q k h : ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  (a + P * cos (2 * π * s), Q * sin (2 * π * s), k * sin (2 * π * s) + h)

/-- A tilted ellipse with equal semi-axes is a tilted circle. -/
theorem tiltedEllipse_self (a R k h : ℝ) : tiltedEllipse a R R k h = tiltedCircle a R k h :=
  rfl

/-- The velocity of a tilted ellipse. -/
theorem hasDerivAt_tiltedEllipse (a P Q k h s : ℝ) :
    HasDerivAt (tiltedEllipse a P Q k h)
      (-(P * sin (2 * π * s) * (2 * π)), Q * cos (2 * π * s) * (2 * π),
        k * cos (2 * π * s) * (2 * π)) s := by
  have h0 : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * π)
  have h1 : HasDerivAt (fun s : ℝ => a + P * cos (2 * π * s))
      (-(P * sin (2 * π * s) * (2 * π))) s :=
    ((h0.cos.const_mul P).const_add a).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ => Q * sin (2 * π * s)) (Q * cos (2 * π * s) * (2 * π)) s :=
    (h0.sin.const_mul Q).congr_deriv (by ring)
  have h3 : HasDerivAt (fun s : ℝ => k * sin (2 * π * s) + h)
      (k * cos (2 * π * s) * (2 * π)) s :=
    ((h0.sin.const_mul k).add_const h).congr_deriv (by ring)
  exact h1.prodMk (h2.prodMk h3)

/-- A tilted ellipse is a curve of class `C²`. -/
theorem contDiff_tiltedEllipse (a P Q k h : ℝ) : ContDiff ℝ 2 (tiltedEllipse a P Q k h) := by
  unfold tiltedEllipse
  fun_prop

/-- A tilted ellipse has period `1`. -/
theorem periodic_tiltedEllipse (a P Q k h : ℝ) :
    Function.Periodic (tiltedEllipse a P Q k h) 1 := by
  intro s
  simp only [tiltedEllipse, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

/-- Where the plane ellipse of centre `(a, 0)` and semi-axes `P`, `Q` meets the plane circle of
centre `(b, 0)` and radius `ρ`, given one meeting point with the cosines `cA`, `cB` and the
sines `sA`, `sB` of its angles on the two curves, and given that `cA` is the only cosine of an
angle of the ellipse at which the two curves meet: every meeting point has the same cosines, and
its sines are `sA`, `sB` or their opposites. -/
theorem cos_sin_of_ellipse_circle_meet {a b P Q ρ cA sA cB sB : ℝ} (hρ : 0 < ρ)
    (hA1 : cA ^ 2 + sA ^ 2 = 1) (hx : a + P * cA = b + ρ * cB) (hy : Q * sA = ρ * sB)
    (huniq : ∀ c ∈ Icc (-1 : ℝ) 1, (a + P * c - b) ^ 2 + Q ^ 2 * (1 - c ^ 2) = ρ ^ 2 → c = cA)
    {α β : ℝ} (h1 : a + P * cos α = b + ρ * cos β) (h2 : Q * sin α = ρ * sin β) :
    cos α = cA ∧ cos β = cB ∧ (sin α = sA ∧ sin β = sB ∨ sin α = -sA ∧ sin β = -sB) := by
  have pα := cos_sq_add_sin_sq α
  have pβ := cos_sq_add_sin_sq β
  have hcα : cos α = cA := by
    refine huniq (cos α) ⟨neg_one_le_cos α, cos_le_one α⟩ ?_
    have e1 : a + P * cos α - b = ρ * cos β := by linarith
    have e2 : Q ^ 2 * (1 - cos α ^ 2) = (ρ * sin β) ^ 2 := by
      rw [← h2, mul_pow]
      linear_combination -Q ^ 2 * pα
    rw [e1, e2]
    linear_combination ρ ^ 2 * pβ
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

/-- A tilted ellipse and a level circle whose projections cross do not meet when the tilt is
large: with the notation of `GaussLinking.cos_sin_of_ellipse_circle_meet`, when
`|h₁ - h₂| < k sA`. -/
theorem tiltedEllipse_ne {a b P Q ρ k h₁ h₂ cA sA cB sB : ℝ} (hρ : 0 < ρ)
    (hA1 : cA ^ 2 + sA ^ 2 = 1) (hx : a + P * cA = b + ρ * cB) (hy : Q * sA = ρ * sB)
    (huniq : ∀ c ∈ Icc (-1 : ℝ) 1, (a + P * c - b) ^ 2 + Q ^ 2 * (1 - c ^ 2) = ρ ^ 2 → c = cA)
    (hk : |h₁ - h₂| < k * sA) (s t : ℝ) :
    tiltedEllipse a P Q k h₁ s ≠ tiltedCircle b ρ 0 h₂ t := by
  intro h
  have h1 : a + P * cos (2 * π * s) = b + ρ * cos (2 * π * t) := congrArg Prod.fst h
  have h2 : Q * sin (2 * π * s) = ρ * sin (2 * π * t) :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have h3 : k * sin (2 * π * s) + h₁ = 0 * sin (2 * π * t) + h₂ :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  obtain ⟨-, -, ⟨hs, -⟩ | ⟨hs, -⟩⟩ := cos_sin_of_ellipse_circle_meet hρ hA1 hx hy huniq h1 h2
  · rw [hs, zero_mul, zero_add] at h3
    have := neg_abs_le (h₁ - h₂)
    linarith
  · rw [hs, zero_mul, zero_add] at h3
    have := le_abs_self (h₁ - h₂)
    linarith

/-- **The Gauss linking integral of a tilted ellipse and a level circle.**  Let the plane ellipse
of centre `(a, 0)` and semi-axes `P`, `Q` and the plane circle of centre `(b, 0)` and radius `ρ`
meet at a point of the upper half plane whose angles on the two curves have the cosines `cA`,
`cB` and the sines `sA`, `sB`, and let `cA` be the only cosine of an angle of the ellipse at
which the two curves meet, so that they meet at this point and at its mirror image only.  Lift
the ellipse to the height `k sin θ + h₁` over its point of angle `θ` and the circle to the
constant height `h₂`.  If `|h₁ - h₂| < k sA`, so that the first curve passes above the second at
the meeting point of the upper half plane and below it at the other one, and if the two plane
curves cross there, the Gauss linking integral of the two curves is `4π` times the sign of
`Q cA sB - P sA cB`, the sense of that crossing. -/
theorem gaussLinking_tiltedEllipse {a b P Q ρ k h₁ h₂ cA sA cB sB : ℝ}
    (hρ : 0 < ρ) (hA1 : cA ^ 2 + sA ^ 2 = 1) (hB1 : cB ^ 2 + sB ^ 2 = 1) (hsA : 0 < sA)
    (hsB : 0 < sB) (hx : a + P * cA = b + ρ * cB) (hy : Q * sA = ρ * sB)
    (huniq : ∀ c ∈ Icc (-1 : ℝ) 1, (a + P * c - b) ^ 2 + Q ^ 2 * (1 - c ^ 2) = ρ ^ 2 → c = cA)
    (hd : Q * cA * sB - P * sA * cB ≠ 0) (hk : |h₁ - h₂| < k * sA) :
    gaussLinking 1 (tiltedEllipse a P Q k h₁) (tiltedCircle b ρ 0 h₂) =
      4 * π * (SignType.sign (Q * cA * sB - P * sA * cB) : ℝ) := by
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
  have hne := tiltedEllipse_ne (P := P) hρ hA1 hx hy huniq hk
  have hC : ∀ p ∈ ({(σ, τ), (1 - σ, 1 - τ)} : Finset (ℝ × ℝ)),
      p ∈ Ioo (0 : ℝ) (0 + 1) ×ˢ Ioo (0 : ℝ) (0 + 1) := by
    intro p hp
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨⟨hσ0, by linarith⟩, ⟨hτ0, by linarith⟩⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hCz : ∀ p ∈ ({(σ, τ), (1 - σ, 1 - τ)} : Finset (ℝ × ℝ)),
      planeDistSq (tiltedEllipse a P Q k h₁) (tiltedCircle b ρ 0 h₂) p = 0 := by
    intro p hp
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [planeDistSq_eq_zero_iff]
    rcases hp with rfl | rfl
    · simp only [tiltedEllipse, tiltedCircle, e2σ, e2τ, cosA, cosB, sinA, sinB]
      exact ⟨hx, hy⟩
    · simp only [tiltedEllipse, tiltedCircle, e2σ', e2τ', cos_two_pi_sub, sin_two_pi_sub, cosA,
        cosB, sinA, sinB]
      exact ⟨hx, by linarith⟩
  have hzero : ∀ p ∈ Icc (0 : ℝ) (0 + 1) ×ˢ Icc (0 : ℝ) (0 + 1),
      planeDistSq (tiltedEllipse a P Q k h₁) (tiltedCircle b ρ 0 h₂) p = 0 →
        p ∈ ({(σ, τ), (1 - σ, 1 - τ)} : Finset (ℝ × ℝ)) := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩ hp
    rw [zero_add] at hs ht
    rw [planeDistSq_eq_zero_iff] at hp
    obtain ⟨h1, h2⟩ := hp
    obtain ⟨hcs, hct, ⟨hss, hst⟩ | ⟨hss, hst⟩⟩ :=
      cos_sin_of_ellipse_circle_meet hρ hA1 hx hy huniq h1 h2
    · rw [Finset.mem_insert]
      refine Or.inl (Prod.ext ?_ ?_)
      · exact eq_arccos_div_of_sin_pos hs hcs (by rw [hss]; exact hsA)
      · exact eq_arccos_div_of_sin_pos ht hct (by rw [hst]; exact hsB)
    · rw [Finset.mem_insert, Finset.mem_singleton]
      refine Or.inr (Prod.ext ?_ ?_)
      · exact eq_one_sub_arccos_div_of_sin_neg hs hcs (by rw [hss]; linarith)
      · exact eq_one_sub_arccos_div_of_sin_neg ht hct (by rw [hst]; linarith)
  have hdet : ∀ s t, crossDet (tiltedEllipse a P Q k h₁) (tiltedCircle b ρ 0 h₂) (s, t) =
      (2 * π) ^ 2 * ρ *
        (Q * cos (2 * π * s) * sin (2 * π * t) - P * sin (2 * π * s) * cos (2 * π * t)) := by
    intro s t
    simp only [crossDet, (hasDerivAt_tiltedEllipse a P Q k h₁ s).deriv,
      (hasDerivAt_tiltedCircle b ρ 0 h₂ t).deriv]
    ring
  have h3 : 0 < (2 * π) ^ 2 * ρ := by positivity
  have hd1 : crossDet (tiltedEllipse a P Q k h₁) (tiltedCircle b ρ 0 h₂) (σ, τ) =
      (2 * π) ^ 2 * ρ * (Q * cA * sB - P * sA * cB) := by
    rw [hdet, e2σ, e2τ, cosA, cosB, sinA, sinB]
  have hd2 : crossDet (tiltedEllipse a P Q k h₁) (tiltedCircle b ρ 0 h₂) (1 - σ, 1 - τ) =
      -((2 * π) ^ 2 * ρ * (Q * cA * sB - P * sA * cB)) := by
    rw [hdet, e2σ', e2τ', cos_two_pi_sub, sin_two_pi_sub, cos_two_pi_sub, sin_two_pi_sub, cosA,
      cosB, sinA, sinB]
    ring
  have htrans : ∀ p ∈ ({(σ, τ), (1 - σ, 1 - τ)} : Finset (ℝ × ℝ)),
      crossDet (tiltedEllipse a P Q k h₁) (tiltedCircle b ρ 0 h₂) p ≠ 0 := by
    intro p hp
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [hd1]
      exact mul_ne_zero h3.ne' hd
    · rw [hd2]
      exact neg_ne_zero.2 (mul_ne_zero h3.ne' hd)
  have hh1 : 0 < heightDiff (tiltedEllipse a P Q k h₁) (tiltedCircle b ρ 0 h₂) (σ, τ) := by
    simp only [heightDiff, tiltedEllipse, tiltedCircle, e2σ, sinA]
    have := neg_abs_le (h₁ - h₂)
    linarith
  have hh2 : ¬ 0 < heightDiff (tiltedEllipse a P Q k h₁) (tiltedCircle b ρ 0 h₂)
      (1 - σ, 1 - τ) := by
    simp only [heightDiff, tiltedEllipse, tiltedCircle, e2σ', sin_two_pi_sub, sinA]
    have := le_abs_self (h₁ - h₂)
    linarith
  have hpne : ((σ, τ) : ℝ × ℝ) ≠ (1 - σ, 1 - τ) := by
    intro h
    have := congrArg Prod.fst h
    simp only at this
    linarith
  rw [gaussLinking_eq_sum_over one_pos (contDiff_tiltedEllipse a P Q k h₁)
    (contDiff_tiltedCircle b ρ 0 h₂) (periodic_tiltedEllipse a P Q k h₁)
    (periodic_tiltedCircle b ρ 0 h₂) hne hC hCz hzero htrans,
    Finset.sum_filter, Finset.sum_pair hpne, if_pos hh1, if_neg hh2, add_zero, hd1,
    sign_mul, sign_pos h3, one_mul]

/-- **A tilted ellipse and its lifted copy are not linked**: the Gauss linking integral of a
tilted ellipse lifted by `u > 0` and the tilted ellipse itself is `0`. -/
theorem gaussLinking_tiltedEllipse_add {a P Q k h u : ℝ} (hQ : 0 < Q) (hu : 0 < u) :
    gaussLinking 1 (tiltedEllipse a P Q k (h + u)) (tiltedEllipse a P Q k h) = 0 := by
  have e : tiltedEllipse a P Q k (h + u) = fun t => tiltedEllipse a P Q k h t + (0, 0, u) := by
    funext t
    simp only [tiltedEllipse, Prod.mk_add_mk, add_zero]
    rw [add_assoc]
  have hsin : ∀ s t, planeDistSq (tiltedEllipse a P Q k h) (tiltedEllipse a P Q k h) (s, t) = 0 →
      sin (2 * π * s) = sin (2 * π * t) := by
    intro s t hp
    rw [planeDistSq_eq_zero_iff] at hp
    have h2 : Q * sin (2 * π * s) = Q * sin (2 * π * t) := hp.2
    exact mul_left_cancel₀ hQ.ne' h2
  have hne : ∀ s t,
      tiltedEllipse a P Q k h s + ((0 : ℝ), (0 : ℝ), u) ≠ tiltedEllipse a P Q k h t := by
    intro s t heq
    have h2 : Q * sin (2 * π * s) + 0 = Q * sin (2 * π * t) :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) heq
    have h3 : k * sin (2 * π * s) + h + u = k * sin (2 * π * t) + h :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) heq
    have h4 : sin (2 * π * s) = sin (2 * π * t) := by
      rw [add_zero] at h2
      exact mul_left_cancel₀ hQ.ne' h2
    rw [h4] at h3
    linarith
  rw [e, gaussLinking_symm zero_le_one
    (((contDiff_tiltedEllipse a P Q k h).add contDiff_const).of_le (by norm_num))
    ((contDiff_tiltedEllipse a P Q k h).of_le (by norm_num)) hne,
    gaussLinking_add_vertical_eq_sum one_pos (contDiff_tiltedEllipse a P Q k h)
      (periodic_tiltedEllipse a P Q k h) ∅ (by simp) (fun s t hp hpos => ?_) (by simp) (by simp)
      hu (by simp)]
  · simp
  · exfalso
    have h4 := hsin s t hp
    simp only [heightDiff, tiltedEllipse, h4, sub_self, lt_self_iff_false] at hpos

end GaussLinking
