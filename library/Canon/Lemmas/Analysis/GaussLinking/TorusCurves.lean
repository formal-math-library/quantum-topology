/-
The Gauss linking integrals of longitudes, of meridians and of diagonal curves on nested tori of
revolution.
-/
import Canon.Lemmas.Analysis.GaussLinking.Flatten.Crossings
import Canon.Lemmas.Analysis.GaussLinking.ArcLinking

/-!
# Gauss linking integrals of curves on nested tori of revolution

Consider the tori of revolution about the first coordinate axis of `ℝ × ℝ × ℝ` with core circle of
radius `4` in the plane `x = 0` and tube radius `ρ`; the point with angle `s` around the tube and
angle `u` around the axis is `GaussLinking.torusPoint ρ s u`.

* Two longitudes `u ↦ torusPoint ρ 0 u` are circles in the plane `x = 0`: their Gauss linking
  integral vanishes (`GaussLinking.gaussLinking_torusPoint_longitude`).
* Two meridians `s ↦ torusPoint ρ s 0` are circles in the plane `y = 0`: their Gauss linking
  integral vanishes (`GaussLinking.gaussLinking_torusPoint_meridian`).
* Two diagonal curves `u ↦ torusPoint ρ u u` on tori of different tube radii `ρ' < ρ` wind once
  around each other: their Gauss linking integral is `4π`
  (`GaussLinking.gaussLinking_torusPoint_diagonal`).  The inner curve is shrunk to the core
  circle, and the integral with the core circle is computed by the crossings of the plane
  projections.

These are the edges of the images in `ℝ³` of the vertical bands over a longitude and over a
meridian of the torus, and of the image of the band over a longitude under a Dehn twist.
-/

open Real Set

namespace GaussLinking

/-- The point with angle `s` around the tube and angle `u` around the axis on the torus of
revolution about the first coordinate axis, with core circle of radius `4` and tube radius
`ρ`. -/
noncomputable def torusPoint (ρ s u : ℝ) : ℝ × ℝ × ℝ :=
  (ρ * sin s, (4 + ρ * cos s) * sin u, (4 + ρ * cos s) * cos u)

/-- The velocity of a curve that stays in a plane `x = k` has vanishing first coordinate. -/
theorem deriv_fst_eq_zero {c : ℝ → ℝ × ℝ × ℝ} {k : ℝ} (hc : ∀ s, (c s).1 = k) (s : ℝ) :
    (deriv c s).1 = 0 := by
  by_cases h : DifferentiableAt ℝ c s
  · have h₁ : HasDerivAt (fun τ => (c τ).1) (deriv c s).1 s := h.hasDerivAt.fst
    have h₂ : (fun τ => (c τ).1) = fun _ => k := funext hc
    rw [h₂] at h₁
    exact h₁.unique (hasDerivAt_const s k)
  · rw [deriv_zero_of_not_differentiableAt h]
    rfl

/-- The Gauss linking integral of two curves lying in one plane `x = k` vanishes. -/
theorem gaussLinking_eq_zero_of_fst_eq {T k : ℝ} {c₁ c₂ : ℝ → ℝ × ℝ × ℝ}
    (hc₁ : ∀ s, (c₁ s).1 = k) (hc₂ : ∀ t, (c₂ t).1 = k) : gaussLinking T c₁ c₂ = 0 := by
  have h : ∀ s t, gaussIntegrand (deriv c₁ s) (deriv c₂ t) (c₁ s - c₂ t) = 0 := by
    intro s t
    have e₁ := deriv_fst_eq_zero hc₁ s
    have e₂ := deriv_fst_eq_zero hc₂ t
    simp [gaussIntegrand, det3, e₁, e₂, hc₁ s, hc₂ t]
  simp [gaussLinking, h]

/-- **Longitudes do not link.**  The Gauss linking integral of two longitudes of tori of
revolution about the same axis and with the same core circle vanishes: both are circles in the
plane of the core circle. -/
theorem gaussLinking_torusPoint_longitude (T ρ ρ' : ℝ) :
    gaussLinking T (fun u => torusPoint ρ 0 u) (fun u => torusPoint ρ' 0 u) = 0 :=
  gaussLinking_eq_zero_of_fst_eq (k := 0) (fun s => by simp [torusPoint])
    (fun s => by simp [torusPoint])

/-- The Gauss linking integral of two curves lying in the plane `y = 0` vanishes. -/
theorem gaussLinking_eq_zero_of_snd_fst_eq {T : ℝ} {c₁ c₂ : ℝ → ℝ × ℝ × ℝ}
    (hc₁ : ∀ s, (c₁ s).2.1 = 0) (hc₂ : ∀ t, (c₂ t).2.1 = 0) : gaussLinking T c₁ c₂ = 0 := by
  have h : ∀ s t, gaussIntegrand (deriv c₁ s) (deriv c₂ t) (c₁ s - c₂ t) = 0 := by
    intro s t
    have e₁ := deriv_snd_fst_eq_zero hc₁ s
    have e₂ := deriv_snd_fst_eq_zero hc₂ t
    simp [gaussIntegrand, det3, e₁, e₂, hc₁ s, hc₂ t]
  simp [gaussLinking, h]

/-- **Meridians do not link.**  The Gauss linking integral of two meridians `s ↦ torusPoint ρ s 0`
of tori of revolution about the same axis and with the same core circle vanishes: both are
circles in the plane `y = 0`. -/
theorem gaussLinking_torusPoint_meridian (T ρ ρ' : ℝ) :
    gaussLinking T (fun s => torusPoint ρ s 0) (fun s => torusPoint ρ' s 0) = 0 :=
  gaussLinking_eq_zero_of_snd_fst_eq (fun s => by simp [torusPoint])
    (fun s => by simp [torusPoint])

/-- Diagonal curves on tori of different tube radii, both less than the core radius, are
disjoint. -/
theorem torusPoint_diagonal_ne {ρ ρ' : ℝ} (h0 : 0 ≤ ρ') (h : ρ' < ρ) (h4 : ρ < 4) (s t : ℝ) :
    torusPoint ρ s s ≠ torusPoint ρ' t t := by
  intro he
  simp only [torusPoint, Prod.mk.injEq] at he
  obtain ⟨h1, h2, h3⟩ := he
  have hR : 0 < 4 + ρ * cos s := by nlinarith [neg_one_le_cos s, cos_le_one s]
  have hR' : 0 < 4 + ρ' * cos t := by nlinarith [neg_one_le_cos t, cos_le_one t]
  have hsq : (4 + ρ * cos s) ^ 2 = (4 + ρ' * cos t) ^ 2 := by
    have e1 : (4 + ρ * cos s) ^ 2 =
        ((4 + ρ * cos s) * sin s) ^ 2 + ((4 + ρ * cos s) * cos s) ^ 2 := by
      linear_combination (-(4 + ρ * cos s) ^ 2) * sin_sq_add_cos_sq s
    have e2 : (4 + ρ' * cos t) ^ 2 =
        ((4 + ρ' * cos t) * sin t) ^ 2 + ((4 + ρ' * cos t) * cos t) ^ 2 := by
      linear_combination (-(4 + ρ' * cos t) ^ 2) * sin_sq_add_cos_sq t
    rw [e1, e2, h2, h3]
  have hRR : 4 + ρ * cos s = 4 + ρ' * cos t := by nlinarith
  have hc : ρ * cos s = ρ' * cos t := by linarith
  have hρ : ρ ^ 2 = ρ' ^ 2 := by
    have e1 : ρ ^ 2 = (ρ * sin s) ^ 2 + (ρ * cos s) ^ 2 := by
      linear_combination (-ρ ^ 2) * sin_sq_add_cos_sq s
    have e2 : ρ' ^ 2 = (ρ' * sin t) ^ 2 + (ρ' * cos t) ^ 2 := by
      linear_combination (-ρ' ^ 2) * sin_sq_add_cos_sq t
    rw [e1, e2, h1, hc]
  nlinarith

/-- The velocity of a diagonal curve. -/
theorem hasDerivAt_torusPoint_diagonal (ρ s : ℝ) :
    HasDerivAt (fun s => torusPoint ρ s s)
      (ρ * cos s, ρ * -sin s * sin s + (4 + ρ * cos s) * cos s,
        ρ * -sin s * cos s + (4 + ρ * cos s) * -sin s) s := by
  have hs := hasDerivAt_sin s
  have hc := hasDerivAt_cos s
  have hR : HasDerivAt (fun s => 4 + ρ * cos s) (ρ * -sin s) s := (hc.const_mul ρ).const_add 4
  exact (hs.const_mul ρ).prodMk ((hR.mul hs).prodMk (hR.mul hc))

/-- The diagonal curves are smooth, jointly in the tube radius and the angle. -/
theorem contDiff_torusPoint_diagonal {n : WithTop ℕ∞} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n fun p : ℝ × ℝ => torusPoint (f p) p.2 p.2 := by
  have hs : ContDiff ℝ n fun p : ℝ × ℝ => sin p.2 := contDiff_sin.comp contDiff_snd
  have hc : ContDiff ℝ n fun p : ℝ × ℝ => cos p.2 := contDiff_cos.comp contDiff_snd
  have hR : ContDiff ℝ n fun p : ℝ × ℝ => 4 + f p * cos p.2 := contDiff_const.add (hf.mul hc)
  exact (hf.mul hs).prodMk ((hR.mul hs).prodMk (hR.mul hc))

/-- The diagonal curves have period `2π`. -/
theorem torusPoint_diagonal_periodic (ρ : ℝ) :
    Function.Periodic (fun s => torusPoint ρ s s) (2 * π) := fun s => by
  simp [torusPoint]

/-- In the interval `[-π / 2, 3π / 2]` the sine vanishes only at `0` and at `π`. -/
theorem eq_zero_or_eq_pi_of_sin_eq_zero {s : ℝ} (hs : sin s = 0) (h1 : -(π / 2) ≤ s)
    (h2 : s ≤ -(π / 2) + 2 * π) : s = 0 ∨ s = π := by
  obtain ⟨n, rfl⟩ := Real.sin_eq_zero_iff.1 hs
  have hpi := Real.pi_pos
  have hn0 : (-1 : ℝ) < n := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hn1 : (n : ℝ) < 2 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hn0' : -1 < n := by exact_mod_cast hn0
  have hn1' : n < 2 := by exact_mod_cast hn1
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl
  · left; simp
  · right; simp

/-- The squared distance of the plane projections of a point of a diagonal curve and a point of
the core circle. -/
theorem planeDistSq_torusPoint_diagonal_core (ρ : ℝ) (p : ℝ × ℝ) :
    planeDistSq (fun s => torusPoint ρ s s) (fun u => torusPoint 0 u u) p =
      (ρ * sin p.1) ^ 2 + ((4 + ρ * cos p.1) * sin p.1 - 4 * sin p.2) ^ 2 := by
  simp [planeDistSq, torusPoint]

/-- The difference of the heights of a point of a diagonal curve and a point of the core
circle. -/
theorem heightDiff_torusPoint_diagonal_core (ρ : ℝ) (p : ℝ × ℝ) :
    heightDiff (fun s => torusPoint ρ s s) (fun u => torusPoint 0 u u) p =
      (4 + ρ * cos p.1) * cos p.1 - 4 * cos p.2 := by
  simp [heightDiff, torusPoint]

/-- The determinant of the projected velocities of a diagonal curve and of the core circle. -/
theorem crossDet_torusPoint_diagonal_core (ρ : ℝ) (p : ℝ × ℝ) :
    crossDet (fun s => torusPoint ρ s s) (fun u => torusPoint 0 u u) p =
      4 * ρ * cos p.1 * cos p.2 := by
  simp only [crossDet, (hasDerivAt_torusPoint_diagonal ρ p.1).deriv,
    (hasDerivAt_torusPoint_diagonal 0 p.2).deriv]
  ring

/-- A diagonal curve is smooth. -/
theorem contDiff_torusPoint_diagonal_curve {n : WithTop ℕ∞} (ρ : ℝ) :
    ContDiff ℝ n fun s => torusPoint ρ s s := by
  have hR : ContDiff ℝ n fun s : ℝ => 4 + ρ * cos s :=
    contDiff_const.add (contDiff_const.mul contDiff_cos)
  exact (contDiff_const.mul contDiff_sin).prodMk
    ((hR.mul contDiff_sin).prodMk (hR.mul contDiff_cos))

/-- **A diagonal curve winds once around the core circle.**  The Gauss linking integral of the
diagonal curve on the torus of tube radius `ρ`, `0 < ρ < 4`, with the core circle, run through
in the same direction, is `4π`. -/
theorem gaussLinking_torusPoint_diagonal_core {ρ : ℝ} (h0 : 0 < ρ) (h4 : ρ < 4) :
    gaussLinking (2 * π) (fun s => torusPoint ρ s s) (fun u => torusPoint 0 u u) = 4 * π := by
  classical
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hC : ∀ p ∈ ({((0 : ℝ), (0 : ℝ)), ((0 : ℝ), π), (π, (0 : ℝ)), (π, π)} : Finset (ℝ × ℝ)),
      p = (0, 0) ∨ p = (0, π) ∨ p = (π, 0) ∨ p = (π, π) := fun p hp => by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hp
  have key := gaussLinking_eq_sum_crossings (c₁ := fun s => torusPoint ρ s s)
    (c₂ := fun u => torusPoint 0 u u) h2pi (contDiff_torusPoint_diagonal_curve ρ)
    (contDiff_torusPoint_diagonal_curve 0)
    (torusPoint_diagonal_periodic ρ) (torusPoint_diagonal_periodic 0)
    (fun s t => torusPoint_diagonal_ne le_rfl h0 h4 s t) (a := -(π / 2)) (b := -(π / 2))
    (C := {((0 : ℝ), (0 : ℝ)), ((0 : ℝ), π), (π, (0 : ℝ)), (π, π)}) ?_ ?_ ?_ ?_
  · rw [key]
    have n1 : ((0 : ℝ), (0 : ℝ)) ∉ ({((0 : ℝ), π), (π, (0 : ℝ)), (π, π)} : Finset (ℝ × ℝ)) := by
      simp [hpi.ne]
    have n2 : ((0 : ℝ), π) ∉ ({(π, (0 : ℝ)), (π, π)} : Finset (ℝ × ℝ)) := by
      simp [hpi.ne]
    have n3 : (π, (0 : ℝ)) ∉ ({(π, π)} : Finset (ℝ × ℝ)) := by
      simp [hpi.ne]
    rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_insert n3, Finset.sum_singleton]
    simp only [heightDiff_torusPoint_diagonal_core, crossDet_torusPoint_diagonal_core, cos_zero,
      cos_pi]
    have s1 : SignType.sign ((4 + ρ * 1) * 1 - 4 * 1) = (1 : SignType) := sign_pos (by linarith)
    have s2 : SignType.sign (4 * ρ * 1 * 1) = (1 : SignType) := sign_pos (by linarith)
    have s3 : SignType.sign ((4 + ρ * 1) * 1 - 4 * -1) = (1 : SignType) := sign_pos (by linarith)
    have s4 : SignType.sign (4 * ρ * 1 * -1) = (-1 : SignType) := sign_neg (by linarith)
    have s5 : SignType.sign ((4 + ρ * -1) * -1 - 4 * 1) = (-1 : SignType) :=
      sign_neg (by linarith)
    have s6 : SignType.sign (4 * ρ * -1 * 1) = (-1 : SignType) := sign_neg (by linarith)
    have s7 : SignType.sign ((4 + ρ * -1) * -1 - 4 * -1) = (1 : SignType) :=
      sign_pos (by linarith)
    have s8 : SignType.sign (4 * ρ * -1 * -1) = (1 : SignType) := sign_pos (by linarith)
    rw [s1, s2, s3, s4, s5, s6, s7, s8]
    simp
    ring
  · intro p hp
    rcases hC p hp with rfl | rfl | rfl | rfl <;>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith
  · intro p hp
    rw [planeDistSq_torusPoint_diagonal_core]
    rcases hC p hp with rfl | rfl | rfl | rfl <;> simp
  · rintro ⟨s, u⟩ ⟨⟨hs1, hs2⟩, ⟨hu1, hu2⟩⟩ hz
    rw [planeDistSq_torusPoint_diagonal_core] at hz
    simp only at hz hs1 hs2 hu1 hu2
    have hz1 : ρ * sin s = 0 := by
      nlinarith [sq_nonneg (ρ * sin s), sq_nonneg ((4 + ρ * cos s) * sin s - 4 * sin u)]
    have hss : sin s = 0 := (mul_eq_zero.1 hz1).resolve_left h0.ne'
    have hz2 : (4 + ρ * cos s) * sin s - 4 * sin u = 0 := by
      nlinarith [sq_nonneg (ρ * sin s), sq_nonneg ((4 + ρ * cos s) * sin s - 4 * sin u)]
    have hsu : sin u = 0 := by
      rw [hss] at hz2
      linarith
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases eq_zero_or_eq_pi_of_sin_eq_zero hss hs1 hs2 with rfl | rfl <;>
      rcases eq_zero_or_eq_pi_of_sin_eq_zero hsu hu1 hu2 with rfl | rfl <;> simp
  · intro p hp
    rw [crossDet_torusPoint_diagonal_core]
    rcases hC p hp with rfl | rfl | rfl | rfl <;> simp [h0.ne']

/-- **Diagonal curves on nested tori wind once around each other.**  For tube radii
`0 ≤ ρ' < ρ < 4`, the Gauss linking integral of the diagonal curves on the tori of tube radii `ρ`
and `ρ'` is `4π`. -/
theorem gaussLinking_torusPoint_diagonal {ρ ρ' : ℝ} (h0 : 0 ≤ ρ') (h : ρ' < ρ) (h4 : ρ < 4) :
    gaussLinking (2 * π) (fun s => torusPoint ρ s s) (fun u => torusPoint ρ' u u) = 4 * π := by
  have hfam := gaussLinking_eq_of_smooth_family (g₁ := fun _ s => torusPoint ρ s s)
    (g₂ := fun v u => torusPoint (ρ' * cos v ^ 2) u u) (T := 2 * π)
    (contDiff_torusPoint_diagonal (f := fun _ => ρ) contDiff_const)
    (contDiff_torusPoint_diagonal (f := fun p => ρ' * cos p.1 ^ 2)
      (contDiff_const.mul ((contDiff_cos.comp contDiff_fst).pow 2)))
    (fun _ s => torusPoint_diagonal_periodic ρ s)
    (fun v u => torusPoint_diagonal_periodic (ρ' * cos v ^ 2) u)
    (fun v s t => torusPoint_diagonal_ne (mul_nonneg h0 (sq_nonneg _))
      (lt_of_le_of_lt (by nlinarith [cos_sq_le_one v, sq_nonneg (cos v)]) h) h4 s t)
    0 (π / 2)
  simp only [cos_zero, one_pow, mul_one, cos_pi_div_two, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero] at hfam
  rw [hfam]
  exact gaussLinking_torusPoint_diagonal_core (lt_of_le_of_lt h0 h) h4

end GaussLinking
