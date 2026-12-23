/-
The Gauss linking integrals of the slope curves on nested tori of revolution.
-/
import Canon.Lemmas.Analysis.GaussLinking.TorusCurves
import Canon.Lemmas.Analysis.GaussLinking.Covering

/-!
# Gauss linking integrals of slope curves on nested tori of revolution

On the torus of revolution about the first coordinate axis with core circle of radius `4` and
tube radius `ρ`, the slope-`(p, q)` curve `s ↦ torusPoint ρ (p s) (q s)` winds `p` times around
the tube while it goes `q` times around the axis.  For tube radii `0 ≤ ρ' < ρ < 4` and all
integers `p`, `q` the Gauss linking integral of the slope-`(p, q)` curves on the two tori is
`4πpq` (`GaussLinking.gaussLinking_torusPoint_slope`): each of the two torus curves winds `pq`
times around the other.

The inner curve is shrunk to the core circle, run through `q` times, which multiplies the
integral by `q`.  Seen along the axis of revolution, the core circle is a circle of radius `4`
and the outer curve has polar radius `4 + ρ cos (p s)` at the angle `q s`; for `p ≥ 1` they cross
at the `2p` parameters where `cos (p s) = 0`, always with the same sign, so the outer curve winds
`p` times around the core circle (`GaussLinking.gaussLinking_torusPoint_slope_core`).  To look
along the first coordinate axis the coordinates are permuted cyclically, which does not change
the Gauss linking integral (`GaussLinking.gaussLinking_cyc`).
-/

open Real Set

namespace GaussLinking

/-! ### Cyclic permutation of the coordinates -/

/-- The cyclic permutation `(x, y, z) ↦ (y, z, x)` of the coordinates of `ℝ × ℝ × ℝ`. -/
def cyc : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearEquiv.prodComm ℝ ℝ (ℝ × ℝ)).trans (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ)

/-- The cyclic permutation of the coordinates, in coordinates. -/
theorem cyc_apply (p : ℝ × ℝ × ℝ) : cyc p = (p.2.1, p.2.2, p.1) := rfl

/-- The Gauss integrand is invariant under the cyclic permutation of the coordinates. -/
theorem gaussIntegrand_cyc (a b d : ℝ × ℝ × ℝ) :
    gaussIntegrand (cyc a) (cyc b) (cyc d) = gaussIntegrand a b d := by
  have e₁ : det3 (cyc a) (cyc b) (cyc d) = det3 a b d := by
    simp only [det3, cyc_apply]
    ring
  have e₂ : dot3 (cyc d) (cyc d) = dot3 d d := by
    simp only [dot3, cyc_apply]
    ring
  simp only [gaussIntegrand, e₁, e₂]

/-- The velocity of a curve with cyclically permuted coordinates. -/
theorem deriv_cyc (c : ℝ → ℝ × ℝ × ℝ) (s : ℝ) :
    deriv (fun s => cyc (c s)) s = cyc (deriv c s) := by
  rw [← fderiv_apply_one_eq_deriv, ← fderiv_apply_one_eq_deriv]
  have := ContinuousLinearEquiv.comp_fderiv (f := c) (x := s) cyc
  rw [show (fun s => cyc (c s)) = cyc ∘ c from rfl, this]
  rfl

/-- The Gauss linking integral does not change when the coordinates of both curves are permuted
cyclically. -/
theorem gaussLinking_cyc (T : ℝ) (c₁ c₂ : ℝ → ℝ × ℝ × ℝ) :
    gaussLinking T (fun s => cyc (c₁ s)) (fun t => cyc (c₂ t)) = gaussLinking T c₁ c₂ := by
  unfold gaussLinking
  simp only [deriv_cyc, ← map_sub, gaussIntegrand_cyc]

/-! ### Slope curves -/

/-- Points of two tori of revolution with the same core circle and different tube radii, both
less than the core radius, are different. -/
theorem torusPoint_ne {ρ ρ' : ℝ} (h0 : 0 ≤ ρ') (h : ρ' < ρ) (h4 : ρ < 4) (a b a' b' : ℝ) :
    torusPoint ρ a b ≠ torusPoint ρ' a' b' := by
  intro he
  simp only [torusPoint, Prod.mk.injEq] at he
  obtain ⟨h1, h2, h3⟩ := he
  have hR : 0 < 4 + ρ * cos a := by nlinarith [neg_one_le_cos a, cos_le_one a]
  have hR' : 0 < 4 + ρ' * cos a' := by nlinarith [neg_one_le_cos a', cos_le_one a']
  have hsq : (4 + ρ * cos a) ^ 2 = (4 + ρ' * cos a') ^ 2 := by
    have e1 : (4 + ρ * cos a) ^ 2 =
        ((4 + ρ * cos a) * sin b) ^ 2 + ((4 + ρ * cos a) * cos b) ^ 2 := by
      linear_combination (-(4 + ρ * cos a) ^ 2) * sin_sq_add_cos_sq b
    have e2 : (4 + ρ' * cos a') ^ 2 =
        ((4 + ρ' * cos a') * sin b') ^ 2 + ((4 + ρ' * cos a') * cos b') ^ 2 := by
      linear_combination (-(4 + ρ' * cos a') ^ 2) * sin_sq_add_cos_sq b'
    rw [e1, e2, h2, h3]
  have hRR : 4 + ρ * cos a = 4 + ρ' * cos a' := by nlinarith
  have hc : ρ * cos a = ρ' * cos a' := by linarith
  have hρ : ρ ^ 2 = ρ' ^ 2 := by
    have e1 : ρ ^ 2 = (ρ * sin a) ^ 2 + (ρ * cos a) ^ 2 := by
      linear_combination (-ρ ^ 2) * sin_sq_add_cos_sq a
    have e2 : ρ' ^ 2 = (ρ' * sin a') ^ 2 + (ρ' * cos a') ^ 2 := by
      linear_combination (-ρ' ^ 2) * sin_sq_add_cos_sq a'
    rw [e1, e2, h1, hc]
  nlinarith

/-- The velocity of a slope curve. -/
theorem hasDerivAt_torusPoint_slope (ρ p q s : ℝ) :
    HasDerivAt (fun s => torusPoint ρ (p * s) (q * s))
      (ρ * (cos (p * s) * p),
        ρ * (-sin (p * s) * p) * sin (q * s) + (4 + ρ * cos (p * s)) * (cos (q * s) * q),
        ρ * (-sin (p * s) * p) * cos (q * s) + (4 + ρ * cos (p * s)) * (-sin (q * s) * q)) s := by
  have hp : HasDerivAt (fun s : ℝ => p * s) p s := by
    simpa using (hasDerivAt_id s).const_mul p
  have hq : HasDerivAt (fun s : ℝ => q * s) q s := by
    simpa using (hasDerivAt_id s).const_mul q
  have hsp : HasDerivAt (fun s => sin (p * s)) (cos (p * s) * p) s :=
    (hasDerivAt_sin (p * s)).comp s hp
  have hcp : HasDerivAt (fun s => cos (p * s)) (-sin (p * s) * p) s :=
    (hasDerivAt_cos (p * s)).comp s hp
  have hsq : HasDerivAt (fun s => sin (q * s)) (cos (q * s) * q) s :=
    (hasDerivAt_sin (q * s)).comp s hq
  have hcq : HasDerivAt (fun s => cos (q * s)) (-sin (q * s) * q) s :=
    (hasDerivAt_cos (q * s)).comp s hq
  have hR : HasDerivAt (fun s => 4 + ρ * cos (p * s)) (ρ * (-sin (p * s) * p)) s :=
    (hcp.const_mul ρ).const_add 4
  exact (hsp.const_mul ρ).prodMk ((hR.mul hsq).prodMk (hR.mul hcq))

/-- The velocity of the core circle. -/
theorem hasDerivAt_torusPoint_core (u : ℝ) :
    HasDerivAt (fun u => torusPoint 0 0 u) (0, 4 * cos u, -(4 * sin u)) u := by
  have h : (fun u => torusPoint 0 0 u) = fun u : ℝ => ((0 : ℝ), 4 * sin u, 4 * cos u) := by
    funext u
    simp [torusPoint]
  rw [h]
  have hc : HasDerivAt (fun u => 4 * cos u) (-(4 * sin u)) u := by
    simpa using (hasDerivAt_cos u).const_mul 4
  exact (hasDerivAt_const u (0 : ℝ)).prodMk (((hasDerivAt_sin u).const_mul 4).prodMk hc)

/-- The slope curves are smooth, jointly in the tube radius and the angle. -/
theorem contDiff_torusPoint_slope {n : WithTop ℕ∞} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ n f)
    (p q : ℝ) : ContDiff ℝ n fun x : ℝ × ℝ => torusPoint (f x) (p * x.2) (q * x.2) := by
  have hsq : ContDiff ℝ n fun x : ℝ × ℝ => sin (q * x.2) :=
    contDiff_sin.comp (contDiff_const.mul contDiff_snd)
  have hcq : ContDiff ℝ n fun x : ℝ × ℝ => cos (q * x.2) :=
    contDiff_cos.comp (contDiff_const.mul contDiff_snd)
  have hsp : ContDiff ℝ n fun x : ℝ × ℝ => sin (p * x.2) :=
    contDiff_sin.comp (contDiff_const.mul contDiff_snd)
  have hcp : ContDiff ℝ n fun x : ℝ × ℝ => cos (p * x.2) :=
    contDiff_cos.comp (contDiff_const.mul contDiff_snd)
  have hR : ContDiff ℝ n fun x : ℝ × ℝ => 4 + f x * cos (p * x.2) :=
    contDiff_const.add (hf.mul hcp)
  exact (hf.mul hsp).prodMk ((hR.mul hsq).prodMk (hR.mul hcq))

/-- A slope curve is smooth. -/
theorem contDiff_torusPoint_slope_curve {n : WithTop ℕ∞} (ρ p q : ℝ) :
    ContDiff ℝ n fun s => torusPoint ρ (p * s) (q * s) := by
  have hR : ContDiff ℝ n fun s : ℝ => 4 + ρ * cos (p * s) :=
    contDiff_const.add (contDiff_const.mul (contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  exact (contDiff_const.mul (contDiff_sin.comp (contDiff_const.mul contDiff_id))).prodMk
    ((hR.mul (contDiff_sin.comp (contDiff_const.mul contDiff_id))).prodMk
      (hR.mul (contDiff_cos.comp (contDiff_const.mul contDiff_id))))

/-- The core circle is smooth. -/
theorem contDiff_torusPoint_core {n : WithTop ℕ∞} : ContDiff ℝ n fun u => torusPoint 0 0 u := by
  have h := contDiff_torusPoint_slope_curve (n := n) 0 0 1
  simpa using h

/-- The slope-`(p, q)` curves, `p` and `q` integers, have period `2π`. -/
theorem torusPoint_slope_periodic (ρ : ℝ) (p q : ℤ) :
    Function.Periodic (fun s => torusPoint ρ (p * s) (q * s)) (2 * π) := fun s => by
  have hp : (p : ℝ) * (s + 2 * π) = p * s + p * (2 * π) := by ring
  have hq : (q : ℝ) * (s + 2 * π) = q * s + q * (2 * π) := by ring
  simp [torusPoint, hp, hq]

/-- The core circle has period `2π`. -/
theorem torusPoint_core_periodic : Function.Periodic (fun u => torusPoint 0 0 u) (2 * π) :=
  fun u => by simp [torusPoint]

/-! ### The crossings seen along the axis -/

/-- The squared distance of the projections along the axis of revolution of a point of a slope
curve and a point of the core circle. -/
theorem planeDistSq_cyc_torusPoint_slope_core (ρ p q : ℝ) (x : ℝ × ℝ) :
    planeDistSq (fun s => cyc (torusPoint ρ (p * s) (q * s))) (fun u => cyc (torusPoint 0 0 u))
        x =
      ((4 + ρ * cos (p * x.1)) * sin (q * x.1) - 4 * sin x.2) ^ 2 +
        ((4 + ρ * cos (p * x.1)) * cos (q * x.1) - 4 * cos x.2) ^ 2 := by
  simp [planeDistSq, cyc_apply, torusPoint]

/-- The difference of the coordinates along the axis of revolution of a point of a slope curve
and a point of the core circle. -/
theorem heightDiff_cyc_torusPoint_slope_core (ρ p q : ℝ) (x : ℝ × ℝ) :
    heightDiff (fun s => cyc (torusPoint ρ (p * s) (q * s))) (fun u => cyc (torusPoint 0 0 u))
        x = ρ * sin (p * x.1) := by
  simp [heightDiff, cyc_apply, torusPoint]

/-- The determinant of the velocities, projected along the axis of revolution, of a slope curve
and of the core circle. -/
theorem crossDet_cyc_torusPoint_slope_core (ρ p q : ℝ) (x : ℝ × ℝ) :
    crossDet (fun s => cyc (torusPoint ρ (p * s) (q * s))) (fun u => cyc (torusPoint 0 0 u)) x =
      (ρ * (-sin (p * x.1) * p) * sin (q * x.1) +
            (4 + ρ * cos (p * x.1)) * (cos (q * x.1) * q)) * (-(4 * sin x.2)) -
        (ρ * (-sin (p * x.1) * p) * cos (q * x.1) +
            (4 + ρ * cos (p * x.1)) * (-sin (q * x.1) * q)) * (4 * cos x.2) := by
  have d1 := deriv_cyc (fun s => torusPoint ρ (p * s) (q * s)) x.1
  have d2 := deriv_cyc (fun u => torusPoint 0 0 u) x.2
  rw [(hasDerivAt_torusPoint_slope ρ p q x.1).deriv] at d1
  rw [(hasDerivAt_torusPoint_core x.2).deriv] at d2
  unfold crossDet
  rw [d1, d2]
  simp only [cyc_apply]

/-- The signs of two real numbers with a positive product multiply to `1`. -/
theorem sign_mul_sign_of_mul_pos {x y : ℝ} (h : 0 < x * y) :
    ((SignType.sign x : SignType) : ℝ) * ((SignType.sign y : SignType) : ℝ) = 1 := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · simp [sign_pos hx, sign_pos hy]
  · simp [sign_neg hx, sign_neg hy]

/-- **A slope-`(p, q)` curve winds `p` times around the core circle.**  For integers `p ≥ 1` and
`q`, the Gauss linking integral of the slope-`(p, q)` curve on the torus of tube radius `ρ`,
`0 < ρ < 4`, with the core circle is `4πp`. -/
theorem gaussLinking_torusPoint_slope_core_of_pos {p : ℕ} (hp : 0 < p) (q : ℤ) {ρ : ℝ}
    (h0 : 0 < ρ) (h4 : ρ < 4) :
    gaussLinking (2 * π) (fun s => torusPoint ρ (p * s) (q * s)) (fun u => torusPoint 0 0 u) =
      4 * π * p := by
  classical
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hP : (0 : ℝ) < p := by exact_mod_cast hp
  rw [← gaussLinking_cyc]
  set b : ℝ := -(π / (4 * p)) with hb
  set θ : ℕ → ℝ := fun j => (2 * (j : ℝ) + 1) * π / (2 * p) with hθ
  set n : ℕ → ℤ := fun j => ⌊(q * θ j - b) / (2 * π)⌋ with hn
  set w : ℕ → ℝ := fun j => q * θ j - n j * (2 * π) with hw
  have hcosθ : ∀ j, cos (p * θ j) = 0 := by
    intro j
    refine Real.cos_eq_zero_iff.2 ⟨j, ?_⟩
    simp only [hθ]
    push_cast
    field_simp
  have hsinθ : ∀ j, sin (p * θ j) ^ 2 = 1 := by
    intro j
    have h := sin_sq_add_cos_sq (p * θ j)
    rw [hcosθ j] at h
    linarith
  have hsinw : ∀ j, sin (w j) = sin (q * θ j) := fun j => Real.sin_sub_int_mul_two_pi _ _
  have hcosw : ∀ j, cos (w j) = cos (q * θ j) := fun j => Real.cos_sub_int_mul_two_pi _ _
  have hθk : ∀ j : ℕ, θ j * (4 * p) = 2 * (2 * (j : ℝ) + 1) * π := by
    intro j
    simp only [hθ]
    field_simp
    ring
  have hbk : b * (4 * p) = -π := by
    simp only [hb]
    field_simp
  have hθmem : ∀ j : ℕ, j < 2 * p → b < θ j ∧ θ j < b + 2 * π := by
    intro j hj
    have hJ : (j : ℝ) + 1 ≤ 2 * p := by exact_mod_cast hj
    have hJ0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h4p : (0 : ℝ) < 4 * p := by positivity
    constructor
    · refine lt_of_mul_lt_mul_right ?_ h4p.le
      rw [hθk, hbk]
      nlinarith
    · refine lt_of_mul_lt_mul_right ?_ h4p.le
      rw [hθk, add_mul, hbk]
      nlinarith
  have hwmem : ∀ j, b < w j ∧ w j < b + 2 * π := by
    intro j
    have hfl := Int.floor_le ((q * θ j - b) / (2 * π))
    have hlt := Int.lt_floor_add_one ((q * θ j - b) / (2 * π))
    rw [le_div_iff₀ h2pi] at hfl
    rw [div_lt_iff₀ h2pi] at hlt
    have hle : b ≤ w j := by
      simp only [hw, hn]
      linarith
    refine ⟨lt_of_le_of_ne hle fun heq => ?_, by simp only [hw, hn]; linarith⟩
    have e1 : (q * θ j - b) * (4 * p) = (2 * (q * (2 * (j : ℝ) + 1)) + 1) * π := by
      have : (q * θ j - b) * (4 * p) = q * (θ j * (4 * p)) - b * (4 * p) := by ring
      rw [this, hθk, hbk]
      ring
    have e2 : q * θ j - b = n j * (2 * π) := by
      simp only [hw] at heq
      linarith
    rw [e2] at e1
    have e3 : (2 * (4 * (n j : ℝ) * p)) * π = (2 * (q * (2 * (j : ℝ) + 1)) + 1) * π := by
      linarith
    have e4 : 2 * (4 * (n j : ℝ) * p) = 2 * (q * (2 * (j : ℝ) + 1)) + 1 :=
      mul_right_cancel₀ hpi.ne' e3
    have e5 : 2 * (4 * n j * (p : ℤ)) = 2 * (q * (2 * (j : ℤ) + 1)) + 1 := by exact_mod_cast e4
    omega
  have hθinj : Function.Injective fun j : ℕ => (θ j, w j) := by
    intro i j hij
    have h1 : θ i = θ j := congrArg Prod.fst hij
    simp only [hθ] at h1
    have h2 : (2 * (i : ℝ) + 1) * π = (2 * (j : ℝ) + 1) * π := by
      have hk2 : (2 * (p : ℝ)) ≠ 0 := by positivity
      exact (div_left_inj' hk2).1 h1
    have h3 : (i : ℝ) = j := by
      have := mul_right_cancel₀ hpi.ne' h2
      linarith
    exact_mod_cast h3
  set C : Finset (ℝ × ℝ) := (Finset.range (2 * p)).image fun j : ℕ => (θ j, w j) with hCdef
  have hCmem : ∀ x ∈ C, ∃ j, j < 2 * p ∧ x = (θ j, w j) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨j, Finset.mem_range.1 hj, rfl⟩
  have hcross : ∀ j, crossDet (fun s => cyc (torusPoint ρ (p * s) (q * s)))
      (fun u => cyc (torusPoint 0 0 u)) (θ j, w j) = 4 * ρ * p * sin (p * θ j) := by
    intro j
    rw [crossDet_cyc_torusPoint_slope_core]
    simp only [hcosθ j, hsinw j, hcosw j]
    linear_combination (4 * ρ * p * sin (p * θ j)) * sin_sq_add_cos_sq (q * θ j)
  have key := gaussLinking_eq_sum_crossings
    (c₁ := fun s => cyc (torusPoint ρ (p * s) (q * s)))
    (c₂ := fun u => cyc (torusPoint 0 0 u)) h2pi
    (cyc.contDiff.comp (contDiff_torusPoint_slope_curve ρ p q))
    (cyc.contDiff.comp contDiff_torusPoint_core)
    (fun s => congrArg cyc (torusPoint_slope_periodic ρ p q s))
    (fun s => congrArg cyc (torusPoint_core_periodic s))
    (fun s t he => torusPoint_ne le_rfl h0 h4 _ _ _ _ (cyc.injective he))
    (a := b) (b := b) (C := C) ?_ ?_ ?_ ?_
  · rw [key]
    have hterm : ∀ x ∈ C,
        2 * π * (SignType.sign (heightDiff (fun s => cyc (torusPoint ρ (p * s) (q * s)))
          (fun u => cyc (torusPoint 0 0 u)) x) : ℝ) *
          (SignType.sign (crossDet (fun s => cyc (torusPoint ρ (p * s) (q * s)))
            (fun u => cyc (torusPoint 0 0 u)) x) : ℝ) = 2 * π := by
      intro x hx
      obtain ⟨j, -, rfl⟩ := hCmem x hx
      rw [heightDiff_cyc_torusPoint_slope_core, hcross]
      have hprod : 0 < ρ * sin (p * θ j) * (4 * ρ * p * sin (p * θ j)) := by
        have e2 : ρ * sin (p * θ j) * (4 * ρ * p * sin (p * θ j)) =
            4 * ρ ^ 2 * p * sin (p * θ j) ^ 2 := by ring
        rw [e2, hsinθ j]
        positivity
      rw [mul_assoc, sign_mul_sign_of_mul_pos hprod, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_image_of_injective _ hθinj,
      Finset.card_range]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := hCmem x hx
    exact ⟨hθmem j hj, hwmem j⟩
  · intro x hx
    obtain ⟨j, -, rfl⟩ := hCmem x hx
    rw [planeDistSq_cyc_torusPoint_slope_core]
    simp [hcosθ j, hsinw j, hcosw j]
  · rintro ⟨s, u⟩ ⟨⟨hs1, hs2⟩, ⟨hu1, hu2⟩⟩ hz
    rw [planeDistSq_cyc_torusPoint_slope_core] at hz
    simp only at hz hs1 hs2 hu1 hu2
    have hRpos : 0 < 4 + ρ * cos (p * s) := by
      nlinarith [neg_one_le_cos (p * s), cos_le_one (p * s)]
    have e1 : (4 + ρ * cos (p * s)) * sin (q * s) = 4 * sin u := by
      nlinarith [sq_nonneg ((4 + ρ * cos (p * s)) * sin (q * s) - 4 * sin u),
        sq_nonneg ((4 + ρ * cos (p * s)) * cos (q * s) - 4 * cos u)]
    have e2 : (4 + ρ * cos (p * s)) * cos (q * s) = 4 * cos u := by
      nlinarith [sq_nonneg ((4 + ρ * cos (p * s)) * sin (q * s) - 4 * sin u),
        sq_nonneg ((4 + ρ * cos (p * s)) * cos (q * s) - 4 * cos u)]
    have hR16 : (4 + ρ * cos (p * s)) ^ 2 = 16 := by
      have a1 : (4 + ρ * cos (p * s)) ^ 2 = ((4 + ρ * cos (p * s)) * sin (q * s)) ^ 2 +
          ((4 + ρ * cos (p * s)) * cos (q * s)) ^ 2 := by
        linear_combination (-(4 + ρ * cos (p * s)) ^ 2) * sin_sq_add_cos_sq (q * s)
      rw [a1, e1, e2]
      linear_combination 16 * sin_sq_add_cos_sq u
    have hR4 : 4 + ρ * cos (p * s) = 4 := by nlinarith
    have hcos : cos (p * s) = 0 := by
      have h' : ρ * cos (p * s) = 0 := by linarith
      exact (mul_eq_zero.1 h').resolve_left h0.ne'
    have hss : sin (q * s) = sin u := by
      rw [hR4] at e1
      linarith
    have hcc : cos (q * s) = cos u := by
      rw [hR4] at e2
      linarith
    obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.1 hcos
    have h4ps : s * (4 * p) = 2 * (2 * (m : ℝ) + 1) * π := by
      have : s * (4 * p) = 4 * (p * s) := by ring
      rw [this, hm]
      ring
    have h4p : (0 : ℝ) ≤ 4 * p := by positivity
    have hlow : -π ≤ s * (4 * p) := by
      have h := mul_le_mul_of_nonneg_right hs1 h4p
      rwa [hbk] at h
    have hupp : s * (4 * p) ≤ -π + 2 * π * (4 * p) := by
      have h := mul_le_mul_of_nonneg_right hs2 h4p
      rwa [add_mul, hbk] at h
    have hm0 : 0 ≤ m := by
      have h : 0 ≤ (4 * (m : ℝ) + 3) * π := by linarith
      have h' : 0 ≤ 4 * (m : ℝ) + 3 := nonneg_of_mul_nonneg_left h hpi
      have h'' : (0 : ℤ) ≤ 4 * m + 3 := by exact_mod_cast h'
      omega
    have hm1 : m < 2 * (p : ℤ) := by
      have h : 0 ≤ (8 * (p : ℝ) - 4 * (m : ℝ) - 3) * π := by linarith
      have h' : 0 ≤ 8 * (p : ℝ) - 4 * (m : ℝ) - 3 := nonneg_of_mul_nonneg_left h hpi
      have h'' : (0 : ℤ) ≤ 8 * (p : ℤ) - 4 * m - 3 := by exact_mod_cast h'
      omega
    have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg hm0)
    have hsθ : θ m.toNat = s := by
      simp only [hθ, hcast]
      rw [div_eq_iff (by positivity)]
      linarith
    have hc1 : cos (u - q * s) = 1 := by
      rw [cos_sub, hss, hcc]
      nlinarith [sin_sq_add_cos_sq u]
    obtain ⟨N, hN⟩ := (Real.cos_eq_one_iff _).1 hc1
    have hwm := hwmem m.toNat
    have hdiff : u - w m.toNat = ((N + n m.toNat : ℤ) : ℝ) * (2 * π) := by
      simp only [hw]
      rw [hsθ]
      push_cast
      linarith
    have hN0 : N + n m.toNat = 0 := by
      have hlt : ((N + n m.toNat : ℤ) : ℝ) * (2 * π) < 1 * (2 * π) := by
        rw [← hdiff]
        linarith [hwm.1]
      have hgt : (-1 : ℝ) * (2 * π) < ((N + n m.toNat : ℤ) : ℝ) * (2 * π) := by
        rw [← hdiff]
        linarith [hwm.2]
      have h1 := lt_of_mul_lt_mul_right hlt h2pi.le
      have h2 := lt_of_mul_lt_mul_right hgt h2pi.le
      have h1' : N + n m.toNat < 1 := by exact_mod_cast h1
      have h2' : -1 < N + n m.toNat := by exact_mod_cast h2
      omega
    have huw : u = w m.toNat := by
      rw [hN0] at hdiff
      simp only [Int.cast_zero, zero_mul] at hdiff
      linarith
    refine Finset.mem_image.2 ⟨m.toNat, Finset.mem_range.2 ?_, ?_⟩
    · exact (Int.toNat_lt hm0).2 (by exact_mod_cast hm1)
    · rw [hsθ, huw]
  · intro x hx
    obtain ⟨j, -, rfl⟩ := hCmem x hx
    rw [hcross]
    have hs : sin (p * θ j) ≠ 0 := by
      intro h
      have := hsinθ j
      rw [h] at this
      norm_num at this
    positivity

/-- A point of the torus of tube radius `0` does not depend on the angle around the tube: it is
a point of the core circle. -/
theorem torusPoint_zero (a b : ℝ) : torusPoint 0 a b = torusPoint 0 0 b := by
  simp [torusPoint]

/-- **A slope-`(p, q)` curve winds `p` times around the core circle.**  For all integers `p` and
`q`, the Gauss linking integral of the slope-`(p, q)` curve on the torus of tube radius `ρ`,
`0 < ρ < 4`, with the core circle is `4πp`. -/
theorem gaussLinking_torusPoint_slope_core (p q : ℤ) {ρ : ℝ} (h0 : 0 < ρ) (h4 : ρ < 4) :
    gaussLinking (2 * π) (fun s => torusPoint ρ (p * s) (q * s)) (fun u => torusPoint 0 0 u) =
      4 * π * p := by
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · have hpos : 0 < (-p).toNat := by omega
    have hcast : (((-p).toNat : ℕ) : ℝ) = -(p : ℝ) := by
      have h : (((-p).toNat : ℕ) : ℤ) = -p := Int.toNat_of_nonneg (by omega)
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h
    have h := gaussLinking_torusPoint_slope_core_of_pos hpos (-q) h0 h4
    have hneg := gaussLinking_comp_neg_left (fun u => torusPoint 0 0 u)
      (torusPoint_slope_periodic ρ (-p) (-q))
    have e : (fun s : ℝ => torusPoint ρ (((-p : ℤ) : ℝ) * -s) (((-q : ℤ) : ℝ) * -s)) =
        fun s => torusPoint ρ (p * s) (q * s) := by
      funext s
      push_cast
      congr 1 <;> ring
    rw [e] at hneg
    rw [hneg]
    have e' : (fun s : ℝ => torusPoint ρ (((-p : ℤ) : ℝ) * s) (((-q : ℤ) : ℝ) * s)) =
        fun s => torusPoint ρ (((-p).toNat : ℕ) * s) (((-q : ℤ) : ℝ) * s) := by
      funext s
      rw [hcast]
      push_cast
      rfl
    rw [e', h, hcast]
    ring
  · have h := gaussLinking_eq_zero_of_fst_eq (T := 2 * π) (k := 0)
      (c₁ := fun s : ℝ => torusPoint ρ (((0 : ℤ) : ℝ) * s) (q * s))
      (c₂ := fun u => torusPoint 0 0 u) (fun s => by simp [torusPoint])
      (fun s => by simp [torusPoint])
    rw [h]
    simp
  · have hpos : 0 < p.toNat := by omega
    have hcast : ((p.toNat : ℕ) : ℝ) = (p : ℝ) := by
      have h : ((p.toNat : ℕ) : ℤ) = p := Int.toNat_of_nonneg hp.le
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h
    have h := gaussLinking_torusPoint_slope_core_of_pos hpos q h0 h4
    rwa [hcast] at h

/-- **Slope-`(p, q)` curves on nested tori wind `pq` times around each other.**  For all integers
`p`, `q` and tube radii `0 ≤ ρ' < ρ < 4`, the Gauss linking integral of the slope-`(p, q)` curves
on the tori of tube radii `ρ` and `ρ'` is `4πpq`. -/
theorem gaussLinking_torusPoint_slope (p q : ℤ) {ρ ρ' : ℝ} (h0 : 0 ≤ ρ') (h : ρ' < ρ)
    (h4 : ρ < 4) :
    gaussLinking (2 * π) (fun s => torusPoint ρ (p * s) (q * s))
      (fun u => torusPoint ρ' (p * u) (q * u)) = 4 * π * p * q := by
  have hfam := gaussLinking_eq_of_smooth_family
    (g₁ := fun _ s => torusPoint ρ (p * s) (q * s))
    (g₂ := fun v u => torusPoint (ρ' * cos v ^ 2) (p * u) (q * u)) (T := 2 * π)
    (contDiff_torusPoint_slope (f := fun _ => ρ) contDiff_const p q)
    (contDiff_torusPoint_slope (f := fun x => ρ' * cos x.1 ^ 2)
      (contDiff_const.mul ((contDiff_cos.comp contDiff_fst).pow 2)) p q)
    (fun _ s => torusPoint_slope_periodic ρ p q s)
    (fun v u => torusPoint_slope_periodic (ρ' * cos v ^ 2) p q u)
    (fun v s t => torusPoint_ne (mul_nonneg h0 (sq_nonneg _))
      (lt_of_le_of_lt (by nlinarith [cos_sq_le_one v, sq_nonneg (cos v)]) h) h4 _ _ _ _)
    0 (π / 2)
  simp only [cos_zero, one_pow, mul_one, cos_pi_div_two, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero] at hfam
  have hρ : 0 < ρ := lt_of_le_of_lt h0 h
  have e : (fun u : ℝ => torusPoint 0 (p * u) (q * u)) =
      fun u => (fun v => torusPoint 0 0 v) (q * u) := by
    funext u
    exact torusPoint_zero _ _
  rw [hfam, e, gaussLinking_comp_int_mul_right (contDiff_torusPoint_slope_curve ρ p q)
    contDiff_torusPoint_core torusPoint_core_periodic
    (fun s t => torusPoint_ne le_rfl hρ h4 _ _ _ _) q,
    gaussLinking_torusPoint_slope_core p q hρ h4]
  ring

end GaussLinking
