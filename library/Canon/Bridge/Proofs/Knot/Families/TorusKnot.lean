import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Knot.Torus
import Canon.Lemmas.Knot.CurveFamily
import Canon.Other.Proofs.Knot.Families.TorusKnot

/-!
# Torus knots on the Clifford torus and on the torus of revolution

Inverse stereographic projection carries the torus of revolution with core radius `√2` and tube
radius one onto the Clifford torus. The knot `Knot.torusKnot p q` of the 3-sphere is therefore
the image of a knot of space, which is isotopic to the curve `Canon.Link.torusLink q p` on the
torus with core radius two: the first index of the latter counts the turns along the core.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set

namespace Knot

/-- A point of a torus of revolution with core radius `R` and tube radius one. The tube angle is
bent by the Möbius transformation of the circle with parameter `sin β`, which for `β = π / 4` is
the one induced by stereographic projection of the Clifford torus. -/
def bentRingPoint (R β θ ψ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(R + (sin ψ - sin β) / (1 - sin β * sin ψ)) * cos θ,
    (R + (sin ψ - sin β) / (1 - sin β * sin ψ)) * sin θ,
    cos β * cos ψ / (1 - sin β * sin ψ)]

/-- The bending has no pole while `β` stays within a quarter turn of zero. -/
theorem one_sub_sin_mul_sin_pos {β : ℝ} (hβ : 0 < cos β) (ψ : ℝ) :
    0 < 1 - sin β * sin ψ := by
  nlinarith [sin_sq_add_cos_sq β, sin_sq_add_cos_sq ψ, sq_nonneg (sin β - sin ψ), sq_nonneg (cos ψ)]

/-- The bent tube coordinates lie on the unit circle. -/
theorem bent_sq_add_sq {β : ℝ} (hβ : 0 < cos β) (ψ : ℝ) :
    ((sin ψ - sin β) / (1 - sin β * sin ψ)) ^ 2 + (cos β * cos ψ / (1 - sin β * sin ψ)) ^ 2 =
      1 := by
  have hD := (one_sub_sin_mul_sin_pos hβ ψ).ne'
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hD)]
  linear_combination (cos ψ ^ 2) * sin_sq_add_cos_sq β + (1 - sin β ^ 2) * sin_sq_add_cos_sq ψ

/-- The distance from the axis is positive. -/
theorem bentRingPoint_radius_pos {R β : ℝ} (hR : 1 < R) (hβ : 0 < cos β) (ψ : ℝ) :
    0 < R + (sin ψ - sin β) / (1 - sin β * sin ψ) := by
  nlinarith [bent_sq_add_sq hβ ψ, sq_nonneg (cos β * cos ψ / (1 - sin β * sin ψ))]

/-- A point of the bent torus determines both angles modulo a full turn. -/
theorem bentRingPoint_eq_imp {R β θ θ' ψ ψ' : ℝ} (hR : 1 < R) (hβ : 0 < cos β)
    (h : bentRingPoint R β θ ψ = bentRingPoint R β θ' ψ') :
    (∃ k : ℤ, θ - θ' = k * (2 * π)) ∧ ∃ k : ℤ, ψ - ψ' = k * (2 * π) := by
  have h0 := congrArg (fun p : (EuclideanSpace ℝ (Fin 3)) => p 0) h
  have h1 := congrArg (fun p : (EuclideanSpace ℝ (Fin 3)) => p 1) h
  have h2 := congrArg (fun p : (EuclideanSpace ℝ (Fin 3)) => p 2) h
  simp only [Fin.isValue, bentRingPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2
  have hD := one_sub_sin_mul_sin_pos hβ ψ
  have hD' := one_sub_sin_mul_sin_pos hβ ψ'
  have hr := bentRingPoint_radius_pos hR hβ ψ
  have hr' := bentRingPoint_radius_pos hR hβ ψ'
  have hrr : R + (sin ψ - sin β) / (1 - sin β * sin ψ) =
      R + (sin ψ' - sin β) / (1 - sin β * sin ψ') := by
    refine (sq_eq_sq₀ hr.le hr'.le).1 ?_
    have e0 := congrArg (· ^ 2) h0
    have e1 := congrArg (· ^ 2) h1
    simp only [mul_pow] at e0 e1
    linear_combination e0 + e1
      - (R + (sin ψ - sin β) / (1 - sin β * sin ψ)) ^ 2 * sin_sq_add_cos_sq θ
      + (R + (sin ψ' - sin β) / (1 - sin β * sin ψ')) ^ 2 * sin_sq_add_cos_sq θ'
  refine ⟨cos_sin_eq_iff.1 ⟨?_, ?_⟩, cos_sin_eq_iff.1 ?_⟩
  · rw [← hrr] at h0
    exact mul_left_cancel₀ hr.ne' h0
  · rw [← hrr] at h1
    exact mul_left_cancel₀ hr.ne' h1
  · have hC := add_left_cancel hrr
    rw [div_eq_div_iff hD.ne' hD'.ne'] at hC
    have hs : sin ψ = sin ψ' := by
      have hpos : 0 < 1 - sin β ^ 2 := by nlinarith [sin_sq_add_cos_sq β]
      have : (1 - sin β ^ 2) * (sin ψ - sin ψ') = 0 := by linear_combination hC
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hpos.ne')
    rw [hs, div_left_inj' hD'.ne'] at h2
    exact ⟨mul_left_cancel₀ hβ.ne' h2, hs⟩

/-- A curve of bent torus points whose angles turn at rates `(a, b) ≠ 0` has nowhere vanishing
velocity. -/
theorem deriv_bentRingPoint_ne_zero {R β a b : ℝ} (hR : 1 < R) (hβ : 0 < cos β)
    (hab : a ≠ 0 ∨ b ≠ 0) (e t : ℝ) :
    deriv (fun t => bentRingPoint R β (a * t) (b * t + e)) t ≠ 0 := by
  intro h0
  have hs : ContDiff ℝ ∞ fun t => bentRingPoint R β (a * t) (b * t + e) := by
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, bentRingPoint, Matrix.cons_val_zero,
      Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] <;>
      fun_prop (disch := exact fun x => (one_sub_sin_mul_sin_pos hβ _).ne')
  have hd := ((hs.differentiable (by simp)) t).hasDerivAt
  rw [h0] at hd
  have hj : ∀ j : Fin 3,
      HasDerivAt (fun u => bentRingPoint R β (a * u) (b * u + e) j) 0 t := fun j => by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hd
  have hθ : HasDerivAt (fun u : ℝ => a * u) a t := by simpa using (hasDerivAt_id t).const_mul a
  have hψ : HasDerivAt (fun u : ℝ => b * u + e) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).add_const e
  have hD := one_sub_sin_mul_sin_pos hβ (b * t + e)
  have hDd := (hψ.sin.const_mul (sin β)).const_sub (1 : ℝ)
  have hC := ((hψ.sin.sub_const (sin β)).fun_div hDd hD.ne').const_add R
  have hS := (hψ.cos.const_mul (cos β)).fun_div hDd hD.ne'
  have e0 := (hj 0).unique (by simpa [bentRingPoint] using hC.fun_mul hθ.cos)
  have e1 := (hj 1).unique (by simpa [bentRingPoint] using hC.fun_mul hθ.sin)
  have e2 := (hj 2).unique (by simpa [bentRingPoint] using hS)
  have hr := bentRingPoint_radius_pos hR hβ (b * t + e)
  set ρ := R + (sin (b * t + e) - sin β) / (1 - sin β * sin (b * t + e)) with hρ
  have sθ := sin_sq_add_cos_sq (a * t)
  have ha : a = 0 := by
    have : ρ * a = 0 := by linear_combination (sin (a * t)) * e0 - (cos (a * t)) * e1 - ρ * a * sθ
    exact (mul_eq_zero.1 this).resolve_left hr.ne'
  have hC0 : b * cos (b * t + e) * (1 - sin β ^ 2) = 0 := by
    rw [ha] at e0 e1
    simp only [mul_zero, zero_mul, add_zero, neg_zero, cos_zero, sin_zero,
      mul_one] at e0 e1
    rw [eq_comm, div_eq_zero_iff] at e0
    linear_combination e0.resolve_right (pow_ne_zero 2 hD.ne')
  have hS0 : b * (sin (b * t + e) - sin β) = 0 := by
    rw [eq_comm, div_eq_zero_iff] at e2
    have h3 : cos β * (b * (sin (b * t + e) - sin β)) = 0 := by
      linear_combination -(e2.resolve_right (pow_ne_zero 2 hD.ne')) +
        (cos β * sin β * b) * sin_sq_add_cos_sq (b * t + e)
    exact (mul_eq_zero.1 h3).resolve_left hβ.ne'
  rcases hab with h | h
  · exact h ha
  · have hpos : 1 - sin β ^ 2 ≠ 0 := by
      have := sin_sq_add_cos_sq β
      nlinarith
    have hc : cos (b * t + e) = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 hC0).resolve_right hpos)).resolve_left h
    have hs' : sin (b * t + e) = sin β :=
      sub_eq_zero.1 ((mul_eq_zero.1 hS0).resolve_left h)
    have := sin_sq_add_cos_sq (b * t + e)
    rw [hc, hs'] at this
    nlinarith [sin_sq_add_cos_sq β]

/-- The parameter of the bending along the isotopy of the two tori: a quarter of `π` at time `0`
and zero at time `1`. -/
def bendAngle (u : ℝ) : ℝ := π / 4 * cos (π / 2 * u)

/-- The core radius along the isotopy of the two tori: `√2` at time `0` and two at time `1`. -/
def coreRadius (u : ℝ) : ℝ := √2 + (2 - √2) * sin (π / 2 * u) ^ 2

/-- The bending never reaches a quarter turn. -/
theorem cos_bendAngle_pos (u : ℝ) : 0 < cos (bendAngle u) := by
  have h := abs_le.1 (abs_cos_le_one (π / 2 * u))
  refine cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> unfold bendAngle <;>
    nlinarith [pi_pos, h.1, h.2]

/-- The core radius exceeds the tube radius. -/
theorem one_lt_coreRadius (u : ℝ) : 1 < coreRadius u := by
  have h2 : 1 < √2 := by
    rw [lt_sqrt zero_le_one]; norm_num
  have h3 : √2 < 2 := by
    rw [sqrt_lt' two_pos]; norm_num
  have : 0 ≤ (2 - √2) * sin (π / 2 * u) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  unfold coreRadius
  linarith

/-- The curves of the isotopy between the torus knots on the two tori. -/
def torusKnotFamily (p q : ℤ) (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  bentRingPoint (coreRadius u) (bendAngle u) ((q : ℝ) * t) ((p : ℝ) * t + π / 2 * u)

/-- The family is smooth in both parameters. -/
theorem contDiff_torusKnotFamily (p q : ℤ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => torusKnotFamily p q x.1 x.2 := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, torusKnotFamily, bentRingPoint, coreRadius,
    bendAngle, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk,
    Matrix.cons_val] <;>
    fun_prop (disch := exact fun x => (one_sub_sin_mul_sin_pos (cos_bendAngle_pos x.1) _).ne')

variable {p q : ℤ}

/-- Two parameters of a stage of the family with one image differ by a period. -/
theorem torusKnotFamily_eq_imp (h : Int.gcd p q = 1) {u s t : ℝ}
    (he : torusKnotFamily p q u s = torusKnotFamily p q u t) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  obtain ⟨⟨k, hk⟩, l, hl⟩ := bentRingPoint_eq_imp (one_lt_coreRadius u) (cos_bendAngle_pos u) he
  exact exists_int_mul_two_pi_of_isCoprime (Int.isCoprime_iff_gcd_eq_one.2 h)
    ⟨l, by linear_combination hl⟩ ⟨k, by linear_combination hk⟩

/-- A stage of the family has nowhere vanishing velocity. -/
theorem deriv_torusKnotFamily_ne_zero (h : Int.gcd p q = 1) (u t : ℝ) :
    deriv (torusKnotFamily p q u) t ≠ 0 := by
  refine deriv_bentRingPoint_ne_zero (one_lt_coreRadius u) (cos_bendAngle_pos u) ?_ _ t
  by_contra hc
  rw [not_or, not_not, not_not, Int.cast_eq_zero, Int.cast_eq_zero] at hc
  rw [hc.1, hc.2] at h
  exact absurd h (by decide)

/-- A stage of the family has period `2π`. -/
theorem periodic_torusKnotFamily (u : ℝ) :
    Function.Periodic (torusKnotFamily p q u) (2 * π) := by
  intro t
  have e1 : (q : ℝ) * (t + 2 * π) = q * t + q * (2 * π) := by ring
  have e2 : (p : ℝ) * (t + 2 * π) + π / 2 * u = p * t + π / 2 * u + p * (2 * π) := by ring
  simp only [torusKnotFamily, bentRingPoint, e1, e2, cos_add_int_mul_two_pi,
    sin_add_int_mul_two_pi]

/-- A stage of the family is a smooth curve. -/
theorem contDiff_torusKnotFamily_stage (p q : ℤ) (u : ℝ) :
    ContDiff ℝ ∞ (torusKnotFamily p q u) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => (u, t) := contDiff_const.prodMk contDiff_id
  have h' := (contDiff_torusKnotFamily p q).comp h
  exact h'

/-- A stage of the family as a knot of space. -/
def torusKnotStage (p q : ℤ) (h : Int.gcd p q = 1) (u : ℝ) : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => torusKnotFamily p q u)
    (fun _ => contDiff_torusKnotFamily_stage p q u)
    (fun _ => periodic_torusKnotFamily u) (fun _ => deriv_torusKnotFamily_ne_zero h u)
    (fun i j _ _ he => ⟨Subsingleton.elim i j, torusKnotFamily_eq_imp h he⟩)

/-- Stereographic projection carries the torus of revolution with core radius `√2` and tube
radius one onto the Clifford torus, bending the angle round the tube. -/
theorem stereoInv_bentRingPoint (θ ψ : ℝ) :
    (stereoInv (bentRingPoint √2 (π / 4) θ ψ) : EuclideanSpace ℝ (Fin 4)) =
      torusPoint (1 / √2) (1 / √2) θ ψ := by
  rw [stereoInv_apply, norm_sq_eq_sum_three]
  simp only [bentRingPoint, sin_pi_div_four, cos_pi_div_four, PiLp.toLp_apply, Matrix.cons_val]
  have h2 : √2 * √2 = (2 : ℝ) := mul_self_sqrt (by norm_num)
  have hD₀ := one_sub_sin_mul_sin_pos (β := π / 4) (by rw [cos_pi_div_four]; positivity) ψ
  rw [sin_pi_div_four] at hD₀
  have hr2 : √2 = 2 * (√2 / 2) := by ring
  have hone : (1 / √2 : ℝ) = √2 / 2 := by
    field_simp
    linear_combination -h2
  rw [hone]
  set k : ℝ := √2 / 2 with hk
  have hkk : k * k = 1 / 2 := by rw [hk]; linear_combination (1 / 4 : ℝ) * h2
  have hD : 1 - k * sin ψ ≠ 0 := hD₀.ne'
  clear_value k
  have hC : √2 + (sin ψ - k) / (1 - k * sin ψ) = k / (1 - k * sin ψ) := by
    rw [hr2, eq_div_iff hD, add_mul, div_mul_cancel₀ _ hD]
    linear_combination (-2 * sin ψ) * hkk
  rw [hC]
  set N : ℝ := (k / (1 - k * sin ψ) * cos θ) ^ 2 + (k / (1 - k * sin ψ) * sin θ) ^ 2 +
    (k * cos ψ / (1 - k * sin ψ)) ^ 2 with hN'
  have hN : N = (k ^ 2 * (1 + cos ψ ^ 2)) / (1 - k * sin ψ) ^ 2 := by
    rw [hN', mul_pow, mul_pow, div_pow, div_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
    ring
  have hNp : N + 1 = 2 / (1 - k * sin ψ) := by
    rw [hN, div_add_one (pow_ne_zero 2 hD), div_eq_div_iff (pow_ne_zero 2 hD) hD]
    linear_combination (1 - k * sin ψ) * k ^ 2 * sin_sq_add_cos_sq ψ +
      2 * (1 - k * sin ψ) * hkk
  have hNm : N - 1 = 2 * (k * sin ψ) / (1 - k * sin ψ) := by
    rw [show N - 1 = N + 1 - 2 by ring, hNp]
    field_simp
    ring
  rw [hNp, hNm, euclidean_four_ext_iff]
  simp only [torusPoint.apply_zero, torusPoint.apply_one, torusPoint.apply_two,
    torusPoint.apply_three, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp

/-- Stereographic projection carries the first stage onto the torus knot of the Clifford torus. -/
theorem toSphere_torusKnotStage_zero (h : Int.gcd p q = 1) :
    (torusKnotStage p q h 0).toSphere = torusKnot p q h := by
  refine Link.ext fun i t => Subtype.ext ?_
  change (stereoInv (torusKnotFamily p q 0 t) : EuclideanSpace ℝ (Fin 4)) = torusCurve p q 0 t
  simp [torusKnotFamily, torusCurve, h, bendAngle, coreRadius, stereoInv_bentRingPoint]

/-- The first and the last stage of the family are isotopic. -/
theorem isotopicB_torusKnotStage (h : Int.gcd p q = 1) :
    (torusKnotStage p q h 0).IsotopicB (torusKnotStage p q h 1) :=
  Link.isotopic_of_curveFamily _ _ (fun u _ => torusKnotFamily p q u)
    (fun _ => contDiff_torusKnotFamily p q) (fun u _ _ => periodic_torusKnotFamily u)
    (fun u _ _ => deriv_torusKnotFamily_ne_zero h u)
    (fun _ _ i j _ _ he => ⟨Subsingleton.elim i j, torusKnotFamily_eq_imp h he⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- The knot of space under the torus knot `T(p, q)` of the Clifford torus is, in period one, the
curve that winds `q` times along the core and `p` times round the tube. -/
theorem isIsotopic_torusLink_torusKnotStage (h : Int.gcd p q = 1) :
    (torusKnotStage p q h 0).toPeriodOne.IsIsotopic (Canon.Link.torusLink q p) := by
  have hg : Int.gcd q p = 1 := by rw [Int.gcd_comm]; exact h
  refine (Link.isIsotopic_toPeriodOne (isotopicB_torusKnotStage h)).trans ?_
  have hcurve : ∀ t : ℝ, Canon.Link.torusCurve q p 0 t = torusKnotFamily p q 1 (2 * π * t) := by
    intro t
    simp only [Canon.Link.torusCurve, torusKnotFamily, hg, Nat.cast_one, Int.ediv_one,
      Nat.cast_zero, zero_div, mul_zero, neg_zero, add_zero, bendAngle, coreRadius, mul_one,
      cos_pi_div_two, sin_pi_div_two, bentRingPoint, Canon.torusPoint, sin_zero, cos_zero,
      zero_mul, one_mul, sub_zero, div_one, one_pow, sin_add_pi_div_two, cos_add_pi_div_two]
    rw [show 2 * π * (q : ℝ) * t = q * (2 * π * t) by ring,
      show 2 * π * (p : ℝ) * t = p * (2 * π * t) by ring]
    ext i
    fin_cases i <;> simp
  refine Canon.Link.isIsotopic_of_curve_eq (Equiv.refl (Fin 1)) (finCongr hg.symm)
    fun i => funext fun t => ?_
  rw [Subsingleton.elim i 0]
  exact (hcurve t).symm

/-- The torus knot `T(p, q)` of the 3-sphere is the link of a knot of space whose period-one form
is isotopic to the curve `T(q, p)` on the torus of revolution. -/
theorem exists_torusKnot_eq_toSphere (h : Int.gcd p q = 1) :
    ∃ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1, k.toSphere = torusKnot
        p q h ∧
      k.toPeriodOne.IsIsotopic (Canon.Link.torusLink q p) :=
  ⟨_, toSphere_torusKnotStage_zero h, isIsotopic_torusLink_torusKnotStage h⟩

end Knot
