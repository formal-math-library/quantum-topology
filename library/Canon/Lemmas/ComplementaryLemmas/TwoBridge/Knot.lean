/-
Knots of bridge number at most two on Schubert's normal form.
-/
import Canon.Lemmas.ComplementaryLemmas.TwoBridge.Curve
import Canon.Lemmas.Knot.BridgeNumberValues
import Canon.Lemmas.Knot.PillowLink.Position
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.Knot.SphereRayFamily
import Canon.Lemmas.Knot.StereographicParallel

/-!
# Schubert's normal form has two bridges

For coprime odd `p` and `q`, the closed curve over Schubert's normal form of slope `(q, p)` is
isotopic to the image in the 3-sphere of a knot of `ℝ³` with the height `sin (2 t) / 2`.  This
height has two maxima, so the bridge number of the knot is at most two.

## Main results

* `ComplementaryLemmas.TwoBridge.exists_isotopicB_toSphere`
* `ComplementaryLemmas.TwoBridge.bridgeNumber_le_two`
-/

open Real Set Metric Knot Knot.PillowLink
open scoped ContDiff Manifold

noncomputable section

namespace ComplementaryLemmas.TwoBridge

variable {p : ℕ} {q : ℤ}

/-- There is a positive smooth factor `κ` such that the curve over the arcs with the height
`sin t * κ t` has the norm `cos (π * across q t) + 2 * κ t`.  Projected from the point
`(1, 0, 0, 0)`, this curve gets the height `sin t / 2`. -/
theorem exists_height (hc : IsCoprime (p : ℤ) q) (hq : Odd q) (c : ℤ) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ t, 0 < κ t) ∧ Function.Periodic κ (2 * (2 * π)) ∧
      ∀ t, ‖lift (across q t) (along p c t) (sin t * κ t)‖ = cos (π * across q t) + 2 * κ t := by
  set C : ℝ → ℝ := fun t => cos (π * across q t) with hC
  set D : ℝ → ℝ := fun t => cos (π * along p c t) with hD
  set r : ℝ → ℝ := fun t => 1 - (sin t / 2) ^ 2 with hr
  set w : ℝ → ℝ := fun t => 1 + (C t * D t) ^ 2 - C t ^ 2 with hw
  have hr0 : ∀ t, 0 < r t := fun t => by
    have := sin_sq_le_one t
    simp only [hr]
    nlinarith
  have hw0 : ∀ t, 0 < w t := fun t => by
    have h := sq_cos_mul_sin_lt_one (p := p) hc hq c t
    have h1 := sin_sq_add_cos_sq (π * along p c t)
    simp only [hw, hC, hD]
    nlinarith
  have hpos : ∀ t, 0 < C t ^ 2 + r t * w t := fun t =>
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (hr0 t) (hw0 t))
  have hCs : ContDiff ℝ ∞ C := contDiff_cos.comp (contDiff_const.mul (contDiff_across q))
  have hDs : ContDiff ℝ ∞ D := contDiff_cos.comp (contDiff_const.mul (contDiff_along p c))
  have hrs : ContDiff ℝ ∞ r := contDiff_const.sub ((contDiff_sin.div_const 2).pow 2)
  have hws : ContDiff ℝ ∞ w := (contDiff_const.add ((hCs.mul hDs).pow 2)).sub (hCs.pow 2)
  have hκ0 : ∀ t, 0 < (√(C t ^ 2 + r t * w t) - C t) / (2 * r t) := fun t =>
    div_pos (sub_pos.2 (lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (mul_pos (hr0 t) (hw0 t)))))
      (mul_pos two_pos (hr0 t))
  refine ⟨fun t => (√(C t ^ 2 + r t * w t) - C t) / (2 * r t),
    ((((hCs.pow 2).add (hrs.mul hws)).sqrt fun t => (hpos t).ne').sub hCs).div
      (contDiff_const.mul hrs) fun t => (mul_pos two_pos (hr0 t)).ne', hκ0, fun t => ?_,
    fun t => ?_⟩
  · have h2 : t + 2 * (2 * π) = t + (2 : ℤ) * (2 * π) := by norm_num
    have hCt : C (t + 2 * (2 * π)) = C t := by
      simp only [hC]
      rw [h2, across_add_int_mul_two_pi, show π * (across q t + (2 : ℤ) * (1 - q)) =
        π * across q t + (1 - q : ℤ) * (2 * π) by push_cast; ring, cos_add_int_mul_two_pi]
    have hDt : D (t + 2 * (2 * π)) = D t := by
      simp only [hD]
      rw [h2, along_add_int_mul_two_pi, show π * (along p c t - (2 : ℤ) * p) =
        π * along p c t + (-p : ℤ) * (2 * π) by push_cast; ring, cos_add_int_mul_two_pi]
    have hrt : r (t + 2 * (2 * π)) = r t := by
      simp only [hr]
      rw [h2, sin_add_int_mul_two_pi]
    simp only [hCt, hrt, hw, hDt]
  · have hR := sq_sqrt (hpos t).le
    have hR0 := sqrt_pos.2 (hpos t)
    have hκt := hκ0 t
    have h1 : 2 * r t * ((√(C t ^ 2 + r t * w t) - C t) / (2 * r t)) =
        √(C t ^ 2 + r t * w t) - C t := mul_div_cancel₀ _ (mul_pos two_pos (hr0 t)).ne'
    beta_reduce
    generalize (√(C t ^ 2 + r t * w t) - C t) / (2 * r t) = κ at *
    generalize √(C t ^ 2 + r t * w t) = R at *
    have hr1 : r t ≤ 1 := by
      simp only [hr]
      nlinarith [sq_nonneg (sin t / 2)]
    have h2 : 0 ≤ C t + 2 * κ := by nlinarith
    have h3 : r t * (4 * r t * κ ^ 2 + 4 * C t * κ) = r t * w t := by
      linear_combination hR + (R + C t + 2 * r t * κ) * h1
    have h4 := mul_left_cancel₀ (hr0 t).ne' h3
    change _ = C t + 2 * κ
    rw [← sq_eq_sq₀ (norm_nonneg _) h2, norm_lift_sq]
    simp only [hr, hw, hC, hD] at h4 ⊢
    linear_combination -h4

/-- The closed curve over Schubert's normal form is isotopic to the image in the sphere of a knot
with the height `sin (2 t) / 2`. -/
theorem exists_isotopicB_toSphere (hp : Odd p) (hc : IsCoprime (p : ℤ) q) (hq : Odd q)
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : ∀ i t, (K i t : EuclideanSpace ℝ (Fin 4)) =
      ‖curve p q 0 (2 * t)‖⁻¹ • curve p q 0 (2 * t)) :
    ∃ K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K₀.toSphere ∧ ∀ t, K₀ 0 t 2 = sin (2 * t) / 2 := by
  obtain ⟨κ, hκ, hκ0, hκp, hκn⟩ := exists_height (p := p) hc hq 0
  have hcomb : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, 0 < 1 - u + u * κ s := fun u hu s => by
    rcases hu.1.eq_or_lt with rfl | h
    · simp
    · linarith [mul_pos h (hκ0 s), hu.2]
  have hv : ContDiff ℝ ∞ fun x : ℝ × ℝ => lift (across q (2 * x.2)) (along p 0 (2 * x.2))
      (sin (2 * x.2) * (1 - x.1 + x.1 * κ (2 * x.2))) := by
    have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => 2 * x.2 := contDiff_const.mul contDiff_snd
    have hx : ContDiff ℝ ∞ fun x : ℝ × ℝ => π * across q (2 * x.2) :=
      contDiff_const.mul ((contDiff_across q).comp h2)
    have hy : ContDiff ℝ ∞ fun x : ℝ × ℝ => π * along p 0 (2 * x.2) :=
      contDiff_const.mul ((contDiff_along p 0).comp h2)
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact contDiff_cos.comp hx
    · exact contDiff_cos.comp hy
    · exact (contDiff_sin.comp h2).mul
        ((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul (hκ.comp h2)))
    · exact (contDiff_sin.comp hx).mul (contDiff_sin.comp hy)
  obtain ⟨L, hL, hKL⟩ := Link.exists_isotopic_of_rayFamily K
    (fun u _ t => lift (across q (2 * t)) (along p 0 (2 * t))
      (sin (2 * t) * (1 - u + u * κ (2 * t)))) (fun _ => hv) (fun u _ i t => lift_ne_zero _ _ _)
    (fun u _ i t => by
      have h2 : 2 * (t + 2 * π) = 2 * t + (2 : ℤ) * (2 * π) := by push_cast; ring
      have h3 : 2 * (t + 2 * π) = 2 * t + 2 * (2 * π) := by ring
      beta_reduce
      rw [h2, sin_add_int_mul_two_pi, ← h2, h3, hκp, ← h3, h2]
      rw [across_add_int_mul_two_pi, along_add_int_mul_two_pi]
      exact lift_eq_iff.2 ⟨rfl, q - 1, p, .inl ⟨by push_cast; ring, by push_cast; ring⟩⟩)
    (fun u hu i t μ => by
      obtain ⟨k, hk⟩ := exists_deriv_lift_ne (κ := fun s => 1 - u + u * κ s) hc hq 0
        (((hκ.differentiable (by simp)).const_mul u).const_add (1 - u)) (hcomb u hu) (2 * t) (μ / 2)
      refine ⟨k, fun e => hk ?_⟩
      have h := deriv_comp_mul_left (2 : ℝ)
        (fun s => lift (across q s) (along p 0 s) (sin s * (1 - u + u * κ s)) k) t
      rw [e, smul_eq_mul] at h
      linarith)
    (fun u hu i s t c hc' h => by
      obtain ⟨k, hk, hd⟩ := exists_of_lift_eq_smul hc hq hc' (hcomb u hu _) (hcomb u hu _) h
      obtain ⟨a, rfl⟩ : (2 : ℤ) ∣ k :=
        (Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_left.2 hp)).dvd_of_dvd_mul_right
          (by simpa using hd)
      refine ⟨-a, ?_⟩
      push_cast at hk ⊢
      linarith)
    (fun u _ i j hij => absurd hij (by omega)) fun i t => ⟨‖curve p q 0 (2 * t)‖⁻¹,
      inv_pos.2 (norm_pos_iff.2 (lift_ne_zero _ _ _)), by rw [hK]; simp [curve]⟩
  have hL' : ∀ i t, (L i t).1 = (cos (π * across q (2 * t)) + 2 * κ (2 * t))⁻¹ •
      lift (across q (2 * t)) (along p 0 (2 * t)) (sin (2 * t) * κ (2 * t)) := fun i t => by
    rw [← hκn, hL]
    simp
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  set M := L.rotate (InnerProductGeometry.coordRotation (0 : Fin 4) 3 (by decide) (π / 2)) with hM
  have h3 : ∀ i t, (M i t).1 3 =
      (cos (π * across q (2 * t)) + 2 * κ (2 * t))⁻¹ * cos (π * across q (2 * t)) := fun i t => by
    rw [hM, Link.coe_rotate_apply, InnerProductGeometry.coordRotation_apply, hL']
    simp [lift]
  have h2 : ∀ i t, (M i t).1 2 =
      (cos (π * across q (2 * t)) + 2 * κ (2 * t))⁻¹ * (sin (2 * t) * κ (2 * t)) := fun i t => by
    rw [hM, Link.coe_rotate_apply, InnerProductGeometry.coordRotation_apply, hL']
    simp [lift]
  have hN : ∀ t, 0 < cos (π * across q t) + 2 * κ t := fun t => by
    rw [← hκn]
    exact norm_pos_iff.2 (lift_ne_zero _ _ _)
  obtain ⟨K₀, hK₀, hK₀M⟩ := M.exists_toSphere_eq fun i t e => by
    have e3 := h3 i t
    rw [e, inv_mul_eq_div, eq_div_iff (hN _).ne'] at e3
    simp [spherePole] at e3
    linarith [hκ0 (2 * t)]
  refine ⟨K₀, hK₀ ▸ hKL.trans (L.isotopic_rotate_coordRotation _ _), fun t => ?_⟩
  have hk := hκ0 (2 * t)
  have hn := hN (2 * t)
  rw [hK₀M, stereoProj, h3]
  show _ * (M 0 t).1 2 = _
  rw [h2]
  field_simp
  ring

/-- A knot whose height is half the sine of twice the parameter has bridge number at most two. -/
theorem bridgeNumber_le_two {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : ∀ t, K 0 t 2 = sin (2 * t) / 2) : bridgeNumber K ≤ 2 := by
  have h0 : K.height 0 = fun t => sin (2 * t) / 2 := funext hK
  have h1 : deriv (K.height 0) = fun t => cos (2 * t) := funext fun t => by
    rw [h0]
    have h := (((hasDerivAt_id t).const_mul 2).sin.div_const 2).deriv
    simpa using h
  have h2 : deriv (deriv (K.height 0)) = fun t => -(2 * sin (2 * t)) := funext fun t => by
    rw [h1]
    have h := ((hasDerivAt_id t).const_mul 2).cos.deriv
    simp only [id_eq, mul_one] at h
    rw [h]
    ring
  have hM : K.IsMorse := fun i t hd h => by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have h3 := sin_sq_add_cos_sq (2 * t)
    have hc : cos (2 * t) = 0 := by simpa only [h1] using hd
    have hs : sin (2 * t) = 0 := by simpa [h2] using h
    simp [hc, hs] at h3
  have hmax : heightMaxima K ⊆ {K 0 (π / 4), K 0 (π / 4 + π)} := by
    rintro x ⟨t, rfl, ht⟩
    have hc : cos (2 * t) = 0 := by simpa only [h1] using ht.deriv_eq_zero
    have hs : 0 ≤ sin (2 * t) := by
      simpa [h2] using
        NondegenerateCritical.deriv_deriv_nonpos_of_isLocalMax (by rw [h0]; fun_prop) ht
    have h3 := sin_sq_add_cos_sq (2 * t)
    obtain ⟨k, hk⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq (a := 2 * t) (b := π / 2)
      (by rw [hc, cos_pi_div_two]) (by rw [sin_pi_div_two]; rw [hc] at h3; nlinarith)
    rcases Int.even_or_odd' k with ⟨a, rfl | rfl⟩
    · refine .inl ?_
      rw [← (K.periodic 0).int_mul a (π / 4)]
      congr 1
      push_cast at hk
      linarith
    · refine .inr ?_
      rw [mem_singleton_iff, ← (K.periodic 0).int_mul a (π / 4 + π)]
      congr 1
      push_cast at hk
      linarith
  obtain ⟨n, hn, hn2⟩ := ENat.le_natCast_iff.1 ((encard_le_encard hmax).trans
    ((encard_insert_le _ _).trans_eq (by rw [encard_singleton, one_add_one_eq_two]; rfl)))
  exact (bridgeNumber_le_of_isMorse (.refl K) hM hn).trans hn2

end ComplementaryLemmas.TwoBridge
