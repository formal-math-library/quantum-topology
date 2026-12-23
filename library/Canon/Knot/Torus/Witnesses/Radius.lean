/-
Torus links on the tori `|z₁| = cos α`, `|z₂| = sin α` of the 3-sphere, and the link `z₁^p = z₂^q`.
-/
import Canon.Knot.Torus.Witnesses.Carrier
import Canon.Lemmas.Knot.SphereCurveFamily

/-!
# The link `z₁^p = z₂^q` of the 3-sphere is the torus link

`Knot.torusLink p q` is drawn on the Clifford torus `|z₁| = |z₂| = 1/√2` of `S³ ⊂ ℂ²`.  For
positive `p` and `q` the points of `S³` with `z₁^p = z₂^q` lie on another torus, the torus
`|z₁| = cos α`, `|z₂| = sin α` with `cos^p α = sin^q α`.  This file draws the torus link on every
torus `|z₁| = cos α`, `|z₂| = sin α` with `0 < α < π/2`, shows that the result is isotopic to
`Knot.torusLink p q` (move the radius to the Clifford one), and identifies the link on the torus
`cos^p α = sin^q α` with the set of solutions of `z₁^p = z₂^q`.

## Main definitions and results

* `Knot.TorusRadius.onTorus p q α hα`: the torus link `T(p, q)` on the torus `|z₁| = cos α`,
  `|z₂| = sin α`.
* `Knot.TorusRadius.onTorus_isotopic_torusLink`: it is isotopic to `Knot.torusLink p q`.
* `Knot.TorusRadius.exists_isotopic_torusLink_carrier_eq`: for positive `p`, `q` the solutions of
  `z₁^p = z₂^q` in `S³` are the points of a link isotopic to `Knot.torusLink p q`.
* `Knot.TorusRadius.exists_isotopic_torusKnot_carrier_eq`: the same for torus knots.
-/

open Real
open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace TorusRadius

/-- The `k`-th component of the torus link `T(p, q)` drawn on the torus `|z₁| = cos α`,
`|z₂| = sin α` of `S³ ⊂ ℂ²`: the curve with the same angles as `Knot.torusCurve p q k`. -/
def curve (p q : ℤ) (α : ℝ) (k : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  torusPoint (cos α) (sin α)
    (((q / (Int.gcd p q : ℤ) : ℤ) : ℝ) * t + 2 * π * k * p / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
    (((p / (Int.gcd p q : ℤ) : ℤ) : ℝ) * t - 2 * π * k * q / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))

/-- On the Clifford torus, `α = π / 4`, the curves are the components of `Knot.torusLink`. -/
theorem curve_pi_div_four (p q : ℤ) (k : ℕ) (t : ℝ) :
    curve p q (π / 4) k t = torusCurve p q k t := by
  have h : (√2 / 2 : ℝ) = 1 / √2 := by
    rw [div_eq_div_iff (by norm_num) (by positivity)]
    simp
  unfold curve torusCurve
  rw [cos_pi_div_four, sin_pi_div_four, h]

/-- The curves depend smoothly on the radius angle and the time. -/
theorem contDiff_curve_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p q : ℤ) (k : ℕ) :
    ContDiff ℝ ∞ fun x => curve p q (f x) k (g x) :=
  torusPoint.contDiff (contDiff_cos.comp hf) (contDiff_sin.comp hf)
    ((contDiff_const.mul hg).add contDiff_const) ((contDiff_const.mul hg).sub contDiff_const)

/-- The curves lie on the unit sphere. -/
theorem curve_mem_sphere (p q : ℤ) (α : ℝ) (k : ℕ) (t : ℝ) :
    curve p q α k t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  torusPoint.mem_sphere _ _ (cos_sq_add_sin_sq α)

/-- The curves have period `2π`. -/
theorem curve_periodic (p q : ℤ) (α : ℝ) (k : ℕ) : Function.Periodic (curve p q α k) (2 * π) :=
  torusPoint.periodic_affine _ _ _ _ _ _

/-- On a torus with non-zero radii the curves have nowhere vanishing velocity. -/
theorem deriv_curve_ne_zero {p q : ℤ} {α : ℝ} (hc : cos α ≠ 0) (hs : sin α ≠ 0) {k : ℕ}
    (hk : k < Int.gcd p q) (t : ℝ) : deriv (curve p q α k) t ≠ 0 := by
  have hd : 0 < Int.gcd p q := lt_of_le_of_lt (Nat.zero_le _) hk
  refine torusPoint.deriv_affine_ne_zero hc hs ?_ _ _ t
  by_contra hcon
  rw [not_or, not_not, not_not, Int.cast_eq_zero, Int.cast_eq_zero] at hcon
  have h := isCoprime_div_gcd hd
  rw [hcon.1, hcon.2, isCoprime_zero_left] at h
  exact not_isUnit_zero h

/-- On a torus with non-zero radii the curves are simple and pairwise disjoint. -/
theorem curve_injective {p q : ℤ} {α : ℝ} (hc : cos α ≠ 0) (hs : sin α ≠ 0) {j k : ℕ}
    (hj : j < Int.gcd p q) (hk : k < Int.gcd p q) {s t : ℝ}
    (h : curve p q α j s = curve p q α k t) : j = k ∧ ∃ i : ℤ, s - t = i * (2 * π) := by
  have hd : 0 < Int.gcd p q := lt_of_le_of_lt (Nat.zero_le _) hj
  obtain ⟨h₁, h₂⟩ := torusPoint.eq_iff.1 h
  obtain ⟨m, hm⟩ := h₁.resolve_left hc
  obtain ⟨n, hn⟩ := h₂.resolve_left hs
  exact torusLines_injective (isCoprime_div_gcd hd) isCoprime_one_left hj hk (div_gcd_mul_step hd)
    ⟨m, by rw [← hm]; ring⟩ ⟨n, by rw [← hn]; ring⟩

/-- For `0 < α < π/2` both radii `cos α` and `sin α` are positive. -/
theorem cos_pos_of_mem {α : ℝ} (hα : α ∈ Set.Ioo 0 (π / 2)) : 0 < cos α :=
  cos_pos_of_mem_Ioo ⟨by linarith [hα.1, pi_pos], hα.2⟩

theorem sin_pos_of_mem {α : ℝ} (hα : α ∈ Set.Ioo 0 (π / 2)) : 0 < sin α :=
  sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, pi_pos])

/-- The torus link `T(p, q)` drawn on the torus `|z₁| = cos α`, `|z₂| = sin α` of `S³ ⊂ ℂ²`, for
`0 < α < π/2`: the link whose `k`-th component is `curve p q α k`. -/
def onTorus (p q : ℤ) (α : ℝ) (hα : α ∈ Set.Ioo 0 (π / 2)) :
    Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Int.gcd p q) :=
  Link.ofSphereCurve (fun k => curve p q α k)
    (fun k => contDiff_curve_comp contDiff_const contDiff_id p q k)
    (fun k => curve_mem_sphere p q α k) (fun k => curve_periodic p q α k)
    (fun k => deriv_curve_ne_zero (cos_pos_of_mem hα).ne' (sin_pos_of_mem hα).ne' k.isLt)
    (fun i j _ _ h =>
      ⟨Fin.ext (curve_injective (cos_pos_of_mem hα).ne' (sin_pos_of_mem hα).ne' i.isLt j.isLt h).1,
        (curve_injective (cos_pos_of_mem hα).ne' (sin_pos_of_mem hα).ne' i.isLt j.isLt h).2⟩)

theorem onTorus_apply (p q : ℤ) (α : ℝ) (hα : α ∈ Set.Ioo 0 (π / 2)) (k : Fin (Int.gcd p q))
    (t : ℝ) : (onTorus p q α hα k t : EuclideanSpace ℝ (Fin 4)) = curve p q α k t := rfl

/-- **The radius of the torus is a harmless choice.**  The torus link drawn on the torus
`|z₁| = cos α`, `|z₂| = sin α` is isotopic to `Knot.torusLink p q`, which is drawn on the Clifford
torus: move the angle `α` to `π / 4`. -/
theorem onTorus_isotopic_torusLink (p q : ℤ) (α : ℝ) (hα : α ∈ Set.Ioo 0 (π / 2)) :
    (onTorus p q α hα).IsotopicB (torusLink p q) := by
  have hπ : π / 4 ∈ Set.Ioo 0 (π / 2) := ⟨by positivity, by linarith [pi_pos]⟩
  have hmem : ∀ u ∈ Set.Icc (0 : ℝ) 1, α + u * (π / 4 - α) ∈ Set.Ioo 0 (π / 2) := fun u hu => by
    simpa using (convex_Ioo (0 : ℝ) (π / 2)).add_smul_sub_mem hα hπ hu
  refine Link.isotopic_of_sphereCurveFamily _ _
    (fun u k t => curve p q (α + u * (π / 4 - α)) k t) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k
    exact contDiff_curve_comp (contDiff_const.add (contDiff_fst.mul contDiff_const)) contDiff_snd
      p q k
  · intro u _ k t
    exact curve_mem_sphere p q _ k t
  · intro u _ k
    exact curve_periodic p q _ k
  · intro u hu k t
    exact deriv_curve_ne_zero (cos_pos_of_mem (hmem u hu)).ne' (sin_pos_of_mem (hmem u hu)).ne'
      k.isLt t
  · intro u hu i j s t h
    have := curve_injective (cos_pos_of_mem (hmem u hu)).ne' (sin_pos_of_mem (hmem u hu)).ne'
      i.isLt j.isLt h
    exact ⟨Fin.ext this.1, this.2⟩
  · intro k t
    simp [onTorus_apply]
  · intro k t
    show curve p q (α + 1 * (π / 4 - α)) k t = torusCurve p q k t
    rw [← curve_pi_div_four]
    congr 1
    ring

/-- A point of `ℝ⁴ = ℂ²` whose complex coordinates have moduli `r₁, r₂ > 0` is the polar point
with these radii whose angles are the arguments of the two coordinates. -/
theorem eq_torusPoint_arg_of_pos {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {x : EuclideanSpace ℝ (Fin 4)} (h₁ : x 0 ^ 2 + x 1 ^ 2 = r₁ ^ 2)
    (h₂ : x 2 ^ 2 + x 3 ^ 2 = r₂ ^ 2) :
    x = torusPoint r₁ r₂ (Complex.arg ⟨x 0, x 1⟩) (Complex.arg ⟨x 2, x 3⟩) := by
  have key : ∀ r a b : ℝ, 0 < r → a ^ 2 + b ^ 2 = r ^ 2 →
      a = r * cos (Complex.arg ⟨a, b⟩) ∧ b = r * sin (Complex.arg ⟨a, b⟩) := by
    intro r a b hr hab
    have hn : ‖(⟨a, b⟩ : ℂ)‖ = r := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp only
      rw [hab, Real.sqrt_sq hr.le]
    have hc := Complex.norm_mul_cos_arg (⟨a, b⟩ : ℂ)
    have hsn := Complex.norm_mul_sin_arg (⟨a, b⟩ : ℂ)
    rw [hn] at hc hsn
    exact ⟨hc.symm, hsn.symm⟩
  obtain ⟨e0, e1⟩ := key _ _ _ hr₁ h₁
  obtain ⟨e2, e3⟩ := key _ _ _ hr₂ h₂
  rw [euclidean_four_ext_iff]
  exact ⟨e0, e1, e2, e3⟩

/-- Two pairs of angles that give the same point on one torus with non-zero radii give the same
point on every torus. -/
theorem torusPoint_congr {r₁ r₂ : ℝ} (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0) (s₁ s₂ : ℝ) {θ ψ θ' ψ' : ℝ}
    (h : torusPoint r₁ r₂ θ ψ = torusPoint r₁ r₂ θ' ψ') :
    torusPoint s₁ s₂ θ ψ = torusPoint s₁ s₂ θ' ψ' := by
  rw [torusPoint.eq_iff] at h ⊢
  exact ⟨Or.inr (h.1.resolve_left h₁), Or.inr (h.2.resolve_left h₂)⟩

/-- **The points of the torus link on the torus of angle `α`.**  For integers `p`, `q` not both
zero, a point `(z₁, z₂)` of `S³ ⊂ ℂ²` lies on the torus link drawn on the torus `|z₁| = cos α`,
`|z₂| = sin α` if and only if it is on this torus and `(z₁ / cos α)^p = (z₂ / sin α)^q`. -/
theorem mem_carrier_onTorus_iff (p q : ℤ) (hpq : p ≠ 0 ∨ q ≠ 0) (α : ℝ)
    (hα : α ∈ Set.Ioo 0 (π / 2)) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ (onTorus p q α hα).carrier ↔
      x.1 0 ^ 2 + x.1 1 ^ 2 = cos α ^ 2 ∧ x.1 2 ^ 2 + x.1 3 ^ 2 = sin α ^ 2 ∧
        (⟨x.1 0 / cos α, x.1 1 / cos α⟩ : ℂ) ^ p = (⟨x.1 2 / sin α, x.1 3 / sin α⟩ : ℂ) ^ q := by
  have hc := cos_pos_of_mem hα
  have hs := sin_pos_of_mem hα
  have hdivc : ∀ y : ℝ, cos α * y / cos α = y := fun y => by field_simp
  have hdivs : ∀ y : ℝ, sin α * y / sin α = y := fun y => by field_simp
  rw [Link.mem_carrier]
  constructor
  · rintro ⟨k, t, rfl⟩
    rw [onTorus_apply]
    unfold curve
    simp only [torusPoint.apply_zero, torusPoint.apply_one, torusPoint.apply_two,
      torusPoint.apply_three, hdivc, hdivs]
    refine ⟨?_, ?_, ?_⟩
    · have := cos_sq_add_sin_sq (((q / (Int.gcd p q : ℤ) : ℤ) : ℝ) * t
        + 2 * π * k * p / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
      linear_combination cos α ^ 2 * this
    · have := cos_sq_add_sin_sq (((p / (Int.gcd p q : ℤ) : ℤ) : ℝ) * t
        - 2 * π * k * q / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
      linear_combination sin α ^ 2 * this
    · rw [mk_cos_sin_zpow_eq_iff]
      exact ⟨(k : ℕ), torusCurve_angles hpq k t⟩
  · rintro ⟨h₁, h₂, h₃⟩
    have hx := eq_torusPoint_arg_of_pos hc hs h₁ h₂
    set θ := Complex.arg ⟨x.1 0, x.1 1⟩ with hθ
    set ψ := Complex.arg ⟨x.1 2, x.1 3⟩ with hψ
    have h₃' : (⟨cos θ, sin θ⟩ : ℂ) ^ p = (⟨cos ψ, sin ψ⟩ : ℂ) ^ q := by
      have e0 : x.1 0 / cos α = cos θ := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) hx
        simp only [torusPoint.apply_zero] at this
        rw [this, hdivc]
      have e1 : x.1 1 / cos α = sin θ := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) hx
        simp only [torusPoint.apply_one] at this
        rw [this, hdivc]
      have e2 : x.1 2 / sin α = cos ψ := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) hx
        simp only [torusPoint.apply_two] at this
        rw [this, hdivs]
      have e3 : x.1 3 / sin α = sin ψ := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) hx
        simp only [torusPoint.apply_three] at this
        rw [this, hdivs]
      rw [← e0, ← e1, ← e2, ← e3]
      exact h₃
    obtain ⟨m, hm⟩ := (mk_cos_sin_zpow_eq_iff θ ψ p q).1 h₃'
    obtain ⟨k, hk, t, ht⟩ := exists_torusCurve_eq hpq hm
    have h2 : (1 / √2 : ℝ) ≠ 0 := by positivity
    refine ⟨⟨k, hk⟩, t, Subtype.ext ?_⟩
    rw [onTorus_apply, hx]
    exact torusPoint_congr h2 h2 _ _ ht

/-- For positive `p` and `q` there is a torus `|z₁| = cos α`, `|z₂| = sin α` with
`cos^p α = sin^q α`. -/
theorem exists_cos_pow_eq_sin_pow {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∃ α ∈ Set.Ioo 0 (π / 2), cos α ^ p = sin α ^ q := by
  have hcont : ContinuousOn (fun α : ℝ => cos α ^ p - sin α ^ q) (Set.Icc 0 (π / 2)) := by
    fun_prop
  have h0 : (0 : ℝ) ∈ Set.Ioo ((fun α : ℝ => cos α ^ p - sin α ^ q) (π / 2))
      ((fun α : ℝ => cos α ^ p - sin α ^ q) 0) := by
    simp [hp.ne', hq.ne']
  obtain ⟨α, hα, h⟩ := intermediate_value_Ioo' (by positivity) hcont h0
  exact ⟨α, hα, sub_eq_zero.1 h⟩

/-- Non-negative radii `a`, `b` with `a² + b² = 1` and `a^p = b^q`, for positive `p` and `q`, are
the radii of the torus with `cos^p α = sin^q α`: there is only one such torus. -/
theorem eq_cos_of_pow_eq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 (π / 2)) (h : cos α ^ p = sin α ^ q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ^ 2 + b ^ 2 = 1) (hpow : a ^ p = b ^ q) : a = cos α ∧ b = sin α := by
  have hc := cos_pos_of_mem hα
  have hs := sin_pos_of_mem hα
  have hcs := cos_sq_add_sin_sq α
  have ha' : a = cos α := by
    rcases lt_trichotomy a (cos α) with hlt | heq | hgt
    · have h1 : a ^ 2 < cos α ^ 2 := pow_lt_pow_left₀ hlt ha two_ne_zero
      have hb' : sin α < b := (pow_lt_pow_iff_left₀ hs.le hb two_ne_zero).1 (by linarith)
      have h2 : a ^ p < cos α ^ p := pow_lt_pow_left₀ hlt ha hp.ne'
      have h3 : sin α ^ q < b ^ q := pow_lt_pow_left₀ hb' hs.le hq.ne'
      linarith
    · exact heq
    · have h1 : cos α ^ 2 < a ^ 2 := pow_lt_pow_left₀ hgt hc.le two_ne_zero
      have hb' : b < sin α := (pow_lt_pow_iff_left₀ hb hs.le two_ne_zero).1 (by linarith)
      have h2 : cos α ^ p < a ^ p := pow_lt_pow_left₀ hgt hc.le hp.ne'
      have h3 : b ^ q < sin α ^ q := pow_lt_pow_left₀ hb' hb hq.ne'
      linarith
  refine ⟨ha', (pow_left_inj₀ hb hs.le two_ne_zero).1 ?_⟩
  rw [ha'] at hab
  linarith

/-- **The link `z₁^p = z₂^q`.**  For positive `p`, `q` and the torus with `cos^p α = sin^q α`, the
points of the torus link drawn on this torus are exactly the solutions of `z₁^p = z₂^q` in
`S³ ⊂ ℂ²`. -/
theorem mem_carrier_onTorus_iff_pow_eq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 (π / 2)) (h : cos α ^ p = sin α ^ q)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ (onTorus p q α hα).carrier ↔
      (⟨x.1 0, x.1 1⟩ : ℂ) ^ p = (⟨x.1 2, x.1 3⟩ : ℂ) ^ q := by
  have hc := cos_pos_of_mem hα
  have hs := sin_pos_of_mem hα
  have hx : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 = 1 := by
    have h1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    have h2 := EuclideanSpace.norm_sq_eq x.1
    rw [h1] at h2
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at h2
    linarith
  have hz : ∀ a b r : ℝ, (⟨a / r, b / r⟩ : ℂ) = (⟨a, b⟩ : ℂ) / (r : ℂ) := by
    intro a b r
    apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im]
  have hpowC : ((cos α : ℝ) : ℂ) ^ p = ((sin α : ℝ) : ℂ) ^ q := by exact_mod_cast h
  have hsC : ((sin α : ℝ) : ℂ) ^ q ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hs.ne')
  rw [mem_carrier_onTorus_iff p q (Or.inl (by exact_mod_cast hp.ne')) α hα, hz, hz,
    zpow_natCast, zpow_natCast, div_pow, div_pow, hpowC]
  constructor
  · rintro ⟨-, -, h₃⟩
    exact (div_left_inj' hsC).1 h₃
  · intro h₃
    have hn : ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ ^ p = ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ ^ q := by
      rw [← norm_pow, ← norm_pow, h₃]
    have hn1 : ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      ring
    have hn2 : ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ ^ 2 = x.1 2 ^ 2 + x.1 3 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      ring
    obtain ⟨ea, eb⟩ := eq_cos_of_pow_eq hp hq hα h (norm_nonneg _) (norm_nonneg _)
      (by rw [hn1, hn2]; linarith) hn
    exact ⟨by rw [← hn1, ea], by rw [← hn2, eb], by rw [h₃]⟩

/-- **The equation `z₁^p = z₂^q` gives the torus link back.**  For positive integers `p` and `q`
the set of points `(z₁, z₂)` of `S³ ⊂ ℂ²` with `z₁^p = z₂^q` is the set of points of a link that is
isotopic to `Knot.torusLink p q`. -/
theorem exists_isotopic_torusLink_carrier_eq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∃ L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Int.gcd p q),
      L.IsotopicB (torusLink p q) ∧
        L.carrier = {x | (⟨x.1 0, x.1 1⟩ : ℂ) ^ p = (⟨x.1 2, x.1 3⟩ : ℂ) ^ q} := by
  obtain ⟨α, hα, h⟩ := exists_cos_pow_eq_sin_pow hp hq
  exact ⟨onTorus p q α hα, onTorus_isotopic_torusLink p q α hα,
    Set.ext fun x => mem_carrier_onTorus_iff_pow_eq hp hq hα h x⟩

/-- **The equation `z₁^p = z₂^q` gives the torus knot back.**  For coprime positive integers `p`
and `q` the set of points `(z₁, z₂)` of `S³ ⊂ ℂ²` with `z₁^p = z₂^q` is the set of points of a
knot that is isotopic to `Knot.torusKnot p q`. -/
theorem exists_isotopic_torusKnot_carrier_eq {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : Int.gcd p q = 1) :
    ∃ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      K.IsotopicB (torusKnot p q h) ∧
        K.carrier = {x | (⟨x.1 0, x.1 1⟩ : ℂ) ^ p = (⟨x.1 2, x.1 3⟩ : ℂ) ^ q} := by
  obtain ⟨L, hL, hcar⟩ := exists_isotopic_torusLink_carrier_eq hp hq
  refine ⟨L.component ⟨0, h ▸ Nat.one_pos⟩, hL.component _, ?_⟩
  rw [← hcar]
  ext x
  rw [Link.carrier_component, Link.mem_carrier, Set.mem_range]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨_, t, ht⟩
  · rintro ⟨i, t, ht⟩
    have hi : i = ⟨0, h ▸ Nat.one_pos⟩ := Fin.ext (by have := i.isLt; omega)
    exact ⟨t, hi ▸ ht⟩

end TorusRadius

end Knot
