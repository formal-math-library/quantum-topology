/-
The points of a torus link: the algebraic description on the Clifford torus.
-/
import Canon.Knot.Torus
import Canon.Lemmas.Knot.Isotopy
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The points of a torus link

A point `(z₁, z₂)` of `S³ ⊂ ℂ²` lies on the torus link `T(p, q)` exactly when it is on the
Clifford torus `|z₁|² = |z₂|² = 1/2` and `(√2 z₁)^p = (√2 z₂)^q`.  This is the description of
torus links by the equation `z₁^p = z₂^q`, with both coordinates rescaled to the unit circle.

As a consequence the link meets the meridian circle `z₂ = 1/√2` of the Clifford torus in exactly
`|p|` points and the longitude circle `z₁ = 1/√2` in exactly `|q|` points
(`Knot.ncard_carrier_torusKnot_inter_meridian`, `Knot.ncard_carrier_torusKnot_inter_longitude`).
-/

open Real

namespace Knot

/-- The point `(cos θ, sin θ)` of the complex plane is `e^{iθ}`; its integer powers are
`e^{inθ}`. -/
theorem mk_cos_sin_zpow (θ : ℝ) (n : ℤ) :
    (⟨cos θ, sin θ⟩ : ℂ) ^ n = Complex.exp (n * (θ * Complex.I)) := by
  rw [Complex.exp_int_mul]
  congr 1
  rw [Complex.exp_mul_I]
  apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Integer powers `e^{ipθ}` and `e^{iqψ}` of two points of the unit circle agree exactly when
`p θ - q ψ` is an integer multiple of `2π`. -/
theorem mk_cos_sin_zpow_eq_iff (θ ψ : ℝ) (p q : ℤ) :
    (⟨cos θ, sin θ⟩ : ℂ) ^ p = (⟨cos ψ, sin ψ⟩ : ℂ) ^ q ↔
      ∃ m : ℤ, (p : ℝ) * θ - q * ψ = m * (2 * π) := by
  rw [mk_cos_sin_zpow, mk_cos_sin_zpow, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h := congrArg Complex.im hm
    simp at h
    linarith
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h : ((p : ℝ) * θ : ℂ) = ((q * ψ + m * (2 * π) : ℝ) : ℂ) := by
      rw [← hm]; push_cast; ring
    push_cast at h
    linear_combination Complex.I * h

/-- On the `k`-th component of the torus link `T(p, q)` the combination `p θ - q ψ` of the two
angles is constant, equal to `2π k`. -/
theorem torusCurve_angles {p q : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0) (k : ℕ) (t : ℝ) :
    (p : ℝ) * (((q / (Int.gcd p q : ℤ) : ℤ) : ℝ) * t
        + 2 * π * k * p / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
      - q * (((p / (Int.gcd p q : ℤ) : ℤ) : ℝ) * t
        - 2 * π * k * q / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) = (k : ℤ) * (2 * π) := by
  have hN : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≠ 0 := by
    intro h0
    have hp0 : (p : ℝ) = 0 := by nlinarith [sq_nonneg (p : ℝ), sq_nonneg (q : ℝ)]
    have hq0 : (q : ℝ) = 0 := by nlinarith [sq_nonneg (p : ℝ), sq_nonneg (q : ℝ)]
    rcases hpq with h | h
    · exact h (by exact_mod_cast hp0)
    · exact h (by exact_mod_cast hq0)
  have hcomm : (p : ℝ) * ((q / (Int.gcd p q : ℤ) : ℤ) : ℝ)
      = (q : ℝ) * ((p / (Int.gcd p q : ℤ) : ℤ) : ℝ) := by
    have h1 : p * (q / (Int.gcd p q : ℤ)) = q * (p / (Int.gcd p q : ℤ)) := by
      rw [← Int.mul_ediv_assoc _ (Int.gcd_dvd_right p q),
        ← Int.mul_ediv_assoc _ (Int.gcd_dvd_left p q), mul_comm]
    exact_mod_cast h1
  push_cast
  field_simp
  linear_combination (t * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) * hcomm

/-- Every point of the Clifford torus whose angles satisfy `p θ - q ψ ∈ 2πℤ` lies on one of the
components of the torus link `T(p, q)`. -/
theorem exists_torusCurve_eq {p q : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0) {θ ψ : ℝ} {m : ℤ}
    (h : (p : ℝ) * θ - q * ψ = m * (2 * π)) :
    ∃ k : ℕ, k < Int.gcd p q ∧ ∃ t : ℝ, torusCurve p q k t = torusPoint (1 / √2) (1 / √2) θ ψ := by
  set d : ℕ := Int.gcd p q with hd
  have hdpos : 0 < d := by
    rw [hd]
    exact Int.gcd_pos_iff.2 hpq
  obtain ⟨P, hP⟩ : (d : ℤ) ∣ p := Int.gcd_dvd_left p q
  obtain ⟨Q, hQ⟩ : (d : ℤ) ∣ q := Int.gcd_dvd_right p q
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hPd : p / (d : ℤ) = P := by rw [hP]; exact Int.mul_ediv_cancel_left _ hd0
  have hQd : q / (d : ℤ) = Q := by rw [hQ]; exact Int.mul_ediv_cancel_left _ hd0
  have hcop : IsCoprime Q P := by
    have := isCoprime_div_gcd (p := p) (q := q) (by rw [← hd]; exact hdpos)
    rwa [← hd, hPd, hQd] at this
  have hpr : (p : ℝ) = d * P := by exact_mod_cast hP
  have hqr : (q : ℝ) = d * Q := by exact_mod_cast hQ
  have hN : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≠ 0 := by
    intro h0
    have hp0 : (p : ℝ) = 0 := by nlinarith [sq_nonneg (p : ℝ), sq_nonneg (q : ℝ)]
    have hq0 : (q : ℝ) = 0 := by nlinarith [sq_nonneg (p : ℝ), sq_nonneg (q : ℝ)]
    rcases hpq with h | h
    · exact h (by exact_mod_cast hp0)
    · exact h (by exact_mod_cast hq0)
  -- the component: the residue of `m` modulo `d`
  have hk0 : 0 ≤ m % (d : ℤ) := Int.emod_nonneg m hd0
  have hk1 : m % (d : ℤ) < d := Int.emod_lt_of_pos m (by exact_mod_cast hdpos)
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hk0
  have hkd : k < d := by
    have : (k : ℤ) < d := by rw [← hk]; exact hk1
    exact_mod_cast this
  set c : ℤ := m / (d : ℤ) with hc
  have hm : m = d * c + k := by
    rw [← hk, hc]
    exact (Int.mul_ediv_add_emod m d).symm
  have hmR : (m : ℝ) = d * c + k := by exact_mod_cast hm
  obtain ⟨v, u, huv⟩ := hcop
  -- `v * Q + u * P = 1`
  have huvR : (v : ℝ) * Q + u * P = 1 := by exact_mod_cast huv
  -- shifted angles, on the line through the origin
  set θ'' : ℝ := θ - 2 * π * k * p / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) - (c * u : ℤ) * (2 * π) with hθ
  set ψ'' : ℝ := ψ + 2 * π * k * q / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) - (-(c * v) : ℤ) * (2 * π) with hψ
  have hline : (P : ℝ) * θ'' - Q * ψ'' = 0 := by
    have e1 : (d : ℝ) * ((P : ℝ) * θ'' - Q * ψ'') = 0 := by
      have e2 : (p : ℝ) * (2 * π * k * p / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
          + q * (2 * π * k * q / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) = 2 * π * k := by
        field_simp
      rw [hθ, hψ]
      push_cast
      have e3 : (d : ℝ) * ((P : ℝ) * (θ - 2 * π * k * p / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)
            - (c : ℝ) * u * (2 * π))
          - Q * (ψ + 2 * π * k * q / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) - -((c : ℝ) * v) * (2 * π)))
          = ((p : ℝ) * θ - q * ψ)
            - ((p : ℝ) * (2 * π * k * p / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
              + q * (2 * π * k * q / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)))
            - d * c * (2 * π) * ((v : ℝ) * Q + u * P) := by
        rw [hpr, hqr]; ring
      rw [e3, h, e2, huvR, hmR]
      ring
    rcases mul_eq_zero.1 e1 with h0 | h0
    · exact absurd h0 hdR
    · exact h0
  refine ⟨k, hkd, u * ψ'' + v * θ'', ?_⟩
  have hQt : (Q : ℝ) * (u * ψ'' + v * θ'') = θ'' := by
    linear_combination θ'' * huvR - (u : ℝ) * hline
  have hPt : (P : ℝ) * (u * ψ'' + v * θ'') = ψ'' := by
    linear_combination ψ'' * huvR + (v : ℝ) * hline
  unfold torusCurve
  rw [← hd, hPd, hQd, hQt, hPt, hθ, hψ]
  rw [← torusPoint.add_int_mul_two_pi (1 / √2) (1 / √2) θ ψ (-(c * u)) (c * v)]
  congr 1 <;> push_cast <;> ring

/-- A point of `ℝ⁴ = ℂ²` whose two complex coordinates have squared modulus `1/2` is the point
of the Clifford torus with angles the arguments of the two coordinates. -/
theorem eq_torusPoint_arg {x : EuclideanSpace ℝ (Fin 4)} (h₁ : x 0 ^ 2 + x 1 ^ 2 = 1 / 2)
    (h₂ : x 2 ^ 2 + x 3 ^ 2 = 1 / 2) :
    x = torusPoint (1 / √2) (1 / √2) (Complex.arg ⟨√2 * x 0, √2 * x 1⟩)
      (Complex.arg ⟨√2 * x 2, √2 * x 3⟩) := by
  have hs : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : (√2 : ℝ) ≠ 0 := by positivity
  have key : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 / 2 →
      a = 1 / √2 * cos (Complex.arg ⟨√2 * a, √2 * b⟩) ∧
      b = 1 / √2 * sin (Complex.arg ⟨√2 * a, √2 * b⟩) := by
    intro a b hab
    have hn : ‖(⟨√2 * a, √2 * b⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
      simp only
      nlinarith
    have hc := Complex.norm_mul_cos_arg (⟨√2 * a, √2 * b⟩ : ℂ)
    have hsn := Complex.norm_mul_sin_arg (⟨√2 * a, √2 * b⟩ : ℂ)
    rw [hn, one_mul] at hc hsn
    simp only at hc hsn
    rw [hc, hsn]
    constructor <;> field_simp
  obtain ⟨e0, e1⟩ := key _ _ h₁
  obtain ⟨e2, e3⟩ := key _ _ h₂
  rw [euclidean_four_ext_iff]
  exact ⟨e0, e1, e2, e3⟩

/-- **The points of a torus link.**  For integers `p`, `q` not both zero, a point `(z₁, z₂)` of
`S³ ⊂ ℂ²` lies on the torus link `T(p, q)` if and only if `|z₁|² = |z₂|² = 1/2` and
`(√2 z₁)^p = (√2 z₂)^q`, the powers being integer powers of complex numbers. -/
theorem mem_carrier_torusLink_iff (p q : ℤ) (hpq : p ≠ 0 ∨ q ≠ 0)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ (torusLink p q).carrier ↔
      x.1 0 ^ 2 + x.1 1 ^ 2 = 1 / 2 ∧ x.1 2 ^ 2 + x.1 3 ^ 2 = 1 / 2 ∧
        (⟨√2 * x.1 0, √2 * x.1 1⟩ : ℂ) ^ p = (⟨√2 * x.1 2, √2 * x.1 3⟩ : ℂ) ^ q := by
  have hs : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : (√2 : ℝ) ≠ 0 := by positivity
  have hmul : ∀ y : ℝ, √2 * (1 / √2 * y) = y := fun y => by field_simp
  rw [Link.mem_carrier]
  constructor
  · rintro ⟨k, t, rfl⟩
    have hx : ((torusLink p q k t : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = torusCurve p q k t := rfl
    rw [hx]
    unfold torusCurve
    simp only [torusPoint.apply_zero, torusPoint.apply_one, torusPoint.apply_two,
      torusPoint.apply_three, hmul]
    refine ⟨?_, ?_, ?_⟩
    · have := sin_sq_add_cos_sq (((q / (Int.gcd p q : ℤ) : ℤ) : ℝ) * t
        + 2 * π * k * p / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
      have h2 : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, hs]; norm_num
      nlinarith
    · have := sin_sq_add_cos_sq (((p / (Int.gcd p q : ℤ) : ℤ) : ℝ) * t
        - 2 * π * k * q / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
      have h2 : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, hs]; norm_num
      nlinarith
    · rw [mk_cos_sin_zpow_eq_iff]
      exact ⟨(k : ℕ), torusCurve_angles hpq k t⟩
  · rintro ⟨h₁, h₂, h₃⟩
    have hx := eq_torusPoint_arg h₁ h₂
    set θ := Complex.arg ⟨√2 * x.1 0, √2 * x.1 1⟩ with hθ
    set ψ := Complex.arg ⟨√2 * x.1 2, √2 * x.1 3⟩ with hψ
    have h₃' : (⟨cos θ, sin θ⟩ : ℂ) ^ p = (⟨cos ψ, sin ψ⟩ : ℂ) ^ q := by
      have e0 : √2 * x.1 0 = cos θ := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) hx
        simp only [torusPoint.apply_zero] at this
        rw [this, hmul]
      have e1 : √2 * x.1 1 = sin θ := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) hx
        simp only [torusPoint.apply_one] at this
        rw [this, hmul]
      have e2 : √2 * x.1 2 = cos ψ := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) hx
        simp only [torusPoint.apply_two] at this
        rw [this, hmul]
      have e3 : √2 * x.1 3 = sin ψ := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) hx
        simp only [torusPoint.apply_three] at this
        rw [this, hmul]
      rw [← e0, ← e1, ← e2, ← e3]
      exact h₃
    obtain ⟨m, hm⟩ := (mk_cos_sin_zpow_eq_iff θ ψ p q).1 h₃'
    obtain ⟨k, hk, t, ht⟩ := exists_torusCurve_eq hpq hm
    exact ⟨⟨k, hk⟩, t, Subtype.ext (ht.trans hx.symm)⟩

/-- A torus knot has the same points as the torus link with the same coprime parameters. -/
theorem carrier_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) :
    (torusKnot p q h).carrier = (torusLink p q).carrier := by
  ext x
  rw [torusKnot, Link.carrier_component, Link.mem_carrier, Set.mem_range]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨_, t, ht⟩
  · rintro ⟨i, t, ht⟩
    have hi : i = ⟨0, h ▸ Nat.one_pos⟩ := Fin.ext (by have := i.isLt; omega)
    exact ⟨t, hi ▸ ht⟩

/-- **The points of a torus knot.**  For coprime integers `p`, `q`, a point `(z₁, z₂)` of
`S³ ⊂ ℂ²` lies on the torus knot `T(p, q)` if and only if `|z₁|² = |z₂|² = 1/2` and
`(√2 z₁)^p = (√2 z₂)^q`. -/
theorem mem_carrier_torusKnot_iff (p q : ℤ) (h : Int.gcd p q = 1)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ (torusKnot p q h).carrier ↔
      x.1 0 ^ 2 + x.1 1 ^ 2 = 1 / 2 ∧ x.1 2 ^ 2 + x.1 3 ^ 2 = 1 / 2 ∧
        (⟨√2 * x.1 0, √2 * x.1 1⟩ : ℂ) ^ p = (⟨√2 * x.1 2, √2 * x.1 3⟩ : ℂ) ^ q := by
  rw [carrier_torusKnot]
  refine mem_carrier_torusLink_iff p q ?_ x
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  rw [hcon.1, hcon.2] at h
  simp at h

/-- The torus link `T(2, 2)` is the union of the two great circles `z₂ = z₁` and `z₂ = -z₁` of
`S³ ⊂ ℂ²`: two fibres of the Hopf fibration. -/
theorem mem_carrier_torusLink_two_two_iff (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ (torusLink 2 2).carrier ↔
      (x.1 2 = x.1 0 ∧ x.1 3 = x.1 1) ∨ (x.1 2 = -x.1 0 ∧ x.1 3 = -x.1 1) := by
  have hs0 : (√2 : ℝ) ≠ 0 := by positivity
  have hx : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 = 1 := by
    have h1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    have h2 := EuclideanSpace.norm_sq_eq x.1
    rw [h1] at h2
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at h2
    linarith
  rw [mem_carrier_torusLink_iff 2 2 (Or.inl (by norm_num))]
  have hz : (⟨√2 * x.1 0, √2 * x.1 1⟩ : ℂ) ^ (2 : ℤ) = (⟨√2 * x.1 2, √2 * x.1 3⟩ : ℂ) ^ (2 : ℤ) ↔
      (x.1 2 = x.1 0 ∧ x.1 3 = x.1 1) ∨ (x.1 2 = -x.1 0 ∧ x.1 3 = -x.1 1) := by
    rw [zpow_ofNat, zpow_ofNat, sq_eq_sq_iff_eq_or_eq_neg, Complex.ext_iff, Complex.ext_iff]
    simp only [Complex.neg_re, Complex.neg_im]
    constructor
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact Or.inl ⟨(mul_left_cancel₀ hs0 h0).symm, (mul_left_cancel₀ hs0 h1).symm⟩
      · refine Or.inr ⟨?_, ?_⟩
        · have : √2 * x.1 2 = √2 * (-x.1 0) := by linarith
          exact mul_left_cancel₀ hs0 this
        · have : √2 * x.1 3 = √2 * (-x.1 1) := by linarith
          exact mul_left_cancel₀ hs0 this
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact Or.inl ⟨by rw [h0], by rw [h1]⟩
      · exact Or.inr ⟨by rw [h0]; ring, by rw [h1]; ring⟩
  constructor
  · rintro ⟨-, -, h3⟩
    exact hz.1 h3
  · intro h
    refine ⟨?_, ?_, hz.2 h⟩
    · rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] at hx <;> nlinarith
    · rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] at hx ⊢ <;> nlinarith


/-! ### Meeting the meridian and the longitude of the Clifford torus

On the Clifford torus the circle `z₂ = 1/√2` bounds a disc in the solid torus `|z₁| ≤ 1/√2`, and
the circle `z₁ = 1/√2` bounds a disc in the other solid torus `|z₂| ≤ 1/√2`: they are a meridian
and a longitude of the unknotted circle `z₁ = 0`, the core of the first solid torus.  The torus
link `T(p, q)` meets the first circle in exactly `|p|` points and the second one in exactly `|q|`
points. -/

/-- For a non-zero integer `p` there are exactly `|p|` complex numbers `w` with `w ^ p = 1`. -/
theorem ncard_zpow_eq_one (p : ℤ) (hp : p ≠ 0) : {w : ℂ | w ^ p = 1}.ncard = p.natAbs := by
  have key : ∀ n : ℕ, n ≠ 0 → {w : ℂ | w ^ n = 1}.ncard = n := by
    intro n hn
    have hset : {w : ℂ | w ^ n = 1} = ↑(Polynomial.nthRootsFinset n (1 : ℂ)) := by
      ext w
      simp [Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hn)]
    rw [hset, Set.ncard_coe_finset]
    exact (Complex.isPrimitiveRoot_exp n hn).card_nthRootsFinset
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg p
  · have hn : n ≠ 0 := by
      rintro rfl
      exact hp rfl
    simpa [zpow_natCast] using key n hn
  · have hn : n ≠ 0 := by
      rintro rfl
      exact hp (by simp)
    simpa [zpow_neg, zpow_natCast, inv_eq_one] using key n hn

/-- A complex number with a non-zero integer power equal to `1` has modulus `1`. -/
theorem norm_eq_one_of_zpow_eq_one {p : ℤ} (hp : p ≠ 0) {w : ℂ} (h : w ^ p = 1) : ‖w‖ = 1 := by
  have h1 : ‖w‖ ^ p = (1 : ℝ) ^ p := by rw [← norm_zpow, h, norm_one, one_zpow]
  exact (zpow_left_inj₀ (norm_nonneg w) zero_le_one hp).1 h1

/-- The coordinates of a point of the unit sphere of `ℝ⁴` have squares that add up to `1`. -/
theorem sum_sq_eq_one_of_mem_sphere (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 = 1 := by
  have h1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  have h2 := EuclideanSpace.norm_sq_eq x.1
  rw [h1] at h2
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at h2
  linarith

/-- A point of the unit circle of `ℂ` is `(cos θ, sin θ)` for `θ` its argument. -/
theorem mk_cos_sin_arg {w : ℂ} (hw : ‖w‖ = 1) : (⟨cos w.arg, sin w.arg⟩ : ℂ) = w := by
  have hc := Complex.norm_mul_cos_arg w
  have hsn := Complex.norm_mul_sin_arg w
  rw [hw, one_mul] at hc hsn
  exact Complex.ext hc hsn

/-- **The torus link meets the meridian `|p|` times.**  For `p ≠ 0` the torus link `T(p, q)` has
exactly `|p|` points on the circle `z₂ = 1/√2` of the Clifford torus of `S³ ⊂ ℂ²`. -/
theorem ncard_carrier_torusLink_inter_meridian (p q : ℤ) (hp : p ≠ 0) :
    {x ∈ (torusLink p q).carrier | x.1 2 = 1 / √2 ∧ x.1 3 = 0}.ncard = p.natAbs := by
  rw [← ncard_zpow_eq_one p hp]
  have hs0 : (√2 : ℝ) ≠ 0 := by positivity
  have hs : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, hs]; norm_num
  have hmul : ∀ y : ℝ, √2 * (1 / √2 * y) = y := fun y => by field_simp
  have hone : (⟨√2 * (1 / √2), 0⟩ : ℂ) = 1 := by
    apply Complex.ext <;> simp
  have hinj : Set.InjOn
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (⟨√2 * x.1 0, √2 * x.1 1⟩ : ℂ))
      {x ∈ (torusLink p q).carrier | x.1 2 = 1 / √2 ∧ x.1 3 = 0} := by
    intro x hx y hy hxy
    have h0 : x.1 0 = y.1 0 := mul_left_cancel₀ hs0 (congrArg Complex.re hxy)
    have h1 : x.1 1 = y.1 1 := mul_left_cancel₀ hs0 (congrArg Complex.im hxy)
    apply Subtype.ext
    rw [euclidean_four_ext_iff]
    exact ⟨h0, h1, hx.2.1.trans hy.2.1.symm, hx.2.2.trans hy.2.2.symm⟩
  rw [← hinj.ncard_image]
  congr 1
  ext w
  constructor
  · rintro ⟨x, ⟨hxc, hx2, hx3⟩, rfl⟩
    obtain ⟨-, -, h3⟩ := (mem_carrier_torusLink_iff p q (Or.inl hp) x).1 hxc
    rw [hx2, hx3, mul_zero, hone, one_zpow] at h3
    exact h3
  · intro hw
    have hn : ‖w‖ = 1 := norm_eq_one_of_zpow_eq_one hp hw
    have hwc := mk_cos_sin_arg hn
    refine ⟨⟨torusPoint (1 / √2) (1 / √2) w.arg 0,
      torusPoint.mem_sphere _ _ (by rw [hr]; norm_num)⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [mem_carrier_torusLink_iff p q (Or.inl hp)]
      simp only [torusPoint.apply_zero, torusPoint.apply_one, torusPoint.apply_two,
        torusPoint.apply_three, hmul, cos_zero, sin_zero, mul_zero, mul_one, hwc, hone, one_zpow]
      refine ⟨?_, ?_, hw⟩
      · have := cos_sq_add_sin_sq w.arg
        linear_combination (1 / √2) ^ 2 * this + hr
      · rw [hr]
        norm_num
    · simp
    · simp
    · simp only [torusPoint.apply_zero, torusPoint.apply_one, hmul, hwc]

/-- **The torus link meets the longitude `|q|` times.**  For `q ≠ 0` the torus link `T(p, q)` has
exactly `|q|` points on the circle `z₁ = 1/√2` of the Clifford torus of `S³ ⊂ ℂ²`. -/
theorem ncard_carrier_torusLink_inter_longitude (p q : ℤ) (hq : q ≠ 0) :
    {x ∈ (torusLink p q).carrier | x.1 0 = 1 / √2 ∧ x.1 1 = 0}.ncard = q.natAbs := by
  rw [← ncard_zpow_eq_one q hq]
  have hs0 : (√2 : ℝ) ≠ 0 := by positivity
  have hs : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, hs]; norm_num
  have hmul : ∀ y : ℝ, √2 * (1 / √2 * y) = y := fun y => by field_simp
  have hone : (⟨√2 * (1 / √2), 0⟩ : ℂ) = 1 := by
    apply Complex.ext <;> simp
  have hinj : Set.InjOn
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (⟨√2 * x.1 2, √2 * x.1 3⟩ : ℂ))
      {x ∈ (torusLink p q).carrier | x.1 0 = 1 / √2 ∧ x.1 1 = 0} := by
    intro x hx y hy hxy
    have h2 : x.1 2 = y.1 2 := mul_left_cancel₀ hs0 (congrArg Complex.re hxy)
    have h3 : x.1 3 = y.1 3 := mul_left_cancel₀ hs0 (congrArg Complex.im hxy)
    apply Subtype.ext
    rw [euclidean_four_ext_iff]
    exact ⟨hx.2.1.trans hy.2.1.symm, hx.2.2.trans hy.2.2.symm, h2, h3⟩
  rw [← hinj.ncard_image]
  congr 1
  ext w
  constructor
  · rintro ⟨x, ⟨hxc, hx0, hx1⟩, rfl⟩
    obtain ⟨-, -, h3⟩ := (mem_carrier_torusLink_iff p q (Or.inr hq) x).1 hxc
    rw [hx0, hx1, mul_zero, hone, one_zpow] at h3
    exact h3.symm
  · intro hw
    have hn : ‖w‖ = 1 := norm_eq_one_of_zpow_eq_one hq hw
    have hwc := mk_cos_sin_arg hn
    refine ⟨⟨torusPoint (1 / √2) (1 / √2) 0 w.arg,
      torusPoint.mem_sphere _ _ (by rw [hr]; norm_num)⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [mem_carrier_torusLink_iff p q (Or.inr hq)]
      simp only [torusPoint.apply_zero, torusPoint.apply_one, torusPoint.apply_two,
        torusPoint.apply_three, hmul, cos_zero, sin_zero, mul_zero, mul_one, hwc, hone, one_zpow]
      refine ⟨?_, ?_, hw.symm⟩
      · rw [hr]
        norm_num
      · have := cos_sq_add_sin_sq w.arg
        linear_combination (1 / √2) ^ 2 * this + hr
    · simp
    · simp
    · simp only [torusPoint.apply_two, torusPoint.apply_three, hmul, hwc]

/-- **The torus knot meets the meridian `|p|` times.**  For coprime `p`, `q` with `p ≠ 0`, the torus
knot `T(p, q)` has exactly `|p|` points on the circle `z₂ = 1/√2` of the Clifford torus: the
circle that bounds a disc in the solid torus `|z₁| ≤ 1/√2`. -/
theorem ncard_carrier_torusKnot_inter_meridian (p q : ℤ) (h : Int.gcd p q = 1) (hp : p ≠ 0) :
    {x ∈ (torusKnot p q h).carrier | x.1 2 = 1 / √2 ∧ x.1 3 = 0}.ncard = p.natAbs := by
  rw [carrier_torusKnot]
  exact ncard_carrier_torusLink_inter_meridian p q hp

/-- **The torus knot meets the longitude `|q|` times.**  For coprime `p`, `q` with `q ≠ 0`, the
torus knot `T(p, q)` has exactly `|q|` points on the circle `z₁ = 1/√2` of the Clifford torus: the
circle that bounds a disc in the solid torus `|z₂| ≤ 1/√2`. -/
theorem ncard_carrier_torusKnot_inter_longitude (p q : ℤ) (h : Int.gcd p q = 1) (hq : q ≠ 0) :
    {x ∈ (torusKnot p q h).carrier | x.1 0 = 1 / √2 ∧ x.1 1 = 0}.ncard = q.natAbs := by
  rw [carrier_torusKnot]
  exact ncard_carrier_torusLink_inter_longitude p q hq

end Knot
