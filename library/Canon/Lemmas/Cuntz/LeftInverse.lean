import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Chebyshev

/-!
# The left inverse of an endomorphism of Cuntz type preserves a KMS functional

Let `s`, `t g` (`g` in a finite group `G`) be elements of a complex `*`-algebra `A` with
`s s⋆ + ∑ g, t g (t g)⋆ = 1` and `(t g)⋆ t g = 1`, let `ρ` be a `*`-endomorphism of `A` and `α` a
family of `*`-endomorphisms, with the relations of Izumi's endomorphisms of Cuntz algebras:
`ρ (α (-g) x) = α g (ρ x)`, `α g (α (-g) x) = x`, `α g s = s`, `ρ (t g) s = t (-g) s`,
`ρ (ρ x) (t g) = t g (α g (ρ x))`. Let `φ` be a unital positive functional with the scaling of a
KMS state at the letters, `φ (s⋆ x s) = d² φ (x s s⋆)` and `φ ((t g)⋆ x (t g)) = d φ (x (t g) (t g)⋆)`,
which is invariant under `ρ` and `α` on a `*`-subalgebra `B` (the fixed points of the gauge
action) that `ρ`, `α` and the compressions by the `t g` preserve. If `|G| < d` and
`d² = |G| d + 1`, then the left inverse `y ↦ s⋆ ρ y s` of `ρ` preserves `φ` on `B`
(`Cuntz.LeftInverse.apply_eq`).

The proof is a contraction argument. The defect `δ y = φ y - φ (s⋆ ρ y s)` satisfies
`δ y = d⁻¹ ∑ g, δ (Ψ g y)` for the maps `Ψ g y = α (-g) ((t g)⋆ ρ y (t g))`, because the left
inverse absorbs each `Ψ g`; the `Ψ g` together contract the seminorm `φ (y⋆ y)` by `d`, and there
are fewer than `d` of them (`Cuntz.LeftInverse.eq_zero_of_average_contraction`).
-/

namespace Cuntz.LeftInverse

open scoped ComplexOrder ComplexConjugate

/-- **Contraction principle.** A complex function `δ` on a set `B` that is the average, with
weight `d⁻¹`, of its values at the images of finitely many maps `Ψ g`, fewer than `d` in number,
and whose square is bounded by a function `q` that the maps contract in the sense
`∑ g, q (Ψ g y) ≤ d * q y`, vanishes on `B`. -/
theorem eq_zero_of_average_contraction {A ι : Type*} [Fintype ι] (B : Set A) (δ : A → ℂ)
    (q : A → ℝ) (Ψ : ι → A → A) (d K : ℝ) (hd : (Fintype.card ι : ℝ) < d) (hK : 0 ≤ K)
    (hΨ : ∀ g, ∀ y ∈ B, Ψ g y ∈ B)
    (hrec : ∀ y ∈ B, δ y = (d : ℂ)⁻¹ * ∑ g, δ (Ψ g y))
    (hbound : ∀ y ∈ B, ‖δ y‖ ^ 2 ≤ K * q y)
    (hsum : ∀ y ∈ B, ∑ g, q (Ψ g y) ≤ d * q y) :
    ∀ y ∈ B, δ y = 0 := by
  have hd0 : 0 < d := lt_of_le_of_lt (Nat.cast_nonneg _) hd
  set r : ℝ := (Fintype.card ι : ℝ) / d with hr
  have hr0 : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) hd0.le
  have hr1 : r < 1 := (div_lt_one hd0).mpr hd
  have key : ∀ n : ℕ, ∀ y ∈ B, ‖δ y‖ ^ 2 ≤ K * r ^ n * q y := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hbound y hy
    | succ n ih =>
      intro y hy
      have h1 : ‖δ y‖ ^ 2 = d⁻¹ ^ 2 * ‖∑ g, δ (Ψ g y)‖ ^ 2 := by
        rw [hrec y hy, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hd0.le]
      have h2 : ‖∑ g, δ (Ψ g y)‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ g, ‖δ (Ψ g y)‖ ^ 2 := by
        have h3 : ‖∑ g, δ (Ψ g y)‖ ≤ ∑ g, ‖δ (Ψ g y)‖ := norm_sum_le _ _
        have h4 : (∑ g, ‖δ (Ψ g y)‖) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ g, ‖δ (Ψ g y)‖ ^ 2 := by
          have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
            (f := fun g => ‖δ (Ψ g y)‖)
          simpa using this
        exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h3 2) h4
      have h5 : ∑ g, ‖δ (Ψ g y)‖ ^ 2 ≤ K * r ^ n * (d * q y) := by
        calc ∑ g, ‖δ (Ψ g y)‖ ^ 2 ≤ ∑ g, K * r ^ n * q (Ψ g y) :=
              Finset.sum_le_sum (fun g _ => ih _ (hΨ g y hy))
          _ = K * r ^ n * ∑ g, q (Ψ g y) := by rw [Finset.mul_sum]
          _ ≤ K * r ^ n * (d * q y) :=
              mul_le_mul_of_nonneg_left (hsum y hy) (mul_nonneg hK (pow_nonneg hr0 n))
      rw [h1]
      calc d⁻¹ ^ 2 * ‖∑ g, δ (Ψ g y)‖ ^ 2
          ≤ d⁻¹ ^ 2 * ((Fintype.card ι : ℝ) * (K * r ^ n * (d * q y))) := by
            refine mul_le_mul_of_nonneg_left (le_trans h2 ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
        _ = K * r ^ (n + 1) * q y := by
            have hdne : d ≠ 0 := hd0.ne'
            rw [pow_succ r n]
            generalize r ^ n = c
            rw [hr]
            field_simp
  intro y hy
  have hlim : Filter.Tendsto (fun n : ℕ => K * r ^ n * q y) Filter.atTop (nhds 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    have h2 := (h1.const_mul K).mul_const (q y)
    simpa using h2
  have h0 : ‖δ y‖ ^ 2 ≤ 0 := ge_of_tendsto' hlim (fun n => key n y hy)
  have h1 : ‖δ y‖ = 0 := by
    have := sq_nonneg ‖δ y‖
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h0 this)
  exact norm_eq_zero.mp h1

section Functional

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

omit [StarModule ℂ A] in
/-- The real part of a positive functional at `star z * z` is non-negative. -/
theorem re_apply_star_mul_self_nonneg (φ : A →ₗ[ℂ] ℂ) (hpos : ∀ z, 0 ≤ φ (star z * z)) (z : A) :
    0 ≤ (φ (star z * z)).re :=
  (Complex.nonneg_iff.mp (hpos z)).1

/-- **Cauchy–Schwarz against the unit.** For a unital positive functional that sends adjoints
to conjugates, `|φ y|² ≤ φ (y⋆ y)`. -/
theorem norm_sq_apply_le (φ : A →ₗ[ℂ] ℂ) (h1 : φ 1 = 1)
    (hstar : ∀ z, φ (star z) = conj (φ z)) (hpos : ∀ z, 0 ≤ φ (star z * z)) (y : A) :
    ‖φ y‖ ^ 2 ≤ (φ (star y * y)).re := by
  have h := re_apply_star_mul_self_nonneg φ hpos (y - φ y • (1 : A))
  have h2 : star (y - φ y • (1 : A)) * (y - φ y • (1 : A)) =
      star y * y - φ y • star y - conj (φ y) • y + (conj (φ y) * φ y) • (1 : A) := by
    simp only [star_sub, star_smul, star_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, starRingEnd_apply]
    module
  rw [h2, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, hstar, h1] at h
  simp only [smul_eq_mul, mul_one] at h
  have h3 : (φ (star y * y) - φ y * conj (φ y) - conj (φ y) * φ y + conj (φ y) * φ y).re =
      (φ (star y * y)).re - ‖φ y‖ ^ 2 := by
    have h4 : φ y * conj (φ y) = ((‖φ y‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [sub_add_cancel, Complex.sub_re, h4, Complex.ofReal_re]
  rw [h3] at h
  linarith

end Functional

section LeftInverse

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {G : Type*} [AddGroup G] [Fintype G]
  (φ : A →ₗ[ℂ] ℂ) (B : StarSubalgebra ℂ A) (s : A) (t : G → A)
  (ρ : A →⋆ₐ[ℂ] A) (α : G → A →⋆ₐ[ℂ] A) (d : ℝ)

omit [StarModule ℂ A] [AddGroup G] in
/-- Compressing by one of the range projections of a family of Cuntz type does not increase a
positive functional: `φ (w⋆ p w) ≤ φ (w⋆ w)` for `p = s s⋆` and for `p = t g (t g)⋆`. -/
theorem re_apply_star_mul_proj_mul_le (hsum : s * star s + ∑ g, t g * star (t g) = 1)
    (hφpos : ∀ z, 0 ≤ φ (star z * z)) (w : A) :
    (φ (star w * (s * star s) * w)).re ≤ (φ (star w * w)).re ∧
      ∀ g, (φ (star w * (t g * star (t g)) * w)).re ≤ (φ (star w * w)).re := by
  have h1 : star w * w = star w * (s * star s) * w + ∑ g, star w * (t g * star (t g)) * w := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← add_mul, ← mul_add, hsum, mul_one]
  have hs : 0 ≤ (φ (star w * (s * star s) * w)).re := by
    have h := re_apply_star_mul_self_nonneg φ hφpos (star s * w)
    rwa [star_mul, star_star, mul_assoc, ← mul_assoc s, ← mul_assoc (star w)] at h
  have ht : ∀ g, 0 ≤ (φ (star w * (t g * star (t g)) * w)).re := by
    intro g
    have h := re_apply_star_mul_self_nonneg φ hφpos (star (t g) * w)
    rwa [star_mul, star_star, mul_assoc, ← mul_assoc (t g), ← mul_assoc (star w)] at h
  have h2 : (φ (star w * w)).re = (φ (star w * (s * star s) * w)).re +
      ∑ g, (φ (star w * (t g * star (t g)) * w)).re := by
    rw [h1, map_add, map_sum, Complex.add_re, Complex.re_sum]
  refine ⟨?_, fun g => ?_⟩
  · rw [h2]
    linarith [Finset.sum_nonneg (fun g (_ : g ∈ Finset.univ) => ht g)]
  · rw [h2]
    have h3 := Finset.single_le_sum (f := fun g => (φ (star w * (t g * star (t g)) * w)).re)
      (fun g _ => ht g) (Finset.mem_univ g)
    linarith

omit [StarModule ℂ A] [AddGroup G] in
/-- For a positive functional `φ` with the scaling relations of a KMS state at the letters
`s`, `t g`, and `x = v⋆ v`: the parts of `φ x` carried by `s s⋆` and by the `t g (t g)⋆` are
both at most `φ x`. -/
theorem re_apply_mul_proj_le (hsum : s * star s + ∑ g, t g * star (t g) = 1)
    (hφpos : ∀ z, 0 ≤ φ (star z * z)) (hd : 0 < d)
    (hKs : ∀ x : A, φ (star s * x * s) = (d : ℂ) ^ 2 * φ (x * (s * star s)))
    (hKt : ∀ g, ∀ x : A, φ (star (t g) * x * t g) = (d : ℂ) * φ (x * (t g * star (t g))))
    (v : A) :
    (φ (star v * v * (s * star s))).re ≤ (φ (star v * v)).re ∧
      ∑ g, (φ (star v * v * (t g * star (t g)))).re ≤ (φ (star v * v)).re := by
  have h1 : star v * v = star v * v * (s * star s) + ∑ g, star v * v * (t g * star (t g)) := by
    rw [← Finset.mul_sum, ← mul_add, hsum, mul_one]
  have hs : 0 ≤ (φ (star v * v * (s * star s))).re := by
    have h := re_apply_star_mul_self_nonneg φ hφpos (v * s)
    rw [star_mul, mul_assoc, ← mul_assoc (star v), ← mul_assoc (star s), hKs (star v * v)] at h
    have h2 : ((d : ℂ) ^ 2 * φ (star v * v * (s * star s))).re =
        d ^ 2 * (φ (star v * v * (s * star s))).re := by
      rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
    rw [h2] at h
    exact nonneg_of_mul_nonneg_right h (by positivity)
  have ht : ∀ g, 0 ≤ (φ (star v * v * (t g * star (t g)))).re := by
    intro g
    have h := re_apply_star_mul_self_nonneg φ hφpos (v * t g)
    rw [star_mul, mul_assoc, ← mul_assoc (star v), ← mul_assoc (star (t g)), hKt g (star v * v),
      Complex.re_ofReal_mul] at h
    exact nonneg_of_mul_nonneg_right h hd
  have h2 : (φ (star v * v)).re = (φ (star v * v * (s * star s))).re +
      ∑ g, (φ (star v * v * (t g * star (t g)))).re := by
    conv_lhs => rw [h1]
    rw [map_add, map_sum, Complex.add_re, Complex.re_sum]
  refine ⟨?_, ?_⟩
  · rw [h2]
    linarith [Finset.sum_nonneg (fun g (_ : g ∈ Finset.univ) => ht g)]
  · rw [h2]
    linarith

section Main

variable (hsum : s * star s + ∑ g, t g * star (t g) = 1) (htt : ∀ g, star (t g) * t g = 1)
  (hρB : ∀ y ∈ B, ρ y ∈ B) (hαB : ∀ g, ∀ y ∈ B, α g y ∈ B)
  (htB : ∀ g, ∀ y ∈ B, star (t g) * y * t g ∈ B)
  (hφ1 : φ 1 = 1) (hφstar : ∀ z, φ (star z) = conj (φ z)) (hφpos : ∀ z, 0 ≤ φ (star z * z))
  (hφρ : ∀ y ∈ B, φ (ρ y) = φ y) (hφα : ∀ g, ∀ y ∈ B, φ (α g y) = φ y)
  (hKs : ∀ x : A, φ (star s * x * s) = (d : ℂ) ^ 2 * φ (x * (s * star s)))
  (hKt : ∀ g, ∀ x : A, φ (star (t g) * x * t g) = (d : ℂ) * φ (x * (t g * star (t g))))
  (hαs : ∀ g, α g s = s) (hρα : ∀ g x, ρ (α (-g) x) = α g (ρ x))
  (hαα : ∀ g x, α g (α (-g) x) = x) (hρts : ∀ g, ρ (t g) * s = t (-g) * s)
  (hρρt : ∀ g x, ρ (ρ x) * t g = t g * α g (ρ x))
  (hd : (Fintype.card G : ℝ) < d) (hd2 : d ^ 2 = Fintype.card G * d + 1)

include hsum hφpos hφρ hKs hKt hd in
omit [AddGroup G] in
/-- The left inverse `y ↦ s⋆ ρ y s` is bounded by `d` for the seminorm of `φ`. -/
theorem re_apply_star_mul_self_le {y : A} (hy : y ∈ B) :
    (φ (star (star s * ρ y * s) * (star s * ρ y * s))).re ≤ d ^ 2 * (φ (star y * y)).re := by
  have hd0 : 0 < d := lt_of_le_of_lt (Nat.cast_nonneg _) hd
  have h1 : star (star s * ρ y * s) * (star s * ρ y * s) =
      star (ρ y * s) * (s * star s) * (ρ y * s) := by
    simp only [star_mul, star_star, mul_assoc]
  have h2 : star (ρ y * s) * (ρ y * s) = star s * (star (ρ y) * ρ y) * s := by
    simp only [star_mul, mul_assoc]
  have h3 := (re_apply_star_mul_proj_mul_le φ s t hsum hφpos (ρ y * s)).1
  have h4 := (re_apply_mul_proj_le φ s t d hsum hφpos hd0 hKs hKt (ρ y)).1
  have h5 : φ (star (ρ y) * ρ y) = φ (star y * y) := by
    rw [← map_star, ← map_mul]
    exact hφρ _ (mul_mem (star_mem hy) hy)
  rw [h1]
  refine le_trans h3 ?_
  rw [h2, hKs, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [h5] at h4
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

include hsum hφpos hφρ hφα hKs hKt hρB htB hd in
/-- The maps `y ↦ α (-g) ((t g)⋆ ρ y (t g))` together contract the seminorm of `φ` by `d`. -/
theorem sum_re_apply_star_twist_le {y : A} (hy : y ∈ B) :
    ∑ g, (φ (star (α (-g) (star (t g) * ρ y * t g)) * α (-g) (star (t g) * ρ y * t g))).re ≤
      d * (φ (star y * y)).re := by
  have hd0 : 0 < d := lt_of_le_of_lt (Nat.cast_nonneg _) hd
  have hx : star (ρ y) * ρ y ∈ B := mul_mem (star_mem (hρB y hy)) (hρB y hy)
  have h5 : φ (star (ρ y) * ρ y) = φ (star y * y) := by
    rw [← map_star, ← map_mul]
    exact hφρ _ (mul_mem (star_mem hy) hy)
  have h4 := (re_apply_mul_proj_le φ s t d hsum hφpos hd0 hKs hKt (ρ y)).2
  rw [h5] at h4
  have hterm : ∀ g, (φ (star (α (-g) (star (t g) * ρ y * t g)) *
      α (-g) (star (t g) * ρ y * t g))).re ≤
      d * (φ (star (ρ y) * ρ y * (t g * star (t g)))).re := by
    intro g
    have hu : star (t g) * ρ y * t g ∈ B := htB g _ (hρB y hy)
    have h1 : star (α (-g) (star (t g) * ρ y * t g)) * α (-g) (star (t g) * ρ y * t g) =
        α (-g) (star (star (t g) * ρ y * t g) * (star (t g) * ρ y * t g)) := by
      rw [map_mul (α (-g)) (star _), map_star]
    have h2 : star (star (t g) * ρ y * t g) * (star (t g) * ρ y * t g) =
        star (ρ y * t g) * (t g * star (t g)) * (ρ y * t g) := by
      simp only [star_mul, star_star, mul_assoc]
    have h3 : star (ρ y * t g) * (ρ y * t g) = star (t g) * (star (ρ y) * ρ y) * t g := by
      simp only [star_mul, mul_assoc]
    rw [h1, hφα (-g) _ (mul_mem (star_mem hu) hu), h2]
    refine le_trans ((re_apply_star_mul_proj_mul_le φ s t hsum hφpos (ρ y * t g)).2 g) ?_
    rw [h3, hKt, Complex.re_ofReal_mul]
  calc ∑ g, (φ (star (α (-g) (star (t g) * ρ y * t g)) *
        α (-g) (star (t g) * ρ y * t g))).re
      ≤ ∑ g, d * (φ (star (ρ y) * ρ y * (t g * star (t g)))).re :=
        Finset.sum_le_sum (fun g _ => hterm g)
    _ = d * ∑ g, (φ (star (ρ y) * ρ y * (t g * star (t g)))).re := by rw [Finset.mul_sum]
    _ ≤ d * (φ (star y * y)).re := mul_le_mul_of_nonneg_left h4 hd0.le

include htt hαs hρα hαα hρts hρρt in
omit [StarModule ℂ A] [Fintype G] in
/-- The left inverse `y ↦ s⋆ ρ y s` absorbs the maps `y ↦ α (-g) ((t g)⋆ ρ y (t g))`. -/
theorem twist_absorb (g : G) (y : A) :
    star s * ρ (α (-g) (star (t g) * ρ y * t g)) * s = star s * ρ y * s := by
  have h1 : star s * ρ (star (t g) * ρ y * t g) * s = star s * α (-g) (ρ y) * s := by
    have h2 : star s * ρ (star (t g) * ρ y * t g) * s =
        star (ρ (t g) * s) * (ρ (ρ y) * (ρ (t g) * s)) := by
      simp only [map_mul, map_star, star_mul, mul_assoc]
    rw [h2, hρts g, ← mul_assoc (ρ (ρ y)), hρρt (-g), star_mul, mul_assoc (star s),
      mul_assoc (t (-g)), ← mul_assoc (star (t (-g))), htt (-g), one_mul, ← mul_assoc]
  have h3 : ∀ X : A, star s * α g X * s = α g (star s * X * s) := by
    intro X
    rw [map_mul, map_mul, map_star, hαs g]
  rw [hρα g, h3, h1, ← h3, hαα g]

include hsum htt hρB htB hφρ hφα hKs hKt hαs hρα hαα hρts hρρt hd hd2 in
/-- The defect of the left inverse is the average, with weight `d⁻¹`, of its values at the
images of the maps `y ↦ α (-g) ((t g)⋆ ρ y (t g))`. -/
theorem apply_sub_apply_eq {y : A} (hy : y ∈ B) :
    φ y - φ (star s * ρ y * s) = (d : ℂ)⁻¹ * ∑ g, (φ (α (-g) (star (t g) * ρ y * t g)) -
      φ (star s * ρ (α (-g) (star (t g) * ρ y * t g)) * s)) := by
  have hd0 : 0 < d := lt_of_le_of_lt (Nat.cast_nonneg _) hd
  have hD : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0.ne'
  have hD2 : (d : ℂ) ^ 2 = (Fintype.card G : ℂ) * d + 1 := by exact_mod_cast hd2
  have h1 : φ y = φ (ρ y * (s * star s)) + ∑ g, φ (ρ y * (t g * star (t g))) := by
    rw [← map_sum, ← map_add, ← Finset.mul_sum, ← mul_add, hsum, mul_one, hφρ y hy]
  have h2 : ∀ g, φ (α (-g) (star (t g) * ρ y * t g)) =
      (d : ℂ) * φ (ρ y * (t g * star (t g))) := by
    intro g
    rw [hφα (-g) _ (htB g _ (hρB y hy)), hKt]
  have h3 : (d : ℂ) * (φ y - φ (star s * ρ y * s)) = ∑ g, (φ (α (-g) (star (t g) * ρ y * t g)) -
      φ (star s * ρ (α (-g) (star (t g) * ρ y * t g)) * s)) := by
    have h4 : ∀ g, φ (star s * ρ (α (-g) (star (t g) * ρ y * t g)) * s) =
        φ (star s * ρ y * s) := fun g => by
      rw [twist_absorb s t ρ α htt hαs hρα hαα hρts hρρt g y]
    simp only [h4, h2]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have h5 : ∑ g, φ (ρ y * (t g * star (t g))) = φ y - φ (ρ y * (s * star s)) := by
      rw [h1]; ring
    rw [h5]
    have h6 := hKs (ρ y)
    apply mul_left_cancel₀ hD
    linear_combination (-(1 : ℂ)) * h6 - (φ (star s * ρ y * s)) * hD2
  rw [← h3, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]

include hsum htt hρB hαB htB hφ1 hφstar hφpos hφρ hφα hKs hKt hαs hρα hαα hρts hρρt hd hd2 in
/-- **The left inverse preserves the functional.** Let `s`, `t g` be a family of Cuntz type
in a `*`-algebra `A`, let `ρ` be a `*`-endomorphism and `α` a family of `*`-endomorphisms with
`ρ (α (-g) x) = α g (ρ x)`, `α g (α (-g) x) = x`, `α g s = s`, `ρ (t g) s = t (-g) s` and
`ρ (ρ x) (t g) = t g (α g (ρ x))`, and let `φ` be a unital positive functional with the scaling
of a KMS state at the letters, invariant under `ρ` and `α` on a `*`-subalgebra `B` that is stable
under `ρ`, `α` and the compressions by the `t g`. If the number of the `t g` is less than `d`
and `d² = |G| d + 1`, then `φ (s⋆ ρ y s) = φ y` for `y` in `B`. -/
theorem apply_eq {y : A} (hy : y ∈ B) : φ (star s * ρ y * s) = φ y := by
  have hd0 : 0 < d := lt_of_le_of_lt (Nat.cast_nonneg _) hd
  have key := eq_zero_of_average_contraction (B : Set A)
    (fun y => φ y - φ (star s * ρ y * s)) (fun y => (φ (star y * y)).re)
    (fun g y => α (-g) (star (t g) * ρ y * t g)) d (2 * (1 + d ^ 2)) hd (by positivity)
    (fun g y hy => hαB (-g) _ (htB g _ (hρB y hy)))
    (fun y hy => apply_sub_apply_eq φ B s t ρ α d hsum htt hρB htB hφρ hφα hKs hKt
      hαs hρα hαα hρts hρρt hd hd2 hy)
    (fun y hy => ?_)
    (fun y hy => sum_re_apply_star_twist_le φ B s t ρ α d hsum hρB htB hφpos hφρ hφα hKs hKt hd hy)
    y hy
  · exact (sub_eq_zero.mp key).symm
  · have h1 := norm_sq_apply_le φ hφ1 hφstar hφpos y
    have h2 := norm_sq_apply_le φ hφ1 hφstar hφpos (star s * ρ y * s)
    have h3 := re_apply_star_mul_self_le φ B s t ρ d hsum hφpos hφρ hKs hKt hd hy
    have h4 := norm_sub_le (φ y) (φ (star s * ρ y * s))
    have h5 : ‖φ y - φ (star s * ρ y * s)‖ ^ 2 ≤ (‖φ y‖ + ‖φ (star s * ρ y * s)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h4 2
    nlinarith [sq_nonneg (‖φ y‖ - ‖φ (star s * ρ y * s)‖)]

end Main

end LeftInverse

end Cuntz.LeftInverse
