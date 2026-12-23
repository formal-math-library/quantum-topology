import Canon.Lemmas.FurtherNotions.EllipticCurve.Gluing
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.AdjoinRoot

/-!
# The functions on the overlap of the charts of a Weierstrass curve

A projective Weierstrass curve is covered by the charts `Y ≠ 0` and `Z ≠ 0`. Every function on the
overlap of the charts is the sum of functions on the charts and of a multiple of `x ^ 2 / y`. The
functions on both charts are the constants.

## Main definitions

* `ComplementaryLemmas.EllipticDeRham.restrict`: the restriction of functions to the overlap.

## Main results

* `ComplementaryLemmas.EllipticDeRham.exists_eq_add`, `ComplementaryLemmas.EllipticDeRham.eq_zero_of_eq_add`: the
  functions on the overlap.
* `ComplementaryLemmas.EllipticDeRham.exists_eq_algebraMap`: the functions on both charts.
-/

open WeierstrassCurve (Projective)
open FurtherNotions.WeierstrassScheme
open scoped WeierstrassCurve.Projective LaurentPolynomial Polynomial

universe u

noncomputable section

namespace ComplementaryLemmas.EllipticDeRham

variable {R : Type u} [CommRing R]

section Polynomial

variable {A : Type*} [CommRing A] [Algebra R A]

private theorem exists_polynomial {s t : A} {c₀ c₁ c₂ : R[X]}
    (h : s ^ 3 = c₀.aeval t + c₁.aeval t * s + c₂.aeval t * s ^ 2) {P : Fin 3 → A}
    (hP : ∀ i, P i = 1 ∨ P i = s ∨ P i = t) (q : MvPolynomial (Fin 3) R) :
    ∃ p₀ p₁ p₂ : R[X],
      MvPolynomial.aeval P q = p₀.aeval t + p₁.aeval t * s + p₂.aeval t * s ^ 2 := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨.C a, 0, 0, by simp⟩
  | add q q' hq hq' =>
    obtain ⟨p₀, p₁, p₂, hp⟩ := hq
    obtain ⟨p₀', p₁', p₂', hp'⟩ := hq'
    exact ⟨p₀ + p₀', p₁ + p₁', p₂ + p₂', by simp only [map_add, hp, hp']; ring⟩
  | mul_X q i hq =>
    obtain ⟨p₀, p₁, p₂, hp⟩ := hq
    rw [map_mul, MvPolynomial.aeval_X, hp]
    rcases hP i with h' | h' | h'
    · exact ⟨p₀, p₁, p₂, by rw [h', mul_one]⟩
    · refine ⟨p₂ * c₀, p₀ + p₂ * c₁, p₁ + p₂ * c₂, ?_⟩
      simp only [map_add, map_mul, h']
      linear_combination p₂.aeval t * h
    · refine ⟨p₀ * .X, p₁ * .X, p₂ * .X, ?_⟩
      simp only [map_mul, Polynomial.aeval_X, h']
      ring

end Polynomial

variable (W : Projective R)

/-- The functions on the chart `Z ≠ 0` are combinations of `1`, `x` and `x ^ 2` over the polynomials
in `y`. -/
theorem exists_eq_sum_two (a : ChartRing W 2) : ∃ p₀ p₁ p₂ : R[X],
    a = p₀.aeval (chartCoord W 2 1) + p₁.aeval (chartCoord W 2 1) * chartCoord W 2 0 +
      p₂.aeval (chartCoord W 2 1) * chartCoord W 2 0 ^ 2 := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [mk_eq_aeval]
  have h := (equation_algebra_iff W _).1 (equation_chartCoord W 2)
  refine exists_polynomial (c₀ := .X ^ 2 + .C W.a₃ * .X - .C W.a₆)
    (c₁ := .C W.a₁ * .X - .C W.a₄) (c₂ := -.C W.a₂) ?_ (fun i => ?_) q
  · simp only [chartCoord_self] at h
    simp only [map_sub, map_add, map_mul, map_pow, map_neg, Polynomial.aeval_X, Polynomial.aeval_C]
    linear_combination -h
  · fin_cases i <;> simp

/-- The functions on the chart `Y ≠ 0` are combinations of `1`, `x / y` and `(x / y) ^ 2` over the
polynomials in `1 / y`. -/
theorem exists_eq_sum_one (a : ChartRing W 1) : ∃ p₀ p₁ p₂ : R[X],
    a = p₀.aeval (chartCoord W 1 2) + p₁.aeval (chartCoord W 1 2) * chartCoord W 1 0 +
      p₂.aeval (chartCoord W 1 2) * chartCoord W 1 0 ^ 2 := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [mk_eq_aeval]
  have h := (equation_algebra_iff W _).1 (equation_chartCoord W 1)
  refine exists_polynomial (c₀ := .X + .C W.a₃ * .X ^ 2 - .C W.a₆ * .X ^ 3)
    (c₁ := .C W.a₁ * .X - .C W.a₄ * .X ^ 2) (c₂ := -.C W.a₂ * .X) ?_ (fun i => ?_) q
  · simp only [chartCoord_self] at h
    simp only [map_sub, map_add, map_mul, map_pow, map_neg, Polynomial.aeval_X, Polynomial.aeval_C]
    linear_combination -h
  · fin_cases i <;> simp

section Laurent

open LaurentPolynomial (T)

/-- The equation of a Weierstrass curve as a polynomial in `x`, where `y` is the variable of the
Laurent polynomials. -/
private def cubic : Polynomial R[T;T⁻¹] :=
  Cubic.toPoly ⟨1, .C W.a₂, .C W.a₄ - .C W.a₁ * T 1, .C W.a₆ - .C W.a₃ * T 1 - T 2⟩

/-- The functions on the overlap of the charts, as a module over the Laurent polynomials in `y`. -/
private abbrev LaurentRing : Type u := AdjoinRoot (cubic W)

private theorem eq_zero_of_sum_eq_zero {c₀ c₁ c₂ : R[T;T⁻¹]}
    (h : AdjoinRoot.of (cubic W) c₀ + .of (cubic W) c₁ * .root (cubic W) +
      .of (cubic W) c₂ * .root (cubic W) ^ 2 = 0) : c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  nontriviality R
  let g : Polynomial R[T;T⁻¹] := Cubic.toPoly ⟨0, c₂, c₁, c₀⟩
  have hg : AdjoinRoot.mk (cubic W) g = 0 := by
    rw [← h]
    simp only [g, Cubic.toPoly, map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
    simp
    ring
  have hg' : g = 0 := by
    by_contra h0
    have hm : (cubic W).Monic := Cubic.monic_of_a_eq_one'
    have hd : (cubic W).degree = 3 := Cubic.degree_of_a_ne_zero' one_ne_zero
    have hd' : g.degree ≤ 2 := Cubic.degree_of_a_eq_zero'
    exact hm.not_dvd_of_degree_lt h0 (hd'.trans_lt (by rw [hd]; norm_num))
      (AdjoinRoot.mk_eq_zero.1 hg)
  have hc (k : ℕ) : g.coeff k = 0 := by rw [hg', Polynomial.coeff_zero]
  exact ⟨Cubic.coeff_eq_d.symm.trans (hc 0), Cubic.coeff_eq_c.symm.trans (hc 1),
    Cubic.coeff_eq_b.symm.trans (hc 2)⟩

private theorem equation_root :
    (W⁄(LaurentRing W)).Equation ![.root (cubic W), .of (cubic W) (T 1), 1] := by
  have h : AdjoinRoot.mk (cubic W) (Cubic.toPoly ⟨1, .C W.a₂, .C W.a₄ - .C W.a₁ * T 1,
    .C W.a₆ - .C W.a₃ * T 1 - T 2⟩) = 0 := AdjoinRoot.mk_self
  have hT : (T 2 : R[T;T⁻¹]) = T 1 ^ 2 := by simp
  have hR (a : R) : algebraMap R (LaurentRing W) a = AdjoinRoot.of _ (.C a) := rfl
  simp only [Cubic.toPoly, map_add, map_sub, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    map_one, hT] at h
  rw [equation_algebra_iff]
  simp only [hR, WeierstrassCurve.Projective.fin3_def_ext]
  linear_combination -h

/-- A function on the overlap of the charts, as a Laurent polynomial in `y`. -/
private def toLaurent : OverlapRing W 2 1 →ₐ[R] LaurentRing W :=
  overlapLift _ (equation_root W) rfl ((LaurentPolynomial.isUnit_T 1).map (AdjoinRoot.of (cubic W)))

private theorem toLaurent_coord (k : Fin 3) : toLaurent W (overlapCoord W 2 1 k) =
    ![AdjoinRoot.root (cubic W), AdjoinRoot.of (cubic W) (T 1), 1] k :=
  overlapLift_overlapCoord _ (equation_root W) rfl _ k

private theorem toLaurent_coord' (k : Fin 3) : toLaurent W (overlapCoord' W 2 1 k) =
    AdjoinRoot.of _ (T (-1)) *
      ![AdjoinRoot.root (cubic W), AdjoinRoot.of (cubic W) (T 1), 1] k := by
  have h := congrArg (toLaurent W) (overlapCoord'_mul W 2 1 k)
  have h1 : AdjoinRoot.of (cubic W) (T (-1)) * AdjoinRoot.of (cubic W) (T 1) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add]
    simp
  rw [map_mul, toLaurent_coord, toLaurent_coord] at h
  rw [← h]
  exact ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) h1).trans (one_mul _))).symm

private theorem aeval_T_one (p : R[X]) : p.aeval (AdjoinRoot.of (cubic W) (T 1)) =
    AdjoinRoot.of (cubic W) (Polynomial.toLaurent p) := by
  have : Polynomial.aeval (AdjoinRoot.of (cubic W) (T 1)) =
      (AdjoinRoot.ofAlgHom R (cubic W)).comp Polynomial.toLaurentAlg :=
    Polynomial.algHom_ext (by simp)
  exact congrArg (fun f => f p) this

private theorem aeval_T_neg_one (p : R[X]) : p.aeval (AdjoinRoot.of (cubic W) (T (-1))) =
    AdjoinRoot.of (cubic W) (LaurentPolynomial.invert (Polynomial.toLaurent p)) := by
  have : Polynomial.aeval (AdjoinRoot.of (cubic W) (T (-1))) =
      ((AdjoinRoot.ofAlgHom R (cubic W)).comp
        (LaurentPolynomial.invert (R := R)).toAlgHom).comp Polynomial.toLaurentAlg :=
    Polynomial.algHom_ext (by simp)
  exact congrArg (fun f => f p) this

end Laurent

/-- The restriction of functions from a chart to the overlap of the charts. -/
def restrict : (i : Fin 2) → ChartRing W i.succ →ₐ[R] OverlapRing W 2 1
  | 0 => (transition W 2 1).comp (IsScalarTower.toAlgHom R (ChartRing W 1) _)
  | 1 => IsScalarTower.toAlgHom R (ChartRing W 2) _

/-- The function `x ^ 2 / y` on the overlap of the charts. -/
def mixed : OverlapRing W 2 1 := overlapCoord W 2 1 0 * overlapCoord' W 2 1 0

/-- The coordinates of the chart `Z ≠ 0` on the overlap. -/
theorem restrict_one (k : Fin 3) : restrict W 1 (chartCoord W 2 k) = overlapCoord W 2 1 k := rfl

/-- The coordinates of the chart `Y ≠ 0` on the overlap. -/
theorem restrict_zero (k : Fin 3) : restrict W 0 (chartCoord W 1 k) = overlapCoord' W 2 1 k :=
  transition_overlapCoord W 2 1 k

section Independence

open LaurentPolynomial (T invert)

private theorem toLaurent_restrict_one (p₀ p₁ p₂ : R[X]) : toLaurent W (restrict W 1
    (p₀.aeval (chartCoord W 2 1) + p₁.aeval (chartCoord W 2 1) * chartCoord W 2 0 +
      p₂.aeval (chartCoord W 2 1) * chartCoord W 2 0 ^ 2)) =
    AdjoinRoot.of (cubic W) p₀.toLaurent + .of (cubic W) p₁.toLaurent * .root (cubic W) +
      .of (cubic W) p₂.toLaurent * .root (cubic W) ^ 2 := by
  have h0 : toLaurent W (restrict W 1 (chartCoord W 2 0)) = .root (cubic W) := toLaurent_coord W 0
  have h1 : toLaurent W (restrict W 1 (chartCoord W 2 1)) = .of (cubic W) (T 1) :=
    toLaurent_coord W 1
  simp only [map_add, map_mul, map_pow, ← Polynomial.aeval_algHom_apply, h0, h1, aeval_T_one]

private theorem toLaurent_restrict_zero (p₀ p₁ p₂ : R[X]) : toLaurent W (restrict W 0
    (p₀.aeval (chartCoord W 1 2) + p₁.aeval (chartCoord W 1 2) * chartCoord W 1 0 +
      p₂.aeval (chartCoord W 1 2) * chartCoord W 1 0 ^ 2)) =
    AdjoinRoot.of (cubic W) (invert p₀.toLaurent) +
      .of (cubic W) (invert p₁.toLaurent * T (-1)) * .root (cubic W) +
        .of (cubic W) (invert p₂.toLaurent * T (-2)) * .root (cubic W) ^ 2 := by
  have h0 : toLaurent W (restrict W 0 (chartCoord W 1 0)) =
      .of (cubic W) (T (-1)) * .root (cubic W) := by
    rw [restrict_zero]
    exact toLaurent_coord' W 0
  have h1 : toLaurent W (restrict W 0 (chartCoord W 1 2)) = .of (cubic W) (T (-1)) := by
    rw [restrict_zero]
    exact (toLaurent_coord' W 2).trans (mul_one _)
  have hT : (T (-2) : R[T;T⁻¹]) = T (-1) ^ 2 := by simp
  simp only [map_add, map_mul, map_pow, ← Polynomial.aeval_algHom_apply, h0, h1, aeval_T_neg_one,
    hT]
  ring

private theorem coeff_natCast (p : R[X]) (n : ℕ) : p.toLaurent.coeff n = p.coeff n :=
  Finsupp.mapDomain_apply Nat.cast_injective _ n

private theorem coeff_of_neg (p : R[X]) {m : ℤ} (h : m < 0) : p.toLaurent.coeff m = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by
    rintro ⟨n, rfl⟩
    exact absurd h (Int.natCast_nonneg n).not_gt)

private theorem coeff_mul_T (f : R[T;T⁻¹]) (m n : ℤ) : (f * T m).coeff n = f.coeff (n - m) :=
  (AddMonoidAlgebra.coeff_mul_single_apply f 1 m n).trans (mul_one _)

private theorem eq_zero_of_invert_mul_T {p q : R[X]} {m : ℤ} (hm : m < 0)
    (h : invert p.toLaurent * T m = q.toLaurent) : p = 0 ∧ q = 0 := by
  have hq : q = 0 := Polynomial.ext fun n => by
    rw [← coeff_natCast, ← h, coeff_mul_T, LaurentPolynomial.invert_apply, coeff_of_neg,
      Polynomial.coeff_zero]
    omega
  refine ⟨?_, hq⟩
  rw [hq, map_zero] at h
  have h' := (LaurentPolynomial.isUnit_T m).mul_left_eq_zero.1 h
  rwa [EmbeddingLike.map_eq_zero_iff, Polynomial.toLaurent_eq_zero] at h'

variable {W}

/-- The functions on both charts are the constants. -/
theorem exists_eq_algebraMap {a₁ : ChartRing W 1} {a₂ : ChartRing W 2}
    (h : restrict W 0 a₁ = restrict W 1 a₂) :
    ∃ r : R, a₁ = algebraMap R _ r ∧ a₂ = algebraMap R _ r := by
  obtain ⟨p₀, p₁, p₂, rfl⟩ := exists_eq_sum_one W a₁
  obtain ⟨q₀, q₁, q₂, rfl⟩ := exists_eq_sum_two W a₂
  have h := congrArg (toLaurent W) h
  rw [toLaurent_restrict_zero, toLaurent_restrict_one] at h
  obtain ⟨h₀, h₁, h₂⟩ := eq_zero_of_sum_eq_zero W (c₀ := invert p₀.toLaurent - q₀.toLaurent)
    (c₁ := invert p₁.toLaurent * T (-1) - q₁.toLaurent)
    (c₂ := invert p₂.toLaurent * T (-2) - q₂.toLaurent) (by
      simp only [map_sub]
      linear_combination h)
  obtain ⟨rfl, rfl⟩ := eq_zero_of_invert_mul_T (by decide) (sub_eq_zero.1 h₁)
  obtain ⟨rfl, rfl⟩ := eq_zero_of_invert_mul_T (by decide) (sub_eq_zero.1 h₂)
  have hc (n : ℤ) : p₀.toLaurent.coeff (-n) = q₀.toLaurent.coeff n := by
    rw [← LaurentPolynomial.invert_apply, sub_eq_zero.1 h₀]
  have hq : q₀ = .C (q₀.coeff 0) := Polynomial.ext fun n => by
    rcases n with _ | n
    · rw [Polynomial.coeff_C_zero]
    · rw [Polynomial.coeff_C_succ, ← coeff_natCast, ← hc, coeff_of_neg]
      omega
  have hp : p₀ = .C (q₀.coeff 0) := Polynomial.ext fun n => by
    rw [← coeff_natCast, ← neg_neg (n : ℤ), hc]
    rcases n with _ | n
    · rw [Polynomial.coeff_C_zero, ← coeff_natCast]
      rfl
    · rw [Polynomial.coeff_C_succ, coeff_of_neg]
      omega
  refine ⟨q₀.coeff 0, ?_, ?_⟩
  · rw [hp]
    simp
  · conv_lhs => rw [hq]
    simp

/-- The function `x ^ 2 / y` and its multiples are not sums of functions on the charts. -/
theorem eq_zero_of_eq_add {a₁ : ChartRing W 1} {a₂ : ChartRing W 2} {r : R}
    (h : r • mixed W = restrict W 0 a₁ + restrict W 1 a₂) : r = 0 := by
  obtain ⟨p₀, p₁, p₂, rfl⟩ := exists_eq_sum_one W a₁
  obtain ⟨q₀, q₁, q₂, rfl⟩ := exists_eq_sum_two W a₂
  have h := congrArg (toLaurent W) h
  have hm : toLaurent W (r • mixed W) =
      .of (cubic W) (.C r * T (-1)) * .root (cubic W) ^ 2 := by
    rw [map_smul, Algebra.smul_def, mixed, map_mul, toLaurent_coord, toLaurent_coord', map_mul]
    change AdjoinRoot.of (cubic W) (.C r) * (.root _ * (_ * .root _)) = _
    ring
  rw [hm, map_add, toLaurent_restrict_zero, toLaurent_restrict_one] at h
  obtain ⟨-, -, h₂⟩ := eq_zero_of_sum_eq_zero W (c₀ := invert p₀.toLaurent + q₀.toLaurent)
    (c₁ := invert p₁.toLaurent * T (-1) + q₁.toLaurent)
    (c₂ := invert p₂.toLaurent * T (-2) + q₂.toLaurent - .C r * T (-1)) (by
      simp only [map_sub, map_add]
      linear_combination -h)
  have h := congrArg (fun f => f.coeff (-1)) (sub_eq_zero.1 h₂)
  have h' : (invert p₂.toLaurent * T (-2)).coeff (-1) + q₂.toLaurent.coeff (-1) =
    (LaurentPolynomial.C r * T (-1)).coeff (-1) := h
  rw [coeff_mul_T, coeff_mul_T, LaurentPolynomial.invert_apply, coeff_of_neg _ (by decide),
    coeff_of_neg _ (by decide), LaurentPolynomial.C_apply, if_pos (by decide), add_zero] at h'
  exact h'.symm

end Independence

variable {W}

variable (W) in
/-- The functions on the overlap that are sums of functions on the charts and of multiples of
`x ^ 2 / y`. -/
private def sums : Submodule R (OverlapRing W 2 1) :=
  LinearMap.range (restrict W 0).toLinearMap ⊔ LinearMap.range (restrict W 1).toLinearMap ⊔
    R ∙ mixed W

private theorem mul_coord' : overlapCoord W 2 1 1 * overlapCoord' W 2 1 2 = 1 := by
  rw [overlapCoord'_mul, overlapCoord_self]

private theorem coord'_mul : overlapCoord' W 2 1 2 * overlapCoord W 2 1 0 =
    overlapCoord' W 2 1 0 := by
  rw [← overlapCoord'_mul W 2 1 0]
  linear_combination overlapCoord' W 2 1 0 * mul_coord' (W := W)

private theorem restrict_zero_mem (a : ChartRing W 1) : restrict W 0 a ∈ sums W :=
  Submodule.mem_sup_left (Submodule.mem_sup_left ⟨a, rfl⟩)

private theorem restrict_one_mem (a : ChartRing W 2) : restrict W 1 a ∈ sums W :=
  Submodule.mem_sup_left (Submodule.mem_sup_right ⟨a, rfl⟩)

private theorem monomial_mem {k : ℕ} (hk : k ≤ 2) (n : ℕ) :
    overlapCoord' W 2 1 2 ^ n * overlapCoord W 2 1 0 ^ k ∈ sums W := by
  rcases le_or_gt k n with h | h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    convert restrict_zero_mem (chartCoord W 1 2 ^ n * chartCoord W 1 0 ^ k) using 1
    rw [map_mul, map_pow, map_pow, restrict_zero, restrict_zero, pow_add, mul_assoc, ← mul_pow,
      coord'_mul]
  · rcases n with _ | n
    · convert restrict_one_mem (chartCoord W 2 0 ^ k) using 1
      rw [pow_zero, one_mul, map_pow, restrict_one]
    · obtain ⟨rfl, rfl⟩ : k = 2 ∧ n = 0 := by omega
      refine Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨1, ?_⟩)
      rw [one_smul, mixed, ← coord'_mul]
      ring

private theorem aeval_mul_mem {k : ℕ} (hk : k ≤ 2) (n : ℕ) (p : R[X]) :
    p.aeval (overlapCoord W 2 1 1) * overlapCoord' W 2 1 2 ^ n * overlapCoord W 2 1 0 ^ k ∈
      sums W := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, add_mul, add_mul]
    exact add_mem hp hq
  | monomial m c =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, smul_mul_assoc, smul_mul_assoc]
    refine Submodule.smul_mem _ c ?_
    rcases le_total n m with h | h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      convert restrict_one_mem (chartCoord W 2 1 ^ m * chartCoord W 2 0 ^ k) using 1
      rw [map_mul, map_pow, map_pow, restrict_one, restrict_one, pow_add, mul_assoc (_ ^ m),
        ← mul_pow, mul_coord', one_pow, mul_one]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
      convert monomial_mem (W := W) hk n using 1
      rw [pow_add, mul_left_comm, ← mul_pow, mul_coord', one_pow, mul_one]

/-- The functions on the overlap are the sums of functions on the charts and of multiples of
`x ^ 2 / y`. -/
theorem exists_eq_add (b : OverlapRing W 2 1) :
    ∃ (a₁ : ChartRing W 1) (a₂ : ChartRing W 2) (r : R),
      b = restrict W 0 a₁ + restrict W 1 a₂ + r • mixed W := by
  have hb : b ∈ sums W := by
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (chartCoord W 2 1) b
    obtain ⟨p₀, p₁, p₂, rfl⟩ := exists_eq_sum_two W a
    have e : b = p₀.aeval (overlapCoord W 2 1 1) * overlapCoord' W 2 1 2 ^ n *
        overlapCoord W 2 1 0 ^ 0 + p₁.aeval (overlapCoord W 2 1 1) * overlapCoord' W 2 1 2 ^ n *
        overlapCoord W 2 1 0 ^ 1 + p₂.aeval (overlapCoord W 2 1 1) * overlapCoord' W 2 1 2 ^ n *
        overlapCoord W 2 1 0 ^ 2 := by
      have h : b * overlapCoord W 2 1 1 ^ n = restrict W 1 _ := ha
      have h' : (overlapCoord W 2 1 1 * overlapCoord' W 2 1 2) ^ n = 1 := by
        rw [mul_coord', one_pow]
      simp only [map_add, map_mul, map_pow, ← Polynomial.aeval_algHom_apply, restrict_one] at h
      rw [mul_pow] at h'
      linear_combination overlapCoord' W 2 1 2 ^ n * h - b * h'
    rw [e]
    exact add_mem (add_mem (aeval_mul_mem (by decide) n p₀) (aeval_mul_mem (by decide) n p₁))
      (aeval_mul_mem le_rfl n p₂)
  obtain ⟨_, hc, _, hr, rfl⟩ := Submodule.mem_sup.1 hb
  obtain ⟨_, ⟨a₁, rfl⟩, _, ⟨a₂, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hc
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hr
  exact ⟨a₁, a₂, r, rfl⟩

end ComplementaryLemmas.EllipticDeRham
