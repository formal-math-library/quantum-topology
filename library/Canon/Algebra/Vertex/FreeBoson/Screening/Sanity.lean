import Canon.Algebra.Vertex.FreeBoson.Screening
import Canon.Algebra.Vertex.FreeField.FockSpace.Sanity
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.PowerSeries.Derivative

open Complex TensorProduct MvPolynomial

noncomputable section

section Residue

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : ChiralBoson.FockModule V} {Q : ChiralBoson.FockModule W}

/-- `∫ V(z) dz |0⟩ = 0` for every `:e^{αφ(z)}:`: `V(z)|0⟩` has no pole at `z = 0`.
Catalogue: rt-con-screening-operator-2. -/
theorem ChiralBoson.ExpVertexOperator.residue_vacuum {α : ℂ}
    (E : ChiralBoson.ExpVertexOperator P Q α) : HVertexOperator.residue E.field P.vacuum = 0 :=
  E.coeff_vacuum_neg (-1) (by norm_num)

/-- The screening operator `∫ V_{-1/ν}(z) dz` kills the vacuum of `π_0`.
Catalogue: rt-con-screening-operator-2. -/
theorem ChiralBoson.screeningOperator_vacuum {P : MultiBoson.FockModule V MultiBoson.κ₂}
    {Q : MultiBoson.FockModule W MultiBoson.κ₂} {ν : ℂ} {hν : ν ≠ 0}
    (S : MultiBoson.MagneticScreening MultiBoson.κ₂ P Q ν hν 1) :
    ChiralBoson.screeningOperator S P.vacuum = 0 :=
  S.coeff_vacuum_neg (-1) (by norm_num)

/-- The screening operator `∫ V_{-1/ν}(z) dz` is the `λ = 0` twisted residue.
Catalogue: rt-con-screening-operator-2. -/
theorem ChiralBoson.screeningOperator_eq_twistedResidue
    {P : MultiBoson.FockModule V MultiBoson.κ₂} {Q : MultiBoson.FockModule W MultiBoson.κ₂}
    {ν : ℂ} {hν : ν ≠ 0} (S : MultiBoson.MagneticScreening MultiBoson.κ₂ P Q ν hν 1) :
    ChiralBoson.screeningOperator S = HVertexOperator.twistedResidue S.field 0 := by
  simp only [ChiralBoson.screeningOperator, MultiBoson.wScreeningOperator,
    HVertexOperator.residue, HVertexOperator.twistedResidue, sub_zero]

/-- `λ = 0` recovers the untwisted residue `∫ A(z) dz`.
Catalogue: rt-def-fourier-components-second-kind-screening-current-other-fock-. -/
theorem HVertexOperator.twistedResidue_zero (A : HVertexOperator ℤ ℂ V W) :
    HVertexOperator.twistedResidue A 0 = HVertexOperator.residue A := by
  simp only [HVertexOperator.twistedResidue, HVertexOperator.residue, sub_zero]

/-- Cauchy's formula: `∫ z⁻¹ V(z) dz |0⟩ = V(0)|0⟩ = |0⟩` for `:e^{αφ(z)}:`.
Catalogue: rt-def-fourier-components-second-kind-screening-current-other-fock-. -/
theorem ChiralBoson.ExpVertexOperator.twistedResidue_neg_one_vacuum {α : ℂ}
    (E : ChiralBoson.ExpVertexOperator P Q α) :
    HVertexOperator.twistedResidue E.field (-1) P.vacuum = Q.vacuum := by
  show HVertexOperator.coeff E.field (-1 - -1) P.vacuum = Q.vacuum
  rw [show (-1 - -1 : ℤ) = 0 by norm_num]
  exact E.coeff_zero_vacuum

/-- `∫ z^λ V(z) dz |0⟩ = 0` for `λ ≥ 0`: `z^λ V(z)|0⟩` is regular.
Catalogue: rt-def-fourier-components-second-kind-screening-current-other-fock-. -/
theorem ChiralBoson.ExpVertexOperator.twistedResidue_vacuum_of_nonneg {α : ℂ}
    (E : ChiralBoson.ExpVertexOperator P Q α) {l : ℤ} (hl : 0 ≤ l) :
    HVertexOperator.twistedResidue E.field l P.vacuum = 0 :=
  E.coeff_vacuum_neg _ (by omega)

end Residue

/-- The level is `k` exactly when `(γ - γ_c)(h_i, h_i) = 2(k + 2)`.
Catalogue: rt-def-screening-operator. -/
theorem Screening.firstKindLevel_eq {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥]
    (γ γc : LinearMap.BilinForm ℂ 𝔥) (h : 𝔥) (k : ℂ) (hk : (γ - γc) h h = 2 * (k + 2)) :
    Screening.firstKindLevel γ γc h = k := by
  rw [Screening.firstKindLevel, hk]
  ring

/-- Degenerate case: `γ = γ_c` (excluded by the source) is the critical level `k = -2`.
Catalogue: rt-def-screening-operator. -/
theorem Screening.firstKindLevel_self {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥]
    (γ : LinearMap.BilinForm ℂ 𝔥) (h : 𝔥) : Screening.firstKindLevel γ γ h = -2 := by
  simp only [Screening.firstKindLevel, sub_self, LinearMap.zero_apply, zero_div, zero_sub]

namespace Miura

/-- `λ = 0` (`χ = 0`, §8.2.3) recovers `ě_i = ∑_j a_{ji} ∑_{n ≥ 0} x_{i,n} ∂/∂u_{j,-n-1}`.
Catalogue: rt-con-screening-operator. -/
theorem screeningDerivation_zero {ι : Type*} (A : Matrix ι ι ℤ) (i : ι) :
    screeningDerivation A 0 i = mkDerivation ℂ fun jn => (A jn.1 i : ℂ) • xCoeff i jn.2 := by
  refine derivation_ext fun jn => ?_
  simp only [screeningDerivation, mkDerivation_X, Pi.zero_apply, zero_le, if_true,
    Nat.sub_zero]

/-- `ě_i(u_{j,-m-λ_i-1}) = a_{ji} x_{i,m}`.
Catalogue: rt-con-screening-operator. -/
theorem screeningDerivation_X_add {ι : Type*} (A : Matrix ι ι ℤ) (lam : ι → ℕ) (i j : ι)
    (m : ℕ) : screeningDerivation A lam i (X (j, m + lam i)) = (A j i : ℂ) • xCoeff i m := by
  simp only [screeningDerivation, mkDerivation_X, Nat.le_add_left, if_true, Nat.add_sub_cancel]

/-- `ě_i(u_{j,-m-1}) = 0` for `m < λ_i`: the shift by `λ_i` does not wrap around in `ℕ`.
Catalogue: rt-con-screening-operator. -/
theorem screeningDerivation_X_of_lt {ι : Type*} (A : Matrix ι ι ℤ) (lam : ι → ℕ) (i j : ι)
    {m : ℕ} (hm : m < lam i) : screeningDerivation A lam i (X (j, m)) = 0 := by
  simp only [screeningDerivation, mkDerivation_X, if_neg (Nat.not_le.mpr hm)]

/-- A derivation sending each `X s` to weight `w s + d` shifts weighted degrees by `d`. -/
private theorem derivation_isWeightedHomogeneous {σ : Type*} (D : Derivation ℂ (MvPolynomial σ ℂ)
    (MvPolynomial σ ℂ)) (w : σ → ℤ) (d : ℤ) (hD : ∀ s, IsWeightedHomogeneous w (D (X s)) (w s + d))
    {φ : MvPolynomial σ ℂ} {n : ℤ} (hφ : IsWeightedHomogeneous w φ n) :
    IsWeightedHomogeneous w (D φ) (n + d) := by
  classical
  have hc : ∀ {p : MvPolynomial σ ℂ} {a b : ℤ}, IsWeightedHomogeneous w p a → a = b →
      IsWeightedHomogeneous w p b := fun h e => e ▸ h
  have hpow : ∀ (s : σ) (e : ℕ), IsWeightedHomogeneous w (D (X s ^ e)) (e • w s + d) := by
    intro s e
    induction e with
    | zero => simpa only [pow_zero, Derivation.map_one_eq_zero] using
        isWeightedHomogeneous_zero ℂ w _
    | succ e ih =>
      rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact (hc (((isWeightedHomogeneous_X ℂ w s).pow e).mul (hD s)) (by rw [succ_nsmul]; abel)).add
        (hc ((isWeightedHomogeneous_X ℂ w s).mul ih) (by rw [succ_nsmul]; abel))
  have hmon : ∀ m : σ →₀ ℕ,
      IsWeightedHomogeneous w (D (monomial m 1)) (Finsupp.weight w m + d) := by
    intro m
    induction m using Finsupp.induction with
    | zero => simpa only [monomial_zero', C_1, Derivation.map_one_eq_zero] using
        isWeightedHomogeneous_zero ℂ w _
    | single_add s e f _ _ ih =>
      rw [← mul_one (1 : ℂ), ← monomial_mul, ← X_pow_eq_monomial, Derivation.leibniz, smul_eq_mul,
        smul_eq_mul, map_add, Finsupp.weight_single]
      exact (hc (((isWeightedHomogeneous_X ℂ w s).pow e).mul ih) (by abel)).add
        (hc ((isWeightedHomogeneous_monomial w f 1 rfl).mul (hpow s e)) (by abel))
  rw [φ.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun m hm => ?_
  rw [← mul_one (coeff m φ), ← smul_eq_mul, ← smul_monomial, D.map_smul,
    ← hφ (mem_support_iff.mp hm)]
  rw [smul_eq_C_mul]
  exact (hmon m).C_mul _

/-- `x_{i,n}` has degree `n` for `deg u_{j,-m-1} = m + 1`. -/
private theorem xCoeff_isWeightedHomogeneous {ι : Type*} (i : ι) (n : ℕ) :
    IsWeightedHomogeneous (fun jm : ι × ℕ => (jm.2 : ℤ) + 1) (xCoeff i n) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      simpa only [xCoeff, FreeBoson.completeHomog, map_one, Nat.cast_zero] using
        isWeightedHomogeneous_one ℂ _
    | succ k =>
      have h : xCoeff i (k + 1) = (-((k + 1 : ℕ) : ℂ)⁻¹) •
          ∑ j : Fin (k + 1), X (i, (j : ℕ)) * xCoeff i (k - j) := by
        rw [neg_smul, ← smul_neg, ← Finset.sum_neg_distrib]
        simp only [xCoeff, FreeBoson.completeHomog, map_smul, map_sum, map_mul, aeval_X, neg_mul]
      rw [h, smul_eq_C_mul]
      refine IsWeightedHomogeneous.C_mul (IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_) _
      have := (isWeightedHomogeneous_X ℂ (fun jm : ι × ℕ => (jm.2 : ℤ) + 1) (i, (j : ℕ))).mul
        (ih (k - j) (by omega))
      convert this using 1
      push_cast [Nat.cast_sub (show (j : ℕ) ≤ k by omega)]
      ring

/-- `ě_i` is homogeneous of degree `-(λ_i + 1)` for the grading `deg u_{j,-m-1} = m + 1`.
Catalogue: rt-con-screening-operator. -/
theorem screeningDerivation_isWeightedHomogeneous {ι : Type*} (A : Matrix ι ι ℤ)
    (lam : ι → ℕ) (i : ι) {φ : MvPolynomial (ι × ℕ) ℂ} {n : ℤ}
    (hφ : IsWeightedHomogeneous (fun jm : ι × ℕ => (jm.2 : ℤ) + 1) φ n) :
    IsWeightedHomogeneous (fun jm : ι × ℕ => (jm.2 : ℤ) + 1) (screeningDerivation A lam i φ)
      (n - (lam i + 1)) := by
  rw [sub_eq_add_neg]
  refine derivation_isWeightedHomogeneous _ _ _ (fun jm => ?_) hφ
  rw [screeningDerivation, mkDerivation_X]
  split_ifs with h
  · rw [smul_eq_C_mul]
    convert (xCoeff_isWeightedHomogeneous i (jm.2 - lam i)).C_mul (A jm.1 i : ℂ) using 1
    push_cast [Nat.cast_sub h]
    ring
  · exact isWeightedHomogeneous_zero ℂ _ _

/-- `ě_i(u_{j,-1}) = a_{ji}`, since `x_{i,0} = 1` (`λ = 0`).
Catalogue: rt-con-screening-operator. -/
theorem screeningDerivation_X_zero {ι : Type*} (A : Matrix ι ι ℤ) (i j : ι) :
    screeningDerivation A 0 i (X (j, 0)) = C (A j i : ℂ) := by
  rw [screeningDerivation_zero, mkDerivation_X, xCoeff, FreeBoson.completeHomog, map_one,
    smul_eq_C_mul, mul_one]

/-- `ě_i(u_{j,-2}) = -a_{ji} u_{i,-1}`, since `x_{i,1} = -u_{i,-1}` (`λ = 0`).
Catalogue: rt-con-screening-operator. -/
theorem screeningDerivation_X_one {ι : Type*} (A : Matrix ι ι ℤ) (i j : ι) :
    screeningDerivation A 0 i (X (j, 1)) = -(C (A j i : ℂ) * X (i, 0)) := by
  rw [screeningDerivation_zero, mkDerivation_X, smul_eq_C_mul, ← mul_neg]
  congr 1
  simp only [xCoeff, FreeBoson.completeHomog, zero_add, Nat.cast_one, inv_one, Nat.reduceAdd,
    Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Fin.val_eq_zero, tsub_self, mul_one,
    Finset.sum_const, Finset.card_singleton, one_smul, aeval_X]

/-- `x_i(t)` solves `∂_t x_i(t) = -u_i(t) x_i(t)` (8.2-8), coefficient by coefficient:
`(n + 1) x_{i,n+1} = -∑_{k + m = n} u_{i,-k-1} x_{i,m}`.
Catalogue: rt-con-screening-operator. -/
theorem succ_mul_xCoeff_succ {ι : Type*} (i : ι) (n : ℕ) :
    ((n : MvPolynomial (ι × ℕ) ℂ) + 1) * xCoeff i (n + 1) =
      -∑ k ∈ Finset.HasAntidiagonal.antidiagonal n, X (i, k.1) * xCoeff i k.2 := by
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
  have hc : (n : MvPolynomial (ι × ℕ) ℂ) + 1 = C ((n + 1 : ℕ) : ℂ) := by
    rw [Nat.cast_succ, map_add, map_natCast, map_one]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun a b => X (i, a) * xCoeff i b,
    ← Fin.sum_univ_eq_sum_range fun a => X (i, a) * xCoeff i (n - a), hc, ← smul_eq_C_mul]
  simp only [xCoeff, FreeBoson.completeHomog, map_smul, map_sum, map_mul, aeval_X, smul_smul,
    mul_inv_cancel₀ hn, one_smul, neg_mul, Finset.sum_neg_distrib]

/-- `x_{i,2} = (u_{i,-1}² - u_{i,-2})/2`, the `t²`-coefficient of
`exp(-u_{i,-1} t - u_{i,-2} t²/2)`.
Catalogue: rt-con-screening-operator. -/
theorem two_smul_xCoeff_two {ι : Type*} (i : ι) :
    (2 : ℂ) • xCoeff i 2 = X (i, 0) ^ 2 - X (i, 1) := by
  have h1 := succ_mul_xCoeff_succ i 1
  have h0 := succ_mul_xCoeff_succ i 0
  have hx : xCoeff i 0 = 1 := by rw [xCoeff, FreeBoson.completeHomog, map_one]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun a b => X (i, a) * xCoeff i b,
    Finset.sum_range_succ] at h0 h1
  rw [Finset.sum_range_succ] at h1
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self, hx,
    Nat.cast_zero, Nat.cast_one, one_mul, mul_one] at h0 h1
  rw [h0] at h1
  rw [smul_eq_C_mul, show (C (2 : ℂ) : MvPolynomial (ι × ℕ) ℂ) = 1 + 1 by
    rw [one_add_one_eq_two, map_ofNat], h1]
  ring

/-- `∂_t x_i(t) = -u_i(t) x_i(t)` (8.2-8), as power series, `u_i(t) = ∑_{n<0} u_{i,n} t^{-n-1}`.
Catalogue: rt-con-screening-operator. -/
theorem derivative_xCoeff {ι : Type*} (i : ι) :
    PowerSeries.derivative _ (PowerSeries.mk (xCoeff i)) =
      -((PowerSeries.mk fun n => X (i, n)) * PowerSeries.mk (xCoeff i)) := by
  ext1 n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_mul,
    mul_comm, succ_mul_xCoeff_succ]
  simp only [PowerSeries.coeff_mk]

/-- The infinitesimal gauge action (8.2-7) for `sl₂`: `[x(t) e, ∂_t + f + u(t) α̌/2] = x(t) α̌` is
again diagonal, because `∂_t x = -u x`.
Catalogue: rt-con-screening-operator. -/
theorem gaugeAction_sl2 :
    let u := PowerSeries.mk fun n => X ((0 : Fin 1), n)
    let x := PowerSeries.mk (xCoeff (0 : Fin 1))
    let h := PowerSeries.C (C (1 / 2 : ℂ) : MvPolynomial (Fin 1 × ℕ) ℂ)
    !![0, x; 0, 0] * !![h * u, 0; 1, -(h * u)] - !![h * u, 0; 1, -(h * u)] * !![0, x; 0, 0] -
        !![0, PowerSeries.derivative _ x; 0, 0] = !![x, 0; 0, -x] := by
  intro u x h
  have hh : h + h = 1 := by
    rw [← map_add, ← C_add, add_halves, C_1, map_one]
  rw [derivative_xCoeff]
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp
  linear_combination (-(u * x)) * hh

/-- The Miura transformation of `sl₂`: `ě` kills every coefficient of `¼ u(t)² + ½ ∂_t u(t)`, so
these functions on connections are functions on opers.
Catalogue: rt-con-screening-operator. -/
theorem screeningDerivation_miura (n : ℕ) :
    screeningDerivation !![2] 0 0 (PowerSeries.coeff n
      (PowerSeries.C (C (1 / 4)) * (PowerSeries.mk fun k => X ((0 : Fin 1), k)) ^ 2 +
        PowerSeries.C (C (1 / 2)) *
          PowerSeries.derivative _ (PowerSeries.mk fun k => X ((0 : Fin 1), k)))) = 0 := by
  set D := screeningDerivation !![2] 0 0 with hD
  have hX : ∀ k, D (X ((0 : Fin 1), k)) = C 2 * xCoeff 0 k := fun k => by
    rw [hD, screeningDerivation_zero, mkDerivation_X, smul_eq_C_mul]
    rfl
  have hC : ∀ (a : ℂ) (p : MvPolynomial (Fin 1 × ℕ) ℂ), D (C a * p) = C a * D p := fun a p => by
    rw [← smul_eq_C_mul, D.map_smul, smul_eq_C_mul]
  have hn : ((n : MvPolynomial (Fin 1 × ℕ) ℂ) + 1) = C ((n : ℂ) + 1) := by simp
  have hs : ∑ k ∈ Finset.HasAntidiagonal.antidiagonal n, D (X (0, k.1) * X (0, k.2)) =
      C 4 * ∑ k ∈ Finset.HasAntidiagonal.antidiagonal n, X (0, k.1) * xCoeff (0 : Fin 1) k.2 := by
    have h1 : ∀ k : ℕ × ℕ, D (X (0, k.1) * X (0, k.2)) =
        C 2 * (X (0, k.1) * xCoeff 0 k.2) + C 2 * (X (0, k.2) * xCoeff 0 k.1) := fun k => by
      rw [D.leibniz, hX, hX, smul_eq_mul, smul_eq_mul]
      ring
    have h2 := Finset.Nat.sum_antidiagonal_swap (n := n)
      (f := fun k : ℕ × ℕ => X (0, k.1) * xCoeff (0 : Fin 1) k.2)
    simp only [Prod.fst_swap, Prod.snd_swap] at h2
    rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, h2, ← add_mul, ← C_add]
    norm_num
  have hx := succ_mul_xCoeff_succ (0 : Fin 1) n
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, sq, PowerSeries.coeff_mul,
    PowerSeries.coeff_derivative]
  simp only [PowerSeries.coeff_mk]
  rw [map_add, hC, hC, map_sum, hs, mul_comm (X _), hn, hC, hX, ← hn]
  have h4 : (C (1 / 4) * C 4 : MvPolynomial (Fin 1 × ℕ) ℂ) = 1 := by rw [← C_mul]; norm_num
  have h2 : (C (1 / 2) * C 2 : MvPolynomial (Fin 1 × ℕ) ℂ) = 1 := by rw [← C_mul]; norm_num
  linear_combination hx + h4 * ∑ k ∈ Finset.HasAntidiagonal.antidiagonal n,
    X (0, k.1) * xCoeff (0 : Fin 1) k.2 + h2 * (((n : MvPolynomial (Fin 1 × ℕ) ℂ) + 1) *
      xCoeff 0 (n + 1))

/-- In the coordinates `-u_{j,n}` the derivation `ě_i` is formula (9.6-15) as printed, with the
series `exp(∑_{m>0} u_{i,-m} tᵐ/m)` of (9.6-14) and a minus sign in front of the sum.
Catalogue: rt-con-screening-operator. -/
theorem screeningDerivation_neg_coordinates {ι : Type*} (A : Matrix ι ι ℤ) (lam : ι → ℕ) (i : ι)
    (p : MvPolynomial (ι × ℕ) ℂ) :
    aeval (fun jm => -X jm) (screeningDerivation A lam i (aeval (fun jm => -X jm) p)) =
      mkDerivation ℂ (fun jm : ι × ℕ => if lam i ≤ jm.2 then
        -((A jm.1 i : ℂ) • rename (fun k => (i, k)) (FreeBoson.completeHomog (jm.2 - lam i)))
          else 0) p := by
  have hinv : ∀ q : MvPolynomial (ι × ℕ) ℂ,
      aeval (fun jm => -X jm) (aeval (fun jm : ι × ℕ => -(X jm : MvPolynomial (ι × ℕ) ℂ)) q) = q :=
    fun q => by
      induction q using MvPolynomial.induction_on with
      | C a => simp only [aeval_C, algebraMap_eq]
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | mul_X p j hp => rw [map_mul, map_mul, hp, aeval_X, map_neg, aeval_X, neg_neg]
  have hx : ∀ n, aeval (fun jm => -X jm) (xCoeff i n) =
      rename (fun k => (i, k)) (FreeBoson.completeHomog n) := fun n => by
    rw [xCoeff, ← AlgHom.comp_apply, comp_aeval, rename_eq_aeval]
    simp only [map_neg, aeval_X, neg_neg]
    rfl
  induction p using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, algebraMap_eq, derivation_C, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
      map_mul, map_mul, hinv, aeval_X, hp, map_neg, map_neg, map_neg, aeval_X, neg_neg,
      mkDerivation_X, screeningDerivation, mkDerivation_X, smul_eq_mul, smul_eq_mul]
    split_ifs
    · rw [map_smul, hx]
    · rw [map_zero, neg_zero]

/-- For `B₂` (`a_{10} = -2`, `a_{01} = -1`), `ě_0(u_{1,-1}) = a_{10} = -2`: the Cartan matrix
enters through its column `i`, not its row.
Catalogue: rt-con-screening-operator. -/
theorem screeningDerivation_B2 :
    screeningDerivation !![2, -1; -2, 2] 0 0 (X (1, 0)) = C (-2 : ℂ) := by
  rw [screeningDerivation_X_zero]
  simp only [Int.reduceNeg, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, Int.cast_neg, Int.cast_ofNat, C_neg]

end Miura

namespace MultiBoson

private theorem κ₂_apply (x y : ℂ) : κ₂ x y = 2 * (x * y) := by
  simp only [κ₂, LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul]

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Agreement: for `𝔥 = ℂ`, `κ(x, y) = 2xy`, the modes `b_n(1)` form a `ChiralBoson.FockModule`,
`[b_n, b_m] = -2n δ_{n,-m}`.
Catalogue: rt-con-screening-operator-3. -/
theorem FockModule.exists_chiral (P : FockModule V κ₂) :
    ∃ Q : ChiralBoson.FockModule V,
      (∀ n, Q.mode n = P.mode n 1) ∧ Q.charge = P.charge 1 ∧ Q.vacuum = P.vacuum :=
  ⟨{ mode := fun n => P.mode n 1
     charge := P.charge 1
     vacuum := P.vacuum
     vacuum_ne_zero := P.vacuum_ne_zero
     lie_mode := fun n m => by
       rw [P.lie_mode, κ₂_apply, show -(n : ℂ) * (2 * (1 * 1)) = -2 * n by ring]
     mode_zero := P.mode_zero 1
     mode_vacuum := fun n hn => P.mode_vacuum n hn 1
     span_vacuum := fun p h0 hcl => P.span_vacuum p h0 fun n y v hv => by
       rw [show P.mode n y = y • P.mode n 1 by rw [← map_smul, smul_eq_mul, mul_one]]
       exact p.smul_mem y (hcl n v hv) }, fun _ => rfl, rfl, rfl⟩

/-- The operator `c • x_i + d • ∂/∂x_i` on `ℂ[x_1, x_2, …]`. -/
private def polyOp (i : ℕ) (c d : ℂ) : Module.End ℂ (MvPolynomial ℕ ℂ) :=
  c • LinearMap.mulLeft ℂ (X i) + d • ((pderiv i : Derivation ℂ _ _) : _ →ₗ[ℂ] MvPolynomial ℕ ℂ)

private theorem polyOp_apply (i : ℕ) (c d : ℂ) (f : MvPolynomial ℕ ℂ) :
    polyOp i c d f = C c * (X i * f) + C d * pderiv i f := by
  simp only [polyOp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply,
    Derivation.coeFn_coe, smul_eq_C_mul]

private theorem pderiv_X_eq (k l : ℕ) :
    pderiv k (X l : MvPolynomial ℕ ℂ) = C (if k = l then 1 else 0) := by
  by_cases h : k = l
  · subst h; rw [pderiv_X_self, if_pos rfl, C_1]
  · rw [if_neg h, pderiv_X_of_ne (Ne.symm h), C_0]

private theorem lie_polyOp (i j : ℕ) (c d c' d' : ℂ) :
    ⁅polyOp i c d, polyOp j c' d'⁆ = if i = j then (d * c' - c * d') • 1 else 0 := by
  refine LinearMap.ext fun f => ?_
  have hcomm : pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
    have h : ⁅pderiv i, pderiv j⁆ = (0 : Derivation ℂ (MvPolynomial ℕ ℂ) _) :=
      MvPolynomial.derivation_ext fun k => by
        rw [Derivation.commutator_apply, pderiv_X_eq, pderiv_X_eq, pderiv_C, pderiv_C, sub_zero]
        rfl
    have := congrArg (fun D : Derivation ℂ (MvPolynomial ℕ ℂ) _ => D f) h
    simp only [Derivation.commutator_apply] at this
    exact sub_eq_zero.mp this
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    polyOp_apply, polyOp_apply, polyOp_apply, polyOp_apply]
  simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X_eq, hcomm, pderiv_C,
    mul_zero, add_zero]
  by_cases h : i = j
  · subst h
    simp only [if_true, map_one, mul_one]
    show _ = (d * c' - c * d') • f
    rw [smul_eq_C_mul, map_sub, map_mul, map_mul]
    ring
  · simp only [if_neg h, if_neg (Ne.symm h), map_zero, LinearMap.zero_apply]
    ring

/-- The rank-one modes on `ℂ[x_1, x_2, …]` (variable `k` is `x_{k+1}`): `b_{-n} = x_n`,
`b_n = -2n ∂/∂x_n` (`n > 0`), `b_0 = 0`. -/
private def bMode (n : ℤ) : Module.End ℂ (MvPolynomial ℕ ℂ) :=
  polyOp (n.natAbs - 1) (if n < 0 then 1 else 0) (if 0 < n then -2 * n else 0)

private theorem lie_bMode (n m : ℤ) :
    ⁅bMode n, bMode m⁆ = if n + m = 0 then (-2 * n : ℂ) • 1 else 0 := by
  rw [bMode, bMode, lie_polyOp]
  by_cases h : n.natAbs - 1 = m.natAbs - 1
  · rw [if_pos h]
    by_cases hs : n + m = 0
    · rw [if_pos hs, show (m : ℂ) = -n by rw [show m = -n by omega]; push_cast; ring]
      rcases lt_trichotomy n 0 with hn | rfl | hn
      · rw [if_neg (by omega), if_pos hn, if_neg (by omega), if_pos (by omega)]; congr 1; ring
      · simp only [lt_self_iff_false, if_false, zero_mul, sub_self, zero_smul, Int.cast_zero,
          mul_zero]
      · rw [if_pos hn, if_pos (show m < 0 by omega), if_neg (show ¬n < 0 by omega),
          if_neg (show ¬0 < m by omega)]
        congr 1
        ring
    · rw [if_neg hs]
      rcases lt_trichotomy n 0 with hn | hn | hn <;> rcases lt_trichotomy m 0 with hm | hm | hm <;>
        first | (exfalso; omega) |
          (subst hn; simp only [lt_self_iff_false, ↓reduceIte, mul_ite, mul_one, mul_zero, ite_self,
            neg_mul, mul_neg, zero_mul, neg_zero, sub_self, zero_smul]) |
          (subst hm; simp only [neg_mul, lt_self_iff_false, ↓reduceIte, mul_zero, sub_self,
            zero_smul]) |
          (rw [if_neg (by omega), if_pos hm, if_pos hn, if_neg (by omega)];
            simp only [mul_one, mul_zero, sub_self, zero_smul]) |
          (rw [if_pos hn, if_neg (by omega), if_neg (by omega), if_pos hm];
            simp only [neg_mul, mul_zero, mul_neg, zero_mul, neg_zero, sub_self, zero_smul])
  · rw [if_neg h, if_neg (by omega)]

/-- The degree `D = ∑_n n x_n ∂/∂x_n` on `ℂ[x_1, x_2, …]`. -/
private def eulerDer : Derivation ℂ (MvPolynomial ℕ ℂ) (MvPolynomial ℕ ℂ) :=
  mkDerivation ℂ fun k => ((k : ℂ) + 1) • X k

private theorem lie_eulerDer_polyOp (i : ℕ) (c d : ℂ) :
    ⁅(eulerDer : Module.End ℂ (MvPolynomial ℕ ℂ)), polyOp i c d⁆ =
      polyOp i (c * ((i : ℂ) + 1)) (-(d * ((i : ℂ) + 1))) := by
  have hd : ⁅eulerDer, pderiv i⁆ = (-((i : ℂ) + 1)) • (pderiv i : Derivation ℂ _ _) :=
    MvPolynomial.derivation_ext fun j => by
      rw [Derivation.commutator_apply, eulerDer, mkDerivation_X, pderiv_X_eq, Derivation.smul_apply,
        Derivation.map_smul, pderiv_X_eq, MvPolynomial.derivation_C]
      by_cases h : i = j
      · subst h; rw [if_pos rfl, C_1, smul_eq_C_mul, smul_eq_C_mul, mul_one, mul_one, zero_sub,
          map_neg]
      · rw [if_neg h, C_0, smul_zero, smul_zero, sub_zero]
  have hP : ∀ f, eulerDer (pderiv i f) = pderiv i (eulerDer f) + (-((i : ℂ) + 1)) • pderiv i f :=
    fun f => by
      have := congrArg (fun D : Derivation ℂ (MvPolynomial ℕ ℂ) _ => D f) hd
      simp only [Derivation.commutator_apply, Derivation.smul_apply] at this
      exact sub_eq_iff_eq_add'.mp this
  have hC : ∀ (a : ℂ) (g : MvPolynomial ℕ ℂ), eulerDer (C a * g) = C a * eulerDer g := fun a g => by
    rw [Derivation.leibniz, MvPolynomial.derivation_C, smul_zero, add_zero, smul_eq_mul]
  have hX : ∀ f, eulerDer (X i * f) = X i * eulerDer f + ((i : ℂ) + 1) • (X i * f) := fun f => by
    rw [Derivation.leibniz, eulerDer, mkDerivation_X, smul_eq_mul, smul_eq_mul, smul_eq_C_mul,
      smul_eq_C_mul]
    ring
  refine LinearMap.ext fun f => ?_
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    Derivation.coeFn_coe, polyOp_apply, polyOp_apply, polyOp_apply, map_add,
    hC, hC, hX, hP]
  simp only [smul_eq_C_mul, map_mul, map_neg]
  ring

private theorem lie_eulerDer_bMode (n : ℤ) :
    ⁅(eulerDer : Module.End ℂ (MvPolynomial ℕ ℂ)), bMode n⁆ = -(n : ℂ) • bMode n := by
  rw [bMode, lie_eulerDer_polyOp, polyOp, polyOp, smul_add, smul_smul, smul_smul]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have h : (((n.natAbs - 1 : ℕ) : ℂ) + 1) = -n := by
      have : ((n.natAbs - 1 : ℕ) : ℤ) + 1 = -n := by omega
      exact_mod_cast this
    rw [h, if_pos hn, if_neg (by omega)]; simp only [one_mul, mul_one, zero_mul, mul_zero, neg_zero]
  · simp only [lt_self_iff_false, if_false, zero_mul, neg_zero, mul_zero, Int.cast_zero]
  · have h : (((n.natAbs - 1 : ℕ) : ℂ) + 1) = n := by
      have : ((n.natAbs - 1 : ℕ) : ℤ) + 1 = n := by omega
      exact_mod_cast this
    rw [h, if_neg (by omega), if_pos hn, zero_mul, mul_zero,
      show -(-2 * (n : ℂ) * n) = -n * (-2 * n) by ring]

/-- `κ(x, y) = 2xy` is nondegenerate, and it has a genuine Fock module: `ℂ[x_1, x_2, …]` with
`b_n(x) = x b_n` for the rank-one modes `b_{-n} = x_n`, `b_n = -2n ∂/∂x_n`, `|0⟩ = 1 ≠ 0`, and
the degree `D = ∑_n n x_n ∂/∂x_n`.
Catalogue: rt-con-screening-operator-3. -/
theorem FockModule.exists_κ₂ :
    κ₂.Nondegenerate ∧ ∃ P : FockModule (MvPolynomial ℕ ℂ) κ₂, P.charge = 0 := by
  have hκ : κ₂.Nondegenerate := ⟨fun x hx => by
    have h := hx 1
    rwa [κ₂_apply, mul_one, mul_eq_zero, or_iff_right two_ne_zero] at h, fun y hy => by
    have h := hy 1
    rwa [κ₂_apply, one_mul, mul_eq_zero, or_iff_right two_ne_zero] at h⟩
  refine ⟨hκ, ?_⟩
  have hX : ∀ (k : ℕ) (f : MvPolynomial ℕ ℂ), bMode (-(k + 1 : ℕ)) f = X k * f := by
    intro k f
    rw [bMode, polyOp_apply, if_pos (by omega), if_neg (by omega),
      show (-((k + 1 : ℕ) : ℤ)).natAbs - 1 = k by omega, C_1, C_0, one_mul, zero_mul, add_zero]
  refine ⟨{ mode := fun n => LinearMap.smulRight LinearMap.id (bMode n)
            charge := 0
            vacuum := 1
            degree := eulerDer
            vacuum_ne_zero := one_ne_zero
            lie_mode := fun n m x y => ?_
            mode_zero := fun x => ?_
            mode_vacuum := fun n hn x => ?_
            span_vacuum := fun p h0 hcl => ?_
            lie_degree_mode := fun n x => ?_
            degree_vacuum := Derivation.map_one_eq_zero _ }, rfl⟩
  · simp only [LinearMap.smulRight_apply, LinearMap.id_apply]
    rw [Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm y x, ← smul_sub,
      ← Ring.lie_def, lie_bMode, κ₂_apply]
    split_ifs
    · rw [smul_smul]
      congr 1
      ring
    · rw [smul_zero]
  · simp only [LinearMap.smulRight_apply, LinearMap.id_apply, LinearMap.zero_apply, zero_smul]
    rw [bMode, polyOp]
    simp only [lt_self_iff_false, if_false, zero_smul, add_zero, smul_zero]
  · simp only [LinearMap.smulRight_apply, LinearMap.id_apply, LinearMap.smul_apply]
    rw [bMode, polyOp_apply, if_neg (by omega), pderiv_one, C_0, zero_mul, mul_zero, add_zero,
      smul_zero]
  · refine eq_top_iff.mpr fun f _ => ?_
    induction f using MvPolynomial.induction_on with
    | C a => rw [← mul_one (C a), ← smul_eq_C_mul]; exact p.smul_mem a h0
    | add f g hf hg => exact p.add_mem (hf trivial) (hg trivial)
    | mul_X f k hf =>
      have := hcl (-(k + 1 : ℕ)) 1 f (hf trivial)
      simp only [LinearMap.smulRight_apply, LinearMap.id_apply, one_smul, hX] at this
      rwa [mul_comm]
  · simp only [LinearMap.smulRight_apply, LinearMap.id_apply]
    rw [Ring.lie_def, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← Ring.lie_def,
      lie_eulerDer_bMode, smul_comm]

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {κ : LinearMap.BilinForm ℂ 𝔥}

/-- `:e^{λ·φ}:` lands in the Fock module of charge `x ↦ -κ(x, λ)`.
Catalogue: rt-con-screening-operator-3. -/
theorem ExpVertexOperator.charge_target {P : FockModule V κ} {Q : FockModule W κ} {l : 𝔥}
    (S : ExpVertexOperator κ P Q l) (x : 𝔥) : Q.charge x = -κ x l := by
  have h := LinearMap.congr_fun (S.lie_mode 0 0 x) P.vacuum
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, sub_self,
    S.coeff_zero_vacuum, P.mode_zero, Q.mode_zero, S.source_charge, LinearMap.zero_apply,
    zero_smul, map_zero, sub_zero, Module.End.one_apply] at h
  have h2 : (Q.charge x - -κ x l) • Q.vacuum = 0 := by rw [sub_smul, h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right Q.vacuum_ne_zero)

/-- The degree condition pins the `z`-dependence: if `V(z)` and `(1 + cz)V(z)` are both
`:e^{λ·φ(z)}:` on `(P, Q, λ)`, then `c = 0`.
Catalogue: rt-con-screening-operator-3. -/
theorem ExpVertexOperator.eq_zero_of_coeff_eq_twist {P : FockModule V κ} {Q : FockModule W κ}
    {l : 𝔥} (E E' : ExpVertexOperator κ P Q l) (c : ℂ)
    (h : ∀ k, HVertexOperator.coeff E'.field k =
      HVertexOperator.coeff E.field k + c • HVertexOperator.coeff E.field (k - 1)) : c = 0 := by
  have h1 := LinearMap.congr_fun (E'.lie_degree 1) P.vacuum
  have h2 := LinearMap.congr_fun (E.lie_degree 1) P.vacuum
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, P.degree_vacuum, map_zero, sub_zero,
    Int.cast_one, one_smul] at h1 h2
  rw [h 1, sub_self] at h1
  simp only [LinearMap.add_apply, LinearMap.smul_apply, E.coeff_zero_vacuum, map_add, map_smul,
    Q.degree_vacuum, smul_zero, add_zero, h2] at h1
  exact (smul_eq_zero.mp (left_eq_add.mp h1)).resolve_right Q.vacuum_ne_zero

/-- `⟨α̌, α⟩ = κ₀(α̌, α) = 2` for a non-isotropic root.
Catalogue: rt-con-screening-operator-3. -/
theorem coroot_pairing (α : 𝔥) (hα : κ α α ≠ 0) : κ (coroot κ α) α = 2 := by
  simp only [coroot, map_smul, LinearMap.smul_apply, smul_eq_mul]
  field_simp

/-- Rank one (`sl₂`, `α = 1`): the magnetic screening is `:e^{-(i/ν)φ}:`, the exponent of
`ChiralBoson.ScreeningVertexOperator`.
Catalogue: rt-con-screening-operator-3. -/
theorem magneticScreening_rank_one (P : FockModule V κ₂) (Q : FockModule W κ₂) (ν : ℂ)
    (hν : ν ≠ 0) : MagneticScreening κ₂ P Q ν hν 1 = ExpVertexOperator κ₂ P Q (-(I / ν)) := by
  show ExpVertexOperator κ₂ P Q (-(I / ν) • (1 : ℂ)) = _
  rw [smul_eq_mul, mul_one]

/-- A root `α = 2` with `κ(α, α) = 8` has coroot `1/2`: the electric screening is
`:e^{(iν/2)φ}:`, built from the coroot, not the root.
Catalogue: rt-con-screening-operator-3. -/
theorem electricScreening_two (P : FockModule V κ₂) (Q : FockModule W κ₂) (ν : ℂ) :
    ElectricScreening κ₂ P Q ν 2 = ExpVertexOperator κ₂ P Q (I * ν / 2) := by
  show ExpVertexOperator κ₂ P Q ((I * ν) • coroot κ₂ (2 : ℂ)) = _
  rw [coroot, κ₂_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  ring

/-- The W-algebra screening `V_{α_i}[-1]` kills the vacuum of `Π_0`.
Catalogue: rt-con-w-algebra-screening-operator-v-alpha-i-1. -/
theorem wScreeningOperator_vacuum {P : FockModule V κ} {Q : FockModule W κ} {l : 𝔥}
    (S : ExpVertexOperator κ P Q l) : wScreeningOperator κ S P.vacuum = 0 :=
  S.coeff_vacuum_neg (-1) (by norm_num)

/-- The vacuum lies in the intersection of the kernels.
Catalogue: rt-con-w-algebra-screening-operator-v-alpha-i-1. -/
theorem vacuum_mem_screeningKernel {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)]
    [∀ i, Module ℂ (W i)] {P : FockModule V κ} {Q : ∀ i, FockModule (W i) κ} {α : ι → 𝔥}
    (S : ∀ i, ExpVertexOperator κ P (Q i) (α i)) : P.vacuum ∈ screeningKernel κ S :=
  Submodule.mem_iInf _ |>.mpr fun i => LinearMap.mem_ker.mpr (wScreeningOperator_vacuum (S i))

/-- Degenerate case: with no simple roots (`ℓ = 0`) the kernel is all of `Π_0`.
Catalogue: rt-con-w-algebra-screening-operator-v-alpha-i-1. -/
theorem screeningKernel_of_isEmpty {ι : Type*} [IsEmpty ι] {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] {P : FockModule V κ}
    {Q : ∀ i, FockModule (W i) κ} {α : ι → 𝔥} (S : ∀ i, ExpVertexOperator κ P (Q i) (α i)) :
    screeningKernel κ S = ⊤ :=
  iInf_of_empty _

/-- The kernel is proper: `b_{-1}(x)|0⟩ ∉ ⋂_i ker V_{α_i}[-1]` when `κ(x, α_i) ≠ 0`, since
`V_{α_i}[-1] b_{-1}(x)|0⟩ = κ(x, α_i)|0⟩`.
Catalogue: rt-con-w-algebra-screening-operator-v-alpha-i-1. -/
theorem mode_neg_one_vacuum_not_mem_screeningKernel {ι : Type*} {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] {P : FockModule V κ}
    {Q : ∀ i, FockModule (W i) κ} {α : ι → 𝔥} (S : ∀ i, ExpVertexOperator κ P (Q i) (α i))
    (i : ι) (x : 𝔥) (hx : κ x (α i) ≠ 0) : P.mode (-1) x P.vacuum ∉ screeningKernel κ S := by
  intro hmem
  have h0 : HVertexOperator.coeff (S i).field (-1) (P.mode (-1) x P.vacuum) = 0 :=
    LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hmem i)
  have h := LinearMap.congr_fun ((S i).lie_mode (-1) (-1) x) P.vacuum
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    (S i).coeff_vacuum_neg (-1) (by norm_num), map_zero, zero_sub,
    show (-1 - -1 : ℤ) = 0 by norm_num, (S i).coeff_zero_vacuum, h0, neg_zero] at h
  rw [eq_comm, smul_eq_zero, neg_eq_zero] at h
  exact h.elim hx (Q i).vacuum_ne_zero

end MultiBoson

namespace CompactifiedBoson

variable {V Vbar : ℂ → Type*} [∀ μ, AddCommGroup (V μ)] [∀ μ, Module ℂ (V μ)]
  [∀ μ, AddCommGroup (Vbar μ)] [∀ μ, Module ℂ (Vbar μ)]

/-- The electric sector `(1, 0)` is `π_ν ⊗ π̄_ν`, the magnetic sector `(0, 1)` is
`π_{-1/ν} ⊗ π̄_{1/ν}`.
Catalogue: rt-con-compactified-free-boson-cft. -/
theorem momenta_electric_magnetic (ν : ℝ) :
    momenta ν (1, 0) = ((ν : ℂ), (ν : ℂ)) ∧ momenta ν (0, 1) = (-1 / (ν : ℂ), 1 / (ν : ℂ)) := by
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;>
    (simp only [momenta, Int.cast_one, Int.cast_zero]; ring)

/-- T-duality of the sectors: radius `ν` with `(n, m)` and radius `1/ν` with `(m, n)` carry the
same antichiral label and opposite chiral labels.
Catalogue: rt-con-compactified-free-boson-cft. -/
theorem momenta_inv_swap (ν : ℝ) (n m : ℤ) :
    momenta ν⁻¹ (m, n) = (-(momenta ν (n, m)).1, (momenta ν (n, m)).2) := by
  refine Prod.ext ?_ ?_ <;>
    (simp only [momenta, Complex.ofReal_inv, div_eq_mul_inv, inv_inv]; ring)

/-- `b_0 ⊗ 1` acts on the sector `(n, m)` by `-2i(nν - m/ν)`.
Catalogue: rt-con-compactified-free-boson-cft. -/
theorem phiModes_zero_fst (F : FockFamily V) (Fbar : FockFamily Vbar) (ν : ℝ) (hν : 0 < ν)
    (nm : ℤ × ℤ) (v : V (momenta ν nm).1) (w : Vbar (momenta ν nm).2) :
    (phiModes F Fbar ν hν 0).1
        (DirectSum.of (fun nm => V (momenta ν nm).1 ⊗[ℂ] Vbar (momenta ν nm).2) nm (v ⊗ₜ w)) =
      DirectSum.of (fun nm => V (momenta ν nm).1 ⊗[ℂ] Vbar (momenta ν nm).2) nm
        (((-2 * I * (momenta ν nm).1) • v) ⊗ₜ w) := by
  show DFinsupp.mapRange (fun nm (x : V (momenta ν nm).1 ⊗[ℂ] Vbar (momenta ν nm).2) =>
      LinearMap.rTensor (Vbar (momenta ν nm).2) ((F.fock (momenta ν nm).1).mode 0 1) x)
      (fun _ => map_zero _) (DFinsupp.single nm (v ⊗ₜ w) :
        Π₀ nm, V (momenta ν nm).1 ⊗[ℂ] Vbar (momenta ν nm).2) = DFinsupp.single nm _
  rw [DFinsupp.mapRange_single]
  simp only [LinearMap.rTensor_tmul, MultiBoson.FockModule.mode_zero, FockFamily.charge_fock,
    LinearMap.smul_apply, Module.End.one_apply]

/-- `-(b_0 ⊗ 1)`, the chiral zero mode of `φ̂`, acts on the sector `(n, m)` by `2i(nν - m/ν)`.
Catalogue: rt-con-compactified-free-boson-cft. -/
theorem phiHatModes_zero_fst (F : FockFamily V) (Fbar : FockFamily Vbar) (ν : ℝ) (hν : 0 < ν)
    (nm : ℤ × ℤ) (v : V (momenta ν nm).1) (w : Vbar (momenta ν nm).2) :
    (phiHatModes F Fbar ν hν 0).1
        (DirectSum.of (fun nm => V (momenta ν nm).1 ⊗[ℂ] Vbar (momenta ν nm).2) nm (v ⊗ₜ w)) =
      DirectSum.of (fun nm => V (momenta ν nm).1 ⊗[ℂ] Vbar (momenta ν nm).2) nm
        (((2 * I * (momenta ν nm).1) • v) ⊗ₜ w) := by
  rw [phiHatModes, LinearMap.neg_apply, phiModes_zero_fst, ← map_neg, ← TensorProduct.neg_tmul,
    ← neg_smul, show -(-2 * I * (momenta ν nm).1) = 2 * I * (momenta ν nm).1 by ring]

private theorem expVO_congr (F : FockFamily V) {μ μ' l l' : ℂ} (h : μ = μ') (h' : l = l') :
    MultiBoson.ExpVertexOperator MultiBoson.κ₂ (F.fock 0) (F.fock μ) l =
      MultiBoson.ExpVertexOperator MultiBoson.κ₂ (F.fock 0) (F.fock μ') l' := by
  subst h h'
  rfl

private theorem coroot_κ₂_one : MultiBoson.coroot MultiBoson.κ₂ (1 : ℂ) = 1 := by
  rw [MultiBoson.coroot, MultiBoson.κ₂_apply]
  norm_num

/-- The electric operator is `V_ν(z) V̄_ν(z̄)`, a pair of rank-one electric screenings
`:e^{iνα̌·φ}:` for `α = 1` (`α̌ = 1`), i.e. of exponent `iν`.
Catalogue: rt-def-electric-magnetic-vertex-operators. -/
theorem electricOperator_eq (F : FockFamily V) (Fbar : FockFamily Vbar) (ν : ℝ) (hν : 0 < ν) :
    ElectricOperator F Fbar ν hν =
      (MultiBoson.ElectricScreening MultiBoson.κ₂ (F.fock 0) (F.fock ν) ν 1 ×
        MultiBoson.ElectricScreening MultiBoson.κ₂ (Fbar.fock 0) (Fbar.fock ν) ν 1) := by
  obtain ⟨h, -⟩ := momenta_electric_magnetic ν
  show (MultiBoson.ExpVertexOperator _ _ _ _ × MultiBoson.ExpVertexOperator _ _ _ _) =
    (MultiBoson.ExpVertexOperator _ _ _ ((I * ν) • MultiBoson.coroot MultiBoson.κ₂ (1 : ℂ)) ×
      MultiBoson.ExpVertexOperator _ _ _ ((I * ν) • MultiBoson.coroot MultiBoson.κ₂ (1 : ℂ)))
  rw [coroot_κ₂_one, smul_eq_mul, mul_one,
    expVO_congr F (congrArg Prod.fst h) (by rw [h]),
    expVO_congr Fbar (congrArg Prod.snd h) (by rw [h])]

/-- The magnetic operator is `V_{-1/ν}(z) V̄_{1/ν}(z̄)`: its chiral half is the rank-one magnetic
screening `:e^{-(i/ν)φ(z)}:` (`α = 1`), its antichiral half the electric one at `1/ν`.
Catalogue: rt-def-electric-magnetic-vertex-operators. -/
theorem magneticOperator_eq (F : FockFamily V) (Fbar : FockFamily Vbar) (ν : ℝ) (hν : 0 < ν) :
    MagneticOperator F Fbar ν hν =
      (MultiBoson.MagneticScreening MultiBoson.κ₂ (F.fock 0) (F.fock (-1 / ν)) ν
          (Complex.ofReal_ne_zero.mpr hν.ne') 1 ×
        MultiBoson.ElectricScreening MultiBoson.κ₂ (Fbar.fock 0) (Fbar.fock (1 / ν)) (1 / ν)
          1) := by
  obtain ⟨-, h⟩ := momenta_electric_magnetic ν
  show (MultiBoson.ExpVertexOperator _ _ _ _ × MultiBoson.ExpVertexOperator _ _ _ _) =
    (MultiBoson.ExpVertexOperator _ _ _ (-(I / ν) • (1 : ℂ)) ×
      MultiBoson.ExpVertexOperator _ _ _ ((I * (1 / ν)) • MultiBoson.coroot MultiBoson.κ₂ (1 : ℂ)))
  rw [coroot_κ₂_one, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    expVO_congr F (μ' := -1 / ν) (l' := -(I / ν)) (by rw [h]) (by rw [h]; dsimp only; ring),
    expVO_congr Fbar (μ' := 1 / ν) (l' := I * (1 / ν)) (by rw [h]) (by rw [h])]

/-- Degenerate case: the vacuum sector `(0, 0)` is a pair of `:e^{0·φ}:`, from `π_0` to itself.
Catalogue: rt-def-electric-magnetic-vertex-operators. -/
theorem sectorVertexOperator_zero (F : FockFamily V) (Fbar : FockFamily Vbar) (ν : ℝ)
    (hν : 0 < ν) : SectorVertexOperator F Fbar ν hν (0, 0) =
      (MultiBoson.ExpVertexOperator MultiBoson.κ₂ (F.fock 0) (F.fock 0) 0 ×
        MultiBoson.ExpVertexOperator MultiBoson.κ₂ (Fbar.fock 0) (Fbar.fock 0) 0) := by
  have h : momenta ν (0, 0) = (0, 0) := by
    simp only [momenta, Int.cast_zero, zero_mul, zero_div, sub_zero, add_zero]
  show (MultiBoson.ExpVertexOperator _ _ _ _ × MultiBoson.ExpVertexOperator _ _ _ _) = _
  rw [expVO_congr F (μ' := 0) (l' := 0) (by rw [h]) (by rw [h]; exact mul_zero I),
    expVO_congr Fbar (μ' := 0) (l' := 0) (by rw [h]) (by rw [h]; exact mul_zero I)]

/-- The chiral half of a vertex operator of the sector `(n, m)` lands in `b_0`-charge
`-2i(nν - m/ν)`, the charge that `[b_0, V(z)] = -2ip V(z)` forces for the exponent `ip`.
Catalogue: rt-def-electric-magnetic-vertex-operators. -/
theorem sectorVertexOperator_charge_fst {F : FockFamily V} {Fbar : FockFamily Vbar} {ν : ℝ}
    {hν : 0 < ν} {n m : ℤ} (E : SectorVertexOperator F Fbar ν hν (n, m)) :
    (F.fock (momenta ν (n, m)).1).charge 1 = -2 * I * ((n : ℂ) * ν - m / ν) := by
  rw [MultiBoson.ExpVertexOperator.charge_target E.1 1, MultiBoson.κ₂_apply]
  simp only [momenta]
  ring

end CompactifiedBoson
