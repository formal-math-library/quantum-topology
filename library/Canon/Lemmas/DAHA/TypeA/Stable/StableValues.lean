/-
The values and the coefficients of stable families.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Perm.Sign

/-!
# Values and coefficients of stable families

At the points `X_(j+1) = q^(-μ_j) t^j` the coefficients `h_l` of `∏ (1 - t X_j z) / (1 - X_j z)`
telescope to polynomials of degree one in `a = t^N`, so the value of a stable family is a
polynomial in `a`.  The coefficients of a stable family do not change when variables are added.

## Main definitions

* `DAHA.TypeA.padExponent`: an exponent padded by zeros.

## Main results

* `DAHA.TypeA.IsRankPolynomial.add`, `DAHA.TypeA.IsRankPolynomial.mul`: the ring operations.
* `DAHA.TypeA.rankPolynomial_ext`: the polynomial in `a` is unique.
* `DAHA.TypeA.isRankPolynomial_rowEval`: the values of stable families.
* `DAHA.TypeA.nonneg_and_coeff_mem_of_mem_stableFamilies`,
  `DAHA.TypeA.coeff_padExponent_of_mem_stableFamilies`: their coefficients.
* `DAHA.TypeA.spectralEval_eq_mul_rowEval`: the two evaluations on a degree part.
* `DAHA.TypeA.algHom_apply_eq_of_symmetric`: symmetric elements do not see permutations.
-/

noncomputable section

open PowerSeries

namespace DAHA.TypeA

variable {K : Type*} [Field K] {A B : Subring K} {q v : Kˣ} {ℓ ℓ' m : ℕ}

/-! ### Functions of the rank that are polynomials -/

section RankPolynomial

variable {f g : ℕ → K}

/-- Only the values from `ℓ` on matter. -/
theorem IsRankPolynomial.congr (hf : IsRankPolynomial A v ℓ f)
    (h : ∀ n, ℓ ≤ n + 1 → g n = f n) : IsRankPolynomial A v ℓ g := by
  obtain ⟨Q, hQ, hf⟩ := hf
  exact ⟨Q, hQ, fun n hn => (h n hn).trans (hf n hn)⟩

/-- More coefficients and a larger bound keep the property. -/
theorem IsRankPolynomial.mono (hf : IsRankPolynomial A v ℓ f) (hAB : A ≤ B) (hℓ : ℓ ≤ ℓ') :
    IsRankPolynomial B v ℓ' f := by
  obtain ⟨Q, hQ, hf⟩ := hf
  exact ⟨Q, fun i => hAB (hQ i), fun n hn => hf n (hℓ.trans hn)⟩

/-- A constant of `A`. -/
theorem isRankPolynomial_const (v : Kˣ) (ℓ : ℕ) {c : K} (hc : c ∈ A) :
    IsRankPolynomial A v ℓ fun _ => c := by
  refine ⟨Polynomial.C c, fun i => ?_, fun n _ => (Polynomial.eval_C).symm⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [hc, zero_mem A]

/-- The function `a = t^N`. -/
theorem isRankPolynomial_rank (A : Subring K) (v : Kˣ) (ℓ : ℕ) :
    IsRankPolynomial A v ℓ fun n => ((v : K) ^ 2) ^ (n + 1) := by
  refine ⟨Polynomial.X, fun i => ?_, fun n _ => (Polynomial.eval_X).symm⟩
  rw [Polynomial.coeff_X]
  split_ifs
  exacts [one_mem A, zero_mem A]

/-- A sum. -/
theorem IsRankPolynomial.add (hf : IsRankPolynomial A v ℓ f) (hg : IsRankPolynomial A v ℓ g) :
    IsRankPolynomial A v ℓ fun n => f n + g n := by
  obtain ⟨P, hP, hf⟩ := hf
  obtain ⟨Q, hQ, hg⟩ := hg
  exact ⟨P + Q, fun i => by rw [Polynomial.coeff_add]; exact add_mem (hP i) (hQ i),
    fun n hn => by rw [Polynomial.eval_add, ← hf n hn, ← hg n hn]⟩

/-- A negative. -/
theorem IsRankPolynomial.neg (hf : IsRankPolynomial A v ℓ f) :
    IsRankPolynomial A v ℓ fun n => -f n := by
  obtain ⟨P, hP, hf⟩ := hf
  exact ⟨-P, fun i => by rw [Polynomial.coeff_neg]; exact neg_mem (hP i),
    fun n hn => by rw [Polynomial.eval_neg, ← hf n hn]⟩

/-- A difference. -/
theorem IsRankPolynomial.sub (hf : IsRankPolynomial A v ℓ f) (hg : IsRankPolynomial A v ℓ g) :
    IsRankPolynomial A v ℓ fun n => f n - g n :=
  (hf.add hg.neg).congr fun _ _ => sub_eq_add_neg _ _

/-- A product. -/
theorem IsRankPolynomial.mul (hf : IsRankPolynomial A v ℓ f) (hg : IsRankPolynomial A v ℓ g) :
    IsRankPolynomial A v ℓ fun n => f n * g n := by
  obtain ⟨P, hP, hf⟩ := hf
  obtain ⟨Q, hQ, hg⟩ := hg
  refine ⟨P * Q, fun i => ?_, fun n hn => by rw [Polynomial.eval_mul, ← hf n hn, ← hg n hn]⟩
  rw [Polynomial.coeff_mul]
  exact sum_mem fun x _ => mul_mem (hP _) (hQ _)

/-- A finite sum. -/
theorem IsRankPolynomial.sum {ι : Type*} {s : Finset ι} {F : ι → ℕ → K}
    (hF : ∀ i ∈ s, IsRankPolynomial A v ℓ (F i)) :
    IsRankPolynomial A v ℓ fun n => ∑ i ∈ s, F i n := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact (isRankPolynomial_const v ℓ (zero_mem A)).congr fun n _ => Finset.sum_empty
  | insert i s hi ih =>
    refine ((hF i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))).congr fun n _ => ?_
    exact Finset.sum_insert hi

/-- A finite product. -/
theorem IsRankPolynomial.prod {ι : Type*} {s : Finset ι} {F : ι → ℕ → K}
    (hF : ∀ i ∈ s, IsRankPolynomial A v ℓ (F i)) :
    IsRankPolynomial A v ℓ fun n => ∏ i ∈ s, F i n := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact (isRankPolynomial_const v ℓ (one_mem A)).congr fun n _ => Finset.prod_empty
  | insert i s hi ih =>
    refine ((hF i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))).congr fun n _ => ?_
    exact Finset.prod_insert hi

/-- A power. -/
theorem IsRankPolynomial.pow (hf : IsRankPolynomial A v ℓ f) (k : ℕ) :
    IsRankPolynomial A v ℓ fun n => f n ^ k :=
  (IsRankPolynomial.prod (s := Finset.range k) fun _ _ => hf).congr fun n _ => by simp

/-- The square of `v` is not `1`. -/
theorem IndependentParameters.sq_ne_one {q v : Kˣ} (hgen : IndependentParameters q v) :
    (v : K) ^ 2 ≠ 1 := fun h => by
  have := (hgen.eq_zero (a := 0) (b := 2) (by ext; push_cast; simpa using h)).2
  omega

/-- Different ranks give different values of `a`. -/
theorem rankValue_injective (h : IndependentParameters q v) :
    Function.Injective fun n : ℕ => ((v : K) ^ 2) ^ (n + 1) := by
  intro a b hab
  simp only [← pow_mul, ← Units.val_pow_eq_pow_val] at hab
  have he : v ^ ((2 * (a + 1) : ℕ) : ℤ) = v ^ ((2 * (b + 1) : ℕ) : ℤ) := by
    simpa only [zpow_natCast] using Units.ext hab
  have := (h.eq_zero (a := 0) (b := ((2 * (a + 1) : ℕ) : ℤ) - ((2 * (b + 1) : ℕ) : ℤ))
    (by rw [zpow_zero, one_mul, zpow_sub, he, mul_inv_cancel])).2
  omega

/-- Two polynomials that agree at `a = t^N` for all large `N` are equal. -/
theorem rankPolynomial_ext (h : IndependentParameters q v) {P Q : Polynomial K}
    (hPQ : ∀ n, ℓ ≤ n + 1 →
      P.eval (((v : K) ^ 2) ^ (n + 1)) = Q.eval (((v : K) ^ 2) ^ (n + 1))) :
    P = Q :=
  Polynomial.eq_of_infinite_eval_eq P Q (Set.infinite_of_injective_forall_mem
    ((rankValue_injective h).comp (add_left_injective ℓ))
    fun k => hPQ (k + ℓ) (by omega))

end RankPolynomial

/-! ### The evaluations -/

variable {n : ℕ} {μ : ℕ → ℕ}

/-- The value at a monomial. -/
theorem rowEval_mon (q v : Kˣ) (μ : ℕ → ℕ) (b : Exponent n) :
    rowEval q v μ (mon b : Laurent K n) = (rowScalar q v μ b : K) := by
  simp [rowEval, mon]

/-- The value at a variable. -/
theorem rowEval_mon_eps (q v : Kˣ) (μ : ℕ → ℕ) (j : Fin (n + 1)) :
    rowEval q v μ (mon (eps j) : Laurent K n) =
      ((q⁻¹ : Kˣ) : K) ^ μ j * ((v : K) ^ 2) ^ (j : ℕ) := by
  have h : ∀ g : ℕ → ℤ, ∑ i : Fin (n + 1), g i * eps j i = g j := fun g => by
    simp [eps, Pi.single_apply]
  rw [rowEval_mon, rowScalar, h (fun i => (μ i : ℤ)), h (fun i => 2 * (i : ℤ)), Units.val_mul,
    zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, zpow_mul, zpow_natCast,
    Units.val_pow_eq_pow_val]
  simp

/-- The spectral value at a monomial. -/
theorem spectralEval_mon (q v : Kˣ) (μ : ℕ → ℕ) (b : Exponent n) :
    spectralEval q v μ (mon b : Laurent K n) = (spectralScalar q v μ b : K) := by
  simp [spectralEval, mon]

/-- The spectral value at a variable. -/
theorem spectralEval_mon_eps (q v : Kˣ) (μ : ℕ → ℕ) (j : Fin (n + 1)) :
    spectralEval q v μ (mon (eps j) : Laurent K n) =
      ((q ^ (-(μ j : ℤ)) * v ^ (2 * (j : ℤ) - n) : Kˣ) : K) := by
  rw [spectralEval_mon]
  simp [spectralScalar, rhoScalar, eps, Pi.single_apply]

/-- At `μ = 0` the spectral evaluation is `{·}_ev`. -/
theorem spectralEval_zero (q v : Kˣ) :
    (spectralEval q v 0 : Laurent K n →ₐ[K] K) = evalRho v := by
  refine laurent_algHom_ext fun j => ?_
  simp [spectralEval, evalRho, spectralScalar, mon]

/-- On a degree part the spectral evaluation is a multiple of that at `X_(j+1) = q^(-μ_j) t^j`. -/
theorem spectralEval_eq_mul_rowEval (q v : Kˣ) (μ : ℕ → ℕ) {f : Laurent K n} {d : ℤ}
    (hf : f ∈ degreePart K n d) :
    spectralEval q v μ f = ((v ^ (-((n : ℤ) * d)) : Kˣ) : K) * rowEval q v μ f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [Set.mem_ofPred_eq] at ha
    rw [spectralEval_mon, rowEval_mon, ← Units.val_mul]
    congr 1
    rw [spectralScalar, rowScalar, rhoScalar, mul_left_comm (v ^ (-((n : ℤ) * d))), ← zpow_add]
    congr 2
    rw [← ha, Finset.mul_sum, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, mul_add]
  | smul c x _ hx => rw [map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- An algebra map does not see a permutation of the variables on a symmetric element. -/
theorem algHom_apply_eq_of_symmetric {R : Type*} [Ring R] [_root_.Algebra K R]
    {f : Laurent K n} (hf : ∀ i : Fin n, simpleSwap i f = f) (σ : Equiv.Perm (Fin (n + 1)))
    {χ χ' : Laurent K n →ₐ[K] R} (h : ∀ j, χ' (mon (eps j)) = χ (mon (eps (σ j)))) :
    χ' f = χ f := by
  obtain ⟨P, hP, hPf⟩ : ∃ P : Laurent K n →ₐ[K] Laurent K n,
      (∀ j, P (mon (eps j)) = mon (eps (σ j))) ∧ P f = f := by
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top σ
    clear h
    induction hσ using Submonoid.closure_induction with
    | mem τ hτ =>
      obtain ⟨i, rfl⟩ := hτ
      refine ⟨(simpleSwap i).toAlgHom, fun j => ?_, hf i⟩
      show simpleSwap i (mon (eps j)) = _
      rw [simpleSwap_mon, swapExponent_eps]
    | one => exact ⟨AlgHom.id K _, fun j => rfl, rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨P, hP, hPf⟩ := ha
      obtain ⟨Q, hQ, hQf⟩ := hb
      exact ⟨P.comp Q, fun j => (congrArg P (hQ j)).trans (hP (b j)),
        (congrArg P hQf).trans hPf⟩
  have hχ : χ' = χ.comp P := laurent_algHom_ext fun j => (h j).trans (congrArg χ (hP j)).symm
  rw [hχ, AlgHom.comp_apply, hPf]

/-! ### The values of stable families -/

/-- The product of `(1 - t x z) / (1 - x z)` over consecutive powers of `t`. -/
theorem prod_ratioSeries_pow (t : K) (ℓ M : ℕ) :
    ∏ j ∈ Finset.range M, ratioSeries t (t ^ (ℓ + j)) =
      (1 - PowerSeries.C (t ^ (ℓ + M)) * PowerSeries.X) * geomSeries (t ^ ℓ) := by
  induction M with
  | zero => simp only [Finset.range_zero, Finset.prod_empty, add_zero, one_sub_mul_geomSeries]
  | succ M ih =>
    rw [Finset.prod_range_succ, ih, ratioSeries, ← pow_succ']
    linear_combination ((1 - PowerSeries.C (t ^ (ℓ + M + 1)) * PowerSeries.X) *
      geomSeries (t ^ ℓ)) * one_sub_mul_geomSeries (t ^ (ℓ + M))

/-- The series of the `h_l` at the point `q^(-μ_j) t^j`, when `μ_j = 0` from `ℓ` on. -/
theorem map_rowEval_symmetricSeries (hμ : ∀ j, ℓ ≤ j → μ j = 0) (hn : ℓ ≤ n + 1) :
    PowerSeries.map (rowEval (n := n) q v μ).toRingHom (symmetricSeries n v) =
      (1 - PowerSeries.C (((v : K) ^ 2) ^ (n + 1)) * PowerSeries.X) *
        ((∏ j ∈ Finset.range ℓ,
          ratioSeries ((v : K) ^ 2) (((q⁻¹ : Kˣ) : K) ^ μ j * ((v : K) ^ 2) ^ j)) *
            geomSeries (((v : K) ^ 2) ^ ℓ)) := by
  obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_le hn
  rw [symmetricSeries, map_prod,
    Finset.prod_congr rfl fun j _ => map_ratioSeries (rowEval (n := n) q v μ).toRingHom _ _]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, rowEval_mon_eps,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [Fin.prod_univ_eq_prod_range (fun j => ratioSeries ((v : K) ^ 2)
      (((q⁻¹ : Kˣ) : K) ^ μ j * ((v : K) ^ 2) ^ j)), hM, Finset.prod_range_add,
    Finset.prod_congr rfl (s₁ := Finset.range M) fun j _ => by
      rw [hμ (ℓ + j) (Nat.le_add_right _ _), pow_zero, one_mul],
    prod_ratioSeries_pow]
  ring

/-- The value of a stable family at `q^(-μ_j) t^j` is a polynomial in `a = t^N`. -/
theorem isRankPolynomial_rowEval {ψ : Family K} (hψ : ψ ∈ stableFamilies A v m) (hm : m ≤ ℓ)
    (hμ : ∀ j, ℓ ≤ j → μ j = 0) (hq : ((q⁻¹ : Kˣ) : K) ∈ A) (hv : (v : K) ^ 2 ∈ A) :
    IsRankPolynomial A v ℓ fun n => rowEval q v μ (ψ n) := by
  induction hψ using Subring.closure_induction with
  | mem x hx =>
    rcases hx with (⟨c, hc, rfl⟩ | ⟨l, rfl⟩) | ⟨j, hj, rfl⟩
    · exact (isRankPolynomial_const v ℓ hc).congr fun n _ => AlgHom.commutes _ c
    · let t : A := ⟨(v : K) ^ 2, hv⟩
      let b : ℕ → K := fun i => A.subtype (coeff i ((∏ j ∈ Finset.range ℓ,
        ratioSeries t (⟨_, hq⟩ ^ μ j * t ^ j)) * geomSeries (t ^ ℓ)))
      have hb : ∀ i, coeff i ((∏ j ∈ Finset.range ℓ,
          ratioSeries ((v : K) ^ 2) (((q⁻¹ : Kˣ) : K) ^ μ j * ((v : K) ^ 2) ^ j)) *
            geomSeries (((v : K) ^ 2) ^ ℓ)) = b i := fun i => by
        refine Eq.trans ?_ (coeff_map _ _ _)
        simp only [map_mul, map_prod, map_ratioSeries, map_geomSeries, map_pow]
        rfl
      have hmem : ∀ i, b i ∈ A := fun i => SetLike.coe_mem _
      have h : ∀ n, ℓ ≤ n + 1 → rowEval q v μ (familySeries v l n) =
          coeff l ((1 - PowerSeries.C (((v : K) ^ 2) ^ (n + 1)) * PowerSeries.X) *
            ((∏ j ∈ Finset.range ℓ,
              ratioSeries ((v : K) ^ 2) (((q⁻¹ : Kˣ) : K) ^ μ j * ((v : K) ^ 2) ^ j)) *
                geomSeries (((v : K) ^ 2) ^ ℓ))) := fun n hn => by
        rw [← map_rowEval_symmetricSeries hμ hn, coeff_map]
        rfl
      cases l with
      | zero =>
        refine (isRankPolynomial_const v ℓ (hmem 0)).congr fun n hn => ?_
        rw [h n hn, ← hb 0]
        simp [coeff_zero_eq_constantCoeff]
      | succ l =>
        refine ((isRankPolynomial_const v ℓ (hmem (l + 1))).sub
          ((isRankPolynomial_rank A v ℓ).mul (isRankPolynomial_const v ℓ (hmem l)))).congr
            fun n hn => ?_
        rw [h n hn, coeff_succ_one_sub_mul, hb, hb]
    · refine (isRankPolynomial_const v ℓ (mul_mem (pow_mem hq (μ j)) (pow_mem hv j))).congr
        fun n hn => ?_
      have hj' : j < n + 1 := lt_of_lt_of_le hj (hm.trans hn)
      show rowEval q v μ (laurentVar K n ((⟨j, hj'⟩ : Fin (n + 1)) : ℕ)) = _
      rw [laurentVar_val, rowEval_mon_eps]
  | zero => exact (isRankPolynomial_const v ℓ (zero_mem A)).congr fun n _ => map_zero _
  | one => exact (isRankPolynomial_const v ℓ (one_mem A)).congr fun n _ => map_one _
  | add x y _ _ hx hy => exact (hx.add hy).congr fun n _ => map_add _ (x n) (y n)
  | neg x _ hx => exact hx.neg.congr fun n _ => map_neg _ (x n)
  | mul x y _ _ hx hy => exact (hx.mul hy).congr fun n _ => map_mul _ (x n) (y n)

/-- A larger bound keeps a family stable. -/
theorem IsStable.mono {φ : Family K} (hφ : IsStable A v ℓ m φ) (hℓ : ℓ ≤ ℓ') {m' : ℕ}
    (hm : m ≤ m') : IsStable A v ℓ' m' φ := by
  obtain ⟨ψ, hψ, hφ⟩ := hφ
  exact ⟨ψ, stableFamilies_mono le_rfl v hm hψ, fun n hn => hφ n (hℓ.trans hn)⟩

/-- The values of a family that is stable from `ℓ` on. -/
theorem IsStable.isRankPolynomial_rowEval {φ : Family K} (hφ : IsStable A v ℓ m φ) (hm : m ≤ ℓ)
    (hμ : ∀ j, ℓ ≤ j → μ j = 0) (hq : ((q⁻¹ : Kˣ) : K) ∈ A) (hv : (v : K) ^ 2 ∈ A) :
    IsRankPolynomial A v ℓ fun n => rowEval q v μ (φ n) := by
  obtain ⟨ψ, hψ, hφ⟩ := hφ
  exact (DAHA.TypeA.isRankPolynomial_rowEval hψ hm hμ hq hv).congr fun n hn =>
    congrArg _ (hφ n hn)

/-! ### The coefficients of stable families -/

/-- An exponent padded by zeros. -/
def padExponent (n' : ℕ) (b : Exponent n) : Exponent n' :=
  fun j => if h : (j : ℕ) ≤ n then b ⟨j, Nat.lt_succ_of_le h⟩ else 0

/-- A partition with at most `N` parts, padded. -/
theorem padExponent_partitionExponent (n' : ℕ) {ν : YoungDiagram} (hν : ν.colLen 0 ≤ n + 1) :
    padExponent n' (partitionExponent n ν) = partitionExponent n' ν := by
  funext j
  simp only [padExponent, partitionExponent]
  split_ifs with h
  · rfl
  · have hz : ν.rowLen j = 0 := by
      by_contra h0
      have : ((j : ℕ), 0) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h0)
      rw [YoungDiagram.mem_iff_lt_colLen] at this
      omega
    rw [hz, Nat.cast_zero]

/-- A product of powers of monomials. -/
theorem prod_mon_pow {ι : Type*} (s : Finset ι) (a : ι → Exponent n) (k : ι → ℕ) :
    (∏ i ∈ s, (mon (a i) : Laurent K n) ^ k i) = mon (∑ i ∈ s, k i • a i) := by
  simp [mon, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single]

/-- A polynomial as a Laurent polynomial, one monomial at a time. -/
theorem aeval_monomial_eq_single (s : Fin (n + 1) →₀ ℕ) (c : K) :
    MvPolynomial.aeval (fun j => (mon (eps j) : Laurent K n)) (MvPolynomial.monomial s c) =
      AddMonoidAlgebra.single (fun j => (s j : ℤ)) c := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    prod_mon_pow, ← Algebra.smul_def, mon, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  congr 1
  funext j
  simp [eps, Pi.single_apply]

/-- The coefficients of a stable family are in `A`, at exponents without negative entries. -/
theorem nonneg_and_coeff_mem_of_mem_stableFamilies {ψ : Family K}
    (hψ : ψ ∈ stableFamilies A v m) (hv : (v : K) ^ 2 ∈ A) (n : ℕ) (b : Exponent n) :
    (ψ n).coeff b ∈ A ∧ ((ψ n).coeff b ≠ 0 → ∀ j, 0 ≤ b j) := by
  let T : MvPolynomial (Fin (n + 1)) A →+* Laurent K n :=
    (MvPolynomial.aeval fun j => (mon (eps j) : Laurent K n)).toRingHom.comp
      (MvPolynomial.map A.subtype)
  have hle : stableFamilies A v m ≤
      T.range.comap (Pi.evalRingHom (fun k => Laurent K k) n) := by
    refine Subring.closure_le.2 ?_
    rintro _ ((⟨c, hc, rfl⟩ | ⟨l, rfl⟩) | ⟨j, -, rfl⟩)
    · exact ⟨MvPolynomial.C ⟨c, hc⟩, by simp [T, familyConst]⟩
    · refine ⟨coeff l (∏ j, ratioSeries (MvPolynomial.C (⟨_, hv⟩ : A)) (MvPolynomial.X j)), ?_⟩
      rw [← coeff_map, map_prod, Finset.prod_congr rfl fun j _ => map_ratioSeries T _ _]
      simp [T, familySeries, symmetricSeries]
    · exact ⟨MvPolynomial.X (Fin.ofNat (n + 1) j), by simp [T, familyVar, laurentVar]⟩
  obtain ⟨p, hp⟩ := hle hψ
  rw [show ψ n = T p from hp.symm]
  clear hp
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    simp only [T, RingHom.comp_apply, MvPolynomial.map_monomial, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_monomial_eq_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs with h
    · exact ⟨SetLike.coe_mem c, fun _ j => by rw [← h]; positivity⟩
    · exact ⟨zero_mem A, fun h' => absurd rfl h'⟩
  | add x y hx hy =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    refine ⟨add_mem hx.1 hy.1, fun h => ?_⟩
    by_cases hx0 : (T x).coeff b = 0
    · exact hy.2 (by rwa [hx0, zero_add] at h)
    · exact hx.2 hx0

/-- The coefficient of a stable family at a padded exponent does not depend on the rank. -/
theorem coeff_padExponent_of_mem_stableFamilies {ψ : Family K}
    (hψ : ψ ∈ stableFamilies A v m) {n n' : ℕ} (hn : n ≤ n') (hm : m ≤ n + 1)
    (b : Exponent n) : (ψ n').coeff (padExponent n' b) = (ψ n).coeff b := by
  let t : K := (v : K) ^ 2
  let G : Fin (n' + 1) → Laurent K n :=
    fun j => if (j : ℕ) ≤ n then laurentVar K n j else 0
  let Φ : MvPolynomial (Fin (n' + 1)) K →+* Laurent K n' × Laurent K n :=
    RingHom.prod (MvPolynomial.aeval fun j => (mon (eps j) : Laurent K n')).toRingHom
      (MvPolynomial.aeval G).toRingHom
  have hle : stableFamilies A v m ≤ Φ.range.comap
      (RingHom.prod (Pi.evalRingHom (fun k => Laurent K k) n')
        (Pi.evalRingHom (fun k => Laurent K k) n)) := by
    refine Subring.closure_le.2 ?_
    rintro _ ((⟨c, -, rfl⟩ | ⟨l, rfl⟩) | ⟨j, hj, rfl⟩)
    · exact ⟨MvPolynomial.C c, by simp [Φ, familyConst]⟩
    · refine ⟨coeff l (∏ j, ratioSeries (MvPolynomial.C t) (MvPolynomial.X j)),
        Prod.ext ?_ ?_⟩
      · show MvPolynomial.aeval (fun j => (mon (eps j) : Laurent K n')) (coeff l _) = _
        refine (coeff_map (MvPolynomial.aeval fun j =>
          (mon (eps j) : Laurent K n')).toRingHom l _).symm.trans ?_
        rw [map_prod, Finset.prod_congr rfl fun j _ => map_ratioSeries _ _ _]
        simp [t, familySeries, symmetricSeries]
      · show MvPolynomial.aeval G (coeff l _) = _
        refine (coeff_map (MvPolynomial.aeval G).toRingHom l _).symm.trans ?_
        rw [map_prod, Finset.prod_congr rfl fun j _ => map_ratioSeries _ _ _]
        let g : ℕ → (Laurent K n)⟦X⟧ := fun j =>
          ratioSeries (algebraMap K _ t) (if j ≤ n then laurentVar K n j else 0)
        have hg : ∏ j : Fin (n' + 1), g j = symmetricSeries n v := by
          rw [Fin.prod_univ_eq_prod_range g, ← Finset.prod_subset (s₁ := Finset.range (n + 1))
            (Finset.range_mono (by omega)) fun j _ hj => ?_, ← Fin.prod_univ_eq_prod_range g,
            symmetricSeries]
          · refine Finset.prod_congr rfl fun j _ => ?_
            simp only [g, t, if_pos (Nat.le_of_lt_succ j.2), laurentVar_val]
          · rw [Finset.mem_range] at hj
            simp only [g, if_neg (show ¬ j ≤ n by omega), ratioSeries, mul_zero, map_zero,
              zero_mul, sub_zero, one_mul]
            ext i : 1
            cases i <;> simp [coeff_geomSeries]
        show _ = coeff l (symmetricSeries n v)
        rw [← hg]
        simp [g, G]
    · refine ⟨MvPolynomial.X (Fin.ofNat (n' + 1) j), Prod.ext ?_ ?_⟩
      · simp [Φ, familyVar, laurentVar]
      · have hj' : j ≤ n := Nat.le_of_lt_succ (lt_of_lt_of_le hj hm)
        simp [Φ, G, familyVar, Nat.mod_eq_of_lt (show j < n' + 1 by omega), hj']
  obtain ⟨p, hp⟩ := hle hψ
  have h1 : ψ n' = (Φ p).1 := congrArg Prod.fst hp.symm
  have h2 : ψ n = (Φ p).2 := congrArg Prod.snd hp.symm
  rw [h1, h2]
  clear hp h1 h2
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    show (MvPolynomial.aeval (fun j => (mon (eps j) : Laurent K n'))
      (MvPolynomial.monomial s c)).coeff _ =
        (MvPolynomial.aeval G (MvPolynomial.monomial s c)).coeff b
    rw [aeval_monomial_eq_single, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    by_cases hs : ∀ j : Fin (n' + 1), n < (j : ℕ) → s j = 0
    · have hG : ∏ j, G j ^ s j = ∏ j : Fin (n' + 1),
          (mon (eps (Fin.ofNat (n + 1) j)) : Laurent K n) ^ s j := by
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : (j : ℕ) ≤ n
        · simp [G, hj, laurentVar]
        · rw [hs j (by omega), pow_zero, pow_zero]
      rw [hG, prod_mon_pow, ← Algebra.smul_def, mon, AddMonoidAlgebra.smul_single, smul_eq_mul,
        mul_one, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
      have he : ∀ k : Fin (n + 1),
          (∑ j : Fin (n' + 1), s j • eps (Fin.ofNat (n + 1) j)) k =
            (s (Fin.castLE (by omega) k) : ℤ) := fun k => by
        rw [Finset.sum_apply, Finset.sum_eq_single (Fin.castLE (by omega) k) (fun j _ hj => ?_)
          (by simp)]
        · simp [eps]
        · by_cases hjn : (j : ℕ) ≤ n
          · have : Fin.ofNat (n + 1) (j : ℕ) ≠ k := fun e => hj (Fin.ext (by
              have := congrArg Fin.val e
              simpa [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hjn)] using this))
            rw [Pi.smul_apply, eps, Pi.single_eq_of_ne this.symm, smul_zero]
          · simp [hs j (by omega)]
      by_cases hb : ∀ k : Fin (n + 1), (s (Fin.castLE (by omega) k) : ℤ) = b k
      · rw [show (∑ j : Fin (n' + 1), s j • eps (Fin.ofNat (n + 1) j)) = b from
          funext fun k => (he k).trans (hb k),
          show (fun j => (s j : ℤ)) = padExponent n' b from funext fun j => ?_,
          Finsupp.single_eq_same, Finsupp.single_eq_same]
        by_cases hj : (j : ℕ) ≤ n
        · rw [padExponent, dif_pos hj, ← hb]
          rfl
        · rw [padExponent, dif_neg hj, hs j (by omega), Nat.cast_zero]
      · rw [Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne]
        · exact fun e => hb fun k => (he k).symm.trans (congrFun e.symm k)
        · refine fun e => hb fun k => ?_
          have := congrFun e.symm (Fin.castLE (by omega) k)
          simpa [padExponent, Nat.le_of_lt_succ k.2] using this
    · push Not at hs
      obtain ⟨j, hj, hsj⟩ := hs
      rw [Finset.prod_eq_zero (Finset.mem_univ j)
        (by simp [G, if_neg (show ¬ (j : ℕ) ≤ n by omega), hsj]), mul_zero,
        AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne fun e => hsj ?_]
      · rfl
      · have := congrFun e j
        simpa [padExponent, show ¬ (j : ℕ) ≤ n by omega] using this.symm
  | add x y hx hy =>
    simp only [map_add, Prod.fst_add, Prod.snd_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      hx, hy]

/-- The coefficients of a family that is stable from `ℓ` on. -/
theorem IsStable.coeff_padExponent {φ : Family K} (hφ : IsStable A v ℓ m φ) {n n' : ℕ}
    (hℓ : ℓ ≤ n + 1) (hn : n ≤ n') (hm : m ≤ n + 1) (b : Exponent n) :
    (φ n').coeff (padExponent n' b) = (φ n).coeff b := by
  obtain ⟨ψ, hψ, hφ⟩ := hφ
  rw [hφ n' (hℓ.trans (Nat.succ_le_succ hn)), hφ n hℓ]
  exact coeff_padExponent_of_mem_stableFamilies hψ hn hm b

/-- The coefficients of a family that is stable from `ℓ` on are in `A`, at exponents without
negative entries. -/
theorem IsStable.nonneg_and_coeff_mem {φ : Family K} (hφ : IsStable A v ℓ m φ)
    (hv : (v : K) ^ 2 ∈ A) {n : ℕ} (hℓ : ℓ ≤ n + 1) (b : Exponent n) :
    (φ n).coeff b ∈ A ∧ ((φ n).coeff b ≠ 0 → ∀ j, 0 ≤ b j) := by
  obtain ⟨ψ, hψ, hφ⟩ := hφ
  rw [hφ n hℓ]
  exact nonneg_and_coeff_mem_of_mem_stableFamilies hψ hv n b

end DAHA.TypeA
