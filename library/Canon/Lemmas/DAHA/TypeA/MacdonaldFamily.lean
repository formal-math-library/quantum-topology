/-
Macdonald polynomials as an orthogonal unitriangular family of symmetric functions.
-/
import Canon.Lemmas.DAHA.TypeA.MacdonaldOrthogonal
import Canon.Lemmas.SymmetricFunction.MonomialSymmetric

/-!
# Macdonald polynomials by orthogonality

Gorsky and Neguț define the Macdonald functions as the family of symmetric functions that is
orthogonal for the scalar product with `⟨p_α, p_β⟩ = δ_(α,β) z_α ∏ (1 - q^(α_i)) / (1 - t^(α_i))`
and unitriangular in the monomial functions.  For algebraically independent parameters there is one
such family, and in `N` variables its members are the Macdonald polynomials.

## Main definitions

* `DAHA.TypeA.IsMacdonaldFamily q t P`: the definition of Gorsky and Neguț.

## Main results

* `DAHA.TypeA.existsUnique_isMacdonaldFamily`: there is exactly one such family.
* `DAHA.TypeA.isMacdonaldPolynomial_iff_gorskyNegut`: in finitely many variables its members are
  the Macdonald polynomials.
-/

noncomputable section

open MvPolynomial SymmetricFunction SkeinStructure.Macdonald
open Homfly.TorusKnot (powerSumVariables)
open SkeinStructure.Deformation (laurentOfPolynomial projection)

namespace DAHA.TypeA

variable {K : Type*} [Field K]

/-- The symmetric functions `P_μ`, written as polynomials in the power sums, are the Macdonald
functions: they are orthogonal to each other, and in any number of variables `P_μ` is the monomial
function `m_μ` plus one combination of monomial functions strictly below it in the dominance
order. -/
structure IsMacdonaldFamily (q t : K) (P : YoungDiagram → MvPolynomial ℕ K) : Prop where
  /-- Different members are orthogonal. -/
  orthogonal : ∀ μ ν, μ ≠ ν → pairing q t (P μ) (P ν) = 0
  /-- The members are unitriangular in the monomial functions. -/
  triangular : ∀ μ, ∃ d : YoungDiagram →₀ K, (∀ ν ∈ d.support, DominanceLE ν μ ∧ ν ≠ μ) ∧
    ∀ N, powerSumVariables K N (P μ) =
      monomialSymmetric K N μ + d.sum fun ν c => c • monomialSymmetric K N ν

/-- An exponent that occurs in a polynomial is one of its exponents. -/
theorem exists_of_coeff_laurentOfPolynomial_ne_zero {n : ℕ} {p : MvPolynomial (Fin (n + 1)) K}
    {b : Exponent n} (h : (laurentOfPolynomial (K := K) n p).coeff b ≠ 0) :
    ∃ β : Fin (n + 1) →₀ ℕ, (fun j => (β j : ℤ)) = b ∧ coeff β p ≠ 0 := by
  rw [p.as_sum, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨β, hβ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [laurentOfPolynomial_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
  exact ⟨β, by_contra fun h' => hne (if_neg h'), mem_support_iff.1 hβ⟩

/-- The power sums in finitely many variables as Laurent polynomials. -/
theorem laurentOfPolynomial_powerSumVariables (n : ℕ) (F : MvPolynomial ℕ K) :
    laurentOfPolynomial n (powerSumVariables K (n + 1) F) = powerVariables K n F := by
  refine AlgHom.congr_fun (φ₁ := (laurentOfPolynomial n).comp (powerSumVariables K (n + 1)))
    (algHom_ext fun m => ?_) F
  simp [powerSumVariables, powerVariables, laurentOfPolynomial]

/-- The rows of a diagram in any order are dominated by every larger diagram. -/
theorem isDominated_of_dominanceLE {n : ℕ} {b : Exponent n} {κ μ : YoungDiagram}
    {τ : Equiv.Perm (Fin (n + 1))} (h : ∀ j, b j = κ.rowLen (τ j)) (hκ : κ.colLen 0 ≤ n + 1)
    (hμ : μ.colLen 0 ≤ n + 1) (hd : DominanceLE κ μ) : IsDominated b μ := by
  refine ⟨fun s => ?_, ?_⟩
  · have hinj : Function.Injective fun j => (τ j : ℕ) := Fin.val_injective.comp τ.injective
    have hle := (sum_le_sum_range (f := κ.rowLen) κ.antitone_rowLen
      (s.image fun j => (τ j : ℕ))).trans (hd.2 _)
    rw [Finset.card_image_of_injective _ hinj, Finset.sum_image hinj.injOn] at hle
    simp only [h, partialSum]
    exact_mod_cast hle
  · have hsum : ∑ j, (κ.rowLen (τ j) : ℤ) = ∑ j ∈ Finset.range (n + 1), (κ.rowLen j : ℤ) :=
      (Equiv.sum_comp τ fun j : Fin (n + 1) => (κ.rowLen j : ℤ)).trans
        (Fin.sum_univ_eq_sum_range (fun j => (κ.rowLen j : ℤ)) (n + 1))
    have hc : κ.card = μ.card := hd.1
    rw [YoungDiagram.card_eq_sum hκ, YoungDiagram.card_eq_sum hμ] at hc
    simp only [h, partialSum]
    rw [hsum]
    exact_mod_cast hc

/-- A diagram whose rows are dominated as an exponent is dominated. -/
theorem dominanceLE_of_isDominated {n : ℕ} {κ μ : YoungDiagram} (hκ : κ.colLen 0 ≤ n + 1)
    (hμ : μ.colLen 0 ≤ n + 1) (h : IsDominated (partitionExponent n κ) μ) : DominanceLE κ μ := by
  have hcard : κ.card = μ.card := by
    have hs := h.2
    simp only [partialSum, partitionExponent] at hs
    rw [Fin.sum_univ_eq_sum_range (fun j => (κ.rowLen j : ℤ)) (n + 1)] at hs
    rw [YoungDiagram.card_eq_sum hκ, YoungDiagram.card_eq_sum hμ]
    exact_mod_cast hs
  refine ⟨hcard, fun k => ?_⟩
  rcases le_total k (n + 1) with hk | hk
  · have hs := h.1 (firstPlaces n k)
    have hc : (firstPlaces n k).card = k := by
      simpa using sum_firstPlaces (n := n) (fun _ => (1 : ℕ)) hk
    simp only [hc, partialSum, partitionExponent] at hs
    rw [sum_firstPlaces (n := n) (fun i => (κ.rowLen i : ℤ)) hk] at hs
    exact_mod_cast hs
  · rw [← YoungDiagram.card_eq_sum (hκ.trans hk), ← YoungDiagram.card_eq_sum (hμ.trans hk), hcard]

/-- A symmetric function that is monic and triangular in any number of variables is the monomial
function plus a combination of lower ones. -/
theorem exists_monomialSymmetric_expansion {F : MvPolynomial ℕ K} {μ : YoungDiagram}
    (h : ∀ n, μ.colLen 0 ≤ n + 1 →
      (powerVariables K n F).coeff (partitionExponent n μ) = 1 ∧
        ∀ b, (powerVariables K n F).coeff b ≠ 0 → IsDominated b μ) :
    ∃ d : YoungDiagram →₀ K, (∀ ν ∈ d.support, DominanceLE ν μ ∧ ν ≠ μ) ∧
      ∀ N, powerSumVariables K N F =
        monomialSymmetric K N μ + d.sum fun ν c => c • monomialSymmetric K N ν := by
  classical
  have hfin : {ν | DominanceLE ν μ ∧ ν ≠ μ}.Finite := by
    have : Finite {ν : YoungDiagram | ν.card = μ.card} := YoungDiagram.finite_card_eq μ.card
    exact (Set.toFinite {ν : YoungDiagram | ν.card = μ.card}).subset fun ν hν => hν.1.1
  have hcoeff : ∀ n κ, (powerVariables K n F).coeff (partitionExponent n κ) =
      coeff (firstRows (n + 1) κ) (powerSumVariables K (n + 1) F) := fun n κ => by
    rw [← laurentOfPolynomial_powerSumVariables, ← coeff_laurentOfPolynomial]
    rfl
  let d : YoungDiagram →₀ K := Finsupp.onFinset hfin.toFinset
    (fun ν => if DominanceLE ν μ ∧ ν ≠ μ then
      (powerVariables K μ.card F).coeff (partitionExponent μ.card ν) else 0)
    fun ν hν => hfin.mem_toFinset.2 (by_contra fun h' => hν (if_neg h'))
  refine ⟨d, fun ν hν => hfin.mem_toFinset.1 (Finsupp.support_onFinset_subset hν), fun N => ?_⟩
  ext β
  obtain ⟨κ, τ, hκ, hτ⟩ := exists_rowLen_perm β
  have hN := (le_max_left N (μ.card + 1)).trans (Nat.le_succ _)
  have hM := (le_max_right N (μ.card + 1)).trans (Nat.le_succ _)
  have hμM := (colLen_le_card μ).trans ((Nat.le_succ _).trans hM)
  rw [coeff_monomialSymmetric_add hκ hτ, coeff_powerSumVariables_of_perm F hτ,
    ← coeff_powerSumVariables_of_le hN F hκ, ← hcoeff]
  by_cases hd : DominanceLE κ μ
  · have hκc : κ.colLen 0 ≤ μ.card + 1 :=
      (colLen_le_card κ).trans (hd.1.le.trans (Nat.le_succ _))
    rw [hcoeff, coeff_powerSumVariables_of_le hM F hκc, ← hcoeff]
    by_cases hκμ : κ = μ
    · rw [if_pos hκμ, hκμ, (h _ ((colLen_le_card μ).trans (Nat.le_succ _))).1]
      simp [d]
    · simp [d, hd, hκμ]
  · rw [if_neg fun e : κ = μ => hd (by rw [e]; exact ⟨rfl, fun _ => le_rfl⟩),
      show d κ = 0 by simp [d, hd], add_zero]
    by_contra hne
    exact hd (dominanceLE_of_isDominated (hκ.trans hN) hμM ((h _ hμM).2 _ hne))

variable {q t : K} {P : YoungDiagram → MvPolynomial ℕ K}

/-- The leading coefficient and the exponents of a member in finitely many variables. -/
theorem IsMacdonaldFamily.coeff_powerVariables (hP : IsMacdonaldFamily q t P) {n : ℕ}
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n + 1) :
    (powerVariables K n (P μ)).coeff (partitionExponent n μ) = 1 ∧
      ∀ b, (powerVariables K n (P μ)).coeff b ≠ 0 → IsDominated b μ := by
  classical
  obtain ⟨d, hd, h⟩ := hP.triangular μ
  rw [← laurentOfPolynomial_powerSumVariables]
  constructor
  · rw [show partitionExponent n μ = fun j => ((firstRows (n + 1) μ j : ℕ) : ℤ) from rfl,
      coeff_laurentOfPolynomial, h,
      coeff_monomialSymmetric_add (τ := 1) hμ fun j => rfl, if_pos rfl,
      Finsupp.notMem_support_iff.1 fun h' => (hd μ h').2 rfl, add_zero]
  · intro b hb
    obtain ⟨β, rfl, hβ⟩ := exists_of_coeff_laurentOfPolynomial_ne_zero hb
    obtain ⟨κ, τ, hκ, hτ⟩ := exists_rowLen_perm β
    rw [h, coeff_monomialSymmetric_add hκ hτ] at hβ
    refine isDominated_of_dominanceLE (fun j => by rw [hτ j]) hκ hμ ?_
    by_cases hκμ : κ = μ
    · rw [hκμ]
      exact ⟨rfl, fun k => le_rfl⟩
    · rw [if_neg hκμ, zero_add] at hβ
      exact (hd κ (Finsupp.mem_support_iff.2 hβ)).1

variable [CharZero K]

/-- A symmetric function in finitely many variables. -/
theorem projection_powerSumCoords_symm (n : ℕ) (F : MvPolynomial ℕ K) :
    projection K n ((powerSumCoords K).symm F) = powerVariables K n F := by
  rw [← powerVariables_powerSumCoords, AlgEquiv.apply_symm_apply]

/-- The members are the Macdonald functions. -/
theorem IsMacdonaldFamily.isMacdonaldFunction (hP : IsMacdonaldFamily q t P)
    (h : AlgebraicIndependent ℚ ![q, t]) (μ : YoungDiagram) :
    IsMacdonaldFunction q t μ ((powerSumCoords K).symm (P μ)) := by
  have hU : IsUnitriangular fun μ => (powerSumCoords K).symm (P μ) := fun μ => by
    have h := fun n (hn : μ.colLen 0 ≤ n + 1) => hP.coeff_powerVariables hn
    simp only [← projection_powerSumCoords_symm] at h
    have hμ := (colLen_le_card μ).trans μ.card.le_succ
    refine ⟨(repr_eq_coeff (h _ hμ).2 hμ).trans (h _ hμ).1, fun a ha => ?_⟩
    have hm := (colLen_le_card μ).trans ((le_max_left μ.card a.card).trans (Nat.le_succ _))
    exact dominanceLE_of_repr_ne_zero (h _ hm).2 hm
      ((colLen_le_card a).trans ((le_max_right μ.card a.card).trans (Nat.le_succ _))) ha
  obtain ⟨-, -, hne⟩ := FurtherTheory.pow_ne_one_of_algebraicIndependent h
  exact isMacdonaldFunction_of_orthogonal hU (fun μ ν h => by
    simpa only [AlgEquiv.apply_symm_apply] using hP.orthogonal μ ν h) (fun k hk => (hne k hk).1)
    (fun k hk => (hne k hk).2) μ

/-- **There is exactly one family of Macdonald functions** for algebraically independent
parameters. -/
theorem existsUnique_isMacdonaldFamily (h : AlgebraicIndependent ℚ ![q, t]) :
    ∃! P : YoungDiagram → MvPolynomial ℕ K, IsMacdonaldFamily q t P := by
  choose F hF huniq using existsUnique_isMacdonaldFunction h
  refine ⟨fun μ => powerSumCoords K (F μ), ⟨fun μ ν hne =>
    pairing_eq_zero_of_isMacdonaldFunction h hne (hF μ) (hF ν), fun μ =>
    exists_monomialSymmetric_expansion fun n hn => ?_⟩, fun P hP => funext fun μ => ?_⟩
  · rw [powerVariables_powerSumCoords]
    exact coeff_projection_of_isMacdonaldFunction h (hF μ) hn
  · rw [← huniq μ _ (hP.isMacdonaldFunction h μ), AlgEquiv.apply_symm_apply]

/-- **In finitely many variables the Macdonald functions of Gorsky and Neguț are the Macdonald
polynomials**, for algebraically independent `q` and `v` with `t = v²`. -/
theorem IsMacdonaldFamily.isMacdonaldPolynomial_iff {q v : Kˣ}
    (hP : IsMacdonaldFamily (q : K) ((v : K) ^ 2) P) (h : AlgebraicIndependent ℚ ![(q : K), v])
    {μ : YoungDiagram} {n : ℕ} (hn : μ.colLen 0 ≤ n + 1) {f : Laurent K n} :
    IsMacdonaldPolynomial q v μ f ↔
      f = laurentOfPolynomial n (powerSumVariables K (n + 1) (P μ)) := by
  have hM := isMacdonaldPolynomial_projection h (hP.isMacdonaldFunction (by
    simpa using FurtherTheory.algebraicIndependent_zpow h one_ne_zero two_ne_zero) μ) hn
  rw [projection_powerSumCoords_symm, ← laurentOfPolynomial_powerSumVariables] at hM
  exact ⟨fun hf => hf.unique (independentParameters_of_algebraicIndependent h) hM,
    fun e => e ▸ hM⟩

/-- **The polynomials of Gorsky and Neguț.**  Let `P_μ` be polynomials in the power sums, the
variable of index `m` being `p_(m+1)`, that are orthogonal to each other for the scalar product with
`⟨p_α, p_β⟩ = δ_(α,β) z_α ∏ (1 - q^(α_i)) / (1 - t^(α_i))`, and let `P_μ` be the monomial function
`m_μ` plus a combination of `m_ν` with `ν < μ` in the dominance order, in any number of variables.
For independent parameters, `t = v²`, the values of the `P_μ` in `N = n + 1` variables are the
Macdonald polynomials. -/
theorem isMacdonaldPolynomial_iff_gorskyNegut {q v : Kˣ} (h : AlgebraicIndependent ℚ ![(q : K), v])
    {B : LinearMap.BilinForm K (MvPolynomial ℕ K)}
    (hB : ∀ α β, B (monomial α 1) (monomial β 1) = if α = β then α.prod fun m e =>
      ((m + 1) ^ e * e.factorial : K) *
        ((1 - (q : K) ^ (m + 1)) / (1 - (v : K) ^ (2 * (m + 1)))) ^ e else 0)
    {P : YoungDiagram → MvPolynomial ℕ K} (horth : ∀ μ ν, μ ≠ ν → B (P μ) (P ν) = 0)
    (hmon : ∀ μ, ∃ d : YoungDiagram →₀ K, (∀ ν ∈ d.support, ν ≠ μ ∧ ν.card = μ.card ∧
        ∀ k, ∑ i ∈ Finset.range k, ν.rowLen i ≤ ∑ i ∈ Finset.range k, μ.rowLen i) ∧
      ∀ N, aeval (fun m => psum (Fin N) K (m + 1)) (P μ) =
        msymm _ K (YoungDiagram.toPartition ⟨μ, rfl⟩) +
          d.sum fun ν c => c • msymm _ K (YoungDiagram.toPartition ⟨ν, rfl⟩))
    {n : ℕ} {μ : YoungDiagram} (hn : μ.colLen 0 ≤ n + 1) {f : Laurent K n} :
    IsMacdonaldPolynomial q v μ f ↔
      f = aeval (fun m => ∑ j : Fin (n + 1), mon (eps j) ^ (m + 1)) (P μ) := by
  have hBp : B = pairing (q : K) ((v : K) ^ 2) := by
    refine (basisMonomials ℕ K).ext fun α => (basisMonomials ℕ K).ext fun β => ?_
    rw [coe_basisMonomials, hB, pairing_monomial, coeff_monomial, one_mul]
    by_cases hαβ : α = β
    · rw [if_pos hαβ, if_pos hαβ.symm, mul_one, pairingWeight, cycleTypeCentralizer, Finsupp.prod,
        Finsupp.prod, Nat.cast_prod, Finsupp.prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun m _ => by simp [partRatio, pow_mul]
    · rw [if_neg hαβ, if_neg (Ne.symm hαβ), mul_zero]
  have hP : IsMacdonaldFamily (q : K) ((v : K) ^ 2) P := by
    refine ⟨fun μ ν hne => hBp ▸ horth μ ν hne, fun μ => ?_⟩
    obtain ⟨d, hd, h'⟩ := hmon μ
    exact ⟨d, fun ν hν => ⟨(hd ν hν).2, (hd ν hν).1⟩, h'⟩
  rw [hP.isMacdonaldPolynomial_iff h hn, laurentOfPolynomial_powerSumVariables]
  rfl

end DAHA.TypeA

end
