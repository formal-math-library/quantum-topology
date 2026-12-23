/-
Existence of the expansions along torus words and the integral form of their evaluations.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Divisibility
import Canon.Lemmas.DAHA.TypeA.Stable.MacdonaldExpansion

/-!
# Existence of the expansions

## Main results

* `DAHA.TypeA.mem_degreePart_of_stable`: a homogeneous stable family is homogeneous in every rank.
* `DAHA.TypeA.MacdonaldData.exists_torusExpansion`: all torus columns have expansions.
* `DAHA.TypeA.exists_rankPolynomial_evaluation`: the evaluations at a stable symmetric family
  with coefficients in `A` are polynomials in `a = t^N` with coefficients in `c^σ A`.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K]

/-- A polynomial whose exponents all have total `d` is homogeneous. -/
theorem mem_degreePart_of_coeff {n : ℕ} {f : Laurent K n} {d : ℤ}
    (h : ∀ a, f.coeff a ≠ 0 → ∑ j, a j = d) : f ∈ degreePart K n d := by
  rw [← AddMonoidAlgebra.sum_coeff_single f]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [show (AddMonoidAlgebra.single a (f.coeff a) : Laurent K n) = f.coeff a • mon a by
    simp [mon, AddMonoidAlgebra.smul_single]]
  exact Submodule.smul_mem _ _ (mon_mem_degreePart (h a (Finsupp.mem_support_iff.1 ha)))

/-- A family in the `h_l` alone that is homogeneous from `ℓ` on is so in every rank. -/
theorem mem_degreePart_of_stable {A : Subring K} {v : Kˣ} {ψ : Family K}
    (hψ : ψ ∈ stableFamilies A v 0) {ℓ d : ℕ}
    (h : ∀ n, ℓ ≤ n + 1 → ψ n ∈ degreePart K n d) (n : ℕ) : ψ n ∈ degreePart K n d := by
  refine mem_degreePart_of_coeff fun a ha => ?_
  rw [← coeff_padExponent_of_mem_stableFamilies hψ (Nat.le_add_right n ℓ) (Nat.zero_le _) a] at ha
  have hsum := sum_eq_of_mem_degreePart (h (n + ℓ) (by omega)) ha
  rw [← hsum]
  simp only [padExponent]
  rw [Fin.sum_univ_eq_sum_range (fun j => if h : j ≤ n then a ⟨j, Nat.lt_succ_of_le h⟩ else 0),
    ← Finset.sum_subset (Finset.range_subset_range.2 (by omega : n + 1 ≤ n + ℓ + 1))
      (fun j _ hj => dif_neg (by simpa [Nat.lt_succ_iff] using hj)), ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => by rw [dif_pos (Nat.le_of_lt_succ j.2)]

/-- Evaluations of torus words at a stable symmetric homogeneous family are polynomials in
`a = t^N`. -/
theorem exists_rankPolynomial_evaluation {A : Subring K} {c v : Kˣ}
    (hqA : (((c ^ 2)⁻¹ : Kˣ) : K) ∈ A) (ht : (v : K) ^ 2 ∈ A) {J : Family K} {ℓ d m k : ℕ}
    (hJ : IsStable A v ℓ 0 J) (hd : ∀ n, ℓ ≤ n + 1 → J n ∈ degreePart K n d)
    (hsym : ∀ n, ℓ ≤ n + 1 → ∀ i, simpleSwap i (J n) = J n) (hm : 0 < m) (hcop : m.Coprime k) :
    ∃ (R : Polynomial K) (σ : ℤ), (∀ i, R.coeff i ∈ A) ∧
      ∀ n, ℓ ≤ n + 1 → ∀ g : FreeGroup (Fin 2),
        (modularImage g).1 0 0 = (m : ℤ) → (modularImage g).1 1 0 = (k : ℤ) →
          scaledEvaluation n (c ^ 2) 1 v (tauWord n c v g (scaledOfLaurent (J n))) =
            ((v ^ (-((n : ℤ) * ((m + k) * d))) : Kˣ) : K) * (((c ^ σ : Kˣ) : K) *
              R.eval (((v : K) ^ 2) ^ (n + 1))) := by
  obtain ⟨ψ, hψ, hJψ⟩ := hJ
  have hψd : ∀ n, ψ n ∈ degreePart K n d :=
    mem_degreePart_of_stable hψ fun n hn => hJψ n hn ▸ hd n hn
  obtain ⟨g₀, σ, g0, g1, hop⟩ :=
    exists_stable_torusOperator (c := c) ht hqA hm hcop (sq c).symm
  obtain ⟨G', hG', h⟩ := hop d ψ hψ hψd 1 (one_mem _)
  obtain ⟨R, hR, hval⟩ := (isRankPolynomial_rowEval (q := c ^ 2) (μ := fun _ => 0) hG'
    (Nat.zero_le ℓ) (fun _ _ => rfl) hqA ht)
  refine ⟨R, σ * d, hR, fun n hn g h0 h1 => ?_⟩
  obtain ⟨he, hdeg⟩ := h n
  have hg : tauWord n c v g (scaledOfLaurent (J n)) =
      scalarTauWord n (c ^ 2) 1 v c g₀ (scaledOfLaurent (ψ n)) := by
    rw [← hJψ n hn]
    exact scalarTauWord_ofLaurent_eq (by rw [mul_one, sq]) (hsym n hn) (h0.trans g0.symm)
      (h1.trans g1.symm)
  have hG0 : G' n ∈ degreePart K n ((m * d : ℕ) : ℤ) := by
    have := hdeg 0 (by
      rw [Pi.one_apply, ← mon_zero]
      exact mon_mem_degreePart (by simp))
    rwa [add_zero] at this
  show evalRho v (scaledRep n (c ^ 2) 1 v (tauWord n c v g (scaledOfLaurent (J n))) 1) = _
  have he' : scaledRep n (c ^ 2) 1 v
      (scalarTauWord n (c ^ 2) 1 v c g₀ (scaledOfLaurent (ψ n))) 1 =
      (((v ^ (n * k * d))⁻¹ * c ^ (σ * d) : Kˣ) : K) • G' n := by
    rw [Units.val_mul, mul_smul, ← he, smul_smul, Units.inv_mul, one_smul]
    rfl
  rw [hg, he', map_smul, smul_eq_mul, ← spectralEval_zero (c ^ 2) v,
    spectralEval_eq_mul_rowEval _ _ _ hG0, show (0 : ℕ → ℕ) = fun _ => 0 from rfl,
    show rowEval (c ^ 2) v (fun _ => 0) (G' n) = _ from hval n hn,
    show v ^ (-((n : ℤ) * ((m + k) * d))) =
      (v ^ (n * k * d))⁻¹ * v ^ (-((n : ℤ) * ((m * d : ℕ) : ℤ))) by
      rw [← zpow_natCast v, ← zpow_neg, ← zpow_add]; congr 1; push_cast; ring]
  simp only [Units.val_mul]
  ring

namespace MacdonaldData

variable {c v : Kˣ} (D : MacdonaldData c v)

/-- All torus columns have expansions. -/
theorem exists_torusExpansion (lam : YoungDiagram) {m k : ℕ} (hm : 0 < m) (hcop : m.Coprime k)
    (ν : YoungDiagram) : ∃ θ, D.IsTorusExpansion lam m k ν θ := by
  obtain ⟨ψ, hψ, hlψ⟩ := D.stable lam
  obtain ⟨χ, hχ, hνχ⟩ := D.stable ν
  have hψd : ∀ n, ψ n ∈ degreePart K n lam.card :=
    mem_degreePart_of_stable hψ fun n hn => hlψ n hn ▸ D.degree lam n hn
  have hχd : ∀ n, χ n ∈ degreePart K n ν.card :=
    mem_degreePart_of_stable hχ fun n hn => hνχ n hn ▸ D.degree ν n hn
  obtain ⟨g₀, σ, g0, g1, hop⟩ := exists_stable_torusOperator (A := ⊤) (q := c ^ 2) (v := v)
    (c := c) trivial trivial hm hcop (sq c).symm
  obtain ⟨G', hG', h⟩ := hop lam.card ψ hψ hψd χ hχ
  obtain ⟨θ, hd, n₀, hn₀⟩ := D.expand (familyConst ((c ^ (σ * lam.card) : Kˣ) : K) * G') 0
    (m * lam.card + ν.card) ⟨_, mul_mem (familyConst_mem v 0 trivial) hG', fun _ _ => rfl⟩
    fun n _ => by
      rw [Pi.mul_apply, familyConst_apply, ← Algebra.smul_def]
      push_cast
      exact Submodule.smul_mem _ _ (by simpa using (h n).2 _ (hχd n))
  refine ⟨θ, hd, max n₀ (lam.card + ν.card), fun n hn g h0 h1 => ?_⟩
  have hl : lam.colLen 0 ≤ n + 1 := (colLen_le_card lam).trans (by omega)
  have hν : ν.colLen 0 ≤ n + 1 := (colLen_le_card ν).trans (by omega)
  have hg : tauWord n c v g (scaledOfLaurent (D.poly lam n)) =
      scalarTauWord n (c ^ 2) 1 v c g₀ (scaledOfLaurent (ψ n)) := by
    rw [← hlψ n hl]
    exact scalarTauWord_ofLaurent_eq (by rw [mul_one, sq]) (D.isMacdonald lam n hl).symmetric
      (h0.trans g0.symm) (h1.trans g1.symm)
  rw [hg, hνχ n hν, ← mul_assoc n, (h n).1, ← hn₀ n (le_of_max_le_left hn), Pi.mul_apply,
    familyConst_apply, ← Algebra.smul_def]

end MacdonaldData

end DAHA.TypeA
