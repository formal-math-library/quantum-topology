/-
Orthogonal unitriangular families of symmetric polynomials.
-/
import Canon.Lemmas.DAHA.TypeA.MacdonaldFamily
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Specialisation
import Canon.Lemmas.SkeinStructure.Macdonald.Degrees

/-!
# Unitriangular families of symmetric polynomials

A family of symmetric polynomials is unitriangular if the member of `μ` is the monomial symmetric
polynomial of `μ` plus lower ones.  Symmetric functionals dual to such a family separate the
symmetric polynomials.  So there is at most one unitriangular family that is orthogonal for a given
scalar product, provided no member is isotropic.

## Main definitions

* `DAHA.TypeA.IsUnitriangular μ P`: the polynomial `P` is `m_μ` plus lower terms.

## Main results

* `DAHA.TypeA.eq_zero_of_apply_eq_zero`: dual functionals separate symmetric polynomials.
-/

noncomputable section

open Finset SymmetricFunction SkeinStructure.Macdonald

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n β : ℕ}

/-- The polynomial is symmetric and is the monomial symmetric polynomial of `μ` plus lower ones. -/
structure IsUnitriangular (μ : YoungDiagram) (P : Laurent K n) : Prop where
  /-- It is symmetric. -/
  symmetric : ∀ i : Fin n, simpleSwap i P = P
  /-- It is monic. -/
  monic : P.coeff (partitionExponent n μ) = 1
  /-- It is triangular for the dominance order. -/
  triangular : ∀ a, P.coeff a ≠ 0 → (∀ j, 0 ≤ a j) ∧ IsDominated a μ

/-- The exponents of a unitriangular polynomial are permutations of lower partitions. -/
theorem IsUnitriangular.exists_comp {μ : YoungDiagram} {P : Laurent K n} (hP : IsUnitriangular μ P)
    (hμ : μ.colLen 0 ≤ n + 1) {a : Exponent n} (ha : P.coeff a ≠ 0) :
    ∃ (τ : YoungDiagram) (σ : Equiv.Perm (Fin (n + 1))), τ.colLen 0 ≤ n + 1 ∧
      partitionExponent n τ = a ∘ σ ∧ DominanceLE τ μ := by
  obtain ⟨τ, σ, hl, hτ, -⟩ := exists_partitionExponent_eq_comp (hP.triangular a ha).1
  exact ⟨τ, σ, hl, hτ, dominanceLE_of_isDominated hl hμ
    (hP.triangular _ (by rwa [hτ, coeff_comp_perm hP.symmetric])).2⟩

/-- A symmetric functional on a symmetric polynomial of which only one orbit contributes. -/
theorem exists_apply_eq {φ : Laurent K n →ₗ[K] K}
    (hφ : ∀ (a : Exponent n) (σ : Equiv.Perm (Fin (n + 1))), φ (mon (a ∘ σ)) = φ (mon a))
    {F : Laurent K n} (hF : ∀ i, simpleSwap i F = F) (b : Exponent n)
    (h : ∀ a, F.coeff a ≠ 0 → (∀ σ : Equiv.Perm (Fin (n + 1)), a ∘ σ ≠ b) → φ (mon a) = 0) :
    ∃ m : ℕ, (F.coeff b ≠ 0 → m ≠ 0) ∧ φ F = m * (F.coeff b * φ (mon b)) := by
  classical
  refine ⟨#{a ∈ F.coeff.support | ∃ σ : Equiv.Perm (Fin (n + 1)), a ∘ σ = b}, fun hb =>
    card_ne_zero_of_mem (mem_filter.2 ⟨Finsupp.mem_support_iff.2 hb, 1, rfl⟩), ?_⟩
  have hF' : F = ∑ a ∈ F.coeff.support, F.coeff a • (mon a : Laurent K n) := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single F, Finsupp.sum]
    exact sum_congr rfl fun a _ => by simp [mon]
  conv_lhs => rw [hF']
  rw [map_sum, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun a ha => ?_
  rw [map_smul, smul_eq_mul]
  split_ifs with hσ
  · obtain ⟨σ, rfl⟩ := hσ
    rw [coeff_comp_perm hF, hφ]
  · rw [h a (Finsupp.mem_support_iff.1 ha) fun σ hσ' => hσ ⟨σ, hσ'⟩, mul_zero]

variable [CharZero K] {P : YoungDiagram → Laurent K n}
  (hP : ∀ ν, ν.colLen 0 ≤ n + 1 → IsUnitriangular ν (P ν))

include hP in
/-- A symmetric functional that is zero on the other members of a unitriangular family is zero on
the monomials of the partitions that are not above. -/
theorem apply_mon_eq_zero {φ : Laurent K n →ₗ[K] K}
    (hφ : ∀ (a : Exponent n) (σ : Equiv.Perm (Fin (n + 1))), φ (mon (a ∘ σ)) = φ (mon a))
    {κ : YoungDiagram} (h0 : ∀ ν, ν.colLen 0 ≤ n + 1 → ν ≠ κ → φ (P ν) = 0)
    {τ : YoungDiagram} (hτ : τ.colLen 0 ≤ n + 1) (h : ¬ DominanceLE κ τ) :
    φ (mon (partitionExponent n τ)) = 0 := by
  induction hr : rowPotential τ using Nat.strong_induction_on generalizing τ with
  | _ r ih =>
    obtain ⟨m, hm, he⟩ := exists_apply_eq hφ (hP τ hτ).symmetric (partitionExponent n τ)
      fun a ha hσ => by
        obtain ⟨ρ, σ, hl, hρ, hle⟩ := (hP τ hτ).exists_comp hτ ha
        have hne : rowPotential ρ < rowPotential τ := lt_of_not_ge fun h' =>
          hσ σ (by rw [← hρ, (rowPotential_le hle).2 h'])
        rw [← hφ a σ, ← hρ]
        exact ih _ (hr ▸ hne) hl (fun h' => h (dominanceLE_trans h' hle)) rfl
    rw [h0 τ hτ (fun e => h (e ▸ ⟨rfl, fun _ => le_rfl⟩)), (hP τ hτ).monic, one_mul, eq_comm,
      mul_eq_zero] at he
    exact he.resolve_left (Nat.cast_ne_zero.2 (hm (by simp [(hP τ hτ).monic])))

include hP in
/-- **Dual functionals of a unitriangular family separate symmetric polynomials.** -/
theorem eq_zero_of_apply_eq_zero {φ : YoungDiagram → Laurent K n →ₗ[K] K}
    (hφ : ∀ κ, κ.colLen 0 ≤ n + 1 → ∀ (a : Exponent n) (σ : Equiv.Perm (Fin (n + 1))),
      φ κ (mon (a ∘ σ)) = φ κ (mon a))
    (h0 : ∀ κ ν, κ.colLen 0 ≤ n + 1 → ν.colLen 0 ≤ n + 1 → ν ≠ κ → φ κ (P ν) = 0)
    (h1 : ∀ κ, κ.colLen 0 ≤ n + 1 → φ κ (P κ) ≠ 0) {D : Laurent K n}
    (hD : ∀ i, simpleSwap i D = D) (hD0 : ∀ a, D.coeff a ≠ 0 → ∀ j, 0 ≤ a j)
    (h : ∀ κ, κ.colLen 0 ≤ n + 1 → D.coeff (partitionExponent n κ) ≠ 0 → φ κ D = 0) : D = 0 := by
  by_contra hne
  set T : Set YoungDiagram := {κ | κ.colLen 0 ≤ n + 1 ∧ D.coeff (partitionExponent n κ) ≠ 0}
  have hfin : T.Finite := by
    refine Set.Finite.of_finite_image (f := partitionExponent n)
      ((D.coeff.support.finite_toSet).subset ?_) fun κ hκ ν hν => ?_
    · rintro _ ⟨κ, hκ, rfl⟩
      exact Finsupp.mem_support_iff.2 hκ.2
    · exact partitionExponent_injective hκ.1 hν.1
  have hT : ∀ a, D.coeff a ≠ 0 → ∃ τ ∈ T, ∃ σ : Equiv.Perm (Fin (n + 1)),
      partitionExponent n τ = a ∘ σ := fun a ha => by
    obtain ⟨τ, σ, hl, hτ, -⟩ := exists_partitionExponent_eq_comp (hD0 a ha)
    exact ⟨τ, ⟨hl, by rwa [hτ, coeff_comp_perm hD]⟩, σ, hτ⟩
  obtain ⟨a, ha⟩ : ∃ a, D.coeff a ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (AddMonoidAlgebra.ext (Finsupp.ext fun a => by simp [hall a]))
  obtain ⟨τ, hτ, -⟩ := hT a ha
  obtain ⟨κ, hκ, hmax⟩ := Set.exists_max_image T rowPotential hfin ⟨τ, hτ⟩
  have hlow : ∀ τ : YoungDiagram, τ.colLen 0 ≤ n + 1 → ¬ DominanceLE κ τ →
      φ κ (mon (partitionExponent n τ)) = 0 := fun τ hl h' =>
    apply_mon_eq_zero hP (hφ κ hκ.1) (fun ν hν hne => h0 κ ν hκ.1 hν hne) hl h'
  obtain ⟨m, hm, he⟩ := exists_apply_eq (hφ κ hκ.1) hD (partitionExponent n κ) fun a ha hσ => by
    obtain ⟨τ, hτ, σ, hτa⟩ := hT a ha
    rw [← hφ κ hκ.1 a σ, ← hτa]
    refine hlow τ hτ.1 fun hle => hσ σ ?_
    rw [← hτa, (rowPotential_le hle).2 (hmax τ hτ)]
  obtain ⟨m', -, he'⟩ := exists_apply_eq (hφ κ hκ.1) (hP κ hκ.1).symmetric (partitionExponent n κ)
    fun a ha hσ => by
      obtain ⟨τ, σ, hl, hτ, hle⟩ := (hP κ hκ.1).exists_comp hκ.1 ha
      rw [← hφ κ hκ.1 a σ, ← hτ]
      refine hlow τ hl fun hle' => hσ σ ?_
      rw [← hτ, (rowPotential_le hle).2 (rowPotential_le hle').1]
  have hκ0 : φ κ (mon (partitionExponent n κ)) ≠ 0 := fun h' => h1 κ hκ.1 (by rw [he', h']; simp)
  rw [h κ hκ.1 hκ.2, eq_comm] at he
  exact mul_ne_zero (Nat.cast_ne_zero.2 (hm hκ.2)) (mul_ne_zero hκ.2 hκ0) he

end DAHA.TypeA

end
