/-
A bilinear count with a cycle in its second variable gives a chain map of all flavours.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws

/-!
# Contraction with a cycle

Let coefficients `N x y v n` of two variables vanish for negative multiplicities and obey the
Leibniz rule for the coefficients of three differentials, multiplicities adding up.  For a cycle
`θ` on the levels `i ≤ 0` of the middle complex, `[x, i] ↦ N([x, i] ⊗ θ)` is then a chain map,
as for the triangle maps of Heegaard Floer complexes with the top generator in one corner.

## Main definitions

* `FloerAnalysis.FlavourLevels.contract N θ`: the coefficients of the map `N(· ⊗ θ)`.

## Main results

* `FloerAnalysis.FlavourLevels.convolve_contract`: they commute with the differentials.
* `FloerAnalysis.FlavourLevels.levelMap_contract_comm`: the chain map on the levels of a flavour.
-/

open HeegaardFloer

noncomputable section

namespace FloerAnalysis.FlavourLevels

variable {R : Type*} [CommRing R] {A B C : Type*}

/-- The coefficients of the map `[x, i] ↦ N([x, i] ⊗ θ)` for a chain `θ` on the levels `i ≤ 0`. -/
def contract (N : A → B → C → ℤ → R) (θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R) (x : A) (v : C) (n : ℤ) :
    R :=
  θ.sum fun q e => e * N x q.1 v (n + (q.2 : ℤ))

/-- The contraction vanishes for negative multiplicities. -/
theorem contract_eq_zero_of_neg {N : A → B → C → ℤ → R}
    (hN : ∀ x y v n, n < 0 → N x y v n = 0) (θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R) (x : A) (v : C)
    (n : ℤ) (hn : n < 0) : contract N θ x v n = 0 :=
  Finset.sum_eq_zero fun q _ => by
    have : (q.2 : ℤ) ≤ 0 := q.2.2
    simp [hN x q.1 v (n + (q.2 : ℤ)) (by omega)]

/-- The contraction with one generator at level zero is the count at that generator. -/
theorem contract_single (N : A → B → C → ℤ → R) (y : B) (x : A) (v : C) (n : ℤ) :
    contract N (Finsupp.single (y, ⟨0, le_refl (0 : ℤ)⟩) 1) x v n = N x y v n := by
  simp [contract, Finsupp.sum_single_index]

/-- Terms of negative multiplicity may be added to a convolution on the left. -/
theorem sum_Icc_mul_shift {a b : ℤ → R} (hb : ∀ n, n < 0 → b n = 0) {n i : ℤ} (hi : i ≤ 0) :
    ∑ k ∈ Finset.Icc 0 (n + i), a k * b (n + i - k) =
      ∑ k ∈ Finset.Icc 0 n, a k * b (n - k + i) := by
  rw [Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (show n + i ≤ n by omega)) fun k hk hk' => ?_]
  · exact Finset.sum_congr rfl fun k _ => by rw [add_sub_right_comm]
  · simp only [Finset.mem_Icc] at hk hk'
    rw [hb _ (by omega), mul_zero]

/-- Terms of negative multiplicity may be added to a convolution on the right. -/
theorem sum_Icc_shift_mul {a b : ℤ → R} (hb : ∀ n, n < 0 → b n = 0) {n i : ℤ} (hi : i ≤ 0) :
    ∑ k ∈ Finset.Icc 0 (n + i), b k * a (n + i - k) =
      ∑ k ∈ Finset.Icc 0 n, b (k + i) * a (n - k) := by
  refine (Finset.sum_subset (Finset.Icc_subset_Icc hi le_rfl) fun k hk hk' => ?_).trans ?_
  · simp only [Finset.mem_Icc] at hk hk'
    rw [hb _ (by omega), zero_mul]
  · refine Finset.sum_nbij' (fun k => k - i) (fun k => k + i) ?_ ?_ ?_ ?_ ?_ <;> intro k hk
    · simp only [Finset.mem_Icc] at hk ⊢
      omega
    · simp only [Finset.mem_Icc] at hk ⊢
      omega
    · simp
    · simp
    · congr 2 <;> ring

/-- A chain against the convolution of coefficients `G` with `f` is the image of the chain under
`G` against `f`. -/
theorem sum_mul_convolve [Finite C] {G : B → C → ℤ → R} {f : C → ℤ → R}
    (hG : ∀ y y' n, n < 0 → G y y' n = 0) (hf : ∀ y' n, n < 0 → f y' n = 0)
    (hsum : IsSummable G (Set.Iic 0)) (θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R) (n : ℤ) :
    (θ.sum fun q e => e * convolve G (fun y' (_ : Unit) => f y') q.1 () (n + (q.2 : ℤ))) =
      (levelMap G (Set.Iic 0) θ).sum fun q e => e * f q.1 (n + (q.2 : ℤ)) := by
  classical
  have := Fintype.ofFinite C
  -- at one middle generator, the coefficient of the image of `θ` appears
  have hrow : ∀ (q : B × ↥(Set.Iic (0 : ℤ))) (y' : C),
      ∑ k ∈ Finset.Icc 0 (n + (q.2 : ℤ)), G q.1 y' k * f y' (n + (q.2 : ℤ) - k) =
        ∑ j ∈ Finset.Icc (-n) 0, G q.1 y' ((q.2 : ℤ) - j) * f y' (n + j) := by
    intro q y'
    have hi : (q.2 : ℤ) ≤ 0 := q.2.2
    refine Eq.trans ?_ (Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hi) fun j hj hj' => ?_)
    · refine Finset.sum_nbij' (fun k => (q.2 : ℤ) - k) (fun j => (q.2 : ℤ) - j) ?_ ?_ ?_ ?_ ?_ <;>
        intro k hk
      · simp only [Finset.mem_Icc] at hk ⊢
        omega
      · simp only [Finset.mem_Icc] at hk ⊢
        omega
      · simp
      · simp
      · rw [sub_sub_cancel]
        congr 2
        ring
    · simp only [Finset.mem_Icc] at hj hj'
      rw [hG _ _ _ (by omega), zero_mul]
  set u := levelMap G (Set.Iic 0) θ
  set T : Finset (C × ↥(Set.Iic (0 : ℤ))) :=
    Finset.univ ×ˢ (Finset.Icc (-n) 0).subtype (· ∈ Set.Iic (0 : ℤ))
  have hT : (u.sum fun q e => e * f q.1 (n + (q.2 : ℤ))) =
      ∑ q ∈ T, u q * f q.1 (n + (q.2 : ℤ)) := by
    refine Finset.sum_congr_of_eq_on_inter (fun q _ hq => ?_) (fun q _ hq => ?_) fun q _ _ => rfl
    · have := q.2.2
      simp only [T, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_subtype,
        Finset.mem_Icc, not_and_or, not_le, Set.mem_Iic] at hq this
      simp only [hf _ _ (show n + (q.2 : ℤ) < 0 by omega), mul_zero]
    · simp only [Finsupp.notMem_support_iff.1 hq, zero_mul]
  simp only [convolve, finsum_eq_sum_of_fintype, Finsupp.sum, Finset.mul_sum, hrow] at hT ⊢
  rw [hT, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_comm, ← Finset.sum_subtype_of_mem (p := (· ∈ Set.Iic (0 : ℤ)))
    (fun j : ℤ => ∑ q ∈ θ.support, θ q * (G q.1 y' ((q.2 : ℤ) - j) * f y' (n + j)))
    fun j hj => (Finset.mem_Icc.1 hj).2]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [u, levelMap_apply hsum, Finsupp.sum, Finset.sum_mul, mul_assoc]

/-- The convolution of a count with a cycle that is differentiated vanishes. -/
theorem sum_mul_convolve_eq_zero [Finite B] {cB : B → B → ℤ → R} {f : B → ℤ → R}
    (hB : ∀ y y' n, n < 0 → cB y y' n = 0) (hf : ∀ y n, n < 0 → f y n = 0)
    (hsum : IsSummable cB (Set.Iic 0))
    {θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R} (hθ : levelDifferential cB (Set.Iic 0) θ = 0) (n : ℤ) :
    (θ.sum fun q e => e * convolve cB (fun y' (_ : Unit) => f y') q.1 () (n + (q.2 : ℤ))) = 0 := by
  rw [sum_mul_convolve hB hf hsum,
    show levelMap cB (Set.Iic (0 : ℤ)) θ = 0 from hθ, Finsupp.sum_zero_index]

/-- The convolution of a contraction on the left, generator by generator of the chain. -/
theorem convolve_contract_left [Finite C] {D : Type*} {d : C → D → ℤ → R} {N : A → B → C → ℤ → R}
    (hN : ∀ x y v n, n < 0 → N x y v n = 0) (θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R) (x : A) (z : D)
    (n : ℤ) : convolve (contract N θ) d x z n =
      θ.sum fun q e => e * convolve (fun x v => N x q.1 v) d x z (n + (q.2 : ℤ)) := by
  classical
  have := Fintype.ofFinite C
  simp only [convolve, contract, finsum_eq_sum_of_fintype, Finsupp.sum, Finset.sum_mul,
    Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_sum, sum_Icc_shift_mul (b := N x q.1 v) (hN x q.1 v) q.2.2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _

/-- The convolution of a contraction on the right, generator by generator of the chain. -/
theorem convolve_contract_right [Finite A] {D : Type*} {c : D → A → ℤ → R}
    {N : A → B → C → ℤ → R} (hN : ∀ x y v n, n < 0 → N x y v n = 0)
    (θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R) (z : D) (v : C) (n : ℤ) :
    convolve c (contract N θ) z v n =
      θ.sum fun q e => e * convolve c (fun x v => N x q.1 v) z v (n + (q.2 : ℤ)) := by
  classical
  have := Fintype.ofFinite A
  simp only [convolve, contract, finsum_eq_sum_of_fintype, Finsupp.sum, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_sum, sum_Icc_mul_shift (b := N x q.1 v) (hN x q.1 v) q.2.2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

/-- **Contraction with a cycle commutes with the differentials.** -/
theorem convolve_contract [Finite A] [Finite B] [Finite C] {N : A → B → C → ℤ → R}
    {cA : A → A → ℤ → R} {cB : B → B → ℤ → R} {cC : C → C → ℤ → R}
    (hN : ∀ x y v n, n < 0 → N x y v n = 0) (hB : ∀ y y' n, n < 0 → cB y y' n = 0)
    (hsum : IsSummable cB (Set.Iic 0))
    (hident : ∀ x y v n, convolve (fun x v' => N x y v') cC x v n =
      convolve cA (fun x' v => N x' y v) x v n + convolve cB (fun y' v => N x y' v) y v n)
    {θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R} (hθ : levelDifferential cB (Set.Iic 0) θ = 0) :
    convolve (contract N θ) cC = convolve cA (contract N θ) := by
  refine funext₃ fun x v n => ?_
  have h0 := sum_mul_convolve_eq_zero (f := fun y' => N x y' v) hB (fun y n => hN x y v n) hsum hθ n
  rw [convolve_contract_left hN, convolve_contract_right hN,
    ← add_zero (θ.sum fun q e => e * convolve cA _ x v (n + (q.2 : ℤ))), ← h0, ← Finsupp.sum_add]
  exact Finsupp.sum_congr fun q _ => by rw [hident, mul_add]; rfl

/-- **The chain map** of the contraction with a cycle on the levels of a flavour. -/
theorem levelMap_contract_comm [Finite A] [Finite B] [Finite C] {N : A → B → C → ℤ → R}
    {cA : A → A → ℤ → R} {cB : B → B → ℤ → R} {cC : C → C → ℤ → R} (f : Flavour)
    (hN : ∀ x y v n, n < 0 → N x y v n = 0) (hA : ∀ x x' n, n < 0 → cA x x' n = 0)
    (hB : ∀ y y' n, n < 0 → cB y y' n = 0) (hC : ∀ v v' n, n < 0 → cC v v' n = 0)
    (hsum : IsSummable cB (Set.Iic 0))
    (hident : ∀ x y v n, convolve (fun x v' => N x y v') cC x v n =
      convolve cA (fun x' v => N x' y v) x v n + convolve cB (fun y' v => N x y' v) y v n)
    {θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R} (hθ : levelDifferential cB (Set.Iic 0) θ = 0)
    (hAf : IsSummable cA f.levels) (hCf : IsSummable cC f.levels)
    (hFf : IsSummable (contract N θ) f.levels)
    (hFCf : IsSummable (convolve (contract N θ) cC) f.levels)
    (v : A × f.levels →₀ R) :
    levelMap cC f.levels (levelMap (contract N θ) f.levels v) =
      levelMap (contract N θ) f.levels (levelMap cA f.levels v) := by
  have := ordConnected_levels f
  have e := convolve_contract hN hB hsum hident hθ
  have hF := contract_eq_zero_of_neg hN θ
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, levelMap_comp hF hC hFf hCf hFCf,
    levelMap_comp hA hF hAf hFf (e ▸ hFCf), e]

end FloerAnalysis.FlavourLevels
