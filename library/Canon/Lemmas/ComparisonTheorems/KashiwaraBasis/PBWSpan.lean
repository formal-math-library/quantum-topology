/-
Spanning sets of ordered monomials in the quantum group of `sl₂`.
-/
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.Presentation

/-!
# Ordered monomials span `U_q(sl₂)`

The quantum group `U = QuantumGroup.QuantumSlTwo q` of `sl₂` is spanned, as a vector space, by the
products `F ^ i (K ^ s K⁻¹ ^ r) E ^ j`, and also by the products `E ^ j (K ^ s K⁻¹ ^ r) F ^ i`.
Consequently two linear forms on `U` that agree on one of these two families are equal.

## Main results

* `span_F_K_E`, `span_E_K_F`: the two families span.
* `dual_ext_F_K_E`, `dual_ext_E_K_F`: linear forms that agree on one of them are equal.
-/

namespace ComparisonTheorems.KashiwaraBasis

open QuantumGroup QuantumSlTwo

variable {k : Type*} [Field k] (q : kˣ)

/-- The element `K ^ s K⁻¹ ^ r` of the quantum group of `sl₂`. -/
noncomputable def torus (s r : ℕ) : QuantumSlTwo q := K q ^ s * Kinv q ^ r

/-- The element `F ^ i (K ^ s K⁻¹ ^ r) E ^ j` of the quantum group of `sl₂`. -/
noncomputable def wordFE (i s r j : ℕ) : QuantumSlTwo q := F q ^ i * torus q s r * E q ^ j

/-- The element `E ^ j (K ^ s K⁻¹ ^ r) F ^ i` of the quantum group of `sl₂`. -/
noncomputable def wordEF (j s r i : ℕ) : QuantumSlTwo q := E q ^ j * torus q s r * F q ^ i

/-- `K⁻¹ E = q⁻² E K⁻¹` in the quantum group of `sl₂`. -/
theorem Kinv_mul_E : Kinv q * E q = ((q : k) ^ 2)⁻¹ • (E q * Kinv q) := by
  have hq : (q : k) ^ 2 ≠ 0 := pow_ne_zero 2 q.ne_zero
  have h := congrArg (Kinv q * ·) (K_mul_E_mul_Kinv q)
  simp only [← mul_assoc, Kinv_mul_K, one_mul, mul_smul_comm] at h
  rw [h, smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- `K⁻¹ F = q² F K⁻¹` in the quantum group of `sl₂`. -/
theorem Kinv_mul_F : Kinv q * F q = ((q : k) ^ (-2 : ℤ))⁻¹ • (F q * Kinv q) := by
  have hq : (q : k) ^ (-2 : ℤ) ≠ 0 := zpow_ne_zero _ q.ne_zero
  have h := congrArg (Kinv q * ·) (K_mul_F_mul_Kinv q)
  simp only [← mul_assoc, Kinv_mul_K, one_mul, mul_smul_comm] at h
  rw [h, smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- If `x y = r y x` for a scalar `r`, then `xⁿ y = rⁿ y xⁿ`. -/
theorem pow_mul_eq_smul {A : Type*} [Ring A] [Algebra k A] {x y : A} {r : k}
    (h : x * y = r • (y * x)) (n : ℕ) : x ^ n * y = r ^ n • (y * x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
      mul_assoc, pow_succ', mul_comm r]

/-- If `x y = r y x` for a scalar `r`, then `x yⁿ = rⁿ yⁿ x`. -/
theorem mul_pow_eq_smul {A : Type*} [Ring A] [Algebra k A] {x y : A} {r : k}
    (h : x * y = r • (y * x)) (n : ℕ) : x * y ^ n = r ^ n • (y ^ n * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      ← mul_assoc, pow_succ]

/-- An element that `K` and `K⁻¹` multiply by inverse scalars when they pass it, and the element
`K ^ s K⁻¹ ^ r`. -/
theorem torus_mul_eq_smul {y : QuantumSlTwo q} {r : kˣ} (h : K q * y = (r : k) • (y * K q))
    (h' : Kinv q * y = ((r⁻¹ : kˣ) : k) • (y * Kinv q)) (s t : ℕ) :
    torus q s t * y = ((r ^ ((s : ℤ) - t) : kˣ) : k) • (y * torus q s t) := by
  rw [torus, mul_assoc, pow_mul_eq_smul h', mul_smul_comm, ← mul_assoc, pow_mul_eq_smul h,
    smul_mul_assoc, smul_smul, mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul]
  congr 2
  rw [sub_eq_neg_add, zpow_add, zpow_neg, zpow_natCast, zpow_natCast, inv_pow]

/-- The products of `K ^ s K⁻¹ ^ r` and a power of `E`. -/
theorem torus_mul_E_pow (s r j : ℕ) :
    torus q s r * E q ^ j =
      ((q ^ (2 * (j : ℤ) * ((s : ℤ) - r)) : kˣ) : k) • (E q ^ j * torus q s r) := by
  have h := torus_mul_eq_smul q (r := q ^ (2 : ℤ)) (y := E q)
    (by rw [K_mul_E, Units.val_zpow_eq_zpow_val, zpow_ofNat])
    (by rw [Kinv_mul_E, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, zpow_ofNat]) s r
  rw [mul_pow_eq_smul h, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
  congr 3
  ring

/-- The products of `K ^ s K⁻¹ ^ r` and a power of `F`. -/
theorem torus_mul_F_pow (s r i : ℕ) :
    torus q s r * F q ^ i =
      ((q ^ (-2 * (i : ℤ) * ((s : ℤ) - r)) : kˣ) : k) • (F q ^ i * torus q s r) := by
  have h := torus_mul_eq_smul q (r := q ^ (-2 : ℤ)) (y := F q)
    (by rw [K_mul_F, Units.val_zpow_eq_zpow_val])
    (by rw [Kinv_mul_F, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val]) s r
  rw [mul_pow_eq_smul h, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
  congr 3
  ring

/-- `K K⁻¹ = K⁻¹ K`, for powers: multiplying `K ^ s K⁻¹ ^ r` by `K` or by `K⁻¹`. -/
theorem K_mul_torus (s r : ℕ) :
    K q * torus q s r = torus q (s + 1) r ∧ Kinv q * torus q s r = torus q s (r + 1) := by
  have hc : Commute (Kinv q) (K q) := (Kinv_mul_K q).trans (K_mul_Kinv q).symm
  refine ⟨by rw [torus, torus, ← mul_assoc, ← pow_succ'], ?_⟩
  rw [torus, torus, ← mul_assoc, (hc.pow_right s).eq, mul_assoc, ← pow_succ']

/-- The quantum group of `sl₂` is spanned by the elements `F ^ i (K ^ s K⁻¹ ^ r) E ^ j`. -/
theorem span_F_K_E :
    Submodule.span k {x | ∃ i s r j : ℕ, x = wordFE q i s r j} = ⊤ := by
  set S := Submodule.span k {x | ∃ i s r j : ℕ, x = wordFE q i s r j} with hS
  have hword : ∀ i s r j, wordFE q i s r j ∈ S := fun i s r j =>
    Submodule.subset_span ⟨i, s, r, j, rfl⟩
  have hF : ∀ x ∈ S, F q * x ∈ S := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, s, r, j, rfl⟩ := hx
      have h : F q * wordFE q i s r j = wordFE q (i + 1) s r j := by
        rw [wordFE, wordFE, ← mul_assoc, ← mul_assoc, ← pow_succ']
      rw [h]
      exact hword _ _ _ _
    | zero => rw [mul_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact S.add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact S.smul_mem c hx
  have hgen : ∀ g : QuantumSlTwo q, (∀ i s r j, g * wordFE q i s r j ∈ S) →
      ∀ x ∈ S, g * x ∈ S := by
    intro g hg x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, s, r, j, rfl⟩ := hx
      exact hg i s r j
    | zero => rw [mul_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact S.add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact S.smul_mem c hx
  have hsucc : ∀ i s r j, wordFE q (i + 1) s r j = F q * wordFE q i s r j := fun i s r j => by
    rw [wordFE, wordFE, ← mul_assoc, ← mul_assoc, ← pow_succ']
  have hK : ∀ x ∈ S, K q * x ∈ S := by
    refine hgen _ fun i => ?_
    induction i with
    | zero =>
      intro s r j
      rw [wordFE, pow_zero, one_mul, ← mul_assoc, (K_mul_torus q s r).1]
      have h := hword 0 (s + 1) r j
      rwa [wordFE, pow_zero, one_mul] at h
    | succ i ih =>
      intro s r j
      rw [hsucc, ← mul_assoc, K_mul_F, smul_mul_assoc, mul_assoc]
      exact S.smul_mem _ (hF _ (ih s r j))
  have hKinv : ∀ x ∈ S, Kinv q * x ∈ S := by
    refine hgen _ fun i => ?_
    induction i with
    | zero =>
      intro s r j
      rw [wordFE, pow_zero, one_mul, ← mul_assoc, (K_mul_torus q s r).2]
      have h := hword 0 s (r + 1) j
      rwa [wordFE, pow_zero, one_mul] at h
    | succ i ih =>
      intro s r j
      rw [hsucc, ← mul_assoc, Kinv_mul_F, smul_mul_assoc, mul_assoc]
      exact S.smul_mem _ (hF _ (ih s r j))
  have hE : ∀ x ∈ S, E q * x ∈ S := by
    refine hgen _ fun i => ?_
    induction i with
    | zero =>
      intro s r j
      have h := hword 0 s r (j + 1)
      rw [wordFE, pow_zero, one_mul, torus_mul_E_pow, Submodule.smul_mem_iff _ (Units.ne_zero _)]
        at h
      rw [wordFE, pow_zero, one_mul, torus_mul_E_pow, mul_smul_comm, ← mul_assoc, ← pow_succ']
      exact S.smul_mem _ h
    | succ i ih =>
      intro s r j
      have h : E q * F q = F q * E q + ((q : k) - (q : k)⁻¹)⁻¹ • (K q - Kinv q) := by
        rw [← E_mul_F_sub_F_mul_E]
        abel
      rw [hsucc, ← mul_assoc, h, add_mul, smul_mul_assoc, sub_mul, mul_assoc]
      exact S.add_mem (hF _ (ih s r j))
        (S.smul_mem _ (S.sub_mem (hK _ (hword _ _ _ _)) (hKinv _ (hword _ _ _ _))))
  have hall : ∀ y x : QuantumSlTwo q, x ∈ S → y * x ∈ S := by
    intro y
    obtain ⟨z, rfl⟩ := mk_surjective q y
    induction z using FreeAlgebra.induction with
    | grade0 c =>
      intro x hx
      rw [AlgHom.commutes, ← Algebra.smul_def]
      exact S.smul_mem c hx
    | grade1 i =>
      fin_cases i
      · exact hE
      · exact hF
      · exact hK
      · exact hKinv
    | mul a b ha hb =>
      intro x hx
      rw [map_mul, mul_assoc]
      exact ha _ (hb x hx)
    | add a b ha hb =>
      intro x hx
      rw [map_add, add_mul]
      exact S.add_mem (ha x hx) (hb x hx)
  rw [eq_top_iff]
  intro y _
  have h1 : (1 : QuantumSlTwo q) ∈ S := by simpa [wordFE, torus] using hword 0 0 0 0
  simpa using hall y 1 h1

/-- The automorphism of the quantum group of `sl₂` that exchanges `E` with `F` and `K` with
`K⁻¹`. -/
noncomputable def exchange : QuantumSlTwo q →ₐ[k] QuantumSlTwo q :=
  lift q (F q) (E q) (Kinv q) (K q) (Kinv_mul_K q) (K_mul_Kinv q)
    (by
      have hq : (q : k) ^ (-2 : ℤ) ≠ 0 := zpow_ne_zero _ q.ne_zero
      rw [Kinv_mul_F, smul_mul_assoc, mul_assoc, Kinv_mul_K, mul_one, zpow_neg, inv_inv,
        zpow_ofNat])
    (by rw [Kinv_mul_E, smul_mul_assoc, mul_assoc, Kinv_mul_K, mul_one, zpow_neg, zpow_ofNat])
    (by rw [← neg_sub (E q * F q), E_mul_F_sub_F_mul_E, ← smul_neg, neg_sub])

/-- The exchange of `E` with `F` and of `K` with `K⁻¹`, on the ordered monomials. -/
theorem exchange_wordFE (i s r j : ℕ) : exchange q (wordFE q i s r j) = wordEF q i r s j := by
  have hc : Commute (Kinv q) (K q) := (Kinv_mul_K q).trans (K_mul_Kinv q).symm
  rw [wordFE, wordEF, torus, torus, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    exchange, lift_E, lift_F, lift_K, lift_Kinv, (hc.pow_pow s r).eq]

/-- The exchange of `E` with `F` and of `K` with `K⁻¹` is an involution. -/
theorem exchange_exchange (x : QuantumSlTwo q) : exchange q (exchange q x) = x := by
  have h : (exchange q).comp (exchange q) = AlgHom.id k (QuantumSlTwo q) := by
    refine algHom_ext ?_ ?_ ?_ <;> simp [exchange]
  exact congrArg (fun f : QuantumSlTwo q →ₐ[k] QuantumSlTwo q => f x) h

/-- The quantum group of `sl₂` is spanned by the elements `E ^ j (K ^ s K⁻¹ ^ r) F ^ i`. -/
theorem span_E_K_F :
    Submodule.span k {x | ∃ j s r i : ℕ, x = wordEF q j s r i} = ⊤ := by
  have h := congrArg (Submodule.map (exchange q).toLinearMap) (span_F_K_E q)
  rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.mpr
    (fun x => ⟨exchange q x, exchange_exchange q x⟩ :
      Function.Surjective (exchange q).toLinearMap)] at h
  rw [eq_top_iff, ← h, Submodule.span_le]
  rintro _ ⟨_, ⟨i, s, r, j, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨i, r, s, j, exchange_wordFE q i s r j⟩

variable {q}

/-- Two linear maps on the quantum group of `sl₂` that agree on the elements
`F ^ i (K ^ s K⁻¹ ^ r) E ^ j` are equal. -/
theorem dual_ext_F_K_E {M : Type*} [AddCommMonoid M] [Module k M] {φ ψ : QuantumSlTwo q →ₗ[k] M}
    (h : ∀ i s r j, φ (wordFE q i s r j) = ψ (wordFE q i s r j)) : φ = ψ := by
  refine LinearMap.ext_on (span_F_K_E q) ?_
  rintro _ ⟨i, s, r, j, rfl⟩
  exact h i s r j

/-- Two linear maps on the quantum group of `sl₂` that agree on the elements
`E ^ j (K ^ s K⁻¹ ^ r) F ^ i` are equal. -/
theorem dual_ext_E_K_F {M : Type*} [AddCommMonoid M] [Module k M] {φ ψ : QuantumSlTwo q →ₗ[k] M}
    (h : ∀ j s r i, φ (wordEF q j s r i) = ψ (wordEF q j s r i)) : φ = ψ := by
  refine LinearMap.ext_on (span_E_K_F q) ?_
  rintro _ ⟨j, s, r, i, rfl⟩
  exact h j s r i

/-- The value of a linear form at the product of an element and `K ^ s K⁻¹ ^ r`, if right
multiplication of the argument by `K` multiplies it by a scalar. -/
theorem apply_mul_torus {φ : QuantumSlTwo q →ₗ[k] k} {e : kˣ}
    (h : ∀ x, φ (x * K q) = e * φ x) (x : QuantumSlTwo q) (s r : ℕ) :
    φ (x * torus q s r) = ((e ^ ((s : ℤ) - r) : kˣ) : k) * φ x := by
  have h0 : ∀ x, φ (x * Kinv q) = ((e⁻¹ : kˣ) : k) * φ x := by
    intro x
    rw [Units.eq_inv_mul_iff_mul_eq, ← h, mul_assoc, Kinv_mul_K, mul_one]
  have h1 : ∀ (r : ℕ) (x : QuantumSlTwo q), φ (x * Kinv q ^ r) = ((e⁻¹ ^ r : kˣ) : k) * φ x := by
    intro r
    induction r with
    | zero => intro x; simp
    | succ r ih =>
      intro x
      rw [pow_succ, ← mul_assoc, h0, ih, ← mul_assoc, pow_succ', Units.val_mul]
  have h2 : ∀ (s : ℕ) (x : QuantumSlTwo q), φ (x * K q ^ s) = ((e ^ s : kˣ) : k) * φ x := by
    intro s
    induction s with
    | zero => intro x; simp
    | succ s ih => intro x; rw [pow_succ, ← mul_assoc, h, ih, ← mul_assoc, pow_succ', Units.val_mul]
  rw [torus, ← mul_assoc, h1, h2, ← mul_assoc, ← Units.val_mul]
  congr 2
  rw [sub_eq_neg_add, zpow_add, zpow_neg, zpow_natCast, zpow_natCast, inv_pow]

end ComparisonTheorems.KashiwaraBasis
