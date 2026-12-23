import Canon.Lemmas.ComplementaryLemmas.TateSen.CyclotomicField
import Mathlib.FieldTheory.NormalizedTrace
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

open Polynomial

namespace ComplementaryLemmas.TateSen

variable (p : ℕ) [hp : Fact p.Prime] (E : Type*) [NormedField E] [NormedAlgebra ℚ_[p] E]

/-- The layer `ℚ_p(μ_{p^{n+1}})` of the cyclotomic tower. -/
noncomputable def layer (n : ℕ) : IntermediateField ℚ_[p] E :=
  IntermediateField.adjoin ℚ_[p] {ζ : E | ζ ^ p ^ (n + 1) = 1}

variable {E}

/-- The roots of unity of order dividing `p^{n+1}` lie in the `n`-th layer. -/
theorem mem_layer {n : ℕ} {ζ : E} (h : ζ ^ p ^ (n + 1) = 1) : ζ ∈ layer p E n :=
  IntermediateField.subset_adjoin _ _ h

/-- The layers increase. -/
theorem layer_mono : Monotone (layer p E) := by
  refine monotone_nat_of_le_succ fun n => IntermediateField.adjoin.mono _ _ _ fun ζ hζ => ?_
  rw [Set.mem_ofPred_eq] at hζ ⊢
  rw [pow_succ, pow_mul, hζ, one_pow]

/-- An automorphism fixing the roots of unity of order dividing `p^{n+1}` fixes the `n`-th layer. -/
theorem apply_eq_of_mem_layer {n : ℕ} {g : Gal(E/ℚ_[p])}
    (hg : ∀ ζ : E, ζ ^ p ^ (n + 1) = 1 → g ζ = ζ) {x : E} (hx : x ∈ layer p E n) : g x = x := by
  have h : layer p E n ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    refine IntermediateField.adjoin_le_iff.2 fun ζ hζ => ?_
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
    have h1 : g ∈ MulAction.stabilizer Gal(E/ℚ_[p]) ζ := hg ζ hζ
    exact zpow_mem h1 k
  exact (IntermediateField.mem_fixedField_iff _ _).1 (h hx) g (Subgroup.mem_zpowers g)

variable [IsCyclotomicExtension (Set.range (p ^ · : ℕ → ℕ)) ℚ_[p] E]

/-- The normalized trace `ℚ_p(μ_{p^∞}) → ℚ_p(μ_{p^{n+1}})`, with values in `ℚ_p(μ_{p^∞})`. -/
noncomputable def normTrace (n : ℕ) : E →ₗ[ℚ_[p]] E :=
  haveI : Algebra.IsIntegral ℚ_[p] E :=
    IsCyclotomicExtension.integral (Set.range (p ^ · : ℕ → ℕ)) ℚ_[p] E
  haveI : Algebra.IsIntegral (layer p E n) E := Algebra.IsIntegral.tower_top (R := ℚ_[p])
  haveI : CharZero (layer p E n) :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] (layer p E n)).injective
  (layer p E n).val.toLinearMap ∘ₗ
    (Algebra.normalizedTrace (layer p E n) E).restrictScalars ℚ_[p]

/-- The values of the `n`-th normalized trace lie in the `n`-th layer. -/
theorem normTrace_mem (n : ℕ) (x : E) : normTrace p n x ∈ layer p E n := by
  unfold normTrace
  exact Subtype.property _

/-- The `n`-th normalized trace is the identity on the `n`-th layer. -/
theorem normTrace_of_mem {n : ℕ} {x : E} (hx : x ∈ layer p E n) : normTrace p n x = x := by
  have : Algebra.IsIntegral ℚ_[p] E :=
    IsCyclotomicExtension.integral (Set.range (p ^ · : ℕ → ℕ)) ℚ_[p] E
  have : Algebra.IsIntegral (layer p E n) E := Algebra.IsIntegral.tower_top (R := ℚ_[p])
  have : CharZero (layer p E n) :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] (layer p E n)).injective
  exact congrArg Subtype.val
    (Algebra.normalizedTrace_algebraMap_apply_eq_self (layer p E n) E ⟨x, hx⟩)

/-- The `n`-th normalized trace is linear over the `n`-th layer. -/
theorem normTrace_mul {n : ℕ} {a : E} (ha : a ∈ layer p E n) (x : E) :
    normTrace p n (a * x) = a * normTrace p n x := by
  have : Algebra.IsIntegral ℚ_[p] E :=
    IsCyclotomicExtension.integral (Set.range (p ^ · : ℕ → ℕ)) ℚ_[p] E
  have : Algebra.IsIntegral (layer p E n) E := Algebra.IsIntegral.tower_top (R := ℚ_[p])
  have : CharZero (layer p E n) :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] (layer p E n)).injective
  exact congrArg Subtype.val
    (map_smul (Algebra.normalizedTrace (layer p E n) E) (⟨a, ha⟩ : layer p E n) x)

/-- The `n`-th normalized trace is invariant under automorphisms that fix the `n`-th layer. -/
theorem normTrace_apply_eq {n : ℕ} {g : Gal(E/ℚ_[p])} (hg : ∀ x ∈ layer p E n, g x = x) (x : E) :
    normTrace p n (g x) = normTrace p n x := by
  have : Algebra.IsIntegral ℚ_[p] E :=
    IsCyclotomicExtension.integral (Set.range (p ^ · : ℕ → ℕ)) ℚ_[p] E
  have : Algebra.IsIntegral (layer p E n) E := Algebra.IsIntegral.tower_top (R := ℚ_[p])
  have : CharZero (layer p E n) :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] (layer p E n)).injective
  let f : E →ₐ[layer p E n] E := { (g : E →+* E) with commutes' := fun r => hg r r.2 }
  exact congrArg Subtype.val (Algebra.normalizedTrace_map (layer p E n) E f x)

variable [IsUltrametricDist E]

omit hp [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E]
  [IsCyclotomicExtension (Set.range (p ^ · : ℕ → ℕ)) ℚ_[p] E] in
/-- A root of unity of `p`-power order is a primitive `p^m`-th root of unity for some `m`. -/
theorem exists_isPrimitiveRoot [hp : Fact p.Prime] {k : ℕ} {ζ : E} (h : ζ ^ p ^ k = 1) :
    ∃ m, IsPrimitiveRoot ζ (p ^ m) := by
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one h)
  exact ⟨m, hm ▸ IsPrimitiveRoot.orderOf ζ⟩

/-- The `n`-th normalized trace vanishes on the roots of unity of `p`-power order that are not in
the `n`-th layer. -/
theorem normTrace_of_ne {n k : ℕ} {ζ : E} (h : ζ ^ p ^ k = 1) (h' : ζ ^ p ^ (n + 1) ≠ 1) :
    normTrace p n ζ = 0 := by
  obtain ⟨m, hm⟩ := exists_isPrimitiveRoot p h
  have hnm : n + 1 < m := by
    by_contra hle
    push Not at hle
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hle
    exact h' (by rw [hi, pow_add, pow_mul, hm.pow_eq_one, one_pow])
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  have hcop : Nat.Coprime (1 + p ^ m) (p ^ (m + 1)) := by
    refine Nat.Coprime.pow_right _ ?_
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp.out]
    intro hd
    have : p ∣ 1 := (Nat.dvd_add_left (dvd_pow_self p (by omega : m ≠ 0))).1 hd
    exact hp.out.one_lt.ne' (Nat.dvd_one.1 this)
  obtain ⟨g, hg⟩ := exists_algEquiv_eq p hm (hm.pow_of_coprime _ hcop)
  have hgl : ∀ x ∈ layer p E n, g x = x := fun x hx => by
    refine apply_eq_of_mem_layer p (fun η hη => ?_) hx
    have hη' : η ^ p ^ m = 1 := by
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (by omega : n + 1 ≤ m)
      rw [hi, pow_add, pow_mul, hη, one_pow]
    obtain ⟨i, rfl⟩ := exists_pow_eq p (Nat.le_succ m) hm hη'
    rw [map_pow, hg, ← pow_mul, add_mul, one_mul, pow_add, mul_comm (p ^ m) i, pow_mul ζ i, hη',
      mul_one]
  have hω : ζ ^ p ^ m ∈ layer p E n := by
    refine mem_layer p ?_
    rw [← pow_mul, ← pow_add, show m + (n + 1) = m + 1 + n by omega, pow_add, pow_mul,
      hm.pow_eq_one, one_pow]
  have h1 := normTrace_apply_eq p hgl ζ
  rw [hg, pow_add, pow_one, mul_comm, normTrace_mul p hω] at h1
  have h2 : (ζ ^ p ^ m - 1) * normTrace p n ζ = 0 := by rw [sub_mul, h1, one_mul, sub_self]
  refine (mul_eq_zero.1 h2).resolve_left fun h3 => ?_
  exact hm.pow_ne_one_of_pos_of_lt (pow_ne_zero _ hp.out.ne_zero)
    (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self m)) (sub_eq_zero.1 h3)

/-- Induction over `ℚ_p(μ_{p^∞})`, the `ℚ_p`-span of the roots of unity of `p`-power order. -/
theorem root_induction {P : E → Prop} (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (root : ∀ (c : ℚ_[p]) (n : ℕ) (ζ : E), ζ ^ p ^ n = 1 → P (c • ζ)) (x : E) : P x := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖x‖ hp1
  have hx : ‖(p : ℚ_[p]) ^ k • x‖ ≤ 1 := by
    rw [norm_smul, norm_pow, Padic.norm_p, inv_pow]
    exact (inv_mul_le_one₀ (by positivity)).2 hk.le
  have h := unitBall_induction p (P := fun y => P (((p : ℚ_[p]) ^ k)⁻¹ • y)) (by simpa using zero)
    (fun y z hy hz => by rw [smul_add]; exact add _ _ hy hz)
    (fun c n ζ _ hζ => by rw [smul_smul]; exact root _ n ζ hζ) hx
  simpa [inv_smul_smul₀ (pow_ne_zero k hp0)] using h

/-- The normalized traces commute with the Galois group. -/
theorem apply_normTrace (n : ℕ) (g : Gal(E/ℚ_[p])) (x : E) :
    g (normTrace p n x) = normTrace p n (g x) := by
  refine root_induction p (P := fun x => g (normTrace p n x) = normTrace p n (g x))
    (by rw [map_zero, map_zero, map_zero]) (fun x y hx hy => ?_) (fun c k ζ hζ => ?_) x
  · rw [map_add, map_add, map_add, map_add, hx, hy]
  · have hg : (g ζ) ^ p ^ k = 1 := by rw [← map_pow, hζ, map_one]
    rw [map_smul, map_smul, map_smul, map_smul]
    by_cases h : ζ ^ p ^ (n + 1) = 1
    · rw [normTrace_of_mem p (mem_layer p h), normTrace_of_mem p (mem_layer p (by
        rw [← map_pow, h, map_one]))]
    · rw [normTrace_of_ne p hζ h, map_zero, normTrace_of_ne p hg fun h' => h (by
        rwa [← map_pow, map_eq_one_iff _ g.injective] at h')]

omit [IsUltrametricDist E] [IsCyclotomicExtension (Set.range (p ^ · : ℕ → ℕ)) ℚ_[p] E] in
/-- A relation stable under multiplication by `ℚ_p` that is solved on the unit ball with norm at
most `C` is solved everywhere with the operator bound `C p`. -/
theorem exists_norm_le_of_unitBall {P : E → E → Prop}
    (hP : ∀ (c : ℚ_[p]) x y, P x y → P (c • x) (c • y)) {C : ℝ}
    (h : ∀ x, ‖x‖ ≤ 1 → ∃ y, P x y ∧ ‖y‖ ≤ C) (x : E) :
    ∃ y, P x y ∧ ‖y‖ ≤ C * p * ‖x‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hp0' : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  by_cases hx : x = 0
  · obtain ⟨y, hy, -⟩ := h 0 (by simp)
    refine ⟨0, ?_, by simp [hx]⟩
    simpa [hx] using hP 0 0 y hy
  obtain ⟨k, hk⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 hx) hp1
  have hn : ‖(p : ℚ_[p]) ^ (k + 1)‖ = ((p : ℝ) ^ (k + 1))⁻¹ := by
    rw [norm_zpow, Padic.norm_p, inv_zpow]
  obtain ⟨y, hy, hyC⟩ := h ((p : ℚ_[p]) ^ (k + 1) • x) (by
    rw [norm_smul, hn]
    exact (inv_mul_le_one₀ (zpow_pos hp0 _)).2 hk.2)
  refine ⟨((p : ℚ_[p]) ^ (k + 1))⁻¹ • y, ?_, ?_⟩
  · have := hP ((p : ℚ_[p]) ^ (k + 1))⁻¹ _ y hy
    rwa [inv_smul_smul₀ (zpow_ne_zero _ hp0')] at this
  · rw [norm_smul, norm_inv, hn, inv_inv, zpow_add₀ hp0.ne', zpow_one]
    have h1 : (p : ℝ) ^ k * p * ‖y‖ ≤ ‖x‖ * p * C := by
      gcongr
      exact hk.1.le
    linarith

end ComplementaryLemmas.TateSen
