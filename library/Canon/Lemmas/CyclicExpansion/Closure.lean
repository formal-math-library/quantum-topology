import Canon.CyclicExpansion
import Canon.Lemmas.CyclicExpansion.Evaluation
import Canon.Lemmas.CyclicExpansion.Reindex
import Canon.Lemmas.CyclicExpansion.SumNorm

/-!
# Closure properties of cyclic sums

The class of the maps of cyclic expansions is closed under sums, multiples and rescaling; the
coefficient norm is a norm for which multiplication by `A` is an isometry; cyclic sums are additive,
and multiplication by a power of `A` or a change of `β` gives a cyclic sum up to `O(1/p)`.

## Main results

* `CyclicExpansion.Closure.exists_coeffNorm_zpow_mul_cyclicSum_sub_le`
* `CyclicExpansion.Closure.exists_coeffNorm_cyclicSum_sub_cyclicSum_le`
-/

namespace CyclicExpansion.Closure

open Polynomial

/-- The zero map is in `classC`. -/
theorem zero_mem_classC : (0 : ℝ → ℝ) ∈ classC :=
  ⟨continuous_zero, HasCompactSupport.zero, ∅, fun _ _ _ => ⟨0, fun t _ => by simp⟩⟩

/-- `classC` is closed under addition. -/
theorem add_mem_classC {f g : ℝ → ℝ} (hf : f ∈ classC) (hg : g ∈ classC) : f + g ∈ classC := by
  classical
  obtain ⟨hf1, hf2, S, hS⟩ := hf
  obtain ⟨hg1, hg2, S', hS'⟩ := hg
  refine ⟨hf1.add hg1, hf2.add hg2, S ∪ S', fun a b hab => ?_⟩
  obtain ⟨q, hq⟩ := hS a b fun s hs => hab s (Finset.mem_union_left _ hs)
  obtain ⟨q', hq'⟩ := hS' a b fun s hs => hab s (Finset.mem_union_right _ hs)
  exact ⟨q + q', fun t ht => by rw [Pi.add_apply, hq t ht, hq' t ht, eval_add]⟩

/-- `classC` is closed under multiplication by real numbers: with the two tests above, it is a
vector space of maps. -/
theorem smul_mem_classC (c : ℝ) {f : ℝ → ℝ} (hf : f ∈ classC) : c • f ∈ classC := by
  obtain ⟨hf1, hf2, S, hS⟩ := hf
  refine ⟨hf1.const_smul c, hf2.smul_left, S, fun a b hab => ?_⟩
  obtain ⟨q, hq⟩ := hS a b hab
  exact ⟨C c * q, fun t ht => by rw [Pi.smul_apply, hq t ht, eval_mul, eval_C, smul_eq_mul]⟩

/-- The norm of an element is non-negative. -/
theorem coeffNorm_nonneg (p : ℕ) (y : AdjoinRoot (cyclotomic (2 * p) ℝ)) : 0 ≤ coeffNorm p y :=
  sInf_sum_abs_nonneg _ y

/-- A representation bounds the norm by the sum of the absolute values of its coefficients. -/
theorem coeffNorm_le_of_repr (p : ℕ) (c : Fin (p + 1) → ℝ) :
    coeffNorm p (∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ)) ≤ ∑ n, |c n| :=
  sInf_sum_abs_le _ c rfl

/-- The norm of `0` is `0`. -/
theorem coeffNorm_zero (p : ℕ) : coeffNorm p 0 = 0 := by
  refine le_antisymm ?_ (coeffNorm_nonneg p 0)
  have h := coeffNorm_le_of_repr p (fun _ => 0)
  simpa using h

/-- Triangle inequality for the norm. -/
theorem coeffNorm_add_le (p : ℕ) (hp : p ≠ 0) (y z : AdjoinRoot (cyclotomic (2 * p) ℝ)) :
    coeffNorm p (y + z) ≤ coeffNorm p y + coeffNorm p z :=
  sInf_sum_abs_add_le _ (exists_repr p hp y) (exists_repr p hp z)

/-- The norm is absolutely homogeneous. -/
theorem coeffNorm_smul (p : ℕ) (t : ℝ) (y : AdjoinRoot (cyclotomic (2 * p) ℝ)) :
    coeffNorm p (t • y) = |t| * coeffNorm p y :=
  sInf_sum_abs_smul _ t y

/-- The norm is even. -/
theorem coeffNorm_neg (p : ℕ) (y : AdjoinRoot (cyclotomic (2 * p) ℝ)) :
    coeffNorm p (-y) = coeffNorm p y := by
  have h := coeffNorm_smul p (-1) y
  rwa [neg_one_smul, abs_neg, abs_one, one_mul] at h

/-- The norm bounds the evaluations at the roots of unity: every `ℝ`-algebra map
`φ : ℝ[A]/(φ_{2p}(A)) → ℂ`, which sends `A` to a primitive `2p`-th root of unity, satisfies
`‖φ y‖ ≤ ‖y‖_p`. -/
theorem norm_algHom_le_coeffNorm (p : ℕ) (hp : p ≠ 0)
    (φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ) (y : AdjoinRoot (cyclotomic (2 * p) ℝ)) :
    ‖φ y‖ ≤ coeffNorm p y :=
  norm_algHom_le_sInf_sum_abs p hp φ y

/-- Multiplication by `A` is an isometry. -/
theorem coeffNorm_root_mul (p : ℕ) (hp : p ≠ 0) (y : AdjoinRoot (cyclotomic (2 * p) ℝ)) :
    coeffNorm p (AdjoinRoot.root (cyclotomic (2 * p) ℝ) * y) = coeffNorm p y :=
  sInf_sum_abs_root_mul p hp y

/-- Value: for `p ≠ 0` the norm of `1` is `1`; the representation `1 = 1/2 - (1/2) A ^ p`, whose
largest coefficient is `1/2`, does not make it smaller. -/
theorem coeffNorm_one (p : ℕ) (hp : p ≠ 0) : coeffNorm p 1 = 1 := by
  refine le_antisymm ?_ ?_
  · have h := coeffNorm_le_of_repr p (fun n : Fin (p + 1) => if n = 0 then 1 else 0)
    have h1 : ∑ n : Fin (p + 1), (if n = 0 then (1 : ℝ) else 0) •
        AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) = 1 := by
      rw [Finset.sum_eq_single 0 (fun b _ hb => by rw [if_neg hb, zero_smul])
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, Fin.val_zero, pow_zero, one_smul]
    have h2 : ∑ n : Fin (p + 1), |(if n = 0 then (1 : ℝ) else 0)| = 1 := by
      rw [Finset.sum_eq_single 0 (fun b _ hb => by rw [if_neg hb, abs_zero])
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, abs_one]
    rw [h1, h2] at h
    exact h
  · obtain ⟨φ, -⟩ := exists_algHom_complex p hp
    have h := norm_algHom_le_coeffNorm p hp φ 1
    rwa [map_one, norm_one] at h

/-- Value: for `p ≠ 0` a real number `t`, as an element of `ℝ[A]/(φ_{2p}(A))`, has norm `|t|`. -/
theorem coeffNorm_algebraMap (p : ℕ) (hp : p ≠ 0) (t : ℝ) :
    coeffNorm p (algebraMap ℝ (AdjoinRoot (cyclotomic (2 * p) ℝ)) t) = |t| := by
  rw [Algebra.algebraMap_eq_smul_one, coeffNorm_smul, coeffNorm_one p hp, mul_one]

/-- The sums over `ℤ` in the definition of a cyclic expansion have finitely many non-zero
terms, for every `p`: a map in `classC` vanishes at `n / p` for all but finitely many `n` when
`p ≠ 0`, and for `p = 0` the ring is zero. -/
theorem finite_support_smul_zpow (p : ℕ) {f : ℝ → ℝ} (hf : f ∈ classC) (a b : ℤ) :
    (Function.support fun n : ℤ => f (n / p) •
      ((rootUnit p ^ (a * n + b) : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
        AdjoinRoot (cyclotomic (2 * p) ℝ))).Finite := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have := subsingleton_adjoinRoot_cyclotomic_zero
    convert Set.finite_empty
    ext n
    simp only [Function.mem_support, ne_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact Subsingleton.elim _ _
  · exact finite_support_smul_of_hasCompactSupport hf.1 hf.2.1 p (by omega) _

/-- With no map, `β = 0`, the sum is `0`. -/
theorem cyclicSum_zero (p : ℕ) (f : Fin (2 * 0) → ℝ → ℝ) : cyclicSum p 0 f = 0 := by
  have : IsEmpty (Fin (2 * 0)) := Fin.isEmpty
  unfold cyclicSum
  rw [Finset.sum_of_isEmpty, smul_zero]

/-- Example: the narrow hat map `t ↦ max 0 (1 - |8t|)`, a rescaling of the hat map, is in
`classC`; more generally `classC` is stable under the rescalings `t ↦ ct`, `c > 0`. -/
theorem comp_mul_mem_classC {f : ℝ → ℝ} (hf : f ∈ classC) {c : ℝ} (hc : 0 < c) :
    (fun t : ℝ => f (c * t)) ∈ classC := by
  classical
  obtain ⟨hf1, hf2, S, hS⟩ := hf
  refine ⟨hf1.comp (continuous_const.mul continuous_id), ?_, S.image (fun s => s / c),
    fun a b hab => ?_⟩
  · exact hf2.comp_homeomorph (Homeomorph.mulLeft₀ c hc.ne')
  · obtain ⟨q, hq⟩ := hS (c * a) (c * b) fun s hs hmem => by
      refine hab (s / c) (Finset.mem_image_of_mem _ hs) ⟨?_, ?_⟩
      · rw [lt_div_iff₀ hc]
        linarith [hmem.1]
      · rw [div_lt_iff₀ hc]
        linarith [hmem.2]
    refine ⟨q.comp (C c * X), fun t ht => ?_⟩
    rw [eval_comp, eval_mul, eval_C, eval_X]
    exact hq (c * t) ⟨mul_lt_mul_of_pos_left ht.1 hc, mul_lt_mul_of_pos_left ht.2 hc⟩

/-- Multiplication by an integer power of `A` is an isometry. -/
theorem coeffNorm_zpow_mul (p : ℕ) (hp : p ≠ 0) (s : ℤ)
    (y : AdjoinRoot (cyclotomic (2 * p) ℝ)) :
    coeffNorm p (((rootUnit p ^ s : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
      AdjoinRoot (cyclotomic (2 * p) ℝ)) * y) = coeffNorm p y := by
  have hpow : ∀ n : ℕ,
      coeffNorm p (AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ n * y) = coeffNorm p y := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_mul]
    | succ n ih => rw [pow_succ', mul_assoc, coeffNorm_root_mul p hp, ih]
  rw [coe_zpow_of_coe_eq_root p hp (rootUnit p) rfl s, smul_mul_assoc, coeffNorm_smul, hpow,
    abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Value: for `p ≠ 0` every integer power of `A` has norm `1`. -/
theorem coeffNorm_zpow (p : ℕ) (hp : p ≠ 0) (s : ℤ) :
    coeffNorm p ((rootUnit p ^ s : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
      AdjoinRoot (cyclotomic (2 * p) ℝ)) = 1 := by
  have h := coeffNorm_zpow_mul p hp s 1
  rwa [mul_one, coeffNorm_one p hp] at h

/-- The sums over `ℤ` are additive in the maps `f_α`. -/
theorem cyclicSum_add (p β : ℕ) (f g : Fin (2 * β) → ℝ → ℝ) (hf : ∀ α, f α ∈ classC)
    (hg : ∀ α, g α ∈ classC) :
    cyclicSum p β (fun α t => f α t + g α t) = cyclicSum p β f + cyclicSum p β g := by
  unfold cyclicSum
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← finsum_add_distrib (finite_support_smul_zpow p (hf α) _ _)
    (finite_support_smul_zpow p (hg α) _ _)]
  exact finsum_congr fun n => add_smul _ _ _

/-- The sums over `ℤ` of the zero maps are `0`. -/
theorem cyclicSum_zero_fun (p β : ℕ) : cyclicSum p β (fun _ _ => 0) = 0 := by
  simp [cyclicSum]

/-- The sums over `ℤ` of a cyclic expansion, multiplied by `A ^ s`, as one sum over the
exponents: for `β ≠ 0` an exponent `k = 2βn + α + s` determines `n = (k - s) / 2β` and
`α = (k - s) % 2β`, so that the product is
`(1/p) ∑_{k ∈ ℤ} f_{(k - s) % 2β}(((k - s) / 2β)/p) A ^ k`. -/
theorem zpow_mul_cyclicSum_eq_finsum (p β : ℕ) [NeZero (2 * β)] (f : Fin (2 * β) → ℝ → ℝ)
    (hf : ∀ α, f α ∈ classC) (s : ℤ) :
    ((rootUnit p ^ s : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
        AdjoinRoot (cyclotomic (2 * p) ℝ)) * cyclicSum p β f =
      (1 / (p : ℝ)) • ∑ᶠ k : ℤ,
        f (Int.divModEquiv (2 * β) (k - s)).2 ((((k - s) / ((2 * β : ℕ) : ℤ) : ℤ) : ℝ) / p) •
          ((rootUnit p ^ k : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
            AdjoinRoot (cyclotomic (2 * p) ℝ)) := by
  unfold cyclicSum
  rw [mul_smul_comm, Finset.mul_sum]
  congr 1
  have h1 : ∀ α : Fin (2 * β),
      ((rootUnit p ^ s : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
        AdjoinRoot (cyclotomic (2 * p) ℝ)) * ∑ᶠ n : ℤ, f α (n / p) •
          ((rootUnit p ^ (2 * β * n + α) : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
            AdjoinRoot (cyclotomic (2 * p) ℝ)) =
      ∑ᶠ n : ℤ, f α (n / p) •
          ((rootUnit p ^ (2 * β * n + α + s) : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
            AdjoinRoot (cyclotomic (2 * p) ℝ)) := by
    intro α
    rw [mul_finsum' _ _ (finite_support_smul_zpow p (hf α) _ _)]
    refine finsum_congr fun n => ?_
    rw [mul_smul_comm, ← Units.val_mul, ← zpow_add, add_comm s]
  simp_rw [h1]
  rw [sum_finsum_eq_finsum_divMod (2 * β) (fun α n => f α (n / p) •
      ((rootUnit p ^ (2 * β * n + α + s) : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
        AdjoinRoot (cyclotomic (2 * p) ℝ)))
    (fun α => by
      have h := finite_support_smul_zpow p (hf α) (2 * β) (α + s)
      simpa only [add_assoc] using h),
    ← finsum_comp_equiv (Equiv.subRight s)]
  refine finsum_congr fun k => ?_
  have hk : 2 * (β : ℤ) * (Int.divModEquiv (2 * β) (k - s)).1 +
      (((Int.divModEquiv (2 * β) (k - s)).2 : ℕ) : ℤ) + s = k := by
    rw [coe_divModEquiv_snd]
    have h2 := Int.mul_ediv_add_emod (k - s) ((2 * β : ℕ) : ℤ)
    have h3 : (Int.divModEquiv (2 * β) (k - s)).1 = (k - s) / ((2 * β : ℕ) : ℤ) := rfl
    rw [h3]
    push_cast at h2 ⊢
    linarith
  show f (Int.divModEquiv (2 * β) (k - s)).2 (((Int.divModEquiv (2 * β) (k - s)).1 : ℝ) / p) •
      ((rootUnit p ^ (2 * (β : ℤ) * (Int.divModEquiv (2 * β) (k - s)).1 +
        (((Int.divModEquiv (2 * β) (k - s)).2 : ℕ) : ℤ) + s) :
          (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) : AdjoinRoot (cyclotomic (2 * p) ℝ)) = _
  rw [hk]
  rfl

/-- The sums over `ℤ` of a cyclic expansion as one sum over the exponents: for `β ≠ 0` the
exponent `k = 2βn + α` determines `n = k / 2β` and `α = k % 2β`, so that the sum is
`(1/p) ∑_{k ∈ ℤ} f_{k % 2β}((k / 2β)/p) A ^ k`. -/
theorem cyclicSum_eq_finsum (p β : ℕ) [NeZero (2 * β)] (f : Fin (2 * β) → ℝ → ℝ)
    (hf : ∀ α, f α ∈ classC) :
    cyclicSum p β f = (1 / (p : ℝ)) • ∑ᶠ k : ℤ,
      f (Int.divModEquiv (2 * β) k).2 (((k / ((2 * β : ℕ) : ℤ) : ℤ) : ℝ) / p) •
        ((rootUnit p ^ k : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
          AdjoinRoot (cyclotomic (2 * p) ℝ)) := by
  have h := zpow_mul_cyclicSum_eq_finsum p β f hf 0
  simpa only [zpow_zero, Units.val_one, one_mul, sub_zero] using h

/-- Multiplication by a power of `A` (Proposition 2.1 of Marché and Santharoubane, proof): for
maps `f_α` in `classC` and an integer `s`, the sums over `ℤ` multiplied by `A ^ s` are, up to
`O(1/p)`, the sums for the maps `g_α = f_{α - s}`, the index being read modulo `2β`. -/
theorem exists_coeffNorm_zpow_mul_cyclicSum_sub_le (β : ℕ) (f : Fin (2 * β) → ℝ → ℝ)
    (hf : ∀ α, f α ∈ classC) (s : ℤ) :
    ∃ (g : Fin (2 * β) → ℝ → ℝ) (C : ℝ), (∀ α, g α ∈ classC) ∧ ∀ p : ℕ, p ≠ 0 →
      coeffNorm p (((rootUnit p ^ s : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
        AdjoinRoot (cyclotomic (2 * p) ℝ)) * cyclicSum p β f - cyclicSum p β g) ≤ C / p := by
  rcases Nat.eq_zero_or_pos β with rfl | hβ
  · exact ⟨f, 0, hf, fun p _ => by
      rw [cyclicSum_zero, mul_zero, sub_zero, coeffNorm_zero, zero_div]⟩
  have : NeZero (2 * β) := ⟨by omega⟩
  have hm : 2 * β ≠ 0 := by omega
  obtain ⟨L, R, hL0, hL, hR⟩ := exists_lipschitz_bound_of_piecewise_eval f hf
  refine ⟨fun α => f (Int.divModEquiv (2 * β) (((α : ℕ) : ℤ) - s)).2,
    (2 * (2 * β * (R + 1) + s.natAbs) + 1 : ℕ) * (L * s.natAbs), fun α => hf _, fun p hp => ?_⟩
  rw [zpow_mul_cyclicSum_eq_finsum p β f hf s, cyclicSum_eq_finsum p β _ (fun α => hf _)]
  have hidx : ∀ k : ℤ, (Int.divModEquiv (2 * β)
      ((((Int.divModEquiv (2 * β) k).2 : ℕ) : ℤ) - s)).2 = (Int.divModEquiv (2 * β) (k - s)).2 :=
    fun k => divModEquiv_snd_eq (2 * β) (by rw [coe_divModEquiv_snd, Int.emod_sub_emod])
  simp_rw [hidx]
  refine apply_smul_finsum_sub_le (coeffNorm p) (coeffNorm_zero p) (coeffNorm_add_le p hp)
    (coeffNorm_smul p) _ (fun k => (coeffNorm_zpow p hp k).le) f hL0 hL hR p hp
    (fun k => (Int.divModEquiv (2 * β) (k - s)).2) (fun k => (k - s) / ((2 * β : ℕ) : ℤ))
    (fun k => k / ((2 * β : ℕ) : ℤ)) s.natAbs (2 * β) s.natAbs (fun k => ?_) (fun k hk => ?_)
    (fun k hk => ?_)
  · rw [Int.natCast_natAbs]
    exact abs_sub_ediv_sub_ediv_le hm k s
  · have h1 := abs_le_of_abs_ediv_le hm (a := k - s) (B := R * p) (by exact_mod_cast hk)
    have h2 : |k| ≤ |k - s| + |s| := by
      have := abs_add_le (k - s) s
      rwa [sub_add_cancel] at this
    rw [Int.natCast_natAbs]
    push_cast at h1 ⊢
    linarith
  · have h1 := abs_le_of_abs_ediv_le hm (a := k) (B := R * p) (by exact_mod_cast hk)
    have h2 : (0 : ℤ) ≤ |s| := abs_nonneg s
    push_cast at h1 ⊢
    linarith

/-- Change of `β` (Proposition 2.1 of Marché and Santharoubane, proof): for maps `f_α` in
`classC`, the sums over `ℤ` with `β` are, up to `O(1/p)`, sums over `ℤ` with any non-zero multiple
`β'` of `β`, for the maps `g_{α'}(t) = f_{α' % 2β}((β'/β) t)`; for `β = 0` the sums are `0`. -/
theorem exists_coeffNorm_cyclicSum_sub_cyclicSum_le (β β' : ℕ) (h : β = 0 ∨ (β ∣ β' ∧ β' ≠ 0))
    (f : Fin (2 * β) → ℝ → ℝ) (hf : ∀ α, f α ∈ classC) :
    ∃ (g : Fin (2 * β') → ℝ → ℝ) (C : ℝ), (∀ α, g α ∈ classC) ∧ ∀ p : ℕ, p ≠ 0 →
      coeffNorm p (cyclicSum p β f - cyclicSum p β' g) ≤ C / p := by
  rcases h with rfl | ⟨⟨δ, rfl⟩, hβ'⟩
  · exact ⟨fun _ _ => 0, 0, fun _ => zero_mem_classC, fun p _ => by
      rw [cyclicSum_zero, cyclicSum_zero_fun, sub_zero, coeffNorm_zero, zero_div]⟩
  have hβ : β ≠ 0 := fun h0 => hβ' (by rw [h0, zero_mul])
  have hδ : δ ≠ 0 := fun h0 => hβ' (by rw [h0, mul_zero])
  have hδR : (0 : ℝ) < δ := by exact_mod_cast Nat.pos_of_ne_zero hδ
  have : NeZero (2 * β) := ⟨by omega⟩
  have : NeZero (2 * (β * δ)) := ⟨by omega⟩
  have hm : 2 * β ≠ 0 := by omega
  have hm' : 2 * (β * δ) ≠ 0 := by omega
  have hcast : ((2 * (β * δ) : ℕ) : ℤ) = ((2 * β : ℕ) : ℤ) * (δ : ℤ) := by push_cast; ring
  obtain ⟨L, R, hL0, hL, hR⟩ := exists_lipschitz_bound_of_piecewise_eval f hf
  have hg : ∀ α : Fin (2 * (β * δ)),
      (fun t : ℝ => f (Int.divModEquiv (2 * β) ((α : ℕ) : ℤ)).2 (δ * t)) ∈ classC :=
    fun α => comp_mul_mem_classC (hf _) hδR
  refine ⟨fun α t => f (Int.divModEquiv (2 * β) ((α : ℕ) : ℤ)).2 (δ * t),
    (2 * (2 * (β * δ) * (R + 1) + 0) + 1 : ℕ) * (L * δ), hg, fun p hp => ?_⟩
  rw [cyclicSum_eq_finsum p β f hf, cyclicSum_eq_finsum p (β * δ) _ hg]
  have hidx : ∀ k : ℤ, (Int.divModEquiv (2 * β)
      (((Int.divModEquiv (2 * (β * δ)) k).2 : ℕ) : ℤ)).2 = (Int.divModEquiv (2 * β) k).2 :=
    fun k => divModEquiv_snd_eq (2 * β) (by
      rw [coe_divModEquiv_snd, hcast]
      exact Int.emod_emod_of_dvd k (dvd_mul_right _ _))
  have harg : ∀ k : ℤ, (δ : ℝ) * (((k / ((2 * (β * δ) : ℕ) : ℤ) : ℤ) : ℝ) / p) =
      (((δ : ℤ) * (k / ((2 * (β * δ) : ℕ) : ℤ)) : ℤ) : ℝ) / p := by
    intro k
    push_cast
    ring
  simp_rw [hidx, harg]
  refine apply_smul_finsum_sub_le (coeffNorm p) (coeffNorm_zero p) (coeffNorm_add_le p hp)
    (coeffNorm_smul p) _ (fun k => (coeffNorm_zpow p hp k).le) f hL0 hL hR p hp
    (fun k => (Int.divModEquiv (2 * β) k).2) (fun k => k / ((2 * β : ℕ) : ℤ))
    (fun k => (δ : ℤ) * (k / ((2 * (β * δ) : ℕ) : ℤ))) δ (2 * (β * δ)) 0 (fun k => ?_)
    (fun k hk => ?_) (fun k hk => ?_)
  · rw [hcast]
    exact abs_ediv_sub_mul_ediv_le hδ k
  · have h1 := abs_le_of_abs_ediv_le hm (a := k) (B := R * p) (by exact_mod_cast hk)
    have h2 : ((2 * β : ℕ) : ℤ) * ((R * p : ℕ) + 1) ≤
        ((2 * (β * δ) : ℕ) : ℤ) * ((R * p : ℕ) + 1) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : 2 * β ≤ 2 * (β * δ) := by
        have := Nat.le_mul_of_pos_right β (Nat.pos_of_ne_zero hδ)
        omega
      exact_mod_cast this
    push_cast at h1 h2 ⊢
    linarith
  · have h0 : |k / ((2 * (β * δ) : ℕ) : ℤ)| ≤ ((R * p : ℕ) : ℤ) := by
      have h3 : |k / ((2 * (β * δ) : ℕ) : ℤ)| ≤ |(δ : ℤ) * (k / ((2 * (β * δ) : ℕ) : ℤ))| := by
        rw [abs_mul, Nat.abs_cast]
        have h4 : (1 : ℤ) ≤ δ := by exact_mod_cast Nat.pos_of_ne_zero hδ
        exact le_mul_of_one_le_left (abs_nonneg _) h4
      exact h3.trans (by exact_mod_cast hk)
    have h1 := abs_le_of_abs_ediv_le hm' (a := k) (B := R * p) h0
    push_cast at h1 ⊢
    linarith

end CyclicExpansion.Closure
