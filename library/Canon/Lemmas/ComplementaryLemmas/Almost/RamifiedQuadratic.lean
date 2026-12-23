import Canon.Lemmas.ComplementaryLemmas.Almost.Diagonal
import Canon.Lemmas.ComplementaryLemmas.Almost.Elements
import Canon.RingTheory.Almost.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# The integers of a ramified quadratic extension

Let `K` be a field with a rank one valuation `v` whose value group is dense, for instance a
perfectoid field, let `V` be its ring of integers and `𝔪` the maximal ideal of `V`, and suppose that
`2` is a unit of `V`. For a non-zero element `π` of `K` let `B` be the ring of all `a + b ω` with
`ω² = π`, `v a ≤ 1` and `v (b² π) ≤ 1`: the integers of the quadratic extension of `K` by a square
root of `π`. If `v π` has no square root in the value group, the extension is ramified.

The tensor square of `B` over `V` carries an almost element which is idempotent, is sent to `1` by
the multiplication and is killed by the kernel of the multiplication. So `B` is unramified over `V`
in the sense of almost mathematics. It is flat, and it is free of rank two up to any element of `𝔪`.
-/

open TensorProduct
open scoped NNReal

namespace ComplementaryLemmas.Almost

section RankOne

variable {V B J : Type*} [CommRing V] [CommRing B] [Algebra V B] [AddCommGroup J] [Module V J]
  {ω : J →ₗ[V] B} {β : J →ₗ[V] J →ₗ[V] V} {𝔪 : Ideal V} {θ : 𝔪 →ₗ[V] B ⊗[V] B}

/-- In `B = V + ω J`, where `ω b · ω c = β b c` for a symmetric form `β` of rank one on `J`, let
`θ` send `β b c` to `ω b ⊗ ω c`. Then `z ⊗ 1` and `1 ⊗ z` agree on `ε + θ ε`, for every `z`. -/
theorem tmul_one_mul_eq (hβ : ∀ b c, ω b * ω c = algebraMap V B (β b c))
    (hs : ∀ b c, β b c = β c b) (hJ : ∀ b c d, β b c • d = β c d • b)
    (hθ : ∀ ε : 𝔪, ∃ b c, β b c = ε ∧ θ ε = ω b ⊗ₜ ω c)
    (hB : ∀ z : B, ∃ a b, z = algebraMap V B a + ω b) (z : B) (ε : 𝔪) :
    (z ⊗ₜ[V] 1) * (algebraMap V _ (ε : V) + θ ε) = (1 ⊗ₜ z) * (algebraMap V _ (ε : V) + θ ε) := by
  obtain ⟨a, f, rfl⟩ := hB z
  obtain ⟨b, c, h, h'⟩ := hθ ε
  have h0 : algebraMap V B a ⊗ₜ[V] (1 : B) = 1 ⊗ₜ algebraMap V B a := by
    rw [Algebra.algebraMap_eq_smul_one, smul_tmul]
  have h1 : (ω f ⊗ₜ[V] (1 : B)) * θ ε = (ε : V) • (1 ⊗ₜ ω f) := by
    rw [h', Algebra.TensorProduct.tmul_mul_tmul, one_mul, hβ, Algebra.algebraMap_eq_smul_one,
      smul_tmul, ← map_smul, hJ, h, map_smul, tmul_smul]
  have h2 : ((1 : B) ⊗ₜ[V] ω f) * θ ε = (ε : V) • (ω f ⊗ₜ 1) := by
    rw [h', Algebra.TensorProduct.tmul_mul_tmul, one_mul, hβ, Algebra.algebraMap_eq_smul_one,
      ← smul_tmul, ← map_smul, hJ, hs, h, map_smul, smul_tmul']
  rw [add_tmul, tmul_add, add_mul, add_mul, h0, mul_add (ω f ⊗ₜ _), mul_add (1 ⊗ₜ ω f), h1, h2,
    ← Algebra.commutes, ← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def,
    add_comm ((ε : V) • (ω f ⊗ₜ[V] (1 : B)))]

/-- In `B = V + ω J`, where `ω b · ω c = β b c` for a symmetric form `β` of rank one on `J`, let
`θ` send `β b c` to `ω b ⊗ ω c`. If `2` is a unit, half of `ε + θ ε` is an almost idempotent which
`μ` sends to `1` and which the kernel of `μ` kills. -/
theorem exists_idempotent_of_rankOne (hβ : ∀ b c, ω b * ω c = algebraMap V B (β b c))
    (hs : ∀ b c, β b c = β c b) (hJ : ∀ b c d, β b c • d = β c d • b)
    (hθ : ∀ ε : 𝔪, ∃ b c, β b c = ε ∧ θ ε = ω b ⊗ₜ ω c)
    (hB : ∀ z : B, ∃ a b, z = algebraMap V B a + ω b) (h2 : IsUnit (2 : V)) :
    ∃ e : 𝔪 →ₗ[V] B ⊗[V] B, (∀ ε δ, e ε * e δ = (ε : V) • e δ) ∧
      (∀ ε, Algebra.TensorProduct.lmul' V (e ε) = algebraMap V B ε) ∧
      ∀ x, Algebra.TensorProduct.lmul' V x = 0 → ∀ ε, x * e ε = 0 := by
  obtain ⟨w, hw⟩ := h2.exists_left_inv
  refine ⟨w • (Algebra.linearMap V _ ∘ₗ 𝔪.subtype + θ), fun ε δ => ?_, fun ε => ?_,
    fun x hx ε => ?_⟩
  · have h1 : θ ε * θ δ = algebraMap V _ ((ε : V) * δ) := by
      obtain ⟨b, c, h, h'⟩ := hθ ε
      obtain ⟨b', c', k, k'⟩ := hθ δ
      have h3 : β b b' * β c c' = (ε : V) * δ := by
        rw [← h, ← k, ← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, hs b b', hJ, map_smul,
          LinearMap.smul_apply, smul_eq_mul]
      rw [h', k', Algebra.TensorProduct.tmul_mul_tmul, hβ, hβ, ← h3,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one (β c c'), tmul_smul,
        smul_tmul', mul_comm (β b b'), map_mul, ← Algebra.smul_def]
    have h3 : (ε : V) • θ δ = (δ : V) • θ ε := by
      rw [← map_smul, ← map_smul]
      exact congrArg θ (Subtype.ext (mul_comm (ε : V) (δ : V)))
    have h4 : (algebraMap V _ (ε : V) + θ ε) * (algebraMap V _ (δ : V) + θ δ) =
        (2 : V) • (ε : V) • (algebraMap V _ (δ : V) + θ δ) := by
      rw [add_mul, mul_add, mul_add, h1, ← Algebra.smul_def, ← Algebra.smul_def,
        ← Algebra.commutes, ← Algebra.smul_def, ← h3, map_mul, ← Algebra.smul_def, smul_add,
        two_smul]
      abel
    change w • (algebraMap V _ (ε : V) + θ ε) * w • (algebraMap V _ (δ : V) + θ δ) =
      (ε : V) • w • (algebraMap V _ (δ : V) + θ δ)
    rw [smul_mul_smul_comm, h4, smul_smul, mul_assoc, hw, mul_one, smul_comm]
  · obtain ⟨b, c, h, h'⟩ := hθ ε
    change Algebra.TensorProduct.lmul' V (w • (algebraMap V _ (ε : V) + θ ε)) = _
    rw [h', map_smul, map_add, Algebra.TensorProduct.lmul'_apply_tmul, hβ, h, AlgHom.commutes,
      ← two_smul V, smul_smul, hw, one_smul]
  · change x * w • (algebraMap V _ (ε : V) + θ ε) = 0
    rw [mul_smul_comm, mul_eq_zero_of_lmul'_eq_zero (fun z => tmul_one_mul_eq hβ hs hJ hθ hB z ε) hx,
      smul_zero]

end RankOne

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0}

/-- If the values below `1` come arbitrarily close to `1`, there is a value between any two positive
numbers. -/
theorem exists_le_valuation_le (hv : ∀ r : ℝ≥0, r < 1 → ∃ x : K, r < v x ∧ v x < 1) {r s : ℝ≥0}
    (hr : 0 < r) (hrs : r < s) : ∃ x : K, r ≤ v x ∧ v x ≤ s := by
  have hs : 0 < s := hr.trans hrs
  obtain ⟨x, hx, hx1⟩ := hv (r / s) ((div_lt_one hs).2 hrs)
  have hx0 : 0 < v x := (div_pos hr hs).trans hx
  obtain ⟨n, hn, hn'⟩ := exists_mem_Ico_zpow hs ((one_lt_inv₀ hx0).2 hx1)
  refine ⟨x⁻¹ ^ n, ?_, ?_⟩
  · rw [map_zpow₀, map_inv₀]
    rw [zpow_add_one₀ (inv_ne_zero hx0.ne'), ← div_eq_mul_inv, lt_div_iff₀ hx0] at hn'
    refine le_trans ?_ hn'.le
    rw [div_lt_iff₀ hs, mul_comm] at hx
    exact hx.le
  · rw [map_zpow₀, map_inv₀]
    exact hn

/-- The maximal ideal of the integers consists of the elements of value below `1`. -/
theorem mem_maximalIdeal_iff {x : v.integer} :
    x ∈ IsLocalRing.maximalIdeal v.integer ↔ v (x : K) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    (Valuation.integer.integers v).isUnit_iff_valuation_eq_one, lt_iff_le_and_ne]
  exact (and_iff_right x.2).symm

/-- If the value group is dense, the maximal ideal of the integers is idempotent. -/
theorem isIdempotentElem_maximalIdeal (hv : ∀ r : ℝ≥0, r < 1 → ∃ x : K, r < v x ∧ v x < 1) :
    IsIdempotentElem (IsLocalRing.maximalIdeal v.integer) := by
  refine le_antisymm Ideal.mul_le_right fun x hx => ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · exact zero_mem _
  have hx1 := mem_maximalIdeal_iff.1 hx
  have hvx : 0 < v (x : K) := zero_lt_iff.2 ((v.ne_zero_iff).2 (Subtype.coe_ne_coe.2 hx0))
  obtain ⟨y, hy, hy1⟩ := hv _ hx1
  have hy0 : 0 < v y := hvx.trans hy
  have hxy : v ((x : K) * y⁻¹) < 1 := by
    rw [map_mul, map_inv₀, ← div_eq_mul_inv, div_lt_one hy0]
    exact hy
  have : x = ⟨(x : K) * y⁻¹, hxy.le⟩ * ⟨y, hy1.le⟩ := Subtype.ext
    (inv_mul_cancel_right₀ ((v.ne_zero_iff).1 hy0.ne') (x : K)).symm
  rw [this]
  exact Ideal.mul_mem_mul (mem_maximalIdeal_iff.2 hxy) (mem_maximalIdeal_iff.2 hy1)

/-- A torsion-free module over the integers of a valued field is flat. -/
theorem flat_integer (M : Type*) [AddCommGroup M] [Module v.integer M]
    [Module.IsTorsionFree v.integer M] : Module.Flat v.integer M :=
  Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2
    (Submodule.isTorsionFree_iff_torsion_eq_bot.1 inferInstance)

variable (v) in
/-- The elements `b` of `K` with `v (b² π) ≤ 1`, as a module over the integers. -/
def rootIdeal (π : K) : Submodule v.integer K where
  carrier := {b | v (b ^ 2 * π) ≤ 1}
  zero_mem' := by simp
  add_mem' {b c} hb hc := by
    simp only [Set.mem_ofPred_eq, map_mul, map_pow] at hb hc ⊢
    refine (mul_le_mul_left (pow_le_pow_left₀ zero_le (v.map_add b c) 2) (v π)).trans ?_
    rcases le_total (v b) (v c) with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  smul_mem' a b hb := by
    simp only [Set.mem_ofPred_eq, map_mul, map_pow] at hb ⊢
    rw [Subring.smul_def, smul_eq_mul, map_mul, mul_pow, mul_assoc]
    exact mul_le_one₀ (pow_le_one₀ zero_le a.2) zero_le hb

theorem mem_rootIdeal {π b : K} : b ∈ rootIdeal v π ↔ v (b ^ 2 * π) ≤ 1 := Iff.rfl

/-- The product of `π` with two elements of `rootIdeal v π` is an integer. -/
theorem valuation_mul_mul_le {π b c : K} (hb : b ∈ rootIdeal v π) (hc : c ∈ rootIdeal v π) :
    v (b * c * π) ≤ 1 := by
  rw [mem_rootIdeal] at hb hc
  have h : v (b * c * π) ^ 2 ≤ 1 := by
    rw [← map_pow, show (b * c * π) ^ 2 = b ^ 2 * π * (c ^ 2 * π) by ring, map_mul]
    exact mul_le_one₀ hb zero_le hc
  exact (pow_le_one_iff_of_nonneg zero_le two_ne_zero).1 h

/-- If the value group is dense, every non-unit of the integers is `π` times a product of two
elements of `rootIdeal v π`. -/
theorem exists_mul_mul_eq (hv : ∀ r : ℝ≥0, r < 1 → ∃ x : K, r < v x ∧ v x < 1) {π : K} (hπ : π ≠ 0)
    {ε : v.integer} (hε : ε ∈ IsLocalRing.maximalIdeal v.integer) :
    ∃ b ∈ rootIdeal v π, ∃ c ∈ rootIdeal v π, b * c * π = ε := by
  rcases eq_or_ne ε 0 with rfl | hε0
  · exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  have hε1 := mem_maximalIdeal_iff.1 hε
  have hvε : 0 < v (ε : K) := zero_lt_iff.2 ((v.ne_zero_iff).2 (Subtype.coe_ne_coe.2 hε0))
  have hvπ : 0 < v π := zero_lt_iff.2 ((v.ne_zero_iff).2 hπ)
  obtain ⟨b, hb, hb'⟩ := exists_le_valuation_le hv (r := NNReal.sqrt (v (ε : K) / v π))
    (s := NNReal.sqrt (1 / v π)) (NNReal.sqrt_pos.2 (div_pos hvε hvπ))
    (NNReal.sqrt_lt_sqrt.2 (div_lt_div_of_pos_right hε1 hvπ))
  have hb0 : b ≠ 0 := (v.ne_zero_iff).1 ((NNReal.sqrt_pos.2 (div_pos hvε hvπ)).trans_le hb).ne'
  have hvb : 0 < v b := zero_lt_iff.2 ((v.ne_zero_iff).2 hb0)
  rw [NNReal.sqrt_le_iff_le_sq, div_le_iff₀ hvπ] at hb
  rw [NNReal.le_sqrt_iff_sq_le, le_div_iff₀ hvπ] at hb'
  refine ⟨b, ?_, ε * (b * π)⁻¹, ?_, by field_simp⟩
  · rwa [mem_rootIdeal, map_mul, map_pow]
  · rw [mem_rootIdeal, show ((ε : K) * (b * π)⁻¹) ^ 2 * π = ε * (ε * (b ^ 2 * π)⁻¹) by field_simp,
      map_mul]
    refine mul_le_one₀ ε.2 zero_le ?_
    rw [map_mul, map_inv₀, map_mul, map_pow, ← div_eq_mul_inv,
      div_le_one (mul_pos (pow_pos hvb 2) hvπ)]
    exact hb

variable (v) in
/-- The integers of the quadratic extension of `K` by a square root `ω` of `π`: the `a + b ω` with
`v a ≤ 1` and `v (b² π) ≤ 1`. -/
noncomputable def quadraticIntegers (π : K) : Subalgebra v.integer (QuadraticAlgebra K π 0) where
  carrier := {z | v z.re ≤ 1 ∧ z.im ∈ rootIdeal v π}
  mul_mem' {z w} hz hw := by
    refine ⟨(v.map_add _ _).trans (max_le ?_ ?_), add_mem (add_mem ?_ ?_) ?_⟩
    · rw [map_mul]
      exact mul_le_one₀ hz.1 zero_le hw.1
    · rw [mul_assoc, mul_comm]
      exact valuation_mul_mul_le hz.2 hw.2
    · exact (rootIdeal v π).smul_mem ⟨z.re, hz.1⟩ hw.2
    · rw [mul_comm]
      exact (rootIdeal v π).smul_mem ⟨w.re, hw.1⟩ hz.2
    · simp
  add_mem' {z w} hz hw := ⟨(v.map_add _ _).trans (max_le hz.1 hw.1), add_mem hz.2 hw.2⟩
  algebraMap_mem' a := ⟨a.2, zero_mem _⟩

/-- The element `b ω` of the integers, for `b` in `rootIdeal v π`. -/
noncomputable def rootMul (π : K) : rootIdeal v π →ₗ[v.integer] quadraticIntegers v π where
  toFun b := ⟨⟨0, b⟩, by simp, b.2⟩
  map_add' b c := Subtype.ext (QuadraticAlgebra.ext (zero_add 0).symm rfl)
  map_smul' a b := Subtype.ext (QuadraticAlgebra.ext (smul_zero a).symm rfl)

/-- The product of `b ω` and `c ω` is `b c π`. -/
theorem rootMul_mul_rootMul {π : K} (b c : rootIdeal v π) :
    rootMul π b * rootMul π c = algebraMap v.integer (quadraticIntegers v π)
      ⟨b * c * π, valuation_mul_mul_le b.2 c.2⟩ := by
  refine Subtype.ext (QuadraticAlgebra.ext ?_ ?_)
  · change 0 * 0 + π * (b : K) * (c : K) = b * c * π
    ring
  · change 0 * (c : K) + (b : K) * 0 + 0 * (b : K) * (c : K) = 0
    ring

/-- Every element of the integers is `a + b ω`. -/
theorem eq_add_rootMul {π : K} (z : quadraticIntegers v π) :
    ∃ (a : v.integer) (b : rootIdeal v π), z = algebraMap _ _ a + rootMul π b :=
  ⟨⟨_, z.2.1⟩, ⟨_, z.2.2⟩, Subtype.ext (QuadraticAlgebra.ext (add_zero _).symm (zero_add _).symm)⟩

/-- Of two elements of `rootIdeal v π`, the one of smaller value is a multiple of the other one. -/
theorem exists_common_factor {π : K} (b b' : rootIdeal v π) :
    ∃ (d : rootIdeal v π) (u u' : v.integer), b = u • d ∧ b' = u' • d := by
  have key : ∀ b b' : rootIdeal v π, v (b : K) ≤ v (b' : K) → ∃ u : v.integer, b = u • b' :=
    fun b b' h => by
      rcases eq_or_ne (b' : K) 0 with h0 | h0
      · refine ⟨0, Subtype.ext ?_⟩
        rw [zero_smul]
        exact (v.zero_iff).1 (le_antisymm (h.trans (by rw [h0, map_zero])) zero_le)
      · refine ⟨⟨(b : K) * (b' : K)⁻¹, ?_⟩, Subtype.ext (inv_mul_cancel_right₀ h0 (b : K)).symm⟩
        rw [Valuation.mem_integer_iff, map_mul, map_inv₀, ← div_eq_mul_inv]
        exact div_le_one_of_le₀ h zero_le
  rcases le_total (v (b : K)) (v (b' : K)) with h | h
  · obtain ⟨u, hu⟩ := key b b' h
    exact ⟨b', u, 1, hu, (one_smul _ _).symm⟩
  · obtain ⟨u, hu⟩ := key b' b h
    exact ⟨b, 1, u, (one_smul _ _).symm, hu⟩

/-- The element `b ω ⊗ c ω` only depends on `b c`. -/
theorem rootMul_tmul_rootMul_eq {π : K} {b c b' c' : rootIdeal v π} (h : (b : K) * c = b' * c') :
    rootMul π b ⊗ₜ[v.integer] rootMul π c = rootMul π b' ⊗ₜ rootMul π c' := by
  obtain ⟨d, u, u', rfl, rfl⟩ := exists_common_factor b b'
  rcases eq_or_ne (d : K) 0 with h0 | h0
  · rw [show d = 0 from Subtype.ext h0, smul_zero, smul_zero, map_zero, zero_tmul, zero_tmul]
  · have h1 : u • c = u' • c' := Subtype.ext (by
      change (u : K) * (c : K) = (u' : K) * (c' : K)
      have h2 : (u : K) * d * c = u' * d * c' := h
      refine mul_left_cancel₀ h0 ?_
      linear_combination h2)
    rw [map_smul, map_smul, smul_tmul, smul_tmul, ← map_smul, ← map_smul, h1]

/-- The almost element of the tensor square that sends `b c π` to `b ω ⊗ c ω`. -/
theorem exists_rootTensor (hv : ∀ r : ℝ≥0, r < 1 → ∃ x : K, r < v x ∧ v x < 1) {π : K}
    (hπ : π ≠ 0) :
    ∃ θ : IsLocalRing.maximalIdeal v.integer →ₗ[v.integer]
        quadraticIntegers v π ⊗[v.integer] quadraticIntegers v π,
      ∀ (ε : IsLocalRing.maximalIdeal v.integer) (b c : rootIdeal v π),
        (b : K) * c * π = (ε : v.integer) → θ ε = rootMul π b ⊗ₜ rootMul π c := by
  have H : ∀ ε : IsLocalRing.maximalIdeal v.integer, ∃ b c : rootIdeal v π,
      (b : K) * c * π = (ε : v.integer) := fun ε => by
    obtain ⟨b, hb, c, hc, h⟩ := exists_mul_mul_eq hv hπ ε.2
    exact ⟨⟨b, hb⟩, ⟨c, hc⟩, h⟩
  choose b c h using H
  have key : ∀ (ε : IsLocalRing.maximalIdeal v.integer) (b' c' : rootIdeal v π),
      (b' : K) * c' * π = (ε : v.integer) →
        rootMul π (b ε) ⊗ₜ[v.integer] rootMul π (c ε) = rootMul π b' ⊗ₜ rootMul π c' :=
    fun ε b' c' h' => rootMul_tmul_rootMul_eq (mul_right_cancel₀ hπ ((h ε).trans h'.symm))
  refine ⟨{ toFun := fun ε => rootMul π (b ε) ⊗ₜ rootMul π (c ε)
            map_add' := fun ε δ => ?_
            map_smul' := fun a ε => ?_ }, fun ε b' c' h' => key ε b' c' h'⟩
  · obtain ⟨d, u, u', hu, hu'⟩ := exists_common_factor (b ε) (b δ)
    rw [key (ε + δ) d (u • c ε + u' • c δ), map_add, tmul_add, map_smul, map_smul, ← smul_tmul,
      ← smul_tmul, ← map_smul, ← map_smul, ← hu, ← hu']
    have h1 := h ε
    have h2 := h δ
    rw [hu] at h1
    rw [hu'] at h2
    change (d : K) * ((u : K) * c ε + u' * c δ) * π = (ε : v.integer) + (δ : v.integer)
    rw [← h1, ← h2]
    change _ = (u : K) * d * c ε * π + u' * d * c δ * π
    ring
  · rw [key (a • ε) (a • b ε) (c ε), map_smul, smul_tmul', RingHom.id_apply]
    change (a : K) * b ε * c ε * π = (a : K) * (ε : v.integer)
    rw [← h ε]
    ring

/-- The integers `V` of a field with a dense rank one valuation in which `2` is a unit, and the
integers `B` of a quadratic extension: the tensor square of `B` has an almost element `e` with
`e² = e` and `μ(e) = 1` for the multiplication `μ`, and the kernel of `μ` kills `e`. -/
theorem exists_almostIdempotent (hv : ∀ r : ℝ≥0, r < 1 → ∃ x : K, r < v x ∧ v x < 1) {π : K}
    (hπ : π ≠ 0) (h2 : IsUnit (2 : v.integer)) :
    ∃ e : IsLocalRing.maximalIdeal v.integer →ₗ[v.integer]
        quadraticIntegers v π ⊗[v.integer] quadraticIntegers v π,
      (∀ ε δ, e ε * e δ = (ε : v.integer) • e δ) ∧
      (∀ ε, Algebra.TensorProduct.lmul' v.integer (e ε) = algebraMap _ _ (ε : v.integer)) ∧
      ∀ x, Algebra.TensorProduct.lmul' v.integer x = 0 → ∀ ε, x * e ε = 0 := by
  obtain ⟨θ, hθ⟩ := exists_rootTensor hv hπ
  let β : rootIdeal v π →ₗ[v.integer] rootIdeal v π →ₗ[v.integer] v.integer :=
    LinearMap.mk₂ v.integer (fun b c => ⟨b * c * π, valuation_mul_mul_le b.2 c.2⟩)
      (fun b b' c => Subtype.ext (by
        change ((b : K) + b') * c * π = b * c * π + b' * c * π
        ring))
      (fun a b c => Subtype.ext (by
        change (a : K) * b * c * π = a * (b * c * π)
        ring))
      (fun b c c' => Subtype.ext (by
        change (b : K) * (c + c') * π = b * c * π + b * c' * π
        ring))
      fun a b c => Subtype.ext (by
        change (b : K) * (a * c) * π = a * (b * c * π)
        ring)
  refine exists_idempotent_of_rankOne (ω := rootMul π) (β := β) (θ := θ) rootMul_mul_rootMul
    (fun b c => Subtype.ext ?_) (fun b c d => Subtype.ext ?_) (fun ε => ?_) eq_add_rootMul h2
  · change (b : K) * c * π = c * b * π
    ring
  · change (b : K) * c * π * d = c * d * π * b
    ring
  · obtain ⟨b, hb, c, hc, h⟩ := exists_mul_mul_eq hv hπ ε.2
    exact ⟨⟨b, hb⟩, ⟨c, hc⟩, Subtype.ext h, hθ ε ⟨b, hb⟩ ⟨c, hc⟩ h⟩

/-- The integers of a quadratic extension are torsion-free over the integers of `K`. -/
instance isTorsionFree_quadraticIntegers (π : K) :
    Module.IsTorsionFree v.integer (quadraticIntegers v π) := by
  infer_instance

/-- Up to any element `ε` of the maximal ideal, the integers of a quadratic extension are free of
rank two. -/
theorem exists_free_quadraticIntegers (hv : ∀ r : ℝ≥0, r < 1 → ∃ x : K, r < v x ∧ v x < 1) {π : K}
    (hπ : π ≠ 0) {ε : v.integer} (hε : ε ∈ IsLocalRing.maximalIdeal v.integer) :
    ∃ f : (v.integer × v.integer) →ₗ[v.integer] quadraticIntegers v π,
      (∀ x, f x = 0 → ε • x = 0) ∧ ∀ y, ∃ x, f x = ε • y := by
  obtain ⟨b, hb, c, hc, h⟩ := exists_mul_mul_eq hv hπ hε
  refine ⟨(Algebra.linearMap _ _).coprod (LinearMap.toSpanSingleton _ _ (rootMul π ⟨b, hb⟩)),
    fun x hx => ?_, fun y => ?_⟩
  · have hx' : algebraMap v.integer (quadraticIntegers v π) x.1 + rootMul π (x.2 • ⟨b, hb⟩) = 0 := by
      rw [map_smul]
      exact hx
    have h1 : (x.1 : K) + 0 = 0 := congrArg (fun z => QuadraticAlgebra.re (Subtype.val z)) hx'
    have h2 : 0 + (x.2 : K) * b = 0 := congrArg (fun z => QuadraticAlgebra.im (Subtype.val z)) hx'
    rw [add_zero] at h1
    rw [zero_add] at h2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (ε : K) * x.1 = 0
      rw [h1, mul_zero]
    · change (ε : K) * x.2 = 0
      rw [← h]
      linear_combination c * π * h2
  · obtain ⟨a, f, rfl⟩ := eq_add_rootMul y
    refine ⟨(ε * a, ⟨f * c * π, valuation_mul_mul_le f.2 hc⟩),
      Subtype.ext (QuadraticAlgebra.ext ?_ ?_)⟩
    · change (ε : K) * a + f * c * π * 0 = ε * (a + 0)
      ring
    · change 0 + (f : K) * c * π * b = ε * (0 + f)
      rw [← h]
      ring

end ComplementaryLemmas.Almost
