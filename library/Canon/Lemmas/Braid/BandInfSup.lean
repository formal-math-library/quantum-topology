import Canon.Lemmas.Braid.BandOrder
import Canon.Lemmas.Braid.DualGarsideValues
import Canon.Lemmas.Braid.TetrahedralModel
import Canon.Lemmas.Garside.SummitValues

/-!
# The two-sided comparison of braids, and infimum and supremum in its terms

Two braids `V`, `W` are compared by Birman, Ko and Lee through products `P₁`, `P₂` of band
generators with `W = P₁ * V * P₂`. The exponent sum makes this comparison antisymmetric, and
inversion reverses it. For the band generators and `δ` the infimum and the supremum of the
general theory, which allow a factor on the right only, are the greatest `u` and the least `v`
with `δ ^ u` below and `δ ^ v` above the braid in the two-sided sense.

## Main results

* `Braid.eq_of_eq_mul_mul_of_eq_mul_mul`: the two-sided comparison is antisymmetric.
* `Braid.sSup_two_sided_eq_inf`, `Braid.sInf_two_sided_eq_sup`: the infimum and the supremum
  for the band generators in two-sided form.
* `Braid.dualGarside_zpow_inv_mul_zpow_mem_iff`: `δ ^ u` is below `δ ^ v` exactly when `u ≤ v`.
* `Braid.σ_one_inv_mul_σ_zero_mul_σ_one_notMem`: on three strands `σ 1` is below `σ 0 * σ 1` in
  the two-sided sense, but `(σ 1)⁻¹ * (σ 0 * σ 1)` is not a product of band generators.
-/

namespace Braid

open Garside Garside.Summit BraidGroup DualThree

variable {n : ℕ}

/-- The two-sided comparison of braids is antisymmetric: if `W = P₁ * V * P₂` and
`V = Q₁ * W * Q₂` for products `P₁`, `P₂`, `Q₁`, `Q₂` of band generators, then `V = W`. -/
theorem eq_of_eq_mul_mul_of_eq_mul_mul {V W P₁ P₂ Q₁ Q₂ : BraidGroup n}
    (hP₁ : P₁ ∈ bandSubmonoid n) (hP₂ : P₂ ∈ bandSubmonoid n) (hQ₁ : Q₁ ∈ bandSubmonoid n)
    (hQ₂ : Q₂ ∈ bandSubmonoid n) (hW : W = P₁ * V * P₂) (hV : V = Q₁ * W * Q₂) : V = W := by
  have e1 := congrArg (fun x => Multiplicative.toAdd (exponentSum n x)) hW
  have e2 := congrArg (fun x => Multiplicative.toAdd (exponentSum n x)) hV
  simp only [toAdd_exponentSum_mul] at e1 e2
  have p1 := DualGarside.toAdd_exponentSum_nonneg hP₁
  have p2 := DualGarside.toAdd_exponentSum_nonneg hP₂
  have q1 := DualGarside.toAdd_exponentSum_nonneg hQ₁
  have q2 := DualGarside.toAdd_exponentSum_nonneg hQ₂
  have h1 : P₁ = 1 := DualGarside.eq_one_of_exponentSum_eq_zero hP₁ (by linarith)
  have h2 : P₂ = 1 := DualGarside.eq_one_of_exponentSum_eq_zero hP₂ (by linarith)
  rw [hW, h1, h2, one_mul, mul_one]

/-- Inversion reverses the two-sided comparison of braids. -/
theorem exists_inv_eq_mul_inv_mul_iff {V W : BraidGroup n} :
    (∃ P₁ ∈ bandSubmonoid n, ∃ P₂ ∈ bandSubmonoid n, V⁻¹ = P₁ * W⁻¹ * P₂) ↔
      ∃ P₁ ∈ bandSubmonoid n, ∃ P₂ ∈ bandSubmonoid n, W = P₁ * V * P₂ := by
  constructor
  · rintro ⟨P₁, h₁, P₂, h₂, e⟩
    refine ⟨P₂, h₂, P₁, h₁, ?_⟩
    have e' : V = P₂⁻¹ * W * P₁⁻¹ := by
      rw [← inv_inv V, e]
      group
    rw [e']
    group
  · rintro ⟨P₁, h₁, P₂, h₂, e⟩
    refine ⟨P₂, h₂, P₁, h₁, ?_⟩
    rw [e]
    group

/-- For the band generators and `δ`, the infimum of a braid `W` is the supremum of the set of
integers `u` such that `W = P₁ * δ ^ u * P₂` for products `P₁`, `P₂` of band generators. -/
theorem sSup_two_sided_eq_inf (W : BraidGroup n) :
    sSup {u : ℤ | ∃ P₁ ∈ bandSubmonoid n, ∃ P₂ ∈ bandSubmonoid n,
      W = P₁ * dualGarside n ^ u * P₂} = Garside.inf (bandGenerators n) (dualGarside n) W := by
  have e : {u : ℤ | ∃ P₁ ∈ bandSubmonoid n, ∃ P₂ ∈ bandSubmonoid n,
      W = P₁ * dualGarside n ^ u * P₂} =
      {u : ℤ | (dualGarside n ^ u)⁻¹ * W ∈ Submonoid.closure (bandGenerators n)} :=
    Set.ext fun u => exists_eq_mul_dualGarside_zpow_mul_iff
  rw [e]
  rfl

/-- For the band generators and `δ`, the supremum of a braid `W` is the infimum of the set of
integers `v` such that `δ ^ v = P₁ * W * P₂` for products `P₁`, `P₂` of band generators. -/
theorem sInf_two_sided_eq_sup (W : BraidGroup n) :
    sInf {v : ℤ | ∃ P₁ ∈ bandSubmonoid n, ∃ P₂ ∈ bandSubmonoid n,
      dualGarside n ^ v = P₁ * W * P₂} = Garside.sup (bandGenerators n) (dualGarside n) W := by
  have e : {v : ℤ | ∃ P₁ ∈ bandSubmonoid n, ∃ P₂ ∈ bandSubmonoid n,
      dualGarside n ^ v = P₁ * W * P₂} =
      {v : ℤ | W⁻¹ * dualGarside n ^ v ∈ Submonoid.closure (bandGenerators n)} :=
    Set.ext fun v => exists_dualGarside_zpow_eq_mul_mul_iff
  rw [e]
  rfl

/-- On at least two strands `(δ ^ u)⁻¹ * δ ^ v` is a product of band generators exactly when
`u ≤ v`. -/
theorem dualGarside_zpow_inv_mul_zpow_mem_iff (hn : 2 ≤ n) {u v : ℤ} :
    (dualGarside n ^ u)⁻¹ * dualGarside n ^ v ∈ bandSubmonoid n ↔ u ≤ v := by
  have h := dualSummitHyp n hn
  have e : (dualGarside n ^ u)⁻¹ * dualGarside n ^ v = dualGarside n ^ (v - u) := by
    rw [zpow_sub]
    group
  rw [e]
  constructor
  · intro hm
    by_contra hlt
    refine notMem_bandSubmonoid_of_exponentSum_neg ?_ hm
    rw [toAdd_exponentSum_dualGarside_zpow]
    have hpos : (0 : ℤ) < ((n - 1 : ℕ) : ℤ) := by
      have : 0 < n - 1 := by omega
      exact_mod_cast this
    have : v - u < 0 := by omega
    exact mul_neg_of_neg_of_pos this hpos
  · intro hle
    exact h.zpow_mem (by omega)

/-- On three strands `(σ 1)⁻¹ * (σ 0 * σ 1)` is not a product of band generators, although
`σ 0 * σ 1` is `σ 0` times `σ 1`: the two-sided comparison is not the prefix order. -/
theorem σ_one_inv_mul_σ_zero_mul_σ_one_notMem :
    ((σ 1 : BraidGroup 3))⁻¹ * (σ 0 * σ 1) ∉ bandSubmonoid 3 := by
  intro hm
  have hb : (σ 0 : BraidGroup 3) * σ 1 * σ 0 = σ 1 * σ 0 * σ 1 :=
    σ_braid (i := (0 : Fin (3 - 1))) (j := (1 : Fin (3 - 1))) rfl
  have k : ((σ 1 : BraidGroup 3))⁻¹ * (σ 0 * σ 1) = σ 0 * σ 1 * (σ 0)⁻¹ :=
    calc ((σ 1 : BraidGroup 3))⁻¹ * (σ 0 * σ 1)
        = (σ 1)⁻¹ * (σ 0 * σ 1 * σ 0) * (σ 0)⁻¹ := by group
      _ = (σ 1)⁻¹ * (σ 1 * σ 0 * σ 1) * (σ 0)⁻¹ := by rw [hb]
      _ = σ 0 * σ 1 * (σ 0)⁻¹ := by group
  have he : Multiplicative.toAdd (exponentSum 3 (((σ 1 : BraidGroup 3))⁻¹ * (σ 0 * σ 1))) = 1 := by
    simp only [toAdd_exponentSum_mul, toAdd_exponentSum_inv, toAdd_exponentSum_σ]
    norm_num
  have hg := mem_bandGenerators_of_exponentSum_eq_one hm he
  rw [bandGenerators_three_eq] at hg
  rcases hg with h | h | h
  · exact σ_zero_mul_σ_one_ne (by
      have := congrArg (fun x => (σ 1 : BraidGroup 3) * x) h
      simpa [mul_assoc] using this)
  · exact σ_zero_ne_σ_one (by
      have := congrArg (fun x => (σ 1 : BraidGroup 3) * x * (σ 1)⁻¹) h
      simpa [mul_assoc] using this)
  · rw [k, band_two_zero] at h
    exact σ_one_conj_ne_σ_zero_conj h.symm

end Braid
