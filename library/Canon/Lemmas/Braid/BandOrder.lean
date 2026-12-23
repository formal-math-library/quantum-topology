import Canon.Lemmas.Braid.DualGarside

/-!
# The two-sided order of Birman, Ko and Lee and the prefix order

Birman, Ko and Lee compare two braids `V` and `W` by asking for products `P₁`, `P₂` of band
generators with `W = P₁ * V * P₂`. Since conjugation by a power of `δ` preserves the products
of band generators, comparing with a power of `δ` in this two-sided sense is the same as
comparing in the prefix order: a factor on the left of `δ ^ u` can be moved to its right.

## Main results

* `Braid.dualGarside_zpow_conj_mem`: conjugation by an integer power of `δ` preserves the
  products of band generators.
* `Braid.exists_eq_mul_dualGarside_zpow_mul_iff`: `W = P₁ * δ ^ u * P₂` for products `P₁`, `P₂`
  of band generators exactly when `(δ ^ u)⁻¹ * W` is such a product.
* `Braid.exists_dualGarside_zpow_eq_mul_mul_iff`: `δ ^ v = P₁ * W * P₂` for products `P₁`, `P₂`
  of band generators exactly when `W⁻¹ * δ ^ v` is such a product.
-/

namespace Braid

open BraidGroup

variable {n : ℕ}

/-- Conjugation by a power of `δ` preserves the products of band generators. -/
theorem dualGarside_pow_conj_mem (j : ℕ) {q : BraidGroup n} (hq : q ∈ bandSubmonoid n) :
    dualGarside n ^ j * q * (dualGarside n ^ j)⁻¹ ∈ bandSubmonoid n := by
  induction j with
  | zero => simpa using hq
  | succ j ih =>
    have h := DualGarside.dualGarside_conj_mem ih
    have e : dualGarside n ^ (j + 1) * q * (dualGarside n ^ (j + 1))⁻¹ =
        dualGarside n * (dualGarside n ^ j * q * (dualGarside n ^ j)⁻¹) * (dualGarside n)⁻¹ := by
      rw [pow_succ']
      group
    rw [e]
    exact h

/-- Conjugation by the inverse of a power of `δ` preserves the products of band generators. -/
theorem dualGarside_pow_inv_conj_mem (j : ℕ) {q : BraidGroup n} (hq : q ∈ bandSubmonoid n) :
    (dualGarside n ^ j)⁻¹ * q * dualGarside n ^ j ∈ bandSubmonoid n := by
  induction j with
  | zero => simpa using hq
  | succ j ih =>
    have h := DualGarside.dualGarside_inv_conj_mem ih
    have e : (dualGarside n ^ (j + 1))⁻¹ * q * dualGarside n ^ (j + 1) =
        (dualGarside n)⁻¹ * ((dualGarside n ^ j)⁻¹ * q * dualGarside n ^ j) * dualGarside n := by
      rw [pow_succ']
      group
    rw [e]
    exact h

/-- Conjugation by an integer power of `δ` preserves the products of band generators. -/
theorem dualGarside_zpow_conj_mem (k : ℤ) {q : BraidGroup n} (hq : q ∈ bandSubmonoid n) :
    dualGarside n ^ k * q * (dualGarside n ^ k)⁻¹ ∈ bandSubmonoid n := by
  cases k with
  | ofNat j => simpa using dualGarside_pow_conj_mem j hq
  | negSucc j =>
    have h := dualGarside_pow_inv_conj_mem (j + 1) hq
    simpa [zpow_negSucc] using h

/-- A braid is `P₁ * δ ^ u * P₂` for products `P₁`, `P₂` of band generators exactly when
`(δ ^ u)⁻¹ * W` is a product of band generators: the two-sided comparison of `δ ^ u` with `W`
is the comparison in the prefix order. -/
theorem exists_eq_mul_dualGarside_zpow_mul_iff {W : BraidGroup n} {u : ℤ} :
    (∃ P₁ ∈ bandSubmonoid n, ∃ P₂ ∈ bandSubmonoid n, W = P₁ * dualGarside n ^ u * P₂) ↔
      (dualGarside n ^ u)⁻¹ * W ∈ bandSubmonoid n := by
  constructor
  · rintro ⟨P₁, h₁, P₂, h₂, rfl⟩
    have h := (bandSubmonoid n).mul_mem (dualGarside_zpow_conj_mem (-u) h₁) h₂
    have e : (dualGarside n ^ u)⁻¹ * (P₁ * dualGarside n ^ u * P₂) =
        dualGarside n ^ (-u) * P₁ * (dualGarside n ^ (-u))⁻¹ * P₂ := by
      rw [zpow_neg]
      group
    rw [e]
    exact h
  · intro h
    exact ⟨1, one_mem _, _, h, by group⟩

/-- A power `δ ^ v` is `P₁ * W * P₂` for products `P₁`, `P₂` of band generators exactly when
`W⁻¹ * δ ^ v` is a product of band generators: the two-sided comparison of `W` with `δ ^ v` is
the comparison in the prefix order. -/
theorem exists_dualGarside_zpow_eq_mul_mul_iff {W : BraidGroup n} {v : ℤ} :
    (∃ P₁ ∈ bandSubmonoid n, ∃ P₂ ∈ bandSubmonoid n, dualGarside n ^ v = P₁ * W * P₂) ↔
      W⁻¹ * dualGarside n ^ v ∈ bandSubmonoid n := by
  constructor
  · rintro ⟨P₁, h₁, P₂, h₂, e⟩
    have h := (bandSubmonoid n).mul_mem h₂ (dualGarside_zpow_conj_mem (-v) h₁)
    have e' : W⁻¹ * dualGarside n ^ v =
        P₂ * (dualGarside n ^ (-v) * P₁ * (dualGarside n ^ (-v))⁻¹) := by
      have hW : W = P₁⁻¹ * dualGarside n ^ v * P₂⁻¹ := by
        rw [e]
        group
      rw [hW, zpow_neg]
      group
    rw [e']
    exact h
  · intro h
    exact ⟨1, one_mem _, _, h, by group⟩

end Braid
