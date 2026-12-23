/-
The anomaly of a comparison of surgery formulas.
-/
import Canon.ReshetikhinTuraev.GraphTQFT

/-!
# Surgery factors of two theories

Let `C'` have as square root of its dimension that of `C` divided by `c`, as `C_A` has for
`c = φ⁴ tr ψ⁴`.  If also its Gauss sum is that of `C` divided by `c`, its surgery factor is that
of `C` times `c ^ (m + 1)`.  Conversely the Gauss sums are so related as soon as the latter
factors give the same number at two presentations whose signatures differ by one.

## Main results

* `FieldTheoryResults.Orbifold.pow_mul_surgeryFactor`: the factors differ by a power of the anomaly ratio.
* `FieldTheoryResults.Orbifold.gaussSum_mul_eq_of_signatures`: the ratio is one.
* `FieldTheoryResults.Orbifold.surgeryFactor_div`: the factors in the absence of a ratio.
-/

open CategoryTheory MonoidalCategory ReshetikhinTuraev

universe w v u v' u'

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [BraidedCategory C']
  [RightRigidCategory C'] [Preadditive C'] [Linear k C'] {θ' : 𝟭 C' ≅ 𝟭 C'} {r c : k}

/-- The surgery factors differ by a power of `Δ / (c Δ')`. -/
theorem pow_mul_surgeryFactor (hc : c ≠ 0) (hg' : TensorCat.gaussSum k θ' (-1) ≠ 0) (σ : ℤ)
    (m : ℕ) : c ^ (m + 1) * surgeryFactor k θ r σ m =
      (TensorCat.gaussSum k θ (-1) / (TensorCat.gaussSum k θ' (-1) * c)) ^ σ *
        surgeryFactor k θ' (r / c) σ m := by
  unfold surgeryFactor
  generalize TensorCat.gaussSum k θ (-1) = g
  generalize hgd : TensorCat.gaussSum k θ' (-1) = g' at hg' ⊢
  have h : c ^ (m + 1) = c ^ (-σ) * (c ^ (-σ - (m : ℤ) - 1))⁻¹ := by
    rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ hc]
    exact congrArg (c ^ ·) (by push_cast; ring)
  rw [h, div_zpow, div_zpow, mul_zpow, zpow_neg]
  field_simp [zpow_ne_zero σ hg', zpow_ne_zero σ hc, zpow_ne_zero (-σ - (m : ℤ) - 1) hc]

/-- **The anomaly from two presentations**: if the weighted factors of `C` give one number at two
presentations with signatures differing by one at which those of `C'` give one number, not zero,
then `Δ' c = Δ`. -/
theorem gaussSum_mul_eq_of_signatures (hc : c ≠ 0) (hg : TensorCat.gaussSum k θ (-1) ≠ 0)
    (hg' : TensorCat.gaussSum k θ' (-1) ≠ 0) {σ : ℤ} {m₀ m₁ : ℕ} {F₀ F₁ : k}
    (h : c ^ (m₁ + 1) * surgeryFactor k θ r (σ + 1) m₁ * F₁ =
      c ^ (m₀ + 1) * surgeryFactor k θ r σ m₀ * F₀)
    (h' : surgeryFactor k θ' (r / c) (σ + 1) m₁ * F₁ = surgeryFactor k θ' (r / c) σ m₀ * F₀)
    (hne : surgeryFactor k θ' (r / c) σ m₀ * F₀ ≠ 0) :
    TensorCat.gaussSum k θ' (-1) * c = TensorCat.gaussSum k θ (-1) := by
  have hq : TensorCat.gaussSum k θ (-1) / (TensorCat.gaussSum k θ' (-1) * c) ≠ 0 :=
    div_ne_zero hg (mul_ne_zero hg' hc)
  rw [pow_mul_surgeryFactor hc hg', pow_mul_surgeryFactor hc hg', mul_assoc, mul_assoc, h',
    zpow_add_one₀ hq, mul_assoc] at h
  have h1 := mul_left_cancel₀ (zpow_ne_zero σ hq) h
  have h2 := mul_right_cancel₀ hne (h1.trans (one_mul _).symm)
  exact ((div_eq_one_iff_eq (mul_ne_zero hg' hc)).1 h2).symm

/-- Without an anomaly ratio the surgery factor of `C'` is `c ^ (m + 1)` times that of `C`. -/
theorem surgeryFactor_div (hc : c ≠ 0) (hg : TensorCat.gaussSum k θ (-1) ≠ 0)
    (h : TensorCat.gaussSum k θ' (-1) * c = TensorCat.gaussSum k θ (-1)) (σ : ℤ) (m : ℕ) :
    surgeryFactor k θ' (r / c) σ m = c ^ (m + 1) * surgeryFactor k θ r σ m := by
  rw [pow_mul_surgeryFactor (θ' := θ') hc (left_ne_zero_of_mul (h.symm ▸ hg)), h, div_self hg,
    one_zpow, one_mul]

end FieldTheoryResults.Orbifold

end
