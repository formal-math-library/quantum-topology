/-
Periodic twisted domains at one and at two pairs.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Index

/-!
# Periodic twisted domains

A periodic twisted domain of excess `2 w` at a pair lives in the second resolution there, one of
excess `-2 w` in the first.  If only one resolution has a periodic domain with a twist, all
periodic twisted domains live in it.  On a square, if each middle vertex has one and the first
vertex none, a multiple of every periodic twisted domain is the sum of domains of the two middle
vertices.  These are the hypotheses of the comparisons of degrees in
`Canon.Lemmas.FloerAnalysis.BDC.Gadget.Index`.

## Main results

* `FloerAnalysis.Gadget.periodic_of_target`, `FloerAnalysis.Gadget.periodic_of_source`.
* `FloerAnalysis.Gadget.periodic_of_square`.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode alternation cornerSum)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {ι : Type*} [Fintype ι] {a b : ι → Fin m}
  {q r : Fin m × ZMod 4 → ℤ} {x : Finset (Fin m)} {v w : ι → ℤ}

/-- A multiple of a periodic twisted domain. -/
theorem IsTwisted.smul (hq : IsTwisted edge P a b q ∅ ∅ w) (k : ℤ) :
    IsTwisted edge P a b (k • q) ∅ ∅ (k • w) := by
  refine ⟨fun d => by simp [hq.1], fun d hd => by simp [hq.2.1 d hd], fun p => ?_⟩
  have e : alternation (k • q) p = k * alternation q p := by
    simp only [alternation, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, hq.2.2]
  simp [mul_sum, mul_assoc]

omit [Fintype ι] in
/-- The excess of a combination of two loops. -/
theorem excess_combination (k l : ℤ) (q r : Fin m × ZMod 4 → ℤ) (j : ι) :
    excess a b (k • q + l • r) ∅ ∅ j = k * excess a b q ∅ ∅ j + l * excess a b r ∅ ∅ j := by
  rw [excess_add (k • q) (l • r) ∅ ∅ ∅, excess_smul, excess_smul]

/-- **Periodic domains with a twist in the first resolution only.** -/
theorem periodic_of_target {a b : Fin 1 → Fin m} {v : Fin 1 → ℤ}
    (hr : IsTwisted edge P a b r ∅ ∅ v) (hηr : excess a b r ∅ ∅ 0 = -2 * v 0) (hv : v 0 ≠ 0)
    (hnone : ∀ (q : Fin m × ZMod 4 → ℤ) (c : Fin 1 → ℤ), IsTwisted edge P a b q ∅ ∅ c →
      excess a b q ∅ ∅ 0 = 2 * c 0 → c 0 = 0)
    {c : Fin 1 → ℤ} (hq : IsTwisted edge P a b q ∅ ∅ c) : excess a b q ∅ ∅ 0 = -2 * c 0 := by
  have h := hnone _ _ ((hq.smul (4 * v 0)).add (hr.smul (excess a b q ∅ ∅ 0 - 2 * c 0))) (by
    rw [excess_combination, hηr]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  have : v 0 * (excess a b q ∅ ∅ 0 + 2 * c 0) = 0 := by linear_combination h
  linarith [(mul_eq_zero.1 this).resolve_left hv]

/-- **Periodic domains with a twist in the second resolution only.** -/
theorem periodic_of_source {a b : Fin 1 → Fin m} {v : Fin 1 → ℤ}
    (hr : IsTwisted edge P a b r ∅ ∅ v) (hηr : excess a b r ∅ ∅ 0 = 2 * v 0) (hv : v 0 ≠ 0)
    (hnone : ∀ (q : Fin m × ZMod 4 → ℤ) (c : Fin 1 → ℤ), IsTwisted edge P a b q ∅ ∅ c →
      excess a b q ∅ ∅ 0 = -2 * c 0 → c 0 = 0)
    {c : Fin 1 → ℤ} (hq : IsTwisted edge P a b q ∅ ∅ c) : excess a b q ∅ ∅ 0 = 2 * c 0 := by
  have h := hnone _ _ ((hq.smul (4 * v 0)).add (hr.smul (-excess a b q ∅ ∅ 0 - 2 * c 0))) (by
    rw [excess_combination, hηr]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  have : v 0 * (2 * c 0 - excess a b q ∅ ∅ 0) = 0 := by linear_combination h
  linarith [(mul_eq_zero.1 this).resolve_left hv]

variable (hc : IsDartCode edge circ)

/-- **Periodic domains of a square.**  The middle vertex of `r₁` is first at the pair `0` and
second at the pair `1`, that of `r₂` the other way round, and the vertex that is second at both
pairs has no periodic domain with a twist. -/
theorem periodic_of_square {a b : Fin 2 → Fin m} {r₁ r₂ : Fin m × ZMod 4 → ℤ}
    {v₁ v₂ : Fin 2 → ℤ} {y u : Finset (Fin m)}
    (hr₁ : IsTwisted edge P a b r₁ ∅ ∅ v₁) (hr₂ : IsTwisted edge P a b r₂ ∅ ∅ v₂)
    (h₁₀ : excess a b r₁ ∅ ∅ 0 = -2 * v₁ 0) (h₁₁ : excess a b r₁ ∅ ∅ 1 = 2 * v₁ 1)
    (h₂₀ : excess a b r₂ ∅ ∅ 0 = 2 * v₂ 0) (h₂₁ : excess a b r₂ ∅ ∅ 1 = -2 * v₂ 1)
    (hv₁ : v₁ 0 ≠ 0) (hv₂ : v₂ 1 ≠ 0)
    (hnone : ∀ (q : Fin m × ZMod 4 → ℤ) (c : Fin 2 → ℤ), IsTwisted edge P a b q ∅ ∅ c →
      excess a b q ∅ ∅ 0 = 2 * c 0 → excess a b q ∅ ∅ 1 = 2 * c 1 → c = 0)
    (htor₁ : ∀ (q : Fin m × ZMod 4 → ℤ) (c : Fin 2 → ℤ), IsTwisted edge P a b q ∅ ∅ c →
      excess a b q ∅ ∅ 0 = -2 * c 0 → excess a b q ∅ ∅ 1 = 2 * c 1 →
        twistedIndex hc a b q y y c = 0)
    (htor₂ : ∀ (q : Fin m × ZMod 4 → ℤ) (c : Fin 2 → ℤ), IsTwisted edge P a b q ∅ ∅ c →
      excess a b q ∅ ∅ 0 = 2 * c 0 → excess a b q ∅ ∅ 1 = -2 * c 1 →
        twistedIndex hc a b q u u c = 0)
    {q : Fin m × ZMod 4 → ℤ} {c : Fin 2 → ℤ} (hq : IsTwisted edge P a b q ∅ ∅ c) :
    ∃ (k : ℤ) (q₁ q₂ : Fin m × ZMod 4 → ℤ) (c₁ c₂ : Fin 2 → ℤ), k ≠ 0 ∧
      k • q = q₁ + q₂ ∧ k • c = c₁ + c₂ ∧
      IsTwisted edge P a b q₁ ∅ ∅ c₁ ∧ IsTwisted edge P a b q₂ ∅ ∅ c₂ ∧
      excess a b q₁ ∅ ∅ 0 = -2 * c₁ 0 ∧ excess a b q₁ ∅ ∅ 1 = 2 * c₁ 1 ∧
      twistedIndex hc a b q₁ y y c₁ = 0 ∧
      excess a b q₂ ∅ ∅ 0 = 2 * c₂ 0 ∧ excess a b q₂ ∅ ∅ 1 = -2 * c₂ 1 ∧
      twistedIndex hc a b q₂ u u c₂ = 0 := by
  set e₀ := excess a b q ∅ ∅ 0 - 2 * c 0 with he₀
  set e₁ := excess a b q ∅ ∅ 1 - 2 * c 1 with he₁
  set k := 16 * v₁ 0 * v₂ 1 with hk
  set l₁ := 4 * v₂ 1 * e₀ with hl₁
  set l₂ := 4 * v₁ 0 * e₁ with hl₂
  -- the part without twists
  have hq' := ((hq.smul k).add (hr₁.smul l₁)).add (hr₂.smul l₂)
  have hexc : ∀ i, excess a b (k • q + l₁ • r₁ + l₂ • r₂) ∅ ∅ i =
      k * excess a b q ∅ ∅ i + l₁ * excess a b r₁ ∅ ∅ i + l₂ * excess a b r₂ ∅ ∅ i := fun i => by
    rw [excess_add (k • q + l₁ • r₁) (l₂ • r₂) ∅ ∅ ∅, excess_combination, excess_smul]
  have hz := hnone _ _ hq'
    (by
      rw [hexc, h₁₀, h₂₀]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk, hl₁, hl₂, he₀]
      ring)
    (by
      rw [hexc, h₁₁, h₂₁]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk, hl₁, hl₂, he₁]
      ring)
  have hη₁ : ∀ i, excess a b (k • q + l₂ • r₂) ∅ ∅ i =
      excess a b (k • q + l₁ • r₁ + l₂ • r₂) ∅ ∅ i + -l₁ * excess a b r₁ ∅ ∅ i := fun i => by
    rw [hexc, excess_combination]
    ring
  have hz0 : k * c 0 + l₁ * v₁ 0 + l₂ * v₂ 0 = 0 := by simpa using congrFun hz 0
  have hz1 : k * c 1 + l₁ * v₁ 1 + l₂ * v₂ 1 = 0 := by simpa using congrFun hz 1
  have hq₁ := (hq.smul k).add (hr₂.smul l₂)
  have hq₂ := hr₂.smul (-l₂)
  have a₀ : excess a b (k • q + l₂ • r₂) ∅ ∅ 0 = -2 * (k • c + l₂ • v₂) 0 := by
    rw [hη₁, hexc, h₁₀, h₂₀]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk, hl₁, hl₂, he₀] at hz0 ⊢
    linear_combination 4 * hz0
  have a₁ : excess a b (k • q + l₂ • r₂) ∅ ∅ 1 = 2 * (k • c + l₂ • v₂) 1 := by
    rw [hη₁, hexc, h₁₁, h₂₁]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk, hl₁, hl₂, he₁] at hz1 ⊢
    ring
  have b₀ : excess a b ((-l₂) • r₂) ∅ ∅ 0 = 2 * ((-l₂) • v₂) 0 := by
    rw [excess_smul, h₂₀, Pi.smul_apply, smul_eq_mul]
    ring
  have b₁ : excess a b ((-l₂) • r₂) ∅ ∅ 1 = -2 * ((-l₂) • v₂) 1 := by
    rw [excess_smul, h₂₁, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨k, k • q + l₂ • r₂, (-l₂) • r₂, k • c + l₂ • v₂, (-l₂) • v₂, ?_, by simp, by simp,
    by simpa using hq₁, hq₂, a₀, a₁, ?_, b₀, b₁, htor₂ _ _ hq₂ b₀ b₁⟩
  · rw [hk]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hv₁) hv₂
  · exact htor₁ _ _ (by simpa using hq₁) a₀ a₁

end FloerAnalysis.Gadget
