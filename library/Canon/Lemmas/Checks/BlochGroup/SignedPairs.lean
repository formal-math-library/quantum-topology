/-
The cover of the flattenings as the pairs `(w₀, w₁)` with `± exp w₀ ± exp w₁ = 1`.
-/
import Canon.FiniteTypeFoundations.ComplexVolume
import Canon.Lemmas.Checks.BlochGroup.CombinatorialFlattening
import Canon.RingTheory.KTheory.FlattenedBloch.Topology

/-!
# Flattenings as pairs of signed logarithms

The points of Neumann's cover of `ℂ ∖ {0, 1}` can be given as the pairs `(w₀, w₁)` of complex
numbers with `ε₀ exp w₀ + ε₁ exp w₁ = 1` for some signs `ε₀` and `ε₁`, over the point
`z = ε₀ exp w₀`. The space of the flattenings `(z; p, q)` is homeomorphic to the space of these
pairs. In the coordinates `(w₀, w₁)` the extended Rogers dilogarithm is
`Li₂ z + ½ (w₀ Log (1 - z) - w₁ Log z + Log z Log (1 - z)) - π²/6`.

## Main statements

* `Checks.SignedPairs.exists_homeomorph`
-/

open Complex FlattenedBloch
open scoped Real

noncomputable section

namespace Checks.SignedPairs

/-- The pairs `(w₀, w₁)` with `ε₀ exp w₀ + ε₁ exp w₁ = 1` for some signs `ε₀` and `ε₁`. -/
def signedPairs : Set (ℂ × ℂ) :=
  {w | ∃ ε₀ ε₁ : ℤˣ, (ε₀ : ℂ) * exp w.1 + (ε₁ : ℂ) * exp w.2 = 1}

/-- The pair of a flattening: its first log-parameter and minus the second. -/
def pair (F : Flattening) : ℂ × ℂ :=
  (F.logParam 0, -F.logParam 1)

/-- The square of a sign is one. -/
theorem sign_sq (ε : ℤˣ) : (ε : ℂ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- Two numbers with the same square differ by a sign. -/
theorem exists_sign {a b : ℂ} (h : a ^ 2 = b ^ 2) : ∃ ε : ℤˣ, (ε : ℂ) * a = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with rfl | rfl
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by simp⟩

/-- The squares of the exponentials of the pair of a flattening `(z; p, q)` are those of `z` and
`1 - z`. -/
theorem exp_pair_sq (F : Flattening) :
    exp (pair F).1 ^ 2 = F.z.1 ^ 2 ∧ exp (pair F).2 ^ 2 = (1 - F.z.1) ^ 2 := by
  obtain ⟨⟨z, h0, h1⟩, p, q⟩ := F
  have h := CombinatorialFlattening.exp_add_int_sq (log (1 - z)) (-q)
  constructor
  · simp only [pair, Flattening.logParam, Matrix.cons_val_zero]
    rw [CombinatorialFlattening.exp_add_int_sq, exp_log h0]
  · rw [exp_log (sub_ne_zero.2 (Ne.symm h1))] at h
    rw [← h]
    simp only [pair, Flattening.logParam, Matrix.cons_val_one, Matrix.cons_val_zero]
    congr 2
    push_cast
    ring

/-- The pair of a flattening is one of the pairs of signed logarithms. -/
theorem pair_mem (F : Flattening) : pair F ∈ signedPairs := by
  obtain ⟨ε₀, h₀⟩ := exists_sign (exp_pair_sq F).1
  obtain ⟨ε₁, h₁⟩ := exists_sign (exp_pair_sq F).2
  exact ⟨ε₀, ε₁, by rw [h₀, h₁]; ring⟩

/-- The shape of a flattening is `ε₀ exp w₀`, for whatever signs its pair satisfies the equation. -/
theorem z_eq {F : Flattening} {ε₀ ε₁ : ℤˣ}
    (h : (ε₀ : ℂ) * exp (pair F).1 + (ε₁ : ℂ) * exp (pair F).2 = 1) :
    F.z.1 = ε₀ * exp (pair F).1 := by
  obtain ⟨h₀, h₁⟩ := exp_pair_sq F
  have hB : (ε₁ : ℂ) * exp (pair F).2 = 1 - ε₀ * exp (pair F).1 := by linear_combination h
  have hB2 := congrArg (· ^ 2) hB
  simp only [mul_pow, sign_sq, one_mul, h₁] at hB2
  have hA : ((ε₀ : ℂ) * exp (pair F).1) ^ 2 = F.z.1 ^ 2 := by rw [mul_pow, sign_sq, one_mul, h₀]
  linear_combination -(hA + hB2) / 2

/-- Different flattenings have different pairs. -/
theorem pair_injective : Function.Injective pair := by
  have hpi : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  intro F G h
  obtain ⟨ε₀, ε₁, hε⟩ := pair_mem F
  have hz : F.z = G.z := Subtype.ext ((z_eq hε).trans (by rw [h] at hε ⊢; exact (z_eq hε).symm))
  obtain ⟨z, p, q⟩ := F
  obtain ⟨z', p', q'⟩ := G
  obtain rfl : z = z' := hz
  obtain ⟨h₀, h₁⟩ := Prod.mk.inj h
  simp only [Flattening.logParam, Matrix.cons_val_one, Matrix.cons_val_zero] at h₀ h₁
  have hp : (p : ℂ) * (π * I) = p' * (π * I) := by linear_combination h₀
  have hq : (q : ℂ) * (π * I) = q' * (π * I) := by linear_combination -h₁
  obtain rfl : p = p' := by exact_mod_cast mul_right_cancel₀ hpi hp
  obtain rfl : q = q' := by exact_mod_cast mul_right_cancel₀ hpi hq
  rfl

/-- Every pair of signed logarithms is the pair of a flattening. -/
theorem exists_pair_eq {w : ℂ × ℂ} (hw : w ∈ signedPairs) : ∃ F, pair F = w := by
  obtain ⟨w₀, w₁⟩ := w
  obtain ⟨ε₀, ε₁, h⟩ := hw
  have hne (ε : ℤˣ) (a : ℂ) : (ε : ℂ) * exp a ≠ 0 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [exp_ne_zero]
  have h1 : 1 - (ε₀ : ℂ) * exp w₀ = ε₁ * exp w₁ := by linear_combination -h
  have h1' : 1 - (ε₀ : ℂ) * exp w₀ ≠ 0 := h1 ▸ hne ε₁ w₁
  obtain ⟨p, hp⟩ := CombinatorialFlattening.exists_eq_log_add (w := w₀) (hne ε₀ w₀)
    (by rw [mul_pow, sign_sq, one_mul])
  obtain ⟨q, hq⟩ := CombinatorialFlattening.exists_eq_log_add (w := w₁) h1'
    (by rw [h1, mul_pow, sign_sq, one_mul])
  refine ⟨⟨⟨ε₀ * exp w₀, hne ε₀ w₀, fun h => h1' (by rw [h, sub_self])⟩, p, -q⟩, Prod.ext ?_ ?_⟩
  · simpa [pair, Flattening.logParam] using hp.symm
  · simp only [pair, Flattening.logParam, Matrix.cons_val_one, Matrix.cons_val_zero]
    push_cast
    linear_combination -hq

/-- The cover of `ℂ ∖ {0, 1}` by the flattenings is the space of the pairs `(w₀, w₁)` with
`ε₀ exp w₀ + ε₁ exp w₁ = 1` for some signs, over the point `z = ε₀ exp w₀`; the coordinates are the
first log-parameter and minus the second, and the extended Rogers dilogarithm in them is
`Li₂ z + ½ (w₀ Log (1 - z) - w₁ Log z + Log z Log (1 - z)) - π²/6`. -/
theorem exists_homeomorph :
    ∃ e : Flattening ≃ₜ signedPairs,
      (∀ F, (e F).1 = (F.logParam 0, -F.logParam 1)) ∧
      (∀ (F) (ε₀ ε₁ : ℤˣ), (ε₀ : ℂ) * exp (e F).1.1 + (ε₁ : ℂ) * exp (e F).1.2 = 1 →
        F.z.1 = ε₀ * exp (e F).1.1) ∧
      ∀ F, FiniteTypeFoundations.extendedRogers F = QuotientAddGroup.mk (dilog F.z.1 +
        ((e F).1.1 * log (1 - F.z.1) - (e F).1.2 * log F.z.1 + log F.z.1 * log (1 - F.z.1)) / 2
        - (π : ℂ) ^ 2 / 6) := by
  have hi : Topology.IsInducing pair :=
    (((Homeomorph.refl ℂ).prodCongr (Homeomorph.neg ℂ)).isInducing).comp
      (⟨rfl⟩ : Topology.IsInducing fun F : Flattening => (F.logParam 0, F.logParam 1))
  refine ⟨(Equiv.ofBijective (fun F => (⟨pair F, pair_mem F⟩ : signedPairs))
    ⟨fun F G h => pair_injective (congrArg Subtype.val h), fun w => ?_⟩).toHomeomorphOfIsInducing
      (Topology.IsInducing.subtypeVal.of_comp_iff.1 hi), fun F => rfl, fun F _ _ h => z_eq h,
    fun F => ?_⟩
  · obtain ⟨F, hF⟩ := exists_pair_eq w.2
    exact ⟨F, Subtype.ext hF⟩
  · refine congrArg QuotientAddGroup.mk ?_
    change _ = dilog F.z.1 +
      (F.logParam 0 * log (1 - F.z.1) - -F.logParam 1 * log F.z.1 + _) / 2 - _
    simp only [Flattening.logParam, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

end Checks.SignedPairs

end
