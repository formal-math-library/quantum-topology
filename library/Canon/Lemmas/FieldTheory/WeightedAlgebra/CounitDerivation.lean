/-
Derivations of a weighted algebra that preserve the counit, and the interaction.
-/
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Balanced
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Homotopy

/-!
# Derivations that preserve the counit

A derivation of a weighted algebra whose composite with the counit vanishes is skew for the pairing
and preserves the interaction of the theory.

## Main results

* `BVTheory.WeightedAlgebra.TranslationGhosts.sum_der_mul_counit`: the pairing.
* `BVTheory.WeightedAlgebra.TranslationGhosts.sum_interaction_applyAt`: the interaction.
-/

open scoped Manifold ContDiff Matrix
open Function MeasureTheory FurtherNotions.PolyDifferential FurtherNotions.ClassicalObservables
open FurtherTheory.BVExamples

noncomputable section

namespace BVTheory.WeightedAlgebra.TranslationGhosts

variable {n : ℕ} {A : WeightedAlgebra (n + 1)} (G : A.TranslationGhosts)
  (hG : ∀ i b, ∑ a, G.der i b a * A.counit a = 0) (i : Fin (n + 1))

include hG

/-- A derivation that preserves the counit is skew for the pairing. -/
theorem sum_der_mul_counit (a d : Fin A.size) :
    ∑ e, G.der i a e * ∑ f, A.mul e d f * A.counit f =
      -(A.parity a * ∑ e, G.der i d e * ∑ f, A.mul a e f * A.counit f) := by
  have h : ∑ f, (∑ e, A.mul a d e * G.der i e f) * A.counit f = 0 := by
    simp only [Finset.sum_mul, _root_.mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hG, mul_zero, Finset.sum_const_zero]
  simp only [G.der_mul, add_mul, Finset.sum_add_distrib] at h
  rw [eq_neg_iff_add_eq_zero, ← h]
  refine congrArg₂ _ ?_ ?_ <;>
  · simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [_root_.mul_assoc]

/-- A derivation that preserves the counit preserves the form of three elements. -/
theorem sum_der_tripleForm (b c d : Fin A.size) :
    ∑ e, G.der i b e * A.tripleForm e c d - A.parity b * ∑ e, G.der i c e * A.tripleForm b e d +
      A.parity b * A.parity c * ∑ e, G.der i d e * A.tripleForm b c e = 0 := by
  let P : Fin A.size → Fin A.size → ℝ := fun a d => ∑ f, A.mul a d f * A.counit f
  have hc : ∑ e, G.der i c e * A.tripleForm b e d =
      -(A.parity c * ∑ e, G.der i c e * A.tripleCounit b e d) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : G.der i c e = 0
    · simp [h]
    · rw [tripleForm, show A.parity e = -A.parity c by
        rw [parity, parity, ← G.degree_der i c e h, zpow_add₀ (by norm_num)]
        simp]
      ring
  have hl : ∑ e, G.der i b e * A.tripleCounit e c d +
      A.parity b * ∑ e, G.der i c e * A.tripleCounit b e d =
        ∑ e, A.mul b c e * ∑ a, G.der i e a * P a d := by
    have e1 : ∀ (x y : Fin A.size → ℝ) (X : Fin A.size → Fin A.size → ℝ),
        ∑ e, x e * ∑ a, X e a * y a = ∑ a, (∑ e, x e * X e a) * y a := fun x y X => by
      simp only [Finset.mul_sum, Finset.sum_mul, _root_.mul_assoc]
      exact Finset.sum_comm
    have h1 : ∑ e, G.der i b e * A.tripleCounit e c d = _ :=
      e1 (G.der i b) (fun a => P a d) fun e a => A.mul e c a
    have h2 : ∑ e, G.der i c e * A.tripleCounit b e d = _ :=
      e1 (G.der i c) (fun a => P a d) fun e a => A.mul b e a
    rw [h1, h2, e1 (A.mul b c) (fun a => P a d), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [G.der_mul]
    ring
  have hr : ∑ e, A.mul b c e * ∑ a, G.der i e a * P a d =
      -(A.parity b * A.parity c * ∑ e, G.der i d e * A.tripleCounit b c e) := by
    have e2 : ∀ e, A.mul b c e * ∑ a, G.der i e a * P a d =
        -(A.parity b * A.parity c * (A.mul b c e * ∑ a, G.der i d a * P e a)) := fun e => by
      by_cases h : A.mul b c e = 0
      · simp [h]
      · rw [G.sum_der_mul_counit hG, A.parity_eq h]
        ring
    simp only [e2, Finset.sum_neg_distrib, ← Finset.mul_sum]
    congr 2
    simp only [tripleCounit, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring
  have hf : ∀ (x : Fin A.size → ℝ) (Y : Fin A.size → ℝ),
      ∑ e, x e * (A.parity c * Y e) = A.parity c * ∑ e, x e * Y e := fun x Y => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [hr] at hl
  rw [hc]
  simp only [tripleForm, hf]
  linear_combination A.parity c * hl

/-- **The derivations preserve the interaction.** -/
theorem sum_interaction_applyAt (k : ℕ) {s : Kernel A.fields k} (hs : IsTestKernel s) :
    ∑ p, interaction A.theory k (applyAt 1 (matrixOp (G.matrix i)) p s) = 0 := by
  rcases lt_or_ge k 3 with hk | hk
  · simp [interaction_eq_zero _ hk]
  have hθ (p : Fin k) : IsTestKernel (applyAt 1 (matrixOp (G.matrix i)) p s) :=
    (G.isFieldOperator_matrix i).isTestKernel_applyAt 1 p hs
  rcases eq_or_ne k 3 with rfl | hk3
  swap
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 + 1 := ⟨k - 4, by omega⟩
    simp only [fun p => interaction_apply A.theory (by omega) (hθ p)]
    simp [actionTerm, pairingFunctional, applyFirst, bracket]
  let X (j : Fin 3) (b c d : Fin A.size) : ℝ :=
    ∫ x, slotDeriv (E := A.fields) j (firstVector n) s (fun _ => x) ![b, c, d]
  let Y (p j : Fin 3) (b c d : Fin A.size) : ℝ := ∫ x, slotDeriv (E := A.fields) j (firstVector n)
    (applyAt 1 (matrixOp (G.matrix i)) p s) (fun _ => x) ![b, c, d]
  let Z (b c d : Fin A.size) : ℝ := A.weight c * X 0 b c d - A.weight b * X 1 b c d
  have hpair : ∀ p, interaction A.theory 3 (applyAt 1 (matrixOp (G.matrix i)) p s) =
      -∑ b, ∑ c, ∑ d, A.tripleForm b c d *
        (A.weight c * Y p 0 b c d - A.weight b * Y p 1 b c d) := fun p =>
    (interaction_apply A.theory le_rfl (hθ p)).trans
      (congrArg Neg.neg (A.pairingFunctional_two (hθ p)))
  have hw : ∀ {a b}, G.matrix i a b ≠ 0 → A.weight a = A.weight b := fun {a b} h =>
    G.weight_der i b a fun h0 => h (by simp [matrix, h0])
  have hp (b : Fin A.size) : (-1 : ℝ) ^ (A.degree b - 1) = -A.parity b := by
    rw [parity, zpow_sub₀ (by norm_num), zpow_one, div_neg, div_one]
  have e (p j : Fin 3) (b c d : Fin A.size) : Y p j b c d =
      (-1) ^ (∑ l ∈ Finset.univ.filter (· < p), A.fields.degree (![b, c, d] l)) *
        ∑ g, G.matrix i (![b, c, d] p) g *
          ∫ x, slotDeriv (E := A.fields) j (firstVector n) s (fun _ => x) (update ![b, c, d] p g) :=
    integral_slotDeriv_applyAt hs j p _ _
  have e0 (j : Fin 3) (b c d : Fin A.size) : Y 0 j b c d = ∑ g, G.matrix i b g * X j g c d := by
    rw [e]
    have h : ∑ l ∈ Finset.univ.filter (· < (0 : Fin 3)), A.fields.degree (![b, c, d] l) = 0 := by
      simp
    rw [h, zpow_zero, _root_.one_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [show update ![b, c, d] 0 g = ![g, c, d] from funext fun l => by fin_cases l <;> rfl]
    rfl
  have e1 (j : Fin 3) (b c d : Fin A.size) : Y 1 j b c d =
      -A.parity b * ∑ g, G.matrix i c g * X j b g d := by
    rw [e]
    have h : ∑ l ∈ Finset.univ.filter (· < (1 : Fin 3)), A.fields.degree (![b, c, d] l) =
        A.degree b - 1 := by
      rw [Finset.sum_filter, Fin.sum_univ_three]
      simp
    rw [h, hp]
    refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
    rw [show update ![b, c, d] 1 g = ![b, g, d] from funext fun l => by fin_cases l <;> rfl]
    rfl
  have e2 (j : Fin 3) (b c d : Fin A.size) : Y 2 j b c d =
      A.parity b * A.parity c * ∑ g, G.matrix i d g * X j b c g := by
    rw [e]
    have h : ∑ l ∈ Finset.univ.filter (· < (2 : Fin 3)), A.fields.degree (![b, c, d] l) =
        (A.degree b - 1) + (A.degree c - 1) := by
      rw [Finset.sum_filter, Fin.sum_univ_three]
      simp
    rw [h, zpow_add₀ (by norm_num), hp, hp, neg_mul_neg]
    refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
    rw [show update ![b, c, d] 2 g = ![b, c, g] from funext fun l => by fin_cases l <;> rfl]
    rfl
  rw [Fin.sum_univ_three, hpair, hpair, hpair]
  have z0 (b c d : Fin A.size) : A.weight c * Y 0 0 b c d - A.weight b * Y 0 1 b c d =
      ∑ g, G.matrix i b g * Z g c d := by
    rw [e0, e0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h : G.matrix i b g = 0
    · simp [h]
    · rw [hw h]
      ring
  have z1 (b c d : Fin A.size) : A.weight c * Y 1 0 b c d - A.weight b * Y 1 1 b c d =
      -A.parity b * ∑ g, G.matrix i c g * Z b g d := by
    rw [e1, e1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h : G.matrix i c g = 0
    · simp [h]
    · rw [hw h]
      ring
  have z2 (b c d : Fin A.size) : A.weight c * Y 2 0 b c d - A.weight b * Y 2 1 b c d =
      A.parity b * A.parity c * ∑ g, G.matrix i d g * Z b c g := by
    rw [e2, e2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun g _ => by ring
  have core (κ : ℝ) (t z : Fin A.size → ℝ) : ∑ b, t b * (κ * ∑ g, G.matrix i b g * z g) =
      ∑ b, -(κ * ∑ e, G.der i b e * t e) * z b := by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => ?_
    rw [matrix, Matrix.of_apply]
    ring
  have rot (F : Fin A.size → Fin A.size → Fin A.size → ℝ) :
      ∑ b, ∑ c, ∑ d, F b c d = ∑ c, ∑ d, ∑ b, F b c d :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  have s0 : ∑ b, ∑ c, ∑ d, A.tripleForm b c d * ∑ g, G.matrix i b g * Z g c d =
      ∑ b, ∑ c, ∑ d, -(∑ e, G.der i b e * A.tripleForm e c d) * Z b c d := by
    refine (rot _).trans (.trans (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl
      fun d _ => ?_) (rot _).symm)
    simpa only [_root_.one_mul] using core 1 (A.tripleForm · c d) (Z · c d)
  have s1 : ∑ b, ∑ c, ∑ d, A.tripleForm b c d * (-A.parity b * ∑ g, G.matrix i c g * Z b g d) =
      ∑ b, ∑ c, ∑ d, (A.parity b * ∑ e, G.der i c e * A.tripleForm b e d) * Z b c d := by
    refine Finset.sum_congr rfl fun b _ => Finset.sum_comm.trans (.trans (Finset.sum_congr rfl
      fun d _ => ?_) Finset.sum_comm)
    simpa only [neg_mul, neg_neg] using core (-A.parity b) (A.tripleForm b · d) (Z b · d)
  have s2 : ∑ b, ∑ c, ∑ d, A.tripleForm b c d *
      (A.parity b * A.parity c * ∑ g, G.matrix i d g * Z b c g) =
      ∑ b, ∑ c, ∑ d, -(A.parity b * A.parity c * ∑ e, G.der i d e * A.tripleForm b c e) *
        Z b c d :=
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => core _ _ _
  simp only [z0, z1, z2]
  rw [s0, s1, s2]
  simp only [← neg_add, ← Finset.sum_add_distrib, ← add_mul]
  refine neg_eq_zero.2 (Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
    Finset.sum_eq_zero fun d _ => ?_)
  linear_combination -Z b c d * G.sum_der_tripleForm hG i b c d

end BVTheory.WeightedAlgebra.TranslationGhosts
