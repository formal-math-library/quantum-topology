/-
The Gaussian pairing of a state with a product of linear functionals.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Degree
import Canon.Lemmas.FieldTheoryResults.BVBFV.StatePairing

/-!
# Integration by parts

Against a product of linear functionals a Gaussian integral takes a derivative at zero.  So it is
for the Gaussian pairing: for fields `β₁, …, β_k` with disjoint supports the pairing of a state with
the product of the functionals `∫ β_a X_a` of the conjugate fields is `(i ħ) ^ k` times the value of
the state on these fields, up to the sign of their parities.

## Main results

* `FieldTheoryResults.BVBFV.isGaussianPairing_testState_iff`
-/

open scoped Manifold ContDiff
open _root_.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k : ℕ}

/-- The signs in the pairing with a product of linear functionals, modulo two: `x` are the parities
of the representations, `y` the degrees and `u` marks the fields `𝔸`. -/
theorem sum_testParity_eq (x y u : Fin k → ZMod 2) (m : ZMod 2)
    (h : ∀ a, x a = 1 ∧ u a = 1 ∨ x a = m + 1 ∧ u a = 0) :
    k * (m + 1) + ((∑ a, ((x a + y a) * (1 + y a) + m * u a)) +
        (∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), (x a + y a) * (x a' + y a')) +
        (∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), (m + y a) * y a') +
        ((∑ a, y a * (m + y a)) +
          ∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), y a * (m + y a')) +
        (∑ a, (m + y a)) * ∑ a, y a) =
      (∑ a, y a * x a) +
        ∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), (x a + y a) * (x a' + y a') := by
  have hk : (k : ZMod 2) * (m + 1) = ∑ _a : Fin k, (m + 1) := by simp [mul_add]
  have hd : ∀ a, m + 1 + ((x a + y a) * (1 + y a) + m * u a) + y a * (m + y a) +
      (m + y a) * y a = y a * x a := fun a => by
    have h1 : ∀ m z : ZMod 2, m + 1 + ((1 + z) * (1 + z) + m * 1) + z * (m + z) + (m + z) * z =
        z * 1 := by decide
    have h2 : ∀ m z : ZMod 2, m + 1 + ((m + 1 + z) * (1 + z) + m * 0) + z * (m + z) +
        (m + z) * z = z * (m + 1) := by decide
    rcases h a with ⟨hx, hu⟩ | ⟨hx, hu⟩ <;> rw [hx, hu]
    exacts [h1 _ _, h2 _ _]
  have hp : ∀ a b c : ZMod 2, (c + a) * b + a * (c + b) + ((c + a) * b + (c + b) * a) = 0 := by
    decide
  have h1 := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => hd a
  have h2 := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => Finset.sum_congr rfl
    fun a' (_ : a' ∈ Finset.univ.filter (fun a' => a < a')) => hp (y a) (y a') m
  rw [hk, sum_mul_sum_eq]
  simp only [Finset.sum_add_distrib, Finset.sum_const_zero] at h1 h2 ⊢
  linear_combination h1 + h2

/-- The signs of Wick's rule, of gathering the fields and of the two kernels together: each field of
degree `q` gives `(-1) ^ q`, to the power `n + 1` for a field `𝔹`, and the parameters of the fields
are reversed. -/
theorem pairingSign_mul_gatheringSign (b : Fin k → Bool) (q : Fin k → Fin (n + 1)) :
    ((-1) ^ (n + 1)) ^ k * (pairingSign n b q * (-1) ^ gatheringExponent n q *
        (-1) ^ ((k * n - ∑ a, (q a : ℕ)) * ∑ a, (q a : ℕ))) =
      (∏ a, (-1 : ℂ) ^ ((q a : ℕ) * if b a then 1 else n + 1)) *
        ((∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'),
          pairingParity n (b a) (q a) * pairingParity n (b a') (q a')).negOnePow : ℤˣ) := by
  have hw : k * n - ∑ a, (q a : ℕ) = ∑ a, (n - (q a : ℕ)) := by
    rw [Finset.sum_tsub_distrib _ fun a _ => Nat.lt_succ_iff.1 (q a).isLt]
    simp
  have hq : ∀ a, ((n - (q a : ℕ) : ℕ) : ZMod 2) = n + (q a : ℕ) := fun a => by
    rw [Nat.cast_sub (Nat.lt_succ_iff.1 (q a).isLt), CharTwo.sub_eq_add]
  rw [hw, Finset.prod_pow_eq_pow_sum, ← pow_mul, pairingSign, interleavingSign]
  simp only [← Int.cast_negOnePow_natCast ℂ, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
  refine congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ)) ?_
  rw [Int.negOnePow_eq_iff, ← ZMod.intCast_eq_zero_iff_even, Int.cast_sub, sub_eq_zero]
  have hl : ∀ a, ((if b a then 1 else n + 1 : ℕ) : ZMod 2) = letterParity n (b a) := fun a => by
    cases b a <;> simp [letterParity]
  have hu : ∀ a, ((if b a then (n : ℤ) else 0 : ℤ) : ZMod 2) = n * if b a then 1 else 0 :=
    fun a => by cases b a <;> simp
  simp only [gatheringExponent, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    Int.cast_sub, Int.cast_one, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_one,
    CharTwo.sub_eq_add, cast_pairingParity, hq, hl, hu]
  rw [mul_comm _ (k : ZMod 2)]
  exact sum_testParity_eq _ _ _ _ fun a => by cases b a <;> simp [letterParity]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} [Fintype ι] {aPart : Set N}
  {oN : Manifold.Orientation (𝓡 n) N}
  {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}

/-- A product of `k` linear functionals is paired to zero in the other degrees. -/
theorem IsGaussianPairing.eq_zero_of_testState {j : ℕ} (hA : IsClopen aPart) {b : Fin k → Bool}
    {i : Fin k → ι} {q : Fin k → Fin (n + 1)}
    {β : ∀ a, KindForms n N aPart (oneLetter (b a) (i a) (q a))} {z : ℕ → LaurentSeries ℂ}
    (hz : IsGaussianPairing oN F (testState oN b i β) z) (hj : j ≠ k) : z j = 0 := by
  obtain ⟨m, κ, κ', hκ, -, -⟩ := hz j
  have hl : ∀ l, l.length ≠ k → testState oN b i β l = 0 := by
    clear hz hκ hj
    rw [testState, singlesProduct]
    induction k with
    | zero => exact fun l hl => by cases l <;> simp_all [one]
    | succ k ih =>
      intro l hl
      rw [List.ofFn_succ, List.foldr_cons]
      exact mul_eq_zero_of_length (i := 1) (j := k)
        (fun l hl => singleFunctional_of_length_ne _ _ hl) (ih (b := fun a => b a.succ)
          (i := fun a => i a.succ) (β := fun a => β a.succ)) l (by omega)
  refine HahnSeries.ext (funext fun e => (hz.coeff_eq hA (m := m) (κ := κ)
    (κ' := fun _ _ _ => []) (fun b' i' e' => ⟨fun he => ⟨((hκ b' i' e').1 he).1, rfl⟩,
      (hκ b' i' e').2.1, by simp, [], [], by simp, by simp, fun q' β' => ⟨rfl, ?_⟩⟩)
    (by simp) e).trans (by simp))
  rw [orderCoefficient, hl _ (by simpa [variableList] using hj)]
  simp [pointFunctional]

/-- **Integration by parts.**  For fields `β_a` with disjoint supports the Gaussian integral of a
state times the product of the linear functionals `∫ β_a X_a` of the conjugate fields is `(i ħ) ^ k`
times the value of the state on the fields `β_a`, its derivative at zero in their directions.  A
field of degree `q` gives the sign `(-1) ^ q`, to the power `d = n + 1` for a field `𝔹`, and the
parameters of the fields are reversed. -/
theorem isGaussianPairing_testState_iff (hn : 1 ≤ n) (hA : IsClopen aPart)
    (hF : F ∈ stateSpace ι aPart Empty Empty.elim oN) {b : Fin k → Bool} {i : Fin k → ι}
    {q : Fin k → Fin (n + 1)} {β : ∀ a, KindForms n N aPart (oneLetter (b a) (i a) (q a))}
    (hβ : ∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0) {z : ℕ → LaurentSeries ℂ} :
    IsGaussianPairing oN F (testState oN b i β) z ↔ z = Pi.single k
      (HahnSeries.single (k : ℤ) (Complex.I ^ k *
        ((∏ a, (-1) ^ ((q a : ℕ) * if b a then 1 else n + 1)) *
          ((∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'),
            pairingParity n (b a) (q a) * pairingParity n (b a') (q a')).negOnePow : ℤˣ))) *
        F (List.ofFn fun a => ⟨Sum.inr (oneLetter (b a) (i a) (q a)), β a⟩)) := by
  have hG := testState_mem_stateSpace oN hn hA b i β
  generalize hr : (Pi.single k (HahnSeries.single (k : ℤ) _ * F _) : ℕ → LaurentSeries ℂ) = r
  have key : ∀ w, IsGaussianPairing oN F (testState oN b i β) w → w = r := fun w hw => by
    refine hr ▸ funext fun j => ?_
    by_cases hj : j = k
    · subst hj
      rw [Pi.single_eq_same]
      refine HahnSeries.ext (funext fun e => ?_)
      rw [HahnSeries.coeff_single_mul, ← pairingSign_mul_gatheringSign, ← mul_assoc, ← mul_pow]
      simpa using coeff_pairing_testState hn hA hF β hβ ((isGaussianPairing_iff hA hF hG).1 hw)
        (e - j)
    · rw [Pi.single_eq_of_ne hj, hw.eq_zero_of_testState hA hj]
  refine ⟨key z, fun h => ?_⟩
  obtain ⟨w, hw⟩ := exists_isGaussianPairing hA hF hG
  exact h ▸ key w hw ▸ hw

end FieldTheoryResults.BVBFV

end
