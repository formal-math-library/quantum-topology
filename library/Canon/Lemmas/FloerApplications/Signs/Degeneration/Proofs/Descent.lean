/-
The descent on the powers of two for the degeneration count of pairs of cut systems.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Vanishing

/-!
# The descent of the degeneration count

Let `c α β Z` be the absolute value of an integral count of two cut systems through a tuple.  If
it is natural, the three counts along a small product triangle cancel for some signs, and it
vanishes on graphs with two zeros, then it vanishes on every transverse pair: when `2 ^ k` divides
all counts, the quotients modulo two obey the laws of the degeneration parity, which vanishes.

## Main results

* `FarFloer.Signs.Degeneration.count_eq_zero_of_laws`
-/

noncomputable section

open Set Canon FloerAnalysis.MinusParity
open scoped Manifold ContDiff

namespace FarFloer.Signs.Degeneration

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {n : ℕ}

/-- **The count vanishes**: an absolute count with the laws of the degeneration parity up to
signs is zero on every transverse pair of cut systems of a connected surface. -/
theorem count_eq_zero_of_laws [T2Space F] [PreconnectedSpace F]
    {o : ManifoldOrientation (𝓡 2) F}
    {c : (Fin n → SimpleClosedCurve (𝓡 2) F) → (Fin n → SimpleClosedCurve (𝓡 2) F) →
      (Fin n → F) → ℕ}
    (hcongr : ∀ α α' β β' Z, (∀ i, (α i).range = (α' i).range) →
      (∀ i, (β i).range = (β' i).range) → c α β Z = c α' β' Z)
    (hnatural : ∀ (h : F → F) (α α' β β' : Fin n → SimpleClosedCurve (𝓡 2) F) (Z : Fin n → F),
      IsTwistGenerated (𝓡 2) h → IsTransversePair α β Z →
      (∀ i, (α' i).range = h '' (α i).range) → (∀ i, (β' i).range = h '' (β i).range) →
      c α' β' (h ∘ Z) = c α β Z)
    (htriangle : ∀ (α β γ : Fin n → SimpleClosedCurve (𝓡 2) F) (Z : Fin n → F),
      IsTransversePair α β Z → IsTransversePair β γ Z → IsTransversePair α γ Z →
      (∀ i j k, (α i).range ∩ (β j).range ∩ (γ k).range ⊆ range Z) →
      HasOneTurn o α β γ Z → ∃ e f : ℤ, IsUnit e ∧ IsUnit f ∧
        (c α γ Z : ℤ) = e * c α β Z + f * c β γ Z)
    (htranslate : ∀ β γ Z, IsTransversePair β γ Z → IsGraphOver β γ Z → c β γ Z = 0)
    {α β : Fin n → SimpleClosedCurve (𝓡 2) F} {Z : Fin n → F} (h : IsTransversePair α β Z) :
    c α β Z = 0 := by
  suffices hall : ∀ k α β Z, IsTransversePair α β Z → 2 ^ k ∣ c α β Z from
    Nat.eq_zero_of_dvd_of_lt (hall _ α β Z h) Nat.lt_two_pow_self
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hlaws : ParityLaws o fun α β Z => ((c α β Z / 2 ^ k : ℕ) : ZMod 2) := by
      refine ⟨fun α α' β β' Z hα hβ => ?_, fun g α α' β β' Z hg hp hα hβ => ?_,
        fun α β γ Z hab hbc hac hpts hturn => ?_, fun β γ Z hp hgr => ?_⟩
      · rw [hcongr α α' β β' Z hα hβ]
      · rw [hnatural g α α' β β' Z hg hp hα hβ]
      · obtain ⟨e, f, he, hf, hsum⟩ := htriangle α β γ Z hab hbc hac hpts hturn
        obtain ⟨u, hu⟩ := ih _ _ _ hab
        obtain ⟨v, hv⟩ := ih _ _ _ hbc
        obtain ⟨w, hw⟩ := ih _ _ _ hac
        rw [hu, hv, hw] at hsum
        push_cast at hsum
        have hne : (2 : ℤ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
        have hsum' : (w : ℤ) = e * u + f * v :=
          mul_left_cancel₀ hne (by rw [hsum]; ring)
        have hunit : ∀ {z : ℤ}, IsUnit z → (z : ZMod 2) = 1 := fun hz => by
          rcases Int.isUnit_iff.1 hz with rfl | rfl <;> decide
        have := congrArg (fun z : ℤ => (z : ZMod 2)) hsum'
        push_cast at this
        rw [hunit he, hunit hf, one_mul, one_mul] at this
        simp only [hu, hv, hw, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k), this]
      · rw [htranslate β γ Z hp hgr, Nat.zero_div, Nat.cast_zero]
    intro α β Z hp
    obtain ⟨u, hu⟩ := ih α β Z hp
    have h0 := hlaws.eq_zero hp
    rw [hu, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k), ZMod.natCast_eq_zero_iff_even,
      even_iff_two_dvd] at h0
    obtain ⟨t, rfl⟩ := h0
    exact ⟨t, by rw [hu, pow_succ, mul_assoc]⟩

end FarFloer.Signs.Degeneration

end
