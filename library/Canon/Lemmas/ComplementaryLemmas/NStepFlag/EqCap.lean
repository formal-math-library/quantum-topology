import Canon.Lemmas.ComplementaryLemmas.NStepFlag.Cap
import Canon.Lemmas.ComplementaryLemmas.NStepFlag.EqCrossing

/-!
# The caps between the equivariant bimodules of partial flag varieties
-/

noncomputable section

namespace ComplementaryLemmas.NStepFlag

open MvPolynomial _root_.NStepFlag

variable {r : ℕ}

/-- The equivariant dual classes of a block are the coefficients of the inverse of its total Chern
class. -/
theorem series_mul_eqDualGen (k : DimSeq r) (b : Fin (r + 1)) :
    series (eqRelations k) b * PowerSeries.mk (eqDualGen k b) = 1 := by
  ext α
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    fun i j => PowerSeries.coeff i (series (eqRelations k) b) *
      PowerSeries.coeff j (PowerSeries.mk (eqDualGen k b))]
  have hg (a : ℕ) : PowerSeries.coeff a (series (eqRelations k) b) = eqGen k b a := by
    rw [series, PowerSeries.coeff_mk]
    rfl
  simp only [hg, PowerSeries.coeff_mk]
  cases α with
  | zero => simp [eqGen, eqDualGen]
  | succ α =>
    rw [if_neg (by omega), Finset.sum_range_succ', Nat.sub_zero, eqDualGen, Finset.sum_range]
    simp [eqGen]

/-- The values of an equivariant cap are the integrals of the powers of a line. -/
theorem eqCapValue_eq {k : DimSeq r} (hk : IsValid k) (i : Fin r) (cw : Bool) (a : ℕ) :
    eqCapValue k i cw a = segre (blockSize k (cupBlock i !cw))
      (PowerSeries.mk (eqDualGen k (cupBlock i !cw))) a := by
  rw [eqCapValue, segre, capExponent_eq hk]
  by_cases h : a + 1 < blockSize k (cupBlock i !cw)
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega), PowerSeries.coeff_mk,
      show (a + 1 - blockSize k (cupBlock i !cw) : ℤ).toNat =
        a + 1 - blockSize k (cupBlock i !cw) by omega, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one]

/-- The trace of a line that moves to another block and back, on the equivariant bimodule of two
letters. -/
theorem exists_eqCap {k : DimSeq r} (hk : IsValid k) {s s' : ℤˣ × Fin r}
    (h : (signedAction [s, s'] k).isSome) (h₁ : source s = target s') (h₂ : target s = source s') :
    ∃ g : (eqIterated k [s, s']).1 →+ EqCohomology k,
      (∀ p x, g ((eqIterated k [s, s']).2.1 (Ideal.Quotient.mk _ p) * x) =
        Ideal.Quotient.mk _ p * g x) ∧
      (∀ b x, g ((eqIterated k [s, s']).2.2 b * x) = b * g x) ∧
      ∀ a b, g (eqStrandDiagram k [s, s'] [(a, 1), (b, 1)]) = segre (blockSize k (source s'))
        (PowerSeries.mk (eqDualGen k (source s'))) (a + b) := by
  have hS := isComposite_eqIterated hk h
  rw [h₁, h₂] at hS
  obtain ⟨g, hl, hr, hg⟩ := hS.exists_trace ringHom_ext_polySeries (source_ne_target s').symm
    (map_polySeries _) (isFlagRing_eqCohomology k hk).below (series_mul_eqDualGen k _)
  exact ⟨g, hl, hr, fun a b => by rw [eqStrandDiagram_eq, hg]⟩

/-- **The equivariant cap exists**: for every dimension sequence, every colour and both orientations
there is a map of equivariant bimodules with the values (6.4) or (6.5) of Khovanov and Lauda, for
the dual classes of the equivariant rings. -/
theorem nonempty_eqCapImage (k : DimSeq r) (i : Fin r) (cw : Bool) :
    Nonempty (EqCapImage k i cw) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := source_cupWord i
  by_cases hk : IsValid k
  · by_cases h : (signedAction (cupWord i cw) k).isSome
    · cases cw
      · obtain ⟨g, hl, hr, hg⟩ := exists_eqCap hk h h₄.symm h₃
        exact ⟨⟨g, ⟨hl, hr⟩, fun a b => by rw [eqCapValue_eq hk, ← h₂]; exact hg a b⟩⟩
      · obtain ⟨g, hl, hr, hg⟩ := exists_eqCap hk h h₃.symm h₄
        exact ⟨⟨g, ⟨hl, hr⟩, fun a b => by rw [eqCapValue_eq hk, ← h₁]; exact hg a b⟩⟩
    · have h₀ := not_imp_comm.1 (isSome_cupWord hk) h
      have hF := isFlagRing_eqCohomology k hk
      refine ⟨⟨0, ⟨fun _ _ => (mul_zero _).symm, fun _ _ => (mul_zero _).symm⟩, fun a b => ?_⟩⟩
      have hb := hF.below (cupBlock i !cw)
      rw [h₀] at hb
      rw [eqCapValue_eq hk, h₀, segre_zero hb (hF.const _) (series_mul_eqDualGen k _)]
      rfl
  · have : Subsingleton (eqIterated k []).1 := subsingleton_eqCohomology hk
    exact ⟨⟨0, ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩⟩

end ComplementaryLemmas.NStepFlag
