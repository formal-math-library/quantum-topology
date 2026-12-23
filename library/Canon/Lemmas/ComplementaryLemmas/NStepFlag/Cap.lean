import Canon.Lemmas.ComplementaryLemmas.NStepFlag.Crossing
import Canon.Lemmas.ComplementaryLemmas.NStepFlag.Trace
import Canon.RepresentationTheory.Categorification.QuantumSLn.FlagTwoCategory

/-!
# The caps between the bimodules of partial flag varieties
-/

noncomputable section

namespace ComplementaryLemmas.NStepFlag

open MvPolynomial _root_.NStepFlag

variable {r : ℕ}

/-- The line of a cap starts from the block whose dual classes are its values. -/
theorem source_cupWord (i : Fin r) :
    source (1, i) = cupBlock i !true ∧ source (-1, i) = cupBlock i !false ∧
      target (1, i) = source (-1, i) ∧ target (-1, i) = source (1, i) := by
  have h₁ : (-1 : ℤˣ) ≠ 1 := by decide
  simp [source, target, cupBlock, h₁]

/-- The exponent of the value of a cap is the degree above the rank of the block. -/
theorem capExponent_eq {k : DimSeq r} (hk : IsValid k) (i : Fin r) (cw : Bool) (a : ℕ) :
    capExponent k i cw a = a + 1 - blockSize k (cupBlock i !cw) := by
  cases cw
  · have := hk.2 i.castSucc
    rw [Fin.succ_castSucc] at this
    simp only [capExponent, cupBlock, blockSize, cond_false, Bool.not_false, cond_true,
      Fin.succ_castSucc]
    omega
  · have := hk.2 i.succ
    simp only [capExponent, cupBlock, blockSize, cond_false, Bool.not_true, cond_true]
    rw [← Fin.succ_castSucc] at this ⊢
    omega

/-- The dual classes of a block are the coefficients of the inverse of its total Chern class. -/
theorem series_mul_dualGen {k : DimSeq r} (hk : IsValid k) (b : Fin (r + 1)) :
    series (relations k) b * PowerSeries.mk (dualGen k b) = 1 := by
  have hH := isFlagRing_cohomology k hk
  have h (b : Fin (r + 1)) (a : ℕ) (hb : blockSize k b ≤ a) : X (b, a) ∈ relations k := by
    have := hH.below b (a + 1) (by omega)
    rwa [series, PowerSeries.coeff_mk, if_neg (by omega), Ideal.Quotient.eq_zero_iff_mem] at this
  have hd : PowerSeries.mk (dualGen k b) = ∏ j ∈ Finset.univ.erase b, series (relations k) j := by
    rw [Finset.prod_congr rfl fun j _ => series_eq_coe k h j]
    simp only [← Polynomial.coeToPowerSeries.ringHom_apply]
    rw [← map_prod, ← Polynomial.map_prod]
    ext α
    rw [PowerSeries.coeff_mk, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
      Polynomial.coeff_map]
    rfl
  have hW : ∏ b, (series (relations k) b).map (RingHom.id _) = 1 := hH.whitney (RingHom.id _)
  rw [hd, Finset.mul_prod_erase _ _ (Finset.mem_univ b), ← hW]
  exact Finset.prod_congr rfl fun b _ => by rw [PowerSeries.map_id, id]

/-- The values of a cap are the integrals of the powers of a line. -/
theorem capValue_eq {k : DimSeq r} (hk : IsValid k) (i : Fin r) (cw : Bool) (a : ℕ) :
    capValue k i cw a = segre (blockSize k (cupBlock i !cw))
      (PowerSeries.mk (dualGen k (cupBlock i !cw))) a := by
  rw [capValue, segre, capExponent_eq hk]
  by_cases h : a + 1 < blockSize k (cupBlock i !cw)
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega), PowerSeries.coeff_mk,
      show (a + 1 - blockSize k (cupBlock i !cw) : ℤ).toNat =
        a + 1 - blockSize k (cupBlock i !cw) by omega, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one]

/-- The trace of a line that moves to another block and back, on the bimodule of two letters. -/
theorem exists_cap {k : DimSeq r} (hk : IsValid k) {s s' : ℤˣ × Fin r}
    (h : (signedAction [s, s'] k).isSome) (h₁ : source s = target s') (h₂ : target s = source s') :
    ∃ g : (iterated k [s, s']).1 →+ Cohomology k,
      (∀ p x, g ((iterated k [s, s']).2.1 (Ideal.Quotient.mk _ p) * x) =
        Ideal.Quotient.mk _ p * g x) ∧
      (∀ b x, g ((iterated k [s, s']).2.2 b * x) = b * g x) ∧
      ∀ a b, g (strandDiagram k [s, s'] [(a, 1), (b, 1)]) = segre (blockSize k (source s'))
        (PowerSeries.mk (dualGen k (source s'))) (a + b) := by
  have hS := isComposite_iterated hk h
  rw [h₁, h₂] at hS
  obtain ⟨g, hl, hr, hg⟩ := hS.exists_trace ringHom_ext_polySeries (source_ne_target s').symm
    (map_polySeries _) (isFlagRing_cohomology k hk).below (series_mul_dualGen hk _)
  exact ⟨g, hl, hr, fun a b => by rw [strandDiagram_eq, hg]⟩

/-- The word of a cap is defined unless the block from which its line starts is zero. -/
theorem isSome_cupWord {k : DimSeq r} (hk : IsValid k) {i : Fin r} {cw : Bool}
    (h : blockSize k (cupBlock i !cw) ≠ 0) : (signedAction (cupWord i cw) k).isSome := by
  have h₁ : (-1 : ℤˣ) ≠ 1 := by decide
  cases cw
  · have hi : k i.castSucc.castSucc < k i.succ.castSucc := by
      simpa [blockSize, cupBlock, Nat.sub_eq_zero_iff_le] using h
    have := hk.2 i.succ
    change (signedStep (1, i) (signedStep (-1, i) (some k))).isSome
    rw [signedStep, signedStep, Option.bind_some, if_neg h₁, if_pos hi, Option.bind_some,
      if_pos rfl, if_pos, Option.isSome_some]
    rw [Function.update_self, Function.update_of_ne (by simp [Fin.ext_iff])]
    dsimp only
    omega
  · have hi : k i.succ.castSucc < k i.succ.succ := by
      simpa [blockSize, cupBlock, Nat.sub_eq_zero_iff_le] using h
    have := hk.2 i.castSucc
    change (signedStep (-1, i) (signedStep (1, i) (some k))).isSome
    rw [signedStep, signedStep, Option.bind_some, if_pos rfl, if_pos hi, Option.bind_some,
      if_neg h₁, if_pos, Option.isSome_some]
    rw [Function.update_self, Function.update_of_ne (by simp [Fin.ext_iff])]
    rw [Fin.succ_castSucc] at this
    dsimp only
    omega

/-- The integrals over the lines in a bundle of rank zero vanish. -/
theorem segre_zero {B : Type*} [CommRing B] {c w : PowerSeries B} (hc : Below 1 c)
    (h₀ : PowerSeries.constantCoeff c = 1) (hw : c * w = 1) (a : ℕ) : segre 0 w a = 0 := by
  have h₁ : c = 1 := by
    ext m
    rw [PowerSeries.coeff_one]
    split_ifs with hm
    · rw [hm, PowerSeries.coeff_zero_eq_constantCoeff_apply, h₀]
    · exact hc m (by omega)
  rw [h₁, one_mul] at hw
  rw [segre, hw, if_neg (by omega), PowerSeries.coeff_one, if_neg (by omega), mul_zero]

/-- **The cap exists**: for every dimension sequence, every colour and both orientations there is a
map of bimodules with the values (6.4) or (6.5) of Khovanov and Lauda. -/
theorem nonempty_capImage (k : DimSeq r) (i : Fin r) (cw : Bool) : Nonempty (CapImage k i cw) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := source_cupWord i
  by_cases hk : IsValid k
  · by_cases h : (signedAction (cupWord i cw) k).isSome
    · cases cw
      · obtain ⟨g, hl, hr, hg⟩ := exists_cap hk h h₄.symm h₃
        exact ⟨⟨g, ⟨hl, hr⟩, fun a b => by rw [capValue_eq hk, ← h₂]; exact hg a b⟩⟩
      · obtain ⟨g, hl, hr, hg⟩ := exists_cap hk h h₃.symm h₄
        exact ⟨⟨g, ⟨hl, hr⟩, fun a b => by rw [capValue_eq hk, ← h₁]; exact hg a b⟩⟩
    · have h₀ := not_imp_comm.1 (isSome_cupWord hk) h
      have hF := isFlagRing_cohomology k hk
      refine ⟨⟨0, ⟨fun _ _ => (mul_zero _).symm, fun _ _ => (mul_zero _).symm⟩, fun a b => ?_⟩⟩
      have hb := hF.below (cupBlock i !cw)
      rw [h₀] at hb
      rw [capValue_eq hk, h₀, segre_zero hb (hF.const _) (series_mul_dualGen hk _)]
      rfl
  · have : Subsingleton (iterated k []).1 := subsingleton_cohomology hk
    exact ⟨⟨0, ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩⟩

end ComplementaryLemmas.NStepFlag
