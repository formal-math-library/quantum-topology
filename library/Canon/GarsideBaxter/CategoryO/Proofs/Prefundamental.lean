/-
The q-characters of the positive prefundamental modules.
-/
import Canon.GarsideBaxter.CategoryO.Statements
import Canon.Lemmas.GarsideBaxter.Prefundamental.Character
import Canon.Lemmas.GarsideBaxter.Prefundamental.QCharacterShape
import Canon.Lemmas.GarsideBaxter.Prefundamental.TopWeight

/-!
# The q-characters of the positive prefundamental modules

## Main results

* `GarsideBaxter.Borel.qCharacter_prefundamental_proved`.
-/

namespace GarsideBaxter

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Borel
open scoped ModuleCat

namespace Borel

/-- **q-characters of positive prefundamental modules (Hernandez–Jimbo, Frenkel–Hernandez).**
`L^+_{i,a}` exists in `O`; each of its ℓ-weights is `Ψ_{i,a}` times a constant one, so
`χ_q(L^+_{i,a}) = [Ψ_{i,a}] χ(L^+_{i,a})`; `χ(L^+_{i,a})` does not depend on `a`, is supported
on the weight lattice, and is the limit as `k → ∞` of the normalised characters
`[-kω_i] χ(W^{(i)}_{k,b})` of the Kirillov–Reshetikhin modules, which exist.

Route: in place of Hernandez–Jimbo's asymptotic limit of the Kirillov–Reshetikhin modules, these
modules, twisted by `[-kω_i]` (`Prefundamental.exists_normalizedKR`), are points of families
of highest ℓ-weights polynomial in one parameter through `Ψ_{i,a}` and through `Ψ_{i,B}⁻¹`, along
which the top components are polynomial (`Prefundamental.act_sub_topPoly_smul_mem`). For
Frenkel–Hernandez's lemma on the monomials of bounded depth, cutting a string in two gives
finitely many products of factors `A⁻¹` in each depth (`exists_finset_kirillovReshetikhin`), so
the ℓ-weights at the special points keep the shape they have in the Kirillov–Reshetikhin modules
(`Prefundamental.exists_offset_of_specialisation`): those of `L⁺` are `Ψ_{i,a}` times constants.
This replaces Frenkel–Hernandez's argument with subquotients of `L⁺ ⊗ W`. The weight spaces of
`L⁻` are at most the eventual ones by semicontinuity
(`Prefundamental.exists_finset_finrank_le_of_specialisation`) and at least them by counting in
`L⁻ ⊗ L⁺` (`Prefundamental.finrank_weightSpace_le_of_qCharacter_le`), with multiplicativity from
`QChar.qCharacter_of_isTensorProduct`. In place of the equality of the characters of `L⁺` and
`L⁻`, the antipode and the inversion of `q` turn `L⁻` at `q⁻¹` into `L⁺` at `q`
(`Prefundamental.exists_prefundamental_pos`), and negating the modes takes the
Kirillov–Reshetikhin modules at `q⁻¹` to those at `q`
(`exists_isKirillovReshetikhin_inv`); translations give independence of `a`
(`Prefundamental.character_eq_of_prefundamental`). -/
theorem qCharacter_prefundamental_proved {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (q : ℂˣ) (hfin : C.IsFiniteType) (hsimple : C.IsIndecomposable)
    (_hcoprime : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) (i : I) (a : ℂˣ) :
    (∃ L : ModuleCat.{0} (borel C q),
      IsCategoryO C q L ∧ IsSimpleOfLWeight C q L (prefundamentalLWeight i a 1)) ∧
    (∀ (k : ℕ) (b : ℂˣ), ∃ W : TypeOneModule C q, IsKirillovReshetikhin C q W i k b) ∧
    ∀ L : ModuleCat.{0} (borel C q), IsCategoryO C q L →
      IsSimpleOfLWeight C q L (prefundamentalLWeight i a 1) →
      (∀ Φ, lWeightSpace C q L Φ ≠ ⊥ →
        ∃ ω : I → ℂˣ, Φ = prefundamentalLWeight i a 1 * constantLWeight ω) ∧
      qCharacter C q L =
        lCharacterMul (lClass (prefundamentalLWeight i a 1)) (ofCharacter (character C q L)) ∧
      (∀ (b : ℂˣ) (L' : ModuleCat.{0} (borel C q)), IsCategoryO C q L' →
        IsSimpleOfLWeight C q L' (prefundamentalLWeight i b 1) →
          character C q L' = character C q L) ∧
      (∀ ω : I → ℂˣ, character C q L ω ≠ 0 → ∃ y : I → ℤ, ω = weightCharacter C q y) ∧
      ∀ (b : ℂˣ) (W : ℕ → TypeOneModule C q),
        (∀ k, IsKirillovReshetikhin C q (W k) i k b) →
        IsLimitOfNormalizedCharacters C q (fun k => restrict C q (W k))
          (fun k => weightCharacter C q (Pi.single i (k : ℤ))) (character C q L) := by
  have hpow : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1 := fun n hn he =>
    hn (injective_pow_iff_not_isOfFinOrder.mpr hq (he.trans (pow_zero q).symm))
  obtain ⟨L₀, hL₀, hLO₀⟩ := Prefundamental.exists_prefundamental hfin hsimple hq i a 1
  refine ⟨⟨L₀, hLO₀, hL₀⟩,
    fun k b => exists_typeOneModule_isKirillovReshetikhin (C := C) hfin hpow i k b,
    fun L hLO hL => ?_⟩
  have hshape : ∀ Φ, lWeightSpace C q L Φ ≠ ⊥ →
      ∃ ω : I → ℂˣ, Φ = prefundamentalLWeight i a 1 * constantLWeight ω := fun _ hΦ =>
    Prefundamental.exists_eq_mul_constantLWeight hfin hsimple hq hL hLO hΦ
  have hsupp : ∀ ω : I → ℂˣ, character C q L ω ≠ 0 → ∃ y : I → ℤ, ω = weightCharacter C q y :=
    fun ω hω => by
      obtain ⟨n, rfl⟩ := Prefundamental.exists_eq_rootWeight hfin hsimple hq hL.2
        (fun j => Prefundamental.constantCoeff_prefundamentalLWeight i j a 1) (ν := ω)
        fun h => hω (by rw [character, h, finrank_bot, Nat.cast_zero])
      exact ⟨_, rfl⟩
  refine ⟨hshape,
    Prefundamental.qCharacter_eq_lCharacterMul_of_shape hfin hsimple hq hLO
      (fun j => Prefundamental.constantCoeff_prefundamentalLWeight i j a 1) hshape,
    fun b L' _ hL' => Prefundamental.character_eq_of_prefundamental hfin hsimple hq hL hL',
    hsupp, fun b W hW => ⟨fun k => ?_, fun ω => ?_⟩⟩
  · obtain ⟨-, hbelow, huniq⟩ :=
      Prefundamental.topWeight_kirillovReshetikhin hfin hsimple hq (hW k)
    exact ⟨Baxter.isCategoryO_restrict (W k), huniq, hbelow⟩
  have hmul : ∀ y z : I → ℤ,
      weightCharacter C q (y + z) = weightCharacter C q y * weightCharacter C q z :=
    fun y z => funext fun j => zpow_add _ (y j) (z j)
  by_cases h : ∃ y, ω = weightCharacter C q y
  · obtain ⟨y, rfl⟩ := h
    obtain ⟨K, hK⟩ := Prefundamental.exists_forall_finrank_eq_plus hfin hsimple hq hL y
    refine ⟨K, fun k hk => ?_⟩
    rw [← hmul, character, character, Prefundamental.finrank_weightSpace_restrict,
      hK k hk b (W k) (hW k)]
  · refine ⟨0, fun k _ => ?_⟩
    rw [not_not.1 fun h0 => h (hsupp ω h0)]
    by_contra h0
    obtain ⟨y, hy⟩ := Baxter.exists_eq_weightCharacter_of_weightSpace_restrict_ne_bot (W k)
      fun e => h0 (by rw [character, e, finrank_bot, Nat.cast_zero])
    refine h ⟨y + -Pi.single i (k : ℤ), ?_⟩
    rw [hmul, ← hy, mul_comm, ← mul_assoc, ← hmul, neg_add_cancel]
    exact funext fun j => by simp [weightCharacter]

end Borel

end GarsideBaxter
