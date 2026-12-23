/-
Proof that the invertible objects of a braided fusion category pair with its universal grading
group, perfectly if the braiding is non-degenerate.
-/
import Canon.Lemmas.FurtherTheorems.InvertiblePairing.Perfect
import Canon.Lemmas.TensorCat.UniversalGrading.Factorization
import Canon.FurtherTheorems.InvertiblePairing.Statements

/-!
# Proof: invertible objects pair with the universal grading group

* `FurtherTheorems.InvertiblePairing.exists_monoidHom_aut_id_proved`
-/

namespace FurtherTheorems.InvertiblePairing

open CategoryTheory MonoidalCategory TensorCat

universe w w₁ v u

/-- **Invertible objects pair with the universal grading group**, perfectly if the braiding is
non-degenerate.

Proves: `FurtherTheorems.InvertiblePairing.exists_monoidHom_aut_id`.
Route: the proof of Drinfeld–Gelaki–Nikshych–Ostrik, Lemma 3.31. That `α(X)` is a tensor
automorphism and multiplicative in `X`, which they call straightforward, is
`FurtherTheorems.exists_monoidHom_aut_identity`; it rests on the fact that `α(X)_Y` is the only
endomorphism that becomes the double braiding when it is tensored with `X`. The universal grading
and its characters (Proposition 2.3) are `TensorCat.exists_universalGrading` and
`TensorCat.exists_mulEquiv_autIdentity_characters`. As in the source, perfectness comes from the
faithful grading by the characters of the group of invertible objects, whose trivial component
centralizes the invertible objects and so is the adjoint subcategory:
`TensorCat.exists_mulEquiv_monoidHom_of_universalGrading`, read for `α` in
`FurtherTheorems.exists_pairing_of_isUniversal`. -/
theorem exists_monoidHom_aut_id_proved (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
    [BraidedCategory C] :
    ∃ a : InvertibleClasses C →* Aut (LaxMonoidalFunctor.of (𝟭 C)),
      (∀ (x : InvertibleClasses C) (X X' : C) [ExactPairing X X'] [IsIso (η_ X X')],
        toSkeleton X = x → (a x).hom.hom = (identityAut X X').hom) ∧
      (HasTrivialMugerCenter C → Function.Bijective a) ∧
      (∃ (U : Type u) (_ : Group U) (γ : Grading U C), γ.IsUniversal) ∧
      ∀ (U : Type w₁) [Group U] (γ : Grading U C), γ.IsUniversal →
        ∃ e : Aut (LaxMonoidalFunctor.of (𝟭 C)) ≃* (U →* kˣ), IsCharacterIdentification γ e ∧
          (HasTrivialMugerCenter C → IsPerfect (e.toMonoidHom.comp a)) := by
  obtain ⟨a, ha⟩ := exists_monoidHom_aut_identity C
  obtain ⟨U₀, _, γ₀, hγ₀, hγ₀1, -⟩ := exists_universalGrading.{w, u} k (C := C)
  have huniv : γ₀.IsUniversal := ⟨hγ₀, fun G _ δ hδ =>
    (existsUnique_component_le_and_surjective k γ₀ hγ₀ hγ₀1.le δ hδ).1⟩
  refine ⟨a, fun x X X' _ _ hx => NatTrans.ext (funext fun Y => ?_),
    fun hC => (exists_pairing_of_isUniversal k hC γ₀ huniv a ha).1, ⟨U₀, _, γ₀, huniv⟩,
    fun U _ γ hγ => ?_⟩
  · have hX' : IsInvertible X' :=
      .of_tensorIso (β_ X' X ≪≫ (asIso (η_ X X')).symm) (asIso (η_ X X')).symm
    have h : closedMonodromy X X' Y = (identityAut X X').hom.app Y := by
      simp [identityAut, coevIso, closedMonodromy]
    exact whiskerRight_injective (isInvertible_of_toSkeleton_eq hx)
      ((ha x X hx Y).trans (h ▸ (closedMonodromy_whiskerRight hX' Y).symm))
  · obtain ⟨e, he⟩ := exists_mulEquiv_autIdentity_characters k γ hγ.1
      (component_one_le_adjointPart_of_factors k γ fun G _ δ hδ => (hγ.2 G δ hδ).exists)
    refine ⟨e, he, fun hC => ?_⟩
    obtain ⟨-, B, hB, hB', hval⟩ := exists_pairing_of_isUniversal k hC γ hγ a ha
    have h : e.toMonoidHom.comp a = B := MonoidHom.ext fun g => MonoidHom.ext fun u => by
      obtain ⟨Y, hY, hY0⟩ := hγ.1 u
      exact Units.ext (smul_id_inj (fun h0 => hY0 ((Limits.IsZero.iff_id_eq_zero _).2 h0))
        ((he (a g) u Y hY).symm.trans (hval g u Y hY)))
    rw [h]
    exact ⟨hB, hB'⟩

end FurtherTheorems.InvertiblePairing
