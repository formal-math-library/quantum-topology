import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Curry
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Lifting
import Canon.Lemmas.CobordismProgram.SpectrumMaps.Extension
import Canon.Lemmas.HigherCat.KanReplacementFunctor

/-!
# Maps into an injective symmetric spectrum

Let `E` be an injective symmetric spectrum. Restriction of maps into `E` along an injective level
equivalence is an equivariant trivial fibration, and the levels of the spectrum of maps from `A` to
`E` are Kan complexes. If all morphisms out of `A` lift through the equivariant trivial fibrations,
the spectrum of maps from `A` to `E` is injective.

## Main statements

* `ComplementaryLemmas.SymmetricSmash.equivariantTrivialFibrations_homRestrict`
* `ComplementaryLemmas.SymmetricSmash.kanComplex_homSpectrum`
* `ComplementaryLemmas.SymmetricSmash.isInjective_homSpectrum`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open SSet.SymmetricSpectrum

noncomputable section

namespace ComplementaryLemmas.SymmetricSmash

variable {A X Y E : SSet.SymmetricSpectrum.{u}}

/-- Restriction of maps into an injective spectrum along an injective level equivalence lifts
equivariantly against injections. -/
theorem equivariantTrivialFibrations_homRestrict (hE : IsInjective E) (i : X ⟶ Y)
    (hi : ∀ n, Mono (Hom.app i n)) (hi' : ∀ n, SSet.IsWeakEquivalence (Hom.app i n)) :
    equivariantTrivialFibrations (homRestrict i E) := by
  intro q K L κ τ j _ f g hj hf hg h
  exact exists_extension (ρ := MonoidHom.id (Equiv.Perm (Fin q))) hE Function.injective_id hi hj
    (fun m => by
      have := hi m
      exact isWeakEquivalence_unionProd_left _ (hi' m) _) hf hg h

/-- A symmetric spectrum all of whose morphisms lift through the equivariant trivial fibrations. -/
def HasEquivariantLifts (A : SSet.SymmetricSpectrum.{u}) : Prop :=
  ∀ ⦃Z Q : SSet.SymmetricSpectrum.{u}⦄ (p : Z ⟶ Q), equivariantTrivialFibrations p →
    ∀ f : A ⟶ Q, ∃ g : A ⟶ Z, g ≫ p = f

/-- The spectrum of maps to an injective spectrum is injective. -/
theorem isInjective_homSpectrum (hA : HasEquivariantLifts A) (hE : IsInjective E) :
    IsInjective (homSpectrum A E) := by
  intro B C i hi hi' g
  obtain ⟨l, hl⟩ := hA _ (equivariantTrivialFibrations_homRestrict hE i hi hi')
    (curry (symmetryHom B A ≫ uncurry g))
  have e : smashWhiskerRight i A ≫ uncurry l = symmetryHom B A ≫ uncurry g := by
    refine (curryEquiv B A E).injective ((curry_whiskerRight i (uncurry l)).trans ?_)
    exact (congrArg (· ≫ homRestrict i E) ((curryEquiv C A E).apply_symm_apply l)).trans hl
  refine ⟨curry (symmetryHom A C ≫ uncurry l), ?_⟩
  rw [← curry_whiskerLeft, ← Category.assoc, smashWhiskerLeft_symmetryHom, Category.assoc, e,
    ← Category.assoc, symmetryHom_comp, Category.id_comp]
  exact (curryEquiv A B E).apply_symm_apply g

/-- The levels of the spectrum of maps to an injective spectrum are Kan complexes. -/
theorem kanComplex_homSpectrum (A : SSet.SymmetricSpectrum.{u}) (hE : IsInjective E) (q : ℕ) :
    SSet.KanComplex ((homSpectrum A E).X q) := by
  refine SSet.Ulift.kanComplex_of_exists_filler fun n i f => ?_
  obtain ⟨l, hl, -⟩ := exists_extension_of_mono (i := fromTrivial A) (j := (Λ[n + 1, i]).ι) (f := f)
    (g := toUnit _ ≫ (homSpectrum SSet.SymmetricSpectrum.trivial.{u} E).base q) hE
    (fun m => ⟨fun a b _ => toUnit_unique a b⟩)
    (fun m => CobordismProgram.Extension.isWeakEquivalence_unionProd_right _
      (HigherCat.IsWeakEquivalence.of_comp_left
        (HigherCat.isWeakEquivalence_of_isIso (SSet.Subcomplex.toRange _))
        (HigherCat.IsWeakEquivalence.of_anodyneExtensions (SSet.anodyneExtensions.horn_ι i))))
    (eval_ext fun m k y l => (eval_pt _ l).trans (eval_pt _ l).symm)
  exact ⟨l, hl.symm⟩

end ComplementaryLemmas.SymmetricSmash
