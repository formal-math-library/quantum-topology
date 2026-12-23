import Canon.DerivedGeometry.CotangentSpace
import Mathlib.Algebra.Homology.Embedding.HomEquiv

/-!
# Connective complexes as normalised chains

By the correspondence of Dold and Kan a chain complex of modules without terms in negative degrees
is the complex of normalised chains of a simplicial module.

## Main results

* `MainEquivalence.full_normalisedChains`: every chain map comes from a simplicial map.
* `MainEquivalence.exists_iso_normalisedChains`: the simplicial module.
-/

universe u

open CategoryTheory Simplicial Limits DerivedGeometry

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

/-- The natural degrees are related as they are among the integers. -/
instance isRelIff_natDegrees : natDegrees.IsRelIff :=
  inferInstanceAs (ComplexShape.Embedding.mk' _ _ _ _ _).IsRelIff

/-- Every chain map between normalised chains comes from a simplicial map. -/
instance full_normalisedChains : (normalisedChains K).Full :=
  have : (AlgebraicTopology.normalizedMooreComplex (ModuleCat.{u} K)).Full :=
    inferInstanceAs (CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)).functor.Full
  Functor.Full.comp _ _

/-- **A complex without terms in negative degrees consists of normalised chains.** -/
theorem exists_iso_normalisedChains {L : ChainComplex (ModuleCat.{u} K) ℤ}
    (hL : ∀ i < 0, IsZero (L.X i)) :
    ∃ M : SimplicialObject (ModuleCat.{u} K), Nonempty (L ≅ (normalisedChains K).obj M) := by
  let R := L.restriction natDegrees
  have h : natDegrees.HasLift (𝟙 R) := fun j hj i' hi' => (hj.2 (j + 1) (by
    simp [natDegrees])).elim
  let ψ : L ⟶ R.extend natDegrees := natDegrees.liftExtend (𝟙 R) h
  have : ∀ i, IsIso (ψ.f i) := fun i => by
    by_cases hi : 0 ≤ i
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      exact (natDegrees.isIso_liftExtend_f_iff (𝟙 R) h (i := n) rfl).2
        (inferInstanceAs (IsIso (𝟙 (R.X n))))
    · exact ⟨0, (hL i (not_le.1 hi)).eq_of_src _ _,
        (R.isZero_extend_X natDegrees i fun n hn => hi (hn ▸ Int.natCast_nonneg n)).eq_of_src _ _⟩
  have := HomologicalComplex.Hom.isIso_of_components ψ
  let e := CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)
  exact ⟨e.inverse.obj R, ⟨asIso ψ ≪≫
    (natDegrees.extendFunctor _).mapIso (e.counitIso.app R).symm⟩⟩

end MainEquivalence
end
