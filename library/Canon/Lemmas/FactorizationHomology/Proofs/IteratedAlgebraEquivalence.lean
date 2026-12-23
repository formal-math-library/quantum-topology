import Canon.ChainFactorization.DefectTriple.Proofs.Additivity.CubeUniqueness
import Canon.Lemmas.FactorizationHomology.Proofs.IteratedAlgebraUnique
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport

/-!
# Algebras over the little cubes and their iterated algebras determine each other

Two algebras over the little `n`-cubes are equivalent if and only if their iterated algebras are.
For `n ≥ 1` and values in a good symmetric monoidal infinity-category every algebra with `n`
compatible multiplications is an iterated algebra, so passing to the iterated algebra is a
bijection between equivalence classes.

## Main results

* `FactorizationHomology.IsIteratedAlgebraOf.areNaturallyEquivalentOver_iff`
* `FactorizationHomology.exists_isIteratedAlgebraOf_forall_areNaturallyEquivalentOver`
-/

universe u

open CategoryTheory SSet InfinityCat

namespace FactorizationHomology

variable {n : ℕ}

/-- Two algebras over the little cubes are equivalent if and only if their iterated algebras
are. -/
theorem IsIteratedAlgebraOf.areNaturallyEquivalentOver_iff {V C : SSet.{u}} {q : V ⟶ NFin.{u}}
    {p : C ⟶ NDelta.{u} n} {t : C ⟶ V} {𝔸 𝔸' : (cubeFamilies.{u} n : SSet.{u}) ⟶ V}
    {A A' : NDelta.{u} n ⟶ C} (h : IsIteratedAlgebraOf q p t 𝔸 A)
    (h' : IsIteratedAlgebraOf q p t 𝔸' A') :
    AreNaturallyEquivalentOver q 𝔸 𝔸' ↔ AreNaturallyEquivalentOver p A A' := by
  refine ⟨h.areNaturallyEquivalentOver h', fun e => ?_⟩
  obtain ⟨hn, hq, ht, h𝔸, -, hr⟩ := h
  obtain ⟨-, -, -, h𝔸', -, hr'⟩ := h'
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := hq.isCoCartesianFibration.1
  have := quasicategory_of_innerFibration q
  refine areNaturallyEquivalentOver_of_toCubeFamilies hn hq h𝔸 h𝔸' ?_
  exact (hr.symm_of_nerve.trans_of_nerve
    ((e.comp_of_comm t (NDelta.cut n) ht.w).precomp_of_quasicategory _)).trans_of_nerve hr'

/-- For `n ≥ 1` every algebra with `n` compatible multiplications in a good symmetric monoidal
infinity-category is the iterated algebra of an algebra over the little cubes, which is unique up
to natural equivalence over the base. -/
theorem exists_isIteratedAlgebraOf_forall_areNaturallyEquivalentOver {V C : SSet.{u + 1}}
    {q : V ⟶ NFin.{u + 1}} {p : C ⟶ NDelta.{u + 1} n} {t : C ⟶ V} (hn : 0 < n) (hq : IsGood q)
    (ht : IsCutPullback q p t) {A : NDelta.{u + 1} n ⟶ C}
    (hA : IsDeltaAlg (𝟙 (NDelta.{u + 1} n)) p A) :
    ∃ 𝔸, IsIteratedAlgebraOf q p t 𝔸 A ∧
      ∀ 𝔸', IsIteratedAlgebraOf q p t 𝔸' A → AreNaturallyEquivalentOver q 𝔸 𝔸' := by
  obtain ⟨𝔸, h⟩ := Iterated.exists_isIteratedAlgebraOf_of_isDeltaAlg hq ht hn hA
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := hq.isSymmetricMonoidal.isCoCartesianFibration.1
  have := quasicategory_of_innerFibration q
  exact ⟨𝔸, h, fun 𝔸' h' => (h.areNaturallyEquivalentOver_iff h').2
    (h.areNaturallyEquivalentOver h (.refl_of_quasicategory q 𝔸))⟩

end FactorizationHomology
