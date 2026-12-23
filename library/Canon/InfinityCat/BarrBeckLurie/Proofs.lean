/-
Proof of the Barr–Beck–Lurie monadicity theorem and its dual.
-/
import Canon.Bridge.Proofs.InfinityCat.SplitModules.Realization
import Canon.InfinityCat.BarrBeckLurie.Statements
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.InfinityCat.Monadicity.AdjointComposite
import Canon.Lemmas.InfinityCat.Monadicity.Comonadic
import Canon.Lemmas.InfinityCat.Monadicity.Comparison
import Canon.Lemmas.InfinityCat.Monadicity.FreeEndofunctor
import Canon.Lemmas.InfinityCat.Monadicity.ForgetModulesConservative
import Canon.Lemmas.InfinityCat.Monadicity.FreeModule
import Canon.Lemmas.InfinityCat.Monadicity.Proofs.ComparisonMonadic
import Canon.Lemmas.InfinityCat.Monadicity.Proofs.ModuleReflect
import Canon.Lemmas.InfinityCat.Monadicity.Transfer

/-!
# The Barr–Beck–Lurie theorem: proof

The forward direction is the comparison functor of the monad of the adjunction, the converse the
transfer of the properties of the forgetful functor of the modules along the equivalence, and
the dual the same theorem for the opposite infinity-categories.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CobordismGeneral.Localisation

namespace InfinityCat

attribute [local instance] Adjunction.quasicategory_obj

open Monadicity in
/-- The monadicity clauses of the theorem. -/
theorem barrBeckLurie_monadic {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Adjunction F G) :
    ((IsConservative G.hom ∧
          ∀ V : SimplicialObjectIn D.obj, IsGSplit G.hom V → HasPreservedRealization G.hom V) ↔
        ∃ (T : (monads C.obj) _⦋0⦌) (e : D.obj ⟶ monadModules C.obj T),
          IsEquivalence e ∧ SSet.NatEquiv (e ≫ monadModulesForget C.obj T) G.hom) ∧
      ((IsConservative G.hom ∧
          ∀ V : SimplicialObjectIn D.obj, IsGSplit G.hom V → HasPreservedRealization G.hom V) ↔
        ∃ (E X : SSet.{u}) (p : E ⟶ nerve (DeltaCat.{u} 1)ᵒᵖ) (r : X ⟶ E)
          (U : (tensoredUnderlying p r : SSet.{u}) ⟶ C.obj) (a : (algebraObjects p) _⦋0⦌)
          (e : D.obj ⟶ leftModulesOver p r a),
          IsLeftTensored p r ∧ IsEquivalence U ∧ IsEquivalence e ∧
            SSet.NatEquiv (e ≫ leftModulesForget p r a ≫ U) G.hom) ∧
      ∀ (T : (monads C.obj) _⦋0⦌) (e : D.obj ⟶ monadModules C.obj T),
        IsEquivalence e → SSet.NatEquiv (e ≫ monadModulesForget C.obj T) G.hom →
          SSet.NatEquiv (monadEndofunctor C.obj T) (F.hom ≫ G.hom) := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  have hG : SSet.NatEquiv (adj.comparison ≫ monadModulesForget C.obj adj.monad) G.hom := by
    rw [adj.comparison_forget]
    exact natEquiv_of_areNaturallyEquivalent (areNaturallyEquivalent_refl _)
  refine ⟨⟨fun ⟨hcons, hsplit⟩ => ⟨adj.monad, adj.comparison,
      adj.isEquivalence_comparison hcons hsplit, hG⟩, ?_⟩, ⟨fun ⟨hcons, hsplit⟩ => ?_, ?_⟩, ?_⟩
  · rintro ⟨T, e, he, heG⟩
    have := he.2.1
    have hcons := isConservative_monadModulesForget C.obj T
    have hsplit := fun W => hasPreservedRealization_monadModulesForget (T := T) W
    exact monadicity_conditions_of_isEquivalence he (areNaturallyEquivalent_of_natEquiv heG)
      hcons hsplit
  · exact ⟨_, _, compositionMonoidal C.obj, evaluationAction C.obj, evaluationUnderlying C.obj,
      adj.monad, adj.comparison, isLeftTensored_evaluationAction C.obj,
      isEquivalence_evaluationUnderlying, adj.isEquivalence_comparison hcons hsplit, hG⟩
  · rintro ⟨E, X, p, r, U, a, e, hr, hU, he, heG⟩
    have := he.2.1
    obtain ⟨hcons, hsplit⟩ := hr.monadicity_conditions a hU
    exact monadicity_conditions_of_isEquivalence he (areNaturallyEquivalent_of_natEquiv heG)
      hcons hsplit
  · intro T e he heG
    have hM := he.2.1
    obtain ⟨free, ⟨adjU⟩, hfree⟩ := exists_freeAdjunction hM (exists_freeModule T)
    refine natEquiv_of_areNaturallyEquivalent (hfree.symm.trans
      (areNaturallyEquivalent_comp_of_adjunctions adj
        (e := (ObjectProperty.homMk e : D ⟶ ⟨monadModules C.obj T, hM⟩)) he adjU ?_))
    exact areNaturallyEquivalent_of_natEquiv heG

/-- The Barr–Beck–Lurie theorem and its dual.

Route: Lurie, *Higher algebra*, proof of Theorem 4.7.3.5, with these lemmas for what it cites.
Endomorphism monad and comparison functor: `Adjunction.monad`, `Adjunction.comparison`, from a
final compatible pair in place of Section 4.7.1.  Corollary 4.2.3.2:
`Monadicity.isConservative_monadModulesForget`.  Lemma 4.7.3.12:
`IsLeftTensored.hasPreservedRealization_leftModulesForget` for any left action, with the case of
evaluation `Monadicity.hasPreservedRealization_monadModulesForget`, by
`exists_isColimitCocone_of_split` (Lemma HTT.6.1.3.16), `IsColimitCocone.comp_of_isSplit`
(Remark 4.7.2.4), `IsLeftTensored.isInitialOver_toDiagrams` (Proposition HTT.4.3.1.10),
`IsLeftTensored.exists_isColimitCocone_leftModulesOver` (Corollary 4.2.3.5) and
`exists_isColimitCocone_sections_of` (Lemma 3.2.2.9).  Clause (b): evaluation of endofunctors one
way, `IsLeftTensored.monadicity_conditions` the other.  Lemma 4.7.3.13:
`Adjunction.isEquivalence_comparison`, with reflection of split colimits
`Monadicity.isColimitCocone_of_comp_monadModulesForget` (Remark 4.7.3.7), bar resolutions
`Monadicity.exists_freeResolution` (Example 4.7.2.7) and free modules
`Monadicity.exists_freeModule`, `Monadicity.isUniversalArrow_monadModulesForget` (Corollary
4.2.4.8).  Departures: modules are sections over `N(Δᵒᵖ)` from the start, so Proposition 4.2.2.12
and Lemma 4.2.2.20 are not needed; the comparison is shown to be an equivalence by lifting
resolutions along an inner fibration, with no partially defined adjoint; the converse moves both
conditions along the equivalence (`monadicity_conditions_of_isEquivalence`); the endofunctor is
compared by uniqueness of adjoints (`areNaturallyEquivalent_comp_of_adjunctions`); the dual, not
proved in the source, is the theorem for opposites (`comonadic_of_monadic_opposite`). -/
theorem barrBeckLurie_proved {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Adjunction F G) :
    (((IsConservative G.hom ∧
          ∀ V : SimplicialObjectIn D.obj, IsGSplit G.hom V → HasPreservedRealization G.hom V) ↔
        ∃ (T : (monads C.obj) _⦋0⦌) (e : D.obj ⟶ monadModules C.obj T),
          IsEquivalence e ∧ AreEquivalentFunctors (e ≫ monadModulesForget C.obj T) G.hom) ∧
      ((IsConservative G.hom ∧
          ∀ V : SimplicialObjectIn D.obj, IsGSplit G.hom V → HasPreservedRealization G.hom V) ↔
        ∃ (E X : SSet.{u}) (p : E ⟶ nerve (DeltaCat.{u} 1)ᵒᵖ) (r : X ⟶ E)
          (U : (tensoredUnderlying p r : SSet.{u}) ⟶ C.obj) (a : (algebraObjects p) _⦋0⦌)
          (e : D.obj ⟶ leftModulesOver p r a),
          IsLeftTensored p r ∧ IsEquivalence U ∧ IsEquivalence e ∧
            AreEquivalentFunctors (e ≫ leftModulesForget p r a ≫ U) G.hom) ∧
      ∀ (T : (monads C.obj) _⦋0⦌) (e : D.obj ⟶ monadModules C.obj T),
        IsEquivalence e → AreEquivalentFunctors (e ≫ monadModulesForget C.obj T) G.hom →
          AreEquivalentFunctors (monadEndofunctor C.obj T) (F.hom ≫ G.hom)) ∧
    (((∃ (T : (comonads D.obj) _⦋0⦌) (e : C.obj ⟶ comonadComodules D.obj T),
          IsEquivalence e ∧ AreEquivalentFunctors (e ≫ comonadComodulesForget D.obj T) F.hom) ↔
        IsConservative F.hom ∧
          ∀ V : CosimplicialObjectIn C.obj, IsFSplit F.hom V → HasPreservedTotalization F.hom V) ∧
      ∀ (T : (comonads D.obj) _⦋0⦌) (e : C.obj ⟶ comonadComodules D.obj T),
        IsEquivalence e → AreEquivalentFunctors (e ≫ comonadComodulesForget D.obj T) F.hom →
          AreEquivalentFunctors (comonadEndofunctor D.obj T) (G.hom ≫ F.hom)) :=
  ⟨barrBeckLurie_monadic adj,
    comonadic_of_monadic_opposite adj fun adj' =>
      ⟨(barrBeckLurie_monadic adj').1, (barrBeckLurie_monadic adj').2.2⟩⟩

end InfinityCat
