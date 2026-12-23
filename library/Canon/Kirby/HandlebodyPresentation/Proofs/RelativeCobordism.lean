/-
Relative cobordisms as the free braided category on a factorizable BP Hopf algebra.
-/
import Canon.Kirby.HandlebodyPresentation.Proofs.Factorizable
import Canon.Lemmas.CategoryTheory.BPHopf.QuotientImage
import Canon.Lemmas.FurtherTheory.HabiroHopf.Equivalence
import Canon.Lemmas.FurtherNotions.BobtchevaPiergallini
import Canon.Lemmas.StatementNotions.RelativeCobordism.Proofs.Functor

/-!
# The presentation of relative cobordisms

The front boundary takes 2-handlebodies to relative cobordisms, every one of which it reaches, and
two of them to the same one just when their Kirby tangles are front boundary equivalent. So the free
category on a factorizable BP Hopf algebra is equivalent to relative cobordisms.

## Main results

* `Kirby.exists_equivalence_freeFactorizableBPHopfCat_proved`: relative cobordisms are the free
  braided category on a factorizable, anomaly-free BP Hopf algebra.
-/

open CategoryTheory FiniteTypeFoundations StatementNotions FurtherNotions.BobtchevaPiergallini

namespace Kirby

open HandlebodyCat

/-- **Relative cobordisms are presented by a factorizable, anomaly-free BP Hopf algebra**, and as
well by a Habiro Hopf algebra.

Route: the source's corollary (p. 8) with its theorem on Habiro Hopf algebras. The free category on
a BP Hopf algebra is 2-handlebodies by `Kirby.exists_equivalence_freeBPHopfCat_proved`. The source's
proposition that Kirby tangles up to front boundary equivalence are relative cobordisms is
`Kirby.boundaryFunctor_full` with `Kirby.boundaryFunctor_map_eq_iff`: every cobordism has a surgery
presentation (`StatementNotions.exists_tangle_presentsCobordism`), equivalent tangles present one
cobordism (`StatementNotions.PresentsCobordism.of_frontBoundaryEquiv`), and tangles that present one
cobordism are equivalent (`StatementNotions.PresentsCobordism.frontBoundaryEquiv`). Lemma 5.2.1 of
Bobtcheva and Piergallini, which reduces the moves to the relations `(f)` and `(n)`, is
`Kirby.HandlebodyCat.exists_ofDiagram_fill_trade` and
`Kirby.HandlebodyCat.exists_trade_framedUnknots`, so the free category modulo these relations is
that of Kirby tangles by `StatementNotions.exists_equivalence_of_map_eq_iff`; the two algebraic
presentations agree by `StatementNotions.exists_isEquivalence_isMappedToBP`. Departure: where the
source quotes the calculus of Kirby for the boundaries of handlebodies, the moves of framed tangles
that present one cobordism are read in the category of Kirby tangles. -/
theorem exists_equivalence_freeFactorizableBPHopfCat_proved :
    ∃ (_ : BraidedCategory RelativeCobordismCat) (B : HandlebodyCat ⥤ RelativeCobordismCat)
      (_ : B.Braided), IsFrontBoundary B ∧ B.Full ∧
      (∀ s t : ℕ, FurtherTheory.IsCobordismBraiding s t
        (β_ (RelativeCobordismCat.of s) (RelativeCobordismCat.of t)).hom) ∧
      ∃ (Φ : FreeBPHopfCat ⥤ HandlebodyCat) (_ : Φ.Braided),
        FurtherTheory.IsBobtchevaPiergallini Φ ∧ Φ.IsEquivalence ∧
        (∃ H : BPHopfObj one, H.HasStructureMaps mulHandle unitHandle comulHandle counitHandle
          antipodeHandle ribbonHandle integralHandle cointegralHandle ∧
          FreeBPHopfCat.bpHopfObj.IsMappedTo Φ H) ∧
        ∃ (Ψ : FreeFactorizableBPHopfCat ⥤ RelativeCobordismCat) (_ : Ψ.Braided),
          (∃ e : FreeFactorizableBPHopfCat.quotientFunctor ⋙ Ψ ≅ Φ ⋙ B,
              NatTrans.IsMonoidal e.hom) ∧
            Nonempty (Ψ.obj FreeFactorizableBPHopfCat.gen ≅ RelativeCobordismCat.of 1) ∧
            Ψ.IsEquivalence ∧
          ∃ K : BPHopfObj FreeFactorizableBPHopfCat.gen,
            K.IsFactorizable ∧ K.IsAnomalyFree ∧
              FreeBPHopfCat.bpHopfObj.IsMappedTo FreeFactorizableBPHopfCat.quotientFunctor K ∧
            ∃ (Γ : FreeHabiroHopfCat ⥤ FreeFactorizableBPHopfCat) (_ : Γ.Braided),
              FreeHabiroHopfCat.habiroHopfObj.IsMappedToBP Γ K ∧ Γ.IsEquivalence := by
  obtain ⟨_, E, _, hE, h, hβ⟩ := exists_equivalence_relativeCobordismCat
  have : boundaryFunctor.EssSurj := ⟨fun n => ⟨HandlebodyCat.mk n, ⟨Iso.refl _⟩⟩⟩
  obtain ⟨H, hH, Φ, hΦ, hmap, hΦE, Ψ, hΨ, he, hgen, hΨE⟩ :=
    exists_equivalence_of_map_eq_iff (boundaryFunctor.toFunctor ⋙ E) fun f g =>
      E.map_injective.eq_iff.trans (boundaryFunctor_map_eq_iff f g)
  obtain ⟨K, hf, hn, hK⟩ := FreeFactorizableBPHopfCat.exists_factorizable_bpHopfObj
  exact ⟨_, boundaryFunctor.toFunctor ⋙ E, inferInstance, h, inferInstance, hβ, Φ, hΦ,
    exists_iso_evalFunctor (structureHandle_eq hH) structureHandle_relation hmap, hΦE,
    ⟨H, hH, hmap⟩, Ψ, hΨ, he, hgen.map (· ≪≫ eqToIso (h.1 one)), hΨE,
    K, hf, hn, hK, exists_isEquivalence_isMappedToBP hf hn hK⟩

end Kirby
