/-
Handlebodies form the free braided monoidal category on a BP Hopf algebra.
-/
import Canon.Kirby.HandlebodyPresentation.Proofs
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.Laws
import Canon.Lemmas.HandleCalculus.FreeBPHopf.ReadBack.Presentation
import Canon.Lemmas.HandleCalculus.FreeBPHopf.ReadBack.StdMaps
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Laws.All

/-!
# The algebraic presentation of 2-handlebodies: proof

The proof of `Kirby.exists_equivalence_freeBPHopfCat`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace Kirby

open HandlebodyCat HandleCalculus.FreeBP

/-- The category of 4-dimensional 2-handlebodies is the free braided monoidal category on a BP
Hopf algebra: for the BP Hopf algebra of the handles on `1`, some braided monoidal functor from
the free category carries the generating BP Hopf algebra to it, any two such functors are
monoidally isomorphic, and each is an equivalence that is full and faithful.

Route: that the handles form a BP Hopf algebra, which the published proof uses first, is
`exists_bpHopfObj_one_proved`.  Evaluation at the handles is braided, unique up to monoidal
isomorphism and full, as every admissible class is an image (`handleFunctor_full`).

Departure: for faithfulness the source builds an inverse functor from bi-ascending states of the
undotted components, joined to the end by arcs, and shows that these choices do not matter.  Here a
diagram acts on layered states: lists of chords, each with one factor of a power of the generator,
up to exchanges of neighbouring heights, which act by crossings wound by the copairing
(`RibbonData.opsData`).  These operations satisfy the laws of layered states
(`OpsData.layeredLaws`), so they are invariant under 2-deformations
(`LayeredLaws.sem_of_twoDeformation`), and on standard states they read back the morphism whose
image is the diagram (`readsBack`). -/
theorem exists_equivalence_freeBPHopfCat_proved :
    ∃ H : BPHopfObj one, H.HasStructureMaps mulHandle unitHandle comulHandle counitHandle
      antipodeHandle ribbonHandle integralHandle cointegralHandle ∧
      (∃ (Φ : FreeBPHopfCat ⥤ HandlebodyCat) (_ : Φ.Braided),
        BPHopfObj.IsMappedTo Φ FreeBPHopfCat.bpHopfObj H) ∧
      ∀ (Φ : FreeBPHopfCat ⥤ HandlebodyCat) [Φ.Braided],
        BPHopfObj.IsMappedTo Φ FreeBPHopfCat.bpHopfObj H →
          (Φ.IsEquivalence ∧ Φ.Full ∧ Φ.Faithful) ∧
          ∀ (Ψ : FreeBPHopfCat ⥤ HandlebodyCat) [Ψ.Braided],
            BPHopfObj.IsMappedTo Ψ FreeBPHopfCat.bpHopfObj H →
              ∃ e : Φ ≅ Ψ, NatTrans.IsMonoidal e.hom := by
  obtain ⟨H, hH, -⟩ := exists_bpHopfObj_one_proved
  let := FreeBPHopfCat.bpHopfObj.hopf
  let K := RibbonData.ofBP FreeBPHopfCat.bpHopfObj
  exact ⟨H, hH, presentation_of_opsData hH K.opsData
    (stdMaps_of_generators _ rfl rfl rfl rfl (fun _ _ _ => rfl) (fun _ => rfl) rfl fun _ _ => rfl)
    (K.opsData.layeredLaws K.opsLaws)⟩

end Kirby
