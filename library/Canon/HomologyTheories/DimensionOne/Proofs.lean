/-
The theorem of Ayala and Francis in dimension one: proof.
-/
import Canon.HomologyTheories.DimensionOne.Statements
import Canon.HomologyTheories.Proofs.Assembly.Equivalence
import Canon.HomologyTheories.Proofs.Descent.Excision
import Canon.HomologyTheories.Proofs.Determination.GluingComparison
import Canon.HomologyTheories.Proofs.Determination.SmallSlices
import Canon.HomologyTheories.Proofs.Line.CollarGluing
import Canon.HomologyTheories.Proofs.Monoidal.Monoidal
import Canon.HomologyTheories.Proofs.Sifted.DiskSifted
import Canon.HomologyTheories.Proofs.Small.SmallSifted

/-!
# Homology theories for one-dimensional manifolds: proof

* `HomologyTheories.adjoint_equivalence_algDisk_homologyTheory_one_proved`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat InfinityCat.Rectification FactorizationHomology

noncomputable section

namespace HomologyTheories

/-- **Theorem of Ayala and Francis in dimension `1`.**

Route: the plan is that of Theorem 3.24 of the source, with these lemmas for what it cites.
Proposition 3.7 (the symmetric monoidal left Kan extension is the left adjoint) is
`exists_extension_evalAlgDisk`, a Kan extension with the disk algebra as a parameter, with
`isSymMonFunctor_of_hasSectionColimit`; Corollary 3.22 (disks over a manifold are sifted) is
`isSifted_memberSlice`; Lemma 3.18 (excision) is `isExcisive_of_leftKanExtendedFromDisks`; the
invertibility of the counit is `leftKanExtendedFromDisks_of_isExcisive_of_small`, made natural
in the theory by `areNaturallyEquivalentOver_evalHomologyTheory`.  Departures: excision comes
from descent along the disks in the members of a cover (`isExcisive_of_hasDiskDescent`), so
Corollary 3.12 (bar constructions on an interval) and Proposition 3.23 (push-forward) are not
used; the induction over handles is a single collar-gluing of each finitary 1-manifold from
disks (`exists_isCollarGluing_disk_preimages`); only sifted colimits are assumed in `V`, so the
adjunction comes from the equivalence (`exists_adjointEquivalence_of_extension`) and not from an
adjoint functor theorem. -/
theorem adjoint_equivalence_algDisk_homologyTheory_one_proved {V : SSet.{u + 1}}
    (q : V ⟶ NFin.{u + 1}) [IsSymmetricMonoidal q]
    (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → InfinityCat.IsSifted K →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q) :
    ∃ (int : AlgDisk 1 q ⟶ HomologyTheory 1 q) (ev : HomologyTheory 1 q ⟶ AlgDisk 1 q)
      (adj : InfinityCat.Adjunction int ev),
      (∀ A (F : MfldOp.{u} 1 ⟶ V), F = HomologyTheory.toHom 1 q (int.hom.app _ A) →
        (∀ (M : TopCat.{u}) (hM : IsFinitaryManifold 1 M),
          IsFactorizationHomology 1 q A ⟨M, hM⟩ F) ∧ LeftKanExtendedFromDisks 1 q F) ∧
        IsDiskRestriction 1 q ev ∧ adj.IsAdjointEquivalence := by
  have hq : IsSymmetricMonoidal q := inferInstance
  have hsmall := exists_small_sifted_diskSlice (n := 1) isSifted_memberSlice.{u}
  have hsymmon : ∀ (b : MfldOp.{u} 1 ⟶ elements q)
      (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = MfldOp.proj 1),
      (∀ x, Bridge.HasSectionColimit (IsDiskVertex 1) b hb x) →
      IsSymMonFunctor ((DiskOp.{u} 1).ι ≫ MfldOp.proj 1) q
        ((DiskOp.{u} 1).ι ≫ b ≫ elementsToTotal q) →
      IsSymMonFunctor (MfldOp.proj.{u} 1) q (b ≫ elementsToTotal q) := fun b hb hcol hdisks =>
    isSymMonFunctor_of_hasSectionColimit hq hV
      (fun x _ => let ⟨K, i, hs, _, hK, hi⟩ := hsmall x; ⟨K, i, hs, hK, hi⟩)
      b hb (fun x _ => hcol x) hdisks
  have hdetect : DisksDetectInvertible 1 q := fun F G h hF hG h₀ h₁ hb hdisk M =>
    let ⟨f, hf, hl, hr, hc, hU⟩ := exists_isCollarGluing_disk_preimages M
    isEquivalenceEdge_track_pt_of_diskPreimages hF hG h₀ h₁ hb hdisk f hf hl hr hc hU
  exact exists_adjointEquivalence_of_determination hV (fun x _ => hsmall x) hsymmon
    isExcisive_of_leftKanExtendedFromDisks
    (leftKanExtendedFromDisks_of_isExcisive_of_small hV (fun x _ => hsmall x) hdetect hsymmon
      isExcisive_of_leftKanExtendedFromDisks)

end HomologyTheories

end
