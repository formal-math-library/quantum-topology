/-
The theorem of Ayala and Francis in dimension zero: proof.
-/
import Canon.HomologyTheories.DimensionZero.Statements
import Canon.HomologyTheories.Proofs.Currying.AdjointEquivalenceCriterion
import Canon.HomologyTheories.Proofs.Descent.Excision
import Canon.HomologyTheories.Proofs.KanExtension.Invariance
import Canon.HomologyTheories.Proofs.Point.KanExtension
import Canon.HomologyTheories.Proofs.Point.Restriction

/-!
# Homology theories for zero-dimensional manifolds: proof

* `HomologyTheories.adjoint_equivalence_algDisk_homologyTheory_zero_proved`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat
open FactorizationHomology

namespace HomologyTheories

/-- **Theorem of Ayala and Francis in dimension `0`.**  Restriction to disks is an isomorphism
of ∞-categories from homology theories to disk algebras, and its inverse is factorization
homology.

Route: this departs from the published proof (Theorem 3.24), which takes as left adjoint of
restriction the symmetric monoidal left Kan extension (Proposition 3.7), shows that its values
satisfy excision (Lemma 3.18, from a Kan extension along preimages, Lemma 3.12 and Proposition
3.23), and proves that the counit is invertible by induction on handle decompositions.  In
dimension 0 every manifold is a disk (`diskOp_zero_eq_top`), so restriction is an isomorphism
(`exists_iso_algDisk_homologyTheory_zero`), every functor is left Kan extended from disks
(`leftKanExtendedFromDisks_zero`) and so satisfies excision when it is symmetric monoidal
(Lemma 3.18: `isExcisive_of_leftKanExtendedFromDisks`, by descent along disks in place of the
Kan extension along preimages), and no induction is needed.  The hypothesis on sifted colimits
is not used. -/
theorem adjoint_equivalence_algDisk_homologyTheory_zero_proved {V : SSet.{u + 1}}
    (q : V ⟶ NFin.{u + 1}) [IsSymmetricMonoidal q]
    (_hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q) :
    ∃ (int : AlgDisk 0 q ⟶ HomologyTheory 0 q) (ev : HomologyTheory 0 q ⟶ AlgDisk 0 q)
      (adj : InfinityCat.Adjunction int ev),
      (∀ A (F : MfldOp.{u} 0 ⟶ V), F = HomologyTheory.toHom 0 q (int.hom.app _ A) →
        (∀ (M : TopCat.{u}) (hM : IsFinitaryManifold 0 M),
          IsFactorizationHomology 0 q A ⟨M, hM⟩ F) ∧ LeftKanExtendedFromDisks 0 q F) ∧
        IsDiskRestriction 0 q ev ∧ adj.IsAdjointEquivalence := by
  obtain ⟨e, he, hA⟩ := exists_iso_algDisk_homologyTheory_zero q
    fun F hF => isExcisive_of_leftKanExtendedFromDisks hF (leftKanExtendedFromDisks_zero hF.1)
  obtain ⟨adj, hadj⟩ := exists_isAdjointEquivalence e.hom e.inv
    ((congrArg (fun φ : AlgDisk 0 q ⟶ AlgDisk 0 q => AreNaturallyEquivalent (𝟙 _) φ.hom)
      e.hom_inv_id).mpr (areNaturallyEquivalent_refl _))
    ((congrArg (fun φ : HomologyTheory 0 q ⟶ HomologyTheory 0 q =>
      AreNaturallyEquivalent φ.hom (𝟙 _)) e.inv_hom_id).mpr (areNaturallyEquivalent_refl _))
  refine ⟨e.hom, e.inv, adj, fun A F hF => ?_, he, hadj⟩
  have hs : IsSymMonFunctor (MfldOp.proj 0) q F :=
    hF ▸ (vertex_mem_fullSubcomplex_iff _).1 (e.hom.hom.app _ A).1.2.2
  have hL : LeftKanExtendedFromDisks 0 q F := leftKanExtendedFromDisks_zero hs.1
  exact ⟨fun M hM => isFactorizationHomology_of_restriction_eq hL A (hF ▸ hA A) ⟨M, hM⟩, hL⟩

end HomologyTheories
