/-
The theorem of Ayala and Francis in dimension two: proof.
-/
import Canon.HomologyTheories.DimensionTwo.Statements
import Canon.HomologyTheories.Proofs.Assembly.Equivalence
import Canon.HomologyTheories.Proofs.Assembly.Hypotheses
import Canon.HomologyTheories.Proofs.Descent.Excision
import Canon.HomologyTheories.Proofs.Determination.SmallSlices
import Canon.HomologyTheories.Proofs.Surface.Decomposition
import Canon.HomologyTheories.Proofs.Surface.Detection

/-!
# Homology theories for two-dimensional manifolds: proof

* `HomologyTheories.adjoint_equivalence_algDisk_homologyTheory_two_proved`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat InfinityCat.Rectification FactorizationHomology

noncomputable section

namespace HomologyTheories

/-- **Theorem of Ayala and Francis in dimension `2`.**

Route: the plan is that of Theorem 3.24 of the source, with these lemmas for what it cites.
Proposition 3.7 (the symmetric monoidal left Kan extension is the left adjoint) is
`exists_extension_evalAlgDisk`, a Kan extension with the disk algebra as a parameter, with
`isSymMonFunctor_of_forall_hasSectionColimit`; Corollary 3.22 (disks over a manifold are sifted)
is `isSifted_memberSlice`; Lemma 3.18 (excision) is `isExcisive_of_leftKanExtendedFromDisks`; the
invertibility of the counit is `leftKanExtendedFromDisks_of_isExcisive_of_small`, made natural in
the theory by `areNaturallyEquivalentOver_evalHomologyTheory`.  Departures: excision comes from
descent along the disks in the members of a cover (`isExcisive_of_hasDiskDescent`), so
Corollary 3.12 (bar constructions on an interval) and Proposition 3.23 (push-forward) are not
used; the induction over thickened spheres and over the handles given by handlebody theory is
replaced by `isBuiltFromDisks_mfld`, fed into `disksDetectInvertible_two`: collared compact
domains (`exists_isCollaredDomain`), end charts (`exists_isEndCharts`) and completion
(`exists_completion`) make a connected finitary surface a closed surface less finitely many
points, the classification of closed surfaces (`Surface.exists_closedType`) gives its type, and
each type is glued from planes (`IsBuiltFromDisks.of_compl_finite`); only sifted colimits are
assumed in `V`, so the adjunction comes from the equivalence
(`exists_adjointEquivalence_of_extension`) and not from an adjoint functor theorem. -/
theorem adjoint_equivalence_algDisk_homologyTheory_two_proved {V : SSet.{u + 1}}
    (q : V ⟶ NFin.{u + 1}) [IsSymmetricMonoidal q]
    (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → InfinityCat.IsSifted K →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q) :
    ∃ (int : AlgDisk 2 q ⟶ HomologyTheory 2 q) (ev : HomologyTheory 2 q ⟶ AlgDisk 2 q)
      (adj : InfinityCat.Adjunction int ev),
      (∀ A (F : MfldOp.{u} 2 ⟶ V), F = HomologyTheory.toHom 2 q (int.hom.app _ A) →
        (∀ (M : TopCat.{u}) (hM : IsFinitaryManifold 2 M),
          IsFactorizationHomology 2 q A ⟨M, hM⟩ F) ∧ LeftKanExtendedFromDisks 2 q F) ∧
        IsDiskRestriction 2 q ev ∧ adj.IsAdjointEquivalence := by
  have hq : IsSymmetricMonoidal q := inferInstance
  exact exists_adjointEquivalence_of_determination hV
    (fun x _ => exists_small_sifted_rightAnodyne_diskSlice x)
    (isSymMonFunctor_of_forall_hasSectionColimit hq hV)
    isExcisive_of_leftKanExtendedFromDisks
    (leftKanExtendedFromDisks_of_isExcisive_of_small hV
      (fun x _ => exists_small_sifted_rightAnodyne_diskSlice x)
      (disksDetectInvertible_two isBuiltFromDisks_mfld)
      (isSymMonFunctor_of_forall_hasSectionColimit hq hV) isExcisive_of_leftKanExtendedFromDisks)

end HomologyTheories

end
