/-
The proof of the theorem of Ayala and Francis.
-/
import Canon.FactorizationHomology.Statements
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Equivalence
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Formal.Equivalence
import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.Class

/-!
# Factorization homology of topological manifolds: proofs

* `FactorizationHomology.adjoint_equivalence_algDisk_homologyTheory_proved`: disk algebras and
  homology theories are equivalent, by factorization homology and restriction to disks.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat FurtherTheory

namespace FactorizationHomology

/-- **Theorem of Ayala and Francis** (Theorem 1.2, proved as Theorem 3.24 of the source).

Route: the source's proof of Theorem 3.24. Left Kan extension of disk algebras to manifolds is
symmetric monoidal and left adjoint to restriction (Proposition 3.7):
`GluedHomology.hasMonoidalExtensions` and
`GluedHomology.HasMonoidalExtensions.exists_adjointEquivalence`. Factorization homology satisfies
⊗-excision (Lemma 3.18): `GluedHomology.isExcisive_of_hasDiskDescent`; departure: it has descent
along disks, `GluedHomology.hasDiskDescent_of_isExtendedFrom`, which replaces the push-forward
formula (Proposition 3.23) and the bar construction (Corollary 3.12). The counit is invertible:
`GluedHomology.isEquivalenceEdge_track_pt_of_isGluedClass`; departure: the induction runs over the
collar-gluings that build a finitary manifold, so that the handle decompositions of
Kirby–Siebenmann, Quinn and Moise and the smoothing of punctured 4-manifolds are not used. -/
theorem adjoint_equivalence_algDisk_homologyTheory_proved (n : ℕ) {V : SSet.{u + 1}}
    (q : V ⟶ NFin.{u + 1}) [IsSymmetricMonoidal q]
    (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q) :
    ∃ (int : GluedAlgDisk n q ⟶ GluedHomologyTheory n q)
      (ev : GluedHomologyTheory n q ⟶ GluedAlgDisk n q) (adj : InfinityCat.Adjunction int ev),
      (∀ A, IsGluedFactorizationHomology n q A
        (GluedHomologyTheory.toHom n q (int.hom.app _ A))) ∧
        IsGluedDiskRestriction n q ev ∧ adj.IsAdjointEquivalence := by
  have hd := GluedHomology.fullSubcomplex_isDiskVertex (gluedClass.{u} n)
  obtain ⟨int, ev, adj, hint, hev, hadj⟩ :=
    (GluedHomology.hasMonoidalExtensions (gluedClass n) hV).exists_adjointEquivalence
      (GluedHomology.isExcisive_iff_isExtendedFrom hV (isGluedClass_isGluedManifold n))
      (j := (GluedDiskOp n).ι) (Subcomplex.eqToIso hd) rfl
  refine ⟨int, ev, adj, fun A => ⟨(hint A).2, fun M => ?_⟩, hev, hadj⟩
  have h := (hint A).1.2 (GluedMfldOp.pt M)
  rwa [hd] at h

end FactorizationHomology
