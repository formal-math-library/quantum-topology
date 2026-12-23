import Canon.Lemmas.Disproofs.FactorizationHomology.Proofs.EveryManifoldContractible
import Canon.Lemmas.Disproofs.FactorizationHomology.TrochoidTelescope

/-!
# Disk algebras and homology theories are not equivalent in dimension three

Factorization homology and restriction to disks do not form an adjoint equivalence between disk
algebras and homology theories for all manifolds of dimension three that have a finite good cover:
otherwise these manifolds would be contractible at infinity, and the telescope of a knotted solid
torus is not.

## Main results

* `Disproofs.not_adjoint_equivalence_algDisk_homologyTheory_three`
* `Disproofs.not_adjoint_equivalence_algDisk_homologyTheory`
-/

open CategoryTheory SSet Simplicial InfinityCat FactorizationHomology

namespace Disproofs

/-- **Disk algebras and homology theories in dimension three.**  Our formalisation of the statement that factorization
homology and restriction to disks form an adjoint equivalence in dimension three for every symmetric
monoidal ∞-category of values that is compatible with sifted colimits fails in Lean. -/
theorem not_adjoint_equivalence_algDisk_homologyTheory_three :
    ¬ ∀ {V : SSet.{1}} (q : V ⟶ NFin.{1}) [IsSymmetricMonoidal q],
      (∀ K : SSet.{1}, (∀ m, Small.{0} (K.obj m)) → InfinityCat.IsSifted K →
        IsCompatibleWithColimitsOfShape K (𝟙 _) q) →
      ∃ (int : AlgDisk.{0} 3 q ⟶ HomologyTheory 3 q) (ev : HomologyTheory 3 q ⟶ AlgDisk 3 q)
        (adj : InfinityCat.Adjunction int ev),
        (∀ A (F : MfldOp.{0} 3 ⟶ V), F = HomologyTheory.toHom 3 q (int.hom.app _ A) →
          (∀ (M : TopCat.{0}) (hM : IsFinitaryManifold 3 M),
            IsFactorizationHomology 3 q A ⟨M, hM⟩ F) ∧ LeftKanExtendedFromDisks 3 q F) ∧
          IsDiskRestriction 3 q ev ∧ adj.IsAdjointEquivalence := fun H => by
  obtain ⟨M, _, hM, h⟩ := Trochoid.exists_isFinitaryManifold_not_contractibleAtInfinity
  exact h (contractibleAtInfinity_of_adjointEquivalence H ⟨TopCat.of M, hM⟩)

/-- The theorem of Ayala and Francis, as we read and formalise it, fails in Lean for manifolds with
a finite good cover, in the generality of all dimensions. -/
theorem not_adjoint_equivalence_algDisk_homologyTheory :
    ¬ ∀ (n : ℕ) {V : SSet.{1}} (q : V ⟶ NFin.{1}) [IsSymmetricMonoidal q],
      (∀ K : SSet.{1}, (∀ m, Small.{0} (K.obj m)) → InfinityCat.IsSifted K →
        IsCompatibleWithColimitsOfShape K (𝟙 _) q) →
      ∃ (int : AlgDisk.{0} n q ⟶ HomologyTheory n q) (ev : HomologyTheory n q ⟶ AlgDisk n q)
        (adj : InfinityCat.Adjunction int ev),
        (∀ A (F : MfldOp.{0} n ⟶ V), F = HomologyTheory.toHom n q (int.hom.app _ A) →
          (∀ (M : TopCat.{0}) (hM : IsFinitaryManifold n M),
            IsFactorizationHomology n q A ⟨M, hM⟩ F) ∧ LeftKanExtendedFromDisks n q F) ∧
          IsDiskRestriction n q ev ∧ adj.IsAdjointEquivalence :=
  fun H => not_adjoint_equivalence_algDisk_homologyTheory_three (H 3)

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
