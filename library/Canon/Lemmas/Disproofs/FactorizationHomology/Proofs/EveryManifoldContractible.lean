import Canon.Lemmas.Disproofs.FactorizationHomology.Proofs.DiskDetection
import Canon.Lemmas.Disproofs.FactorizationHomology.Proofs.Excisive
import Canon.Lemmas.Disproofs.FactorizationHomology.Proofs.GermTheory

/-!
# What an equivalence of disk algebras and homology theories says about manifolds

Suppose that factorization homology and restriction to disks form an adjoint equivalence between
disk algebras and homology theories of finitary manifolds of dimension three.  Then every finitary
manifold of dimension three is contractible at infinity, since the classes of germs at infinity are
a homology theory of sets that is trivial on disks.

## Main result

* `Disproofs.contractibleAtInfinity_of_adjointEquivalence`
-/

open CategoryTheory SSet Simplicial Opposite OnePoint InfinityCat FactorizationHomology

namespace Disproofs

/-- If factorization homology and restriction to disks are an adjoint equivalence in dimension three
for every symmetric monoidal ∞-category of values that is compatible with sifted colimits, then
every finitary manifold of dimension three is contractible at infinity. -/
theorem contractibleAtInfinity_of_adjointEquivalence
    (H : ∀ {V : SSet.{1}} (q : V ⟶ NFin.{1}) [IsSymmetricMonoidal q],
      (∀ K : SSet.{1}, (∀ m, Small.{0} (K.obj m)) → InfinityCat.IsSifted K →
        IsCompatibleWithColimitsOfShape K (𝟙 _) q) →
      ∃ (int : AlgDisk.{0} 3 q ⟶ HomologyTheory 3 q) (ev : HomologyTheory 3 q ⟶ AlgDisk 3 q)
        (adj : InfinityCat.Adjunction int ev),
        (∀ A (F : MfldOp.{0} 3 ⟶ V), F = HomologyTheory.toHom 3 q (int.hom.app _ A) →
          (∀ (M : TopCat.{0}) (hM : IsFinitaryManifold 3 M),
            IsFactorizationHomology 3 q A ⟨M, hM⟩ F) ∧ LeftKanExtendedFromDisks 3 q F) ∧
          IsDiskRestriction 3 q ev ∧ adj.IsAdjointEquivalence)
    (M : Mfld.{0} 3) : ContractibleAtInfinity M := by
  let T := germTheory (OnePoint M) ∞
  obtain ⟨S, hS, ⟨u⟩⟩ := nonempty_unique_of_adjointEquivalence H T.isExcisive_toNerve
    (fun D hD => ⟨T.obj D, T.toNerve_app_pt D, by
      obtain ⟨m, ⟨e⟩⟩ := (vertex_mem_fullSubcomplex_iff _).1 hD (0 : Fin 1)
      exact nonempty_unique_germTheory_obj (contractibleAtInfinity_of_homeomorph e) _ _⟩) M
  obtain rfl : S = T.obj M :=
    TypeProd.single_obj_injective (nerveEquiv.symm.injective (hS.symm.trans (T.toNerve_app_pt M)))
  exact contractibleAtInfinity_of_subsingleton ⟨fun x y => (u.uniq x).trans (u.uniq y).symm⟩

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
