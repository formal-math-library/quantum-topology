/-
Proof that the zeroth homology of the blob complex is the skein module.
-/
import Canon.BlobComplex.Statements
import Canon.Lemmas.StatementNotions.PLSkeinModule.Proofs.SmallBlobs
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The zeroth homology of the blob complex: proof

* `PLBlob.LocalRelations.exists_homology_zero_iso_skeinModule_proved`.
-/

open CategoryTheory

universe w

namespace PLBlob.LocalRelations

/-- The zeroth homology of the blob complex is the skein module.

Route: the source's argument.  The chains of degree `0` are the combinations of fields, and a local
relation on an embedded ball is a diagram with this ball as its only blob
(`PLBlob.LocalRelations.map_relations_le`).  Blobs need not be embedded, but every chain can be
moved to small blobs, and a relation on a small blob is one on an embedded ball around it
(`PLBlob.LocalRelations.d_toSkeinModule`). -/
theorem exists_homology_zero_iso_skeinModule_proved {K : Type w} [Field K] {n : ℕ}
    {S : SystemOfFields (n + 1)} (U : LocalRelations S K) {M : Manifold (n + 1)}
    (c : S.Field M.boundary) :
    ∃ e : (U.blobComplex {c}).homology 0 ≅ ModuleCat.of K (U.SkeinModule c),
      (U.blobComplex {c}).homologyπ 0 ≫ e.hom =
        (U.blobComplex {c}).iCycles 0 ≫ U.toSkeinModule c := by
  have hd := U.d_toSkeinModule c
  have := ((U.blobComplex {c}).isIso_descOpcycles_iff (U.toSkeinModule c) hd).2
    ⟨ShortComplex.Exact.moduleCat_of_range_eq_ker _ _ (le_antisymm
      (LinearMap.range_le_ker_iff.2 (congrArg ModuleCat.Hom.hom hd)) fun z hz => ?_),
      (ModuleCat.epi_iff_surjective _).2 ((Submodule.mkQ_surjective _).comp
        (LinearEquiv.surjective _))⟩
  · refine ⟨(U.blobComplex {c}).isoHomologyι₀ ≪≫ @asIso _ _ _ _ _ this, ?_⟩
    rw [Iso.trans_hom, asIso_hom, HomologicalComplex.isoHomologyι_hom,
      HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.p_descOpcycles]
  · obtain ⟨w, rfl⟩ := (U.fieldChains_bijective c).2 z
    exact map_relations_le ⟨w, (Submodule.Quotient.mk_eq_zero _).1
      ((toSkeinModule_fieldChains w).symm.trans hz), rfl⟩

end PLBlob.LocalRelations
