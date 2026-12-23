/-
Proof of the gluing formula for the blob complex.
-/
import Canon.ChainFactorization.GluingFormula.Statements
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.ProductGluing
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.StretchedComplex
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.StretchedTensor
import Canon.Lemmas.StatementNotions.PLUnion.Boundary

/-!
# The gluing formula for the blob complex: proof

* `PLBlob.LocalRelations.gluingFormula_proved`.
-/

open FurtherProofs.BlobGluing

universe w

noncomputable section

namespace PLBlob

section Corner

variable {n k : ℕ} {S : SystemOfFields n} {M M' W : Manifold (k + 1)} {Y : Manifold k}
  {G : GluedAlong M M' Y W} (c : S.SplitBoundaryValue G)

/-- The restriction of a split boundary condition to the rest of the boundary of a piece restricts
to the corner. -/
theorem SystemOfFields.SplitBoundaryValue.restricts_left_corner {ι : Y.bdry → G.left.rest}
    (h : IsPL ι) (hι : ∀ y, G.left.restIncl (ι y) = G.left.incl (Y.bdryIncl y)) :
    S.Restricts ι c.left c.corner := by
  obtain ⟨g, hg, hgr⟩ := c.restricts_left
  obtain ⟨f, hf, hfr⟩ := c.restricts_corner
  refine S.restricts_of_comp h hgr ((funext fun y => W.incl_injective ?_ : f = g ∘ ι) ▸ hfr)
  exact (congrFun hf y).trans ((congrArg (G.inl ∘ M.incl) (hι y)).symm.trans (congrFun hg _).symm)

theorem SystemOfFields.SplitBoundaryValue.restricts_right_corner {ι : Y.bdry → G.right.rest}
    (h : IsPL ι) (hι : ∀ y, G.right.restIncl (ι y) = G.right.incl (Y.bdryIncl y)) :
    S.Restricts ι c.right c.corner := by
  obtain ⟨g, hg, hgr⟩ := c.restricts_right
  obtain ⟨f, hf, hfr⟩ := c.restricts_corner
  refine S.restricts_of_comp h hgr ((funext fun y => W.incl_injective ?_ : f = g ∘ ι) ▸ hfr)
  exact (congrFun hf y).trans ((G.isCover.apply_eq _).trans
    ((congrArg (G.inr ∘ M'.incl) (hι y)).symm.trans (congrFun hg _).symm))

end Corner

namespace LocalRelations

/-- **The gluing formula for the blob complex.**

Route: gluing, as in the source, maps the tensor product to the blob complex of
`M ∪ Y × [0, 1] ∪ M'` (`nonempty_homotopyEquiv_tensorProduct`).  In the source the glued manifold
contains this collar; here it is added, and a collar with a product field on it does not change the
blob complex (`nonempty_homotopyEquiv_stretch`, `exists_quasiIso_collar_right`).  Instead of making
blobs small and of acyclic models, relative cycles are moved by squeezes to blobs that miss an
interval of heights (`exists_terms_sub`), and those of these heights that lie outside a meagre set
can be added to a splitting, so that the complex is the homotopy colimit of the subcomplexes of
chains that split (`quasiIso_hocolimDesc_of_isOnto`).  The source takes the category and the modules
for granted.  They exist because embeddings of intervals act trivially, again as collars change
nothing (`nonempty_homotopy_id_of_quasiIso`). -/
theorem gluingFormula_proved {K : Type w} [Field K] {n : ℕ} {S : SystemOfFields (n + 1)}
    (U : LocalRelations S K) {M M' W : Manifold (n + 1)} {Y : Manifold n} (G : GluedAlong M M' Y W)
    (c : S.SplitBoundaryValue G) :
    Nonempty (U.BlobCategory c.corner) ∧ ∀ A : U.BlobCategory c.corner,
      Nonempty (A.RightModule G.left c.left) ∧ Nonempty (A.LeftModule G.right c.right) ∧
        ∀ (R : A.RightModule G.left c.left) (L : A.LeftModule G.right c.right),
          Nonempty (HomotopyEquiv (U.blobComplex {c.value}) (BlobCategory.tensorProduct R L)) := by
  obtain ⟨ι, h, -, hι⟩ := G.left.exists_corner
  obtain ⟨ι', h', -, hι'⟩ := G.right.exists_corner
  replace hι (y) : G.left.restIncl (ι y) = G.left.incl (Y.bdryIncl y) := (hι _ _).2 ⟨y, rfl, rfl⟩
  replace hι' (y) : G.right.restIncl (ι' y) = G.right.incl (Y.bdryIncl y) :=
    (hι' _ _).2 ⟨y, rfl, rfl⟩
  refine ⟨FurtherProofs.BlobGluing.nonempty_blobCategory U c.corner, fun A => ⟨?_, ?_,
    fun R L => ?_⟩⟩
  · exact FurtherProofs.BlobGluing.nonempty_rightModule U G.left A hι
      (c.restricts_left_corner h hι)
  · exact FurtherProofs.BlobGluing.nonempty_leftModule U G.right A hι'
      (c.restricts_right_corner h' hι')
  · obtain ⟨e⟩ := nonempty_homotopyEquiv_stretch U G c
    obtain ⟨e'⟩ := nonempty_homotopyEquiv_tensorProduct R L
    exact ⟨e.trans e'.symm⟩

end LocalRelations

end PLBlob
