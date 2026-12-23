/-
The zeroth homology of the blob complex is the skein module.
-/
import Canon.StatementNotions.PLSkeinModule
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# The zeroth homology of the blob complex

## Main statements

* `PLBlob.LocalRelations.exists_homology_zero_iso_skeinModule`: the quotient map from the fields to
  the skein module induces an isomorphism from the zeroth homology of the blob complex.
-/

open CategoryTheory

universe w

namespace PLBlob.LocalRelations

/-- Let `M` be a compact manifold with boundary condition `c`.  The quotient map from degree `0` of
the blob complex induces an isomorphism from its zeroth homology to the skein module.

First proved or stated (we believe): Morrison–Walker (2010), The blob complex.
See more: morrison-walker-blob-complex p.21 ; morrison-walker-blob-complex p.5

Catalogue: qt-thm-w-zeroth-homology-of-the-blob-complex-is-the-skein
Convention: manifolds, balls and homeomorphisms are piecewise linear, as p. 5 fixes throughout; p. 50 leaves topological ones open.  As on p.20, the coefficients are any fields with local relations `U`. A disk-like category `C` stands for its associated system of fields (pp. 10, 64, 69): the `C`-fields, with the kernel of evaluation as `U(B; b)`, so that `C(B; b)` is fields on `B` modulo `U(B; b)`. The dimension is `n + 1`. -/
theorem exists_homology_zero_iso_skeinModule {K : Type w} [Field K] {n : ℕ}
    {S : SystemOfFields (n + 1)} (U : LocalRelations S K) {M : Manifold (n + 1)}
    (c : S.Field M.boundary) :
    ∃ e : (U.blobComplex {c}).homology 0 ≅ ModuleCat.of K (U.SkeinModule c),
      (U.blobComplex {c}).homologyπ 0 ≫ e.hom =
        (U.blobComplex {c}).iCycles 0 ≫ U.toSkeinModule c :=
  sorry

end PLBlob.LocalRelations
