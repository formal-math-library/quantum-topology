/-
The gluing formula for the blob complex.
-/
import Canon.StatementNotions.PLBlobTensorProduct
import Mathlib.Algebra.Homology.Homotopy

/-!
# The gluing formula for the blob complex

## Main statements

* `PLBlob.LocalRelations.gluingFormula`: the blob complex of a manifold glued along `Y` is homotopy
  equivalent to the tensor product of the two modules over the A∞ `1`-category of `Y`.
-/

universe w

noncomputable section

namespace PLBlob.LocalRelations

/-- Let `W` be `M` and `M'` glued along a manifold `Y` in their boundaries, and let `c` be a
boundary condition on `W` that splits along the boundary of `Y`.
The blob complexes of the cylinders `Y × J`, with the product of the restriction of `c` to the
boundary of `Y` on their sides, form a disk-like A∞ `1`-category, with gluing as composition.  Those
of `M` and of `M'` with the collars `Y × J`, and with the restrictions of `c` on the rest of the
boundary, form a right and a left module over it.
The blob complex of `W` with boundary condition `c` is homotopy equivalent to the tensor product of
these modules.

Catalogue: qt-thm-w-gluing-formula-for-the-morrisonwalker-blob-compl
Convention: fields and local relations stand for `C` (p.98), defined on unoriented piecewise-linear manifolds as p.5 fixes throughout; the homeomorphisms of intervals are increasing; dimension `n + 1`.
First proved or stated (we believe): Morrison–Walker (2010), The blob complex. -/
theorem gluingFormula {K : Type w} [Field K] {n : ℕ} {S : SystemOfFields (n + 1)}
    (U : LocalRelations S K) {M M' W : Manifold (n + 1)} {Y : Manifold n} (G : GluedAlong M M' Y W)
    (c : S.SplitBoundaryValue G) :
    Nonempty (U.BlobCategory c.corner) ∧ ∀ A : U.BlobCategory c.corner,
      Nonempty (A.RightModule G.left c.left) ∧ Nonempty (A.LeftModule G.right c.right) ∧
        ∀ (R : A.RightModule G.left c.left) (L : A.LeftModule G.right c.right),
          Nonempty (HomotopyEquiv (U.blobComplex {c.value}) (BlobCategory.tensorProduct R L)) :=
  sorry

end PLBlob.LocalRelations

end
