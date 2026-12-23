/-
The space of a fold as a bordism with corners.
-/
import Canon.Lemmas.Bordism.Unoriented.TwoFaces
import Canon.Lemmas.BordismPresentation.Model.FoldExists.TargetCollar

/-!
# The bordism of a fold

The space of a fold with the collars of its source, its target and its two sides is a bordism
from the cylinder over `M` to the gluing of `S` and its reverse.

## Main definitions

* `BordismPresentation.Fold.foldTargetCollar`: the collar of the target.
* `BordismPresentation.Fold.foldBordism`: the bordism.
-/

open Set BordismB BordismB.TwoBordism
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Fold

variable {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N)
  [Nonempty (M.carrier ⊕ N.carrier)]

/-- The collar of the target of a fold. -/
abbrev foldTargetCollar :
    EuclideanHalfSpace 1 × (BordismB.glue S S.reverse).carrier → FoldSpace S :=
  targetCollar (foldIn S) (foldMid S) (foldOut S)

/-- The space of a fold as a bordism from the cylinder over `M` to the gluing of `S` and its
reverse. -/
def foldBordism : TwoBordism (BordismB.cylinder M) (BordismB.glue S S.reverse) where
  carrier := FoldSpace S
  orientation := foldOrientation S
  sourceCollar := foldSourceCollar S
  targetCollar := foldTargetCollar S
  inCollar := foldInCollar S
  outCollar := foldOutCollar S
  isLocalDiffeomorph_sourceCollar := isLocalDiffeomorph_foldSourceCollar S
  injective_sourceCollar := injective_foldSourceCollar S
  preserves_sourceCollar := preserves_foldSourceCollar S
  isLocalDiffeomorph_targetCollar := isLocalDiffeomorph_targetCollar (isCarrier_fold S)
  injective_targetCollar := injective_targetCollar (isCarrier_fold S)
  reverses_targetCollar := reverses_targetCollar (isCarrier_fold S) (preserves_foldMid S)
  isLocalDiffeomorph_inCollar := isLocalDiffeomorph_foldInCollar S
  injective_inCollar := injective_foldInCollar S
  isLocalDiffeomorph_outCollar := isLocalDiffeomorph_foldOutCollar S
  injective_outCollar := injective_foldOutCollar S
  disjoint_range_sourceCollar_targetCollar :=
    disjoint_range_source_targetCollar (isCarrier_fold S)
  disjoint_range_inCollar_outCollar := disjoint_range_foldInCollar_foldOutCollar S
  exists_sourceCollar_inCollar :=
    ⟨1 / 32, by norm_num, fun _ _ x hs ht => foldSourceCollar_inCollar S x hs ht⟩
  exists_sourceCollar_outCollar :=
    ⟨1 / 32, by norm_num, fun _ _ x hs ht => foldSourceCollar_outCollar S x hs ht⟩
  exists_targetCollar_inCollar :=
    ⟨1 / 32, by norm_num, fun _ _ x hs ht =>
      targetCollar_glueInCollar (isCarrier_fold S) x hs ht⟩
  exists_targetCollar_outCollar :=
    ⟨1 / 32, by norm_num, fun _ _ x hs ht =>
      targetCollar_glueOutCollar (isCarrier_fold S) x hs ht⟩
  boundary_eq := boundary_foldSpace_eq S
    (in_mem_image_targetCollar_zero (isCarrier_fold S))
    (out_mem_image_targetCollar_zero (isCarrier_fold S))
    (core_mem_image_targetCollar_zero (isCarrier_fold S))
    (by
      rintro _ ⟨p, hp, rfl⟩
      exact ((isLocalDiffeomorph_targetCollar (isCarrier_fold S)).preimage_boundary
        (by simp)).ge ((Manifold.mem_boundary_halfLine_prod_iff p).2 (Or.inl hp)))

end BordismPresentation.Fold
