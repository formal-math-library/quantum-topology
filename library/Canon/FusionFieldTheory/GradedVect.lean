/-
Vector spaces graded by a finite group, as a finite tensor category.
-/
import Canon.TensorCat.TwistedGroupCategory
import Canon.TensorCat.VecG

/-!
# Graded vector spaces as an object of the 3-category of finite tensor categories

For a finite group `G` and a field `k`, the finite-dimensional `G`-graded vector spaces with
their graded tensor product and trivial associator form a finite tensor category, and so an
object of the symmetric monoidal 3-category of finite tensor categories over `k`.

## Main definitions

* `FusionFieldTheory.gradedVect k G`: the finite tensor category `Vec_G`.
-/

namespace FusionFieldTheory

open CategoryTheory TensorCat

universe w v

/-- The finite tensor category `Vec_G` of a finite group `G` over a field `k`: the
finite-dimensional `G`-graded vector spaces over `k`, the degree of a tensor product of
homogeneous vectors being the product of their degrees and the associator being the trivial
one. Its isomorphism classes of simple objects correspond to the elements of `G`, so the group
has to be finite for the category to be a finite one; for an arbitrary group the monoidal
category alone is `TensorCat.UntwistedVecG k G`.

See more: egno-tensor-categories p.82
See more: egno-tensor-categories p.44
See more: egno-tensor-categories p.45
Convention: `G` is finite, as on p.82 for fusion: a finite tensor category has finitely many simples (p.44 allows any group); the category is `TensorCat.VecG` at the trivial 3-cocycle, whose objects are finite graded sets, a homogeneous basis, and morphisms matrices that preserve degrees. -/
noncomputable abbrev gradedVect (k : Type w) [Field k] (G : Type v) [Group G] [Finite G] :
    FinTensorCat.{w, w, max 1 v} k :=
  VecG.finTensorCat k (1 : groupCohomology.mulCocycles₃ G kˣ)

end FusionFieldTheory
