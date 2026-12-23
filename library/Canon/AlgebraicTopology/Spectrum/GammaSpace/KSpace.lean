import Canon.AlgebraicTopology.Spectrum.GammaSpace
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

universe u

open CategoryTheory

/-- The Γ-spaces with k-space values: `X(A)` is a k-space (Mathlib's `CompactlyGeneratedSpace`)
for every finite based set `A`. -/
def GammaSpace.IsKSpaceValued : ObjectProperty GammaSpace.{u} := fun X =>
  ∀ A : FinBasedSet, CompactlyGeneratedSpace (X.obj.obj A)

/-- A Γ-k-space: a Γ-space `X` (a reduced functor from finite based sets to spaces) whose every
value `X(A)` is a k-space; maps are all natural transformations (a full subcategory).
See more: Schwede, Global homotopy theory, Construction B.20 (pdf p. 772, printed p. 755), which
defines Γ-k-spaces as the Γ-spaces all of whose values are k-spaces.
Catalogue: ht-def-space.
Regime: values in `TopCat.{u}`, the k-space test taken against compact Hausdorff spaces in the
same universe `u`.
Our reading, not the source's: Mathlib's `CompactlyGeneratedSpace` is Schwede's k-space
(Definition A.1, printed p. 690), not his compactly generated space, which adds weak Hausdorff. -/
abbrev GammaKSpace : Type (u + 1) :=
  ObjectProperty.FullSubcategory GammaSpace.IsKSpaceValued.{u}
