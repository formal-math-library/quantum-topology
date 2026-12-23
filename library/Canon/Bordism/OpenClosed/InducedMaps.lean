/-
The linear maps which an open-closed TQFT induces on the state spaces of the circle and the
interval.
-/
import Canon.Bordism.OpenClosed.TQFT
import Canon.Bordism.OpenClosed.WordGenerators
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The maps on the closed and the open state space

An open-closed TQFT `Z` with values in modules over `k` has the space of closed states
`Z (0)` and the space of open states `Z (1)`. The generators give products, units and counits on
both and a map from the first to the second, read through the identifications
`Z (v ⊗ w) ≅ Z v ⊗ Z w` and `Z () ≅ k` which belong to `Z`.

## Main definitions

* `OpenClosedTQFT.closedMul`, `closedUnit`, `closedCounit`: on the closed states.
* `OpenClosedTQFT.openMul`, `openUnit`, `openCounit`: on the open states.
* `OpenClosedTQFT.closedToOpen`: the map of the zipper.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

universe u

noncomputable section

namespace OpenClosedTQFT

open OpenClosedWord

variable {k : Type u} [CommRing k] (Z : OpenClosedTQFT (ModuleCat.{u} k))

/-- The product of closed states: the image of the pair of pants, as a bilinear map.

See more: lauda-pfeiffer-open-closed-strings p.21, moore-segal-dbranes-ktheory-2d-tft p.6 -/
def closedMul : Z.obj circle →ₗ[k] Z.obj circle →ₗ[k] Z.obj circle :=
  TensorProduct.curry (μ Z.toFunctor circle circle ≫ Z.map pantsHom).hom

/-- The unit of the closed states: the image of `1` under the disc.

See more: lauda-pfeiffer-open-closed-strings p.21, moore-segal-dbranes-ktheory-2d-tft p.6 -/
def closedUnit : Z.obj circle :=
  (ε Z.toFunctor ≫ Z.map discHom).hom (1 : k)

/-- The counit of the closed states: the image of the disc read backwards.

See more: lauda-pfeiffer-open-closed-strings p.21, moore-segal-dbranes-ktheory-2d-tft p.6 -/
def closedCounit : Z.obj circle →ₗ[k] k :=
  (Z.map capHom ≫ η Z.toFunctor).hom

/-- The product of open states: the image of the merging strip, as a bilinear map.

Convention: a single boundary label, the intervals unlabelled as in Lauda–Pfeiffer, so this is their multiplication on the interval, Moore–Segal's `O_aa × O_aa → O_aa` for one brane `a`; composition between different labels is outside this notion. Modules over a commutative ring are allowed for vector spaces.

See more: lauda-pfeiffer-open-closed-strings p.21
See more: moore-segal-dbranes-ktheory-2d-tft p.7 -/
def openMul : Z.obj interval →ₗ[k] Z.obj interval →ₗ[k] Z.obj interval :=
  TensorProduct.curry (μ Z.toFunctor interval interval ≫ Z.map mergeHom).hom

/-- The unit of the open states: the image of `1` under the half disc.

Convention: in a theory with a single boundary label `a` this is the identity `1_a` of the algebra `O_aa`, that is `Z(η_A)(1)`, with modules over a commutative ring allowed for vector spaces.

See more: moore-segal-dbranes-ktheory-2d-tft p.7
See more: moore-segal-dbranes-ktheory-2d-tft p.8
See more: lauda-pfeiffer-open-closed-strings p.21 -/
def openUnit : Z.obj interval :=
  (ε Z.toFunctor ≫ Z.map halfDiscHom).hom (1 : k)

/-- The counit of the open states: the image of the half disc read backwards.

See more: lauda-pfeiffer-open-closed-strings p.21, moore-segal-dbranes-ktheory-2d-tft p.6 -/
def openCounit : Z.obj interval →ₗ[k] k :=
  (Z.map halfDiscCapHom ≫ η Z.toFunctor).hom

/-- The closed-to-open map: the image of the zipper.

See more: lauda-pfeiffer-open-closed-strings p.21, moore-segal-dbranes-ktheory-2d-tft p.6 -/
def closedToOpen : Z.obj circle →ₗ[k] Z.obj interval :=
  (Z.map zipperHom).hom

end OpenClosedTQFT
