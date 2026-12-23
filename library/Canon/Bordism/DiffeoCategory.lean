/-
The category of closed oriented manifolds and orientation-preserving diffeomorphisms.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Mathlib.CategoryTheory.Category.Basic

/-!
# The category `Man_n`

The closed oriented manifolds of dimension `n` are the objects of two categories.  In the
bordism category the morphisms are classes of bordisms.  In the category `Man_n` of this file
the morphisms are the diffeomorphisms which preserve orientation, so every morphism of it is
invertible.

## Main definitions

* `BordismB.ClosedOrientedManifold.OrientedDiffeo M N`: the orientation-preserving
  diffeomorphisms from `M` to `N`, and `OrientedDiffeo.toFun`, the map of one of them.
* `BordismB.ClosedOrientedManifold.manCategory n`: the category `Man_n`.

## Implementation notes

The category is a definition and not an instance: in the files on bordisms the type
`ClosedOrientedManifold n` carries the bordism category.  Use
`letI := ClosedOrientedManifold.manCategory n`, or make it a local instance.
-/

open CategoryTheory

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace ClosedOrientedManifold

variable {n : ℕ} {M N : ClosedOrientedManifold n}

/-- The *oriented diffeomorphisms* from the closed oriented manifold `M` to `N`: the
diffeomorphisms of class `C^∞` from `M` onto `N` which preserve orientation. -/
def OrientedDiffeo (M N : ClosedOrientedManifold n) : Type :=
  {f : M.carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N.carrier // M.orientation.Preserves N.orientation f}

/-- The map `M → N` of an oriented diffeomorphism from `M` to `N`. -/
def OrientedDiffeo.toFun (f : OrientedDiffeo M N) : M.carrier → N.carrier :=
  f.1

/-- Two oriented diffeomorphisms with the same map are equal. -/
theorem OrientedDiffeo.ext {f g : OrientedDiffeo M N} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g :=
  Subtype.ext (Diffeomorph.ext h)

/-- The category `Man_n` of closed oriented manifolds of dimension `n`.  Its objects are the
closed oriented smooth manifolds of dimension `n`; a morphism from `M` to `N` is a
diffeomorphism from `M` onto `N` which preserves orientation; the composite of two morphisms is
the composite of the maps, and the identity of `M` is the identity map of `M`.

See more: juhasz-tqft-via-surgery p.1
See more: juhasz-tqft-via-surgery p.2
See more: juhasz-tqft-via-surgery p.1 -/
@[instance_reducible]
def manCategory (n : ℕ) : Category (ClosedOrientedManifold n) where
  Hom := OrientedDiffeo
  id M := ⟨Diffeomorph.refl (𝓡 n) M.carrier ∞, M.orientation.preserves_diffeomorph_refl⟩
  comp f g := ⟨f.1.trans g.1, f.2.diffeomorph_trans g.2⟩
  id_comp _ := OrientedDiffeo.ext fun _ => rfl
  comp_id _ := OrientedDiffeo.ext fun _ => rfl
  assoc _ _ _ := OrientedDiffeo.ext fun _ => rfl

end ClosedOrientedManifold

end BordismB
