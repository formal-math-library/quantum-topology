/-
The groupoid of principal bundles with discrete structure group over a space.
-/
import Canon.FiniteGauge.PrincipalBundle
import Canon.Lemmas.FiniteGauge.Classification
import Mathlib.CategoryTheory.Groupoid.Grpd.Basic

/-!
# The groupoid of principal bundles over a space

For a group `F`, taken with the discrete topology, and a space `X`, the principal `F`-bundles
over `X` and the maps of bundles over the identity of `X` form a groupoid `Bun_F(X)`: every
such map is invertible.

## Main definitions

* `FiniteGauge.Bun F X`: the groupoid of principal `F`-bundles over `X`, as an object of
  Mathlib's category of groupoids.
-/

universe u v

namespace FiniteGauge

open CategoryTheory

/-- The groupoid `Bun_F(X)` of principal `F`-bundles over the space `X`.  Its objects are the
principal `F`-bundles over `X`.  A morphism from a bundle `P` to a bundle `Q` is a map of bundles
over `X`: a continuous map from the total space of `P` to that of `Q` which commutes with the
action of `F` and induces the identity on `X`.  Morphisms are composed as maps, and the identity
of a bundle is the identity map.  Every map of bundles over `X` is a homeomorphism whose inverse
is again such a map; this inverse map is the inverse in the groupoid.

See more: standard textbooks
Convention: the structure group is any group, taken with the discrete topology, where the source takes a finite group; bundles and their maps are topological, as in `FiniteGauge.PrincipalBundleB` and `FiniteGauge.PrincipalBundleB.Hom`; the groupoid is given as an object of Mathlib's category of groupoids `CategoryTheory.Grpd`. -/
noncomputable def Bun (F : Type v) [Group F] (X : Type u) [TopologicalSpace X] :
    Grpd.{max u v, max u v + 1} :=
  @Grpd.of (PrincipalBundleB F X) (Groupoid.ofIsIso fun f => PrincipalBundleB.isIso_hom f)

end FiniteGauge
