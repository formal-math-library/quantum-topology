/-
The bicategory of manifolds with corners.
-/
import Canon.Bordism.CobBicat
import Mathlib.CategoryTheory.ConcreteCategory.Bundled

/-!
# The bicategory of manifolds with corners

The bicategory whose objects are the closed oriented manifolds of dimension `m`, whose 1-cells
are the collared oriented cobordisms of dimension `m + 1` between them, and whose 2-cells are
the classes of oriented cobordisms with corners of dimension `m + 2` between those.  It is the
bicategory built from gluings, `Oriented.CobBicat.bicategory`, as one bundled object; its
disjoint union, which makes `BordismB.BordismBicat` of it, plays no part here.

## Main definitions

* `BordismB.CornerBicat m`: the bicategory MC_n, for `n = m + 2`.
-/

open CategoryTheory

namespace BordismB

noncomputable section

/-- The *bicategory of manifolds with corners* MC_n, for `n = m + 2`.  Its objects are the closed
oriented manifolds of dimension `m`.  Its 1-cells are the collared oriented cobordisms of
dimension `m + 1`, not identified up to diffeomorphism, composed by gluing along the manifold
between them, with cylinders as identities.  Its 2-cells are the cobordisms with corners of
dimension `m + 2` between two 1-cells with the same ends, up to orientation-preserving
diffeomorphisms which respect the collars of the boundary, composed vertically by gluing along
the middle cobordism and horizontally by gluing along the cylinder over the middle manifold.
Associators and unitors are the classes of the mapping cylinders of the evident diffeomorphisms.
All of this is the bicategory `Oriented.CobBicat.bicategory`.

See more: khovanov-functor-valued-tangles p.5
See more: khovanov-functor-valued-tangles p.53
Convention: the source's `n` is `m + 2`; collars are data of the cobordisms, so gluing chooses none and equivalent 2-cells agree near the boundary; 1-cells compose in diagrammatic order; unitors push a glued cylinder into the collar it is glued to. -/
@[reducible] def CornerBicat (m : ℕ) : Bundled Bicategory.{1, 1, 1} :=
  ⟨Oriented.CobBicat m, Oriented.CobBicat.bicategory⟩

namespace CornerBicat

instance (m : ℕ) : Bicategory.{1, 1} (CornerBicat m).α :=
  (CornerBicat m).str

end CornerBicat

end

end BordismB
