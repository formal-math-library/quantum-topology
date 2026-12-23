/-
The symmetric monoidal 3-category of conformal nets: statement.
-/
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory

/-!
# The symmetric monoidal 3-category of conformal nets

Finite conformal nets, defects and sectors form a dicategory object in symmetric monoidal
categories, with the spatial tensor product.

* `FieldTheoryResults.ConformalNets.exists_symmetricMonoidalDicategory`: the statement.
-/

namespace FieldTheoryResults.ConformalNets

open CategoryTheory ConformalNet

/-- **The symmetric monoidal 3-category of conformal nets** (Bartels, Douglas and Henriques).
The groupoid of finite conformal nets, the groupoid of defects and the category of sectors, with
intertwiners composed as maps, carry symmetric monoidal structures whose products are spatial
tensor products, for which sources and targets are symmetric monoidal, and they are the objects of
cells of a dicategory object in symmetric monoidal categories whose structure functors are fusion
of defects over the middle net, which gives defects again, vacuum sectors, vertical and horizontal
Connes fusion and identity sectors; its unit and associativity cells are the canonical ones, its
vertical identity expansions are the canonical isomorphisms of fusions of two vacuum sectors with
vacuum sectors, and its dewhiskers, switch and whisker associators are the maps built from these.
Its cells [2-13] to [2-18] are those that the source makes of identity sectors
(`Supplements.ConformalNets.HasIdentityCells`), and of the isomorphisms `1 ⊠ 1` it has the
positive one, which is unique (`FieldTheoryResults.ConformalNets.VacuumFusion.isPositiveUnitary_iff`).
Forgetting the monoidal structures gives a dicategory object in categories, in whose associated
tricategory the objects and 1-, 2- and 3-morphisms are nets, defects, sectors and intertwiners,
composed as maps.

Isotony of a defect concerns the genuinely bicoloured intervals (Conformal nets III, Definition
1.7), so that direct sums of nets have duals: their evaluation kills the mixed summands. The zero
defect is a 1-morphism, being the fusion over a direct sum of two defects on which different
summands act. The defects whose maps are all injective, between irreducible nets all but the zero
one, are closed under composition.

The coherence cells [2-13] to [2-18] belong to the dicategory object, whose axioms bind them. The
isomorphism `1 ⊠ 1` from the fusion of two vacuum sectors to a vacuum sector is fixed up to a
self-adjoint central unitary. Fusions, vacuum sectors and identity sectors are one choice for all
cells. A finite net is a finite direct sum of irreducible nets of finite `μ`-index. Morphisms of
sectors cover isomorphisms of nets and defects, and those over identities are the intertwiners.

Catalogue: qt-thm-w-the-symmetric-monoidal-3-category-of-conformal-n

First proved or stated (we believe): Bartels, Douglas, Henriques (2016), Conformal nets IV: The 3-category.
See more: bdh-conformal-nets-iv p.5
See more: bdh-conformal-nets-iv p.6
Convention: zero defect a 1-cell, isotony for genuinely bicoloured intervals (CN III, 1.7); cells [2-13] to [2-18] the dicategory's own; 1 ⊠ 1 up to a central unitary; tricategory by its cells; fusions, units one choice; finite net: sum of irreducibles of finite μ-index; sector maps cover isos of nets, defects. -/
theorem exists_symmetricMonoidalDicategory :
    ∃ (T : SpatialTensor) (O : Operations) (C : Dicategory ConcreteTwoCategory.smc.{1, 0}),
      HasNetTensorCells T C.toCells ∧ IsNetsDicategory O C.toTransformations ∧
        ∃ C' : Dicategory ConcreteTwoCategory.cat.{1, 0},
          C'.toTransformations = C.toTransformations.forget ∧ HasNetMorphisms C'.toCells :=
  sorry

end FieldTheoryResults.ConformalNets
