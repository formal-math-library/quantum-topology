/-
The associativity and unit cobordisms of the disjoint union of decorated surfaces.
-/
import Canon.CGP.Cylinder
import Canon.Bordism.SumDiffeomorph

/-!
# The associativity and unit cobordisms

The disjoint union of decorated surfaces is associative and has the empty surface as a unit,
up to the canonical diffeomorphisms `(S ⊔ T) ⊔ U ≃ S ⊔ (T ⊔ U)`, `∅ ⊔ S ≃ S` and `S ⊔ ∅ ≃ S`.
Their mapping cylinders are the associator and the unitors of the monoidal structure of the
decorated cobordisms.

## Main definitions

* `CGP.DecoratedCobordism.IsAssociator A`: `A` is an associator, from `(S ⊔ T) ⊔ U` to
  `S ⊔ (T ⊔ U)`.
* `CGP.DecoratedCobordism.IsLeftUnitor L`: `L` is a left unitor, from `∅ ⊔ S` to `S`.
* `CGP.DecoratedCobordism.IsRightUnitor R`: `R` is a right unitor, from `S ⊔ ∅` to `S`.
-/

open BordismB

noncomputable section

namespace CGP

namespace DecoratedCobordism

variable {r : ℕ} [NeZero r]

/-- The decorated cobordism `A` from `(S ⊔ T) ⊔ U` to `S ⊔ (T ⊔ U)` is an **associator** of the
disjoint union of decorated surfaces: a mapping cylinder of the canonical diffeomorphism
`(S ⊔ T) ⊔ U ≃ S ⊔ (T ⊔ U)`, which is the identity on each of the three surfaces.

See more: bcgp-non-semisimple-tqft p.14
See more: bcgp-non-semisimple-tqft p.13
Convention: the source takes the disjoint union to be strictly associative; here `(S ⊔ T) ⊔ U` and `S ⊔ (T ⊔ U)` are two decorated surfaces, identified by the mapping cylinders of the canonical diffeomorphism, a relation between representatives. -/
def IsAssociator {S T U : DecoratedSurface r}
    (A : DecoratedCobordism ((S.sum T).sum U) (S.sum (T.sum U))) : Prop :=
  A.IsMappingCylinder (ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface)

/-- The decorated cobordism `L` from `∅ ⊔ S` to `S` is a **left unitor** of the disjoint union
of decorated surfaces: a mapping cylinder of the canonical diffeomorphism `∅ ⊔ S ≃ S`.

See more: bcgp-non-semisimple-tqft p.14
See more: bcgp-non-semisimple-tqft p.13
Convention: the source takes the empty surface to be a strict unit of the disjoint union; here `∅ ⊔ S` and `S` are two decorated surfaces, identified by the mapping cylinders of the canonical diffeomorphism, a relation between representatives. -/
def IsLeftUnitor {S : DecoratedSurface r}
    (L : DecoratedCobordism ((DecoratedSurface.empty r).sum S) S) : Prop :=
  L.IsMappingCylinder (ClosedOrientedManifold.emptySum S.surface)

/-- The decorated cobordism `R` from `S ⊔ ∅` to `S` is a **right unitor** of the disjoint union
of decorated surfaces: a mapping cylinder of the canonical diffeomorphism `S ⊔ ∅ ≃ S`.

See more: bcgp-non-semisimple-tqft p.14
See more: bcgp-non-semisimple-tqft p.13
Convention: the source takes the empty surface to be a strict unit of the disjoint union; here `S ⊔ ∅` and `S` are two decorated surfaces, identified by the mapping cylinders of the canonical diffeomorphism, a relation between representatives. -/
def IsRightUnitor {S : DecoratedSurface r}
    (R : DecoratedCobordism (S.sum (DecoratedSurface.empty r)) S) : Prop :=
  R.IsMappingCylinder (ClosedOrientedManifold.sumEmpty S.surface)

end DecoratedCobordism

end CGP
