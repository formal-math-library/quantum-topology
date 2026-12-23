/-
Homology cylinders over the standard once-bordered surface.
-/
import Canon.FiniteTypeFoundations.Cobordism.Basic

/-!
# Homology cylinders over `F_g`

A homology cylinder over `F_g` is a cobordism from `F_g` to itself whose two ends induce the same
isomorphism in first integral homology.  It is in particular a Lagrangian cobordism.  This is
the notion of Cheptea, Habiro and Massuyeau.  `HomologyCylinder S` is the wider one of Garoufalidis
and Levine over a surface `S`, with the boundary pinched along the rim and no equality of the two
isomorphisms, and `SurfaceCobordism.IsHomologyCylinder` is the smooth one among cobordisms with
collars of the category of Crane, Yetter and Kerler.

## Main definitions

* `FiniteTypeFoundations.Cobordism.IsHomologyCylinder`: the condition on a cobordism.
* `FiniteTypeFoundations.CylinderLie.Cylinder g`: the set `C` of classes of homology cylinders.
-/

open Function

noncomputable section

namespace FiniteTypeFoundations

/-- A cobordism `(M, m)` from `F_g` to itself is a **homology cylinder** over `F_g` when the
top and the bottom inclusions both induce isomorphisms `H₁(F_g; ℤ) → H₁(M; ℤ)` and these are
equal.

See more: chm-functorial-lmo-invariant p.43
Convention: topological manifolds and homeomorphisms, as for all cobordisms here; the boundary is vertical over the rim and the two maps on homology are equal, unlike the pinched `HomologyCylinder`, whose two isomorphisms are any. -/
def Cobordism.IsHomologyCylinder {g : ℕ} (M : Cobordism g g) : Prop :=
  Bijective (firstHomologyMap M.top) ∧ Bijective (firstHomologyMap M.bottom) ∧
    firstHomologyMap M.top = firstHomologyMap M.bottom

namespace CylinderLie

/-- The set `C` of classes of homology cylinders over `F_g`: the classes of cobordisms with a
representative which is a homology cylinder.

See more: chm-functorial-lmo-invariant p.43 -/
def Cylinder (g : ℕ) : Type 1 :=
  {c : CobordismClass g g // ∃ M : Cobordism g g, Quot.mk _ M = c ∧ M.IsHomologyCylinder}

/-- The class of a homology cylinder. -/
def Cylinder.mk {g : ℕ} (M : Cobordism g g) (hM : M.IsHomologyCylinder) : Cylinder g :=
  ⟨Quot.mk _ M, M, rfl, hM⟩

/-- The class of cobordisms that an element of `C` is. -/
def Cylinder.toClass {g : ℕ} (x : Cylinder g) : CobordismClass g g :=
  Subtype.val x

end CylinderLie

end FiniteTypeFoundations

end
