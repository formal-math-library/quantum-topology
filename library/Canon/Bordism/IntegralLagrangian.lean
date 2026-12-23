/-
Lagrangian subgroups of the first integral homology of a closed oriented surface.
-/
import Canon.Bordism.Lagrangian
import Canon.Bordism.PoincareDual
import Canon.LinearAlgebra.Lagrangian
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# Lagrangian subgroups of the first homology of a closed oriented surface

A marked surface in the sense of Walker and of Andersen and Ueno carries a Lagrangian subgroup
of its first integral homology: a subgroup which is maximal among those on which the
intersection pairing vanishes, such as the subgroup of the classes which bound in a handlebody
filling the surface.  When the surface is not connected, the subgroup is asked to be the direct
sum of Lagrangian subgroups of the components.

The intersection number of two homology classes is the cup product of their Poincaré dual
cohomology classes, evaluated on the fundamental class, so that the intersection pairing is the
cup product pairing `BordismB.ClosedOrientedManifold.IsCupPairing` of the surface, read on the
dual classes.  The conditions are stated for the subgroup of the dual classes in the first
integral cohomology.  The first cohomology of a surface is the direct sum of the first
cohomologies of its components, and the summand of a component is met as the group of the
classes of the surface which vanish off the component; the pairing of the component is the
restriction of the pairing of the surface to this summand.

## Main definitions

* `BordismB.ClosedOrientedManifold.IsHomologyLagrangian S Λ`: the subgroup `Λ` of `H₁(S; ℤ)` is
  a Lagrangian subspace, component by component.
* `BordismB.ClosedOrientedManifold.IsCupLagrangian S L`: the subgroup `L` of `H¹(S; ℤ)` is
  Lagrangian for the cup product pairing, component by component;
  `BordismB.ClosedOrientedManifold.componentClasses S p`: the classes of `H¹(S; ℤ)` which vanish
  off the connected component of the point `p`.
-/

open CategoryTheory AlgebraicTopology

namespace BordismB

/-- The summand of the connected component of the point `p` in the first integral cohomology of
the surface `S`: the classes whose restriction to the complement of this component vanishes. -/
noncomputable def ClosedOrientedManifold.componentClasses (S : ClosedOrientedManifold 2)
    (p : S.carrier) : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1) :=
  LinearMap.ker (singularCohomologyB.map ℤ ℤ 1
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponent p)ᶜ, S.carrier)))

/-- The subgroup `L` of the first integral cohomology of the closed oriented surface `S` is
Lagrangian for the cup product pairing, component by component: it is the sum of its parts in
the summands of the connected components of `S`, and its part in the summand of each component
is Lagrangian there, that is maximal among the subgroups of that summand on which the cup
product pairing `(a, b) ↦ ⟨a ∪ b, [S]⟩` of `S` vanishes.

For a connected surface this says that `L` is maximal among the subgroups on which the pairing
vanishes.  The Poincaré duals of the classes of such a subgroup form a Lagrangian subspace of
the first integral homology, `BordismB.ClosedOrientedManifold.IsHomologyLagrangian`; a surface
with no point has one such subgroup, the zero subgroup. -/
def ClosedOrientedManifold.IsCupLagrangian (S : ClosedOrientedManifold 2)
    (L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)) : Prop :=
  ∃ β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1),
    S.IsCupPairing (p := 1) (q := 1) ℤ β ∧ L = ⨆ p, L ⊓ S.componentClasses p ∧
      ∀ p, (LinearMap.BilinForm.restrict β (S.componentClasses p)).IsLagrangianB
        (L.comap (S.componentClasses p).subtype)

/-- The subgroup `Λ` of the first integral homology of the closed oriented surface `S` is a
**Lagrangian subspace**: it consists of the Poincaré duals of the classes of a subgroup `L` of
the first integral cohomology of `S` which is Lagrangian for the cup product pairing, component
by component.  That is, `L` is the sum of its parts in the summands of the connected components
of `S`, and its part in each summand is maximal among the subgroups of the summand on which the
cup product pairing `(a, b) ↦ ⟨a ∪ b, [S]⟩` vanishes.

The intersection number of two homology classes is the cup product of their Poincaré dual
cohomology classes on the fundamental class.  So, where the Poincaré duality map of a connected
surface is bijective in degree one, as it is on the torus `ℝ² / ℤ²`, the Lagrangian subspaces
are the subgroups on which the intersection pairing vanishes and which are maximal among the
subgroups with this property; the subgroup spanned by the class of one of the two circles of
the torus is one.  When the surface is not connected, a Lagrangian subspace is the direct sum
of such subgroups for the connected components.

See more: andersen-ueno-rt-from-cft p.4
Convention: the intersection number of two homology classes is the cup product, on the fundamental class, of their Poincaré dual cohomology classes; isotropy, maximality and the splitting over the connected components are stated for the subgroup of these dual classes; the surface may be disconnected or empty. -/
def ClosedOrientedManifold.IsHomologyLagrangian (S : ClosedOrientedManifold 2)
    (Λ : Submodule ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of S.carrier))) : Prop :=
  ∃ L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1),
    S.IsCupLagrangian L ∧
      ∀ c, c ∈ Λ ↔ ∃ a ∈ L, S.IsPoincareDual (q := 1) (p := 1) a c

end BordismB
