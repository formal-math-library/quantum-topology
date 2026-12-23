import Canon.Jacobi.SymmetrizationAt

/-!
# Symmetrization of mixed Jacobi diagrams with respect to a label

In the space of mixed Jacobi diagrams some legs lie on components of the skeleton and the other
legs carry labels; the diagrams are taken modulo the antisymmetry, IHX, STU and link relations.
The symmetrization with respect to a label `y` trades the label for a new circle of the
skeleton: the legs labelled `y` are glued to the circle in all possible ways, and the results
are averaged.

## Main definition

* `Jacobi.labelSymmetrization k κ y hy`: the symmetrization map with respect to the label `y`.
  It is `Jacobi.symmetrizationAt` at a label with link relations, placed on a circle.
-/

noncomputable section

namespace Jacobi

/-- The symmetrization `χ_y` with respect to the label `y`, from the space of mixed Jacobi
diagrams in which `y` is a label of free legs, with link relations, to the space in which `y`
is a new oriented circle of the skeleton; the other components of the skeleton and the other
labels are unchanged. It sends a diagram `D` to the average of the diagrams obtained by gluing
all the legs of `D` labelled `y` to the circle, over all the ways of gluing them.

The spaces are those of `Jacobi.TangleSpace`: the sites `S` are the components of the skeleton
and the labels, the sites of kind `circledAsterisk` are the labels, and the relations are the
antisymmetry, IHX, STU and link relations. The ground field has characteristic zero.

See more: cdm-vassiliev-book p.157
See more: cdm-vassiliev-book p.157
Convention: a gluing is an ordering of the legs labelled `y` along the circle; all `n!` orderings of `n` legs are averaged, and orderings that differ by a rotation give the same diagram, so this is also the average over the cyclic orderings. -/
def labelSymmetrization (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S]
    (κ : S → SiteKind) (y : S) (hy : κ y = SiteKind.circledAsterisk) :
    TangleSpace k κ →ₗ[k] TangleSpace k (Function.update κ y SiteKind.circle) :=
  symmetrizationAt k y κ (Function.update κ y SiteKind.circle)
    (Or.inr ⟨Or.inr hy, Function.update_self y SiteKind.circle κ⟩)
    (fun _ ht => Function.update_of_ne ht SiteKind.circle κ)

end Jacobi

end
