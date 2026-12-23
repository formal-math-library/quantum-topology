/-
L-spaces.
-/
import Canon.HeegaardFloer.Hat
import Canon.Manifold3.RationalHomologySphere
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# L-spaces

An L-space is a rational homology sphere whose hat Heegaard Floer homology is as small as it can
be: its dimension over the field with two elements, summed over all spin^c structures, is the
number of elements of the first integral homology group.

## Main definition

* `HeegaardFloer.IsLSpace Y`: the space `Y` is an L-space.
-/

namespace HeegaardFloer

/-- The space `Y` is an **L-space**: its first homology group with integer coefficients is
finite, and `Y` has a hat Heegaard Floer homology `ĤF(Y)` over the field with two elements, the
sum over all spin^c structures, whose dimension is the number `|H₁(Y; ℤ)|` of elements of that
group.

A space with a hat Heegaard Floer homology is a closed connected three-manifold, so the finiteness
of `H₁(Y; ℤ)` says that `Y` is a rational homology sphere.  The complex of a nice diagram has for
its basis all generators, whatever their spin^c structure, so its homology is the total group.

See more: hrrw-l-spaces-taut p.2 ; afw-3-manifold-groups p.101
Convention: field with two elements; `ĤF(Y)` is the relation `IsHatHomology` on some nice admissible diagram, all giving one dimension by a theorem of the sources; a rational homology sphere is a space with such a diagram and a positive finite order of `H₁(Y; ℤ)`, so no atlas is asked for. -/
def IsLSpace (Y : Type*) [TopologicalSpace Y] [T2Space Y] : Prop :=
  0 < Manifold3.firstHomologyOrder Y ∧
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V),
      IsHatHomology Y V ∧ Module.finrank (ZMod 2) V = Manifold3.firstHomologyOrder Y

end HeegaardFloer
