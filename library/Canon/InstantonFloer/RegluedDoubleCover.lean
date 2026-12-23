/-
The double cover of a surface cut along circles and reglued with its two sheets exchanged.
-/
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The double cover obtained by cutting along circles

Circles on a surface give a double cover of the surface: over the complement of the circles
take two copies of that complement, labelled `1` and `-1`, and glue them back along every circle
with the two sheets exchanged, so that the sheet labelled `1` on one side of a circle continues
as the sheet labelled `-1` on the other side.  Kronheimer and Mrowka use it for the circles
along which a surface `ω` in a 4-manifold meets an embedded surface.

## Main definition

* `SingularInstanton.IsRegluedDoubleCover C p sheet`: the map `p`, with the labels `sheet` of
  its points off `C`, is the double cover cut along `C` and reglued with the sheets exchanged.
-/

namespace SingularInstanton

variable {S : Type*} [TopologicalSpace S]

/-- The map `p` from a space `D` to `S`, with the labels `sheet`, is the double cover of `S`
*cut along `C` and reglued with its two sheets exchanged*.

* The map `p` is a covering map, and exactly two points of `D` lie over every point of `S`.
* Every point of `D` that does not lie over `C` has a label `1` or `-1`; the label is locally
  constant, and the two points over a point of the complement of `C` have different labels.
  These are the two sheets of the cover over the complement of `C`, with their labels.
* Every point of `D` over `C` is a limit of points with the label `1` and of points with the
  label `-1`: the two sheets are exchanged across `C`.

In the source `S` is a surface `Σ` embedded in a 4-manifold `X`, the set `C` is the union of the
circles `∂ω` along which a surface `ω` in `X` meets `Σ`, and `p` is the cover `Σ_Δ → Σ`.

See more: kronheimer-mrowka-unknot-detector p.51
Convention: a relation between the cut, the projection and the labels of the sheets, not a construction of the cover as a quotient; stated for a subset `C` of a topological space, where the source has the circles `∂ω` in the surface `Σ` (the 4-manifold and `ω` enter only through `∂ω`). -/
def IsRegluedDoubleCover (C : Set S) {D : Type*} [TopologicalSpace D] (p : C(D, S))
    (sheet : p ⁻¹' Cᶜ → ℤˣ) : Prop :=
  IsCoveringMap p ∧ (∀ s, (p ⁻¹' {s}).ncard = 2) ∧ IsLocallyConstant sheet ∧
    (∀ y y' : p ⁻¹' Cᶜ, p y.1 = p y'.1 → sheet y = sheet y' → y = y') ∧
    ∀ y, p y ∈ C → ∀ i, y ∈ closure (Subtype.val '' (sheet ⁻¹' {i}))

end SingularInstanton
