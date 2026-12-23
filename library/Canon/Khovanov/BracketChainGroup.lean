/-
The chain groups of the Khovanov bracket of a link diagram, as graded vector spaces.
-/
import Canon.Khovanov.Basic

/-!
# The chain groups of the Khovanov bracket

The cube of resolutions of a link diagram `D` with `n` crossings has a vertex for every choice
`α` of the 0-smoothing or the 1-smoothing at each crossing, a state of the diagram.  The
smoothing of `D` at `α` is a union of `k` circles, and the vertex carries the graded vector space
`V^{⊗k}{r}`, one factor `V = ⟨v₊, v₋⟩` for each circle, shifted by the height `r` of the vertex,
the number of crossings that carry the 1-smoothing.  The `r`-th chain group `⟦D⟧^r` of the
Khovanov bracket is the direct sum of the spaces of the vertices of height `r`.  This file gives
these graded vector spaces; the differential between them is not part of the data.

## Main definition

* `KhovanovB.bracketChainGroup K D r m`: the part of degree `m` of the chain group `⟦D⟧^r` over
  the field `K`, a subspace of the functions on the enhanced states of height `r`.
-/

namespace KhovanovB

open Diagram

/-- The `r`-th chain group `⟦D⟧^r` of the Khovanov bracket of the link diagram `D` over the field
`K`, as a graded vector space: the space of the `K`-valued functions on the enhanced states of
`D` of height `r`, with `bracketChainGroup K D r m` its part of degree `m`.

A vertex `α` of the cube of resolutions is a state of `D`, the choice of the 0-smoothing (`false`)
or the 1-smoothing (`true`) at every crossing; its height is the number of crossings with the
1-smoothing.  At a positive crossing of an oriented diagram the 0-smoothing is the one that
respects the orientation, at a negative crossing the 1-smoothing (`Diagram.PD.orientedState`).
The smoothing of `D` at `α` consists of `k` circles.  The space `V` has the basis `v₊` of degree
`1` and `v₋` of degree `-1`, and `V^{⊗k}`, with one factor for each of the `k` circles, has as
basis the labellings of the circles by `v₊` and `v₋`, the labelling standing for the tensor of
its labels, of degree the number of labels `v₊` minus the number of labels `v₋`.  The vertex
space is `V_α = V^{⊗k}{r}` for `α` of height `r`, where the shift `W{r}` of a graded space has
`(W{r})_m = W_{m-r}`.  The chain group `⟦D⟧^r` is the direct sum of the `V_α` over the vertices
`α` of height `r`, so it has as basis the enhanced states of height `r`, the pairs of a vertex of
height `r` and a labelling of its circles.  Its part of degree `m` is spanned by the enhanced
states whose labelling has degree `m - r`: it consists of the functions that vanish at every
enhanced state whose labelling has another degree.

See more: bar-natan-khovanov-2002 p.4
See more: bar-natan-khovanov-2002 p.3
See more: bar-natan-khovanov-2002 p.4
Convention: a graded vector space is given by its homogeneous parts, indexed by the integers; a circle labelled `false` carries `v₊` and `true` `v₋`, as in `KhovanovB.EnhancedState`; the 0- and 1-smoothings are those of `Diagram.PD.State`; the group is given for every integer `r` and is zero unless `0 ≤ r ≤ n`. -/
def bracketChainGroup (K : Type*) [Field K] (D : PD) (r m : ℤ) :
    Submodule K ({x : EnhancedState D // x.height = r} → K) where
  carrier := {f | ∀ x, f x ≠ 0 →
    ((Finset.univ.filter fun C => x.1.label C = false).card : ℤ) -
      (Finset.univ.filter fun C => x.1.label C = true).card = m - r}
  add_mem' := by
    intro f g hf hg x hx
    by_cases h : f x = 0
    · exact hg x (by simpa [h] using hx)
    · exact hf x h
  zero_mem' := by
    intro x hx
    exact absurd rfl hx
  smul_mem' := by
    intro c f hf x hx
    exact hf x (fun h => hx (by simp [h]))

end KhovanovB
