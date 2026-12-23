/-
The hat link Floer homology groups of an oriented link with numbered components, computed from a
grid presentation of the link.
-/
import Canon.Grid.Link
import Canon.KnotFloer.HatHomology

/-!
# Hat link Floer homology of a link with numbered components

The hat grid homology of a grid diagram is graded by the integers (the Maslov grading) and by one
rational number for each component of the diagram (the Alexander multi-grading).  When the diagram
is a grid presentation of an oriented link `L` whose components are numbered `0`, …, `l - 1`, the
entries of the multi-grading are numbered in the same way, and one obtains the groups
`HL-hat_d(L, s)` with `s = (s_0, …, s_{l-1})`.

## Main definitions

* `KnotFloer.componentEquiv hG`: the bijection from the components of the link to the components
  of a grid diagram that presents it with marked columns.
* `KnotFloer.hatLinkHomologyOfLink L G marked hG S d s`: the group `HL-hat_d(L, s)`, computed from
  the grid presentation `G` of `L` with marked columns `marked` and from the sign assignment `S`.

The group is `KnotFloer.hatLinkHomology` of the diagram; that different presentations of one link
give isomorphic groups is proved in the tests of this file.
-/

open scoped Manifold

namespace KnotFloer

variable {l n : ℕ}

/-- The numbering of the components of a grid diagram `G` by the components of a link `L` that it
presents with the marked columns `marked`: the index `k` goes to the component of `G` that contains
the column `marked k`, on which the `k`-th component of `L` lies.  It is a bijection because the
marked columns lie on different components of `G`, one on each. -/
noncomputable def componentEquiv
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    {G : Grid.Diagram n} {marked : Fin l → Fin n} (hG : G.PresentsAt marked L) :
    Fin l ≃ G.Component :=
  Equiv.ofBijective (G.comp ∘ marked) (let ⟨_, h, _⟩ := hG; h.1)

/-- The hat link Floer homology group `HL-hat_d(L, s)` of an oriented link `L` of the 3-sphere
with `l` numbered components, in Maslov grading `d` and Alexander multi-grading
`s = (s_0, …, s_{l-1})`, in the grid model with integer coefficients, computed from these choices:
a grid diagram `G` that presents `L`, the `O` of the column `marked k` lying on the `k`-th
component of `L`, and a sign assignment `S`.

It is the group `KnotFloer.hatLinkHomology` of `G` and `S` in which the variable set to zero on
the `k`-th component is that of the column `marked k`, taken in Maslov grading `d` and in the
multi-grading whose entry at the component of `G` through the column `marked k` is `s k`.

See more: most-combinatorial-link-floer p.47
See more: most-combinatorial-link-floer p.11
See more: most-combinatorial-link-floer p.47
See more: most-combinatorial-link-floer p.11
Convention: components of `L` and entries of `s` are numbered from 0; `marked k` is the column of the `O` whose variable is set to zero on the `k`-th component; `s` has rational entries and the group is zero unless they are gradings of the complex; the empty link is allowed. -/
noncomputable def hatLinkHomologyOfLink
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
    (G : Grid.Diagram n) (marked : Fin l → Fin n) (hG : G.PresentsAt marked L)
    (S : Grid.SignAssignment n) (d : ℤ) (s : Fin l → ℚ) : ModuleCat ℤ :=
  hatLinkHomology G S
    ⟨fun c => marked ((componentEquiv hG).symm c), fun c => (componentEquiv hG).apply_symm_apply c⟩
    d fun c => s ((componentEquiv hG).symm c)

end KnotFloer
