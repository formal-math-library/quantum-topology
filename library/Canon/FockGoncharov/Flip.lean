import Canon.FockGoncharov.RibbonGraph
import Mathlib.Logic.Equiv.Basic

/-!
# Flips of trivalent ribbon graphs

Two trivalent ribbon graphs on the same surface differ by a sequence of flips. A flip contracts
an edge with two different ends to a vertex of valence four and expands this vertex again in the
other possible way.

## Main definitions

* `FockGoncharov.TrivalentRibbonGraph.conj`: a ribbon graph with its edge ends renamed.
* `FockGoncharov.TrivalentRibbonGraph.IsLoop`: an edge with both ends at the same vertex.
* `FockGoncharov.TrivalentRibbonGraph.flip`: the flip of a ribbon graph at an edge.
-/

namespace FockGoncharov

namespace TrivalentRibbonGraph

variable {E : Type*} (Γ : TrivalentRibbonGraph E)

/-- The ribbon graph in which the edge ends are renamed by a permutation `g`: the end `g d` of
the new graph plays the part of the end `d` of the old one at the vertices, while the pairing of
the ends into edges is kept. -/
def conj (g : Equiv.Perm (E × Bool)) : TrivalentRibbonGraph E where
  rot := g * Γ.rot * g⁻¹
  rot_rot_rot d := by
    simp only [Equiv.Perm.coe_mul, Equiv.Perm.coe_inv, Function.comp_apply,
      Equiv.symm_apply_apply, Γ.rot_rot_rot, Equiv.apply_symm_apply]
  rot_ne d h := by
    apply Γ.rot_ne (g⁻¹ d)
    simp only [Equiv.Perm.coe_mul, Function.comp_apply] at h
    rw [Equiv.Perm.eq_inv_iff_eq]
    exact h

variable [DecidableEq E]

/-- The edge `k` is a loop: its two ends are at the same vertex. -/
def IsLoop (k : E) : Prop :=
  Γ.rot (k, false) = (k, true) ∨ Γ.rot (k, true) = (k, false)

instance (k : E) : Decidable (Γ.IsLoop k) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The flip of a trivalent ribbon graph at the edge `k`, in the setting of Chekhov and Fock: the
three-valent fat graphs that correspond to an open surface, so without univalent vertices; this is
also the setting of §12 of Fock and Goncharov, where no point of the boundary is marked. Suppose that `k` joins two different
vertices, at which the ends counterclockwise are `(k, false), p, q` and `(k, true), r, s`. The
edge `k` is contracted to a vertex of valence four with the ends `p, q, r, s` in this order, and
this vertex is split again in the other way: the flipped graph has the vertices `(k, false), q, r`
and `(k, true), s, p`, and all its other vertices are those of `Γ`. So every other edge keeps its
name and the new edge gets the name of `k`, which is the matching of the edges across a flip. On
the dual triangulation this replaces a diagonal of a quadrilateral by the other diagonal.

See more: chekhov-fock-quantum-teichmuller p.3
See more: chekhov-fock-quantum-teichmuller p.2
Convention: the graphs are the three-valent fat graphs of open surfaces, as on p.2, a univalent vertex at a marked boundary point being another setting; of the two ways of naming the ends of the new edge, (k, false) is the end at the vertex of q and r; a loop cannot be flipped: there the flip is the graph itself. -/
def flip (k : E) : TrivalentRibbonGraph E :=
  if Γ.IsLoop k then Γ
  else Γ.conj (Equiv.swap (Γ.rot (k, false)) (Γ.rot (Γ.rot (k, false))) *
    Equiv.swap (Γ.rot (Γ.rot (k, false))) (Γ.rot (k, true)) *
    Equiv.swap (Γ.rot (k, true)) (Γ.rot (Γ.rot (k, true))))

end TrivalentRibbonGraph

end FockGoncharov
