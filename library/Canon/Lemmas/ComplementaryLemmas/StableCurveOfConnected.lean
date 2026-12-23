/-
Connected stable nodal curves as stable curves with incoming and outgoing marked points.
-/
import Canon.AlgebraicTopology.TQFT.TCFT.ModuliSpace
import Canon.Lemmas.ComplementaryLemmas.StableCurveGluing
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Boundary

/-!
# Connected stable curves among all stable curves

The library has two notions of a stable curve: connected ones of a given arithmetic genus
(`StableNodalCurve`), and possibly disconnected ones with incoming and outgoing marked points
(`StableCurve`).  A connected one is one of the second kind once its marked points are divided.  So
there are stable curves with a node, such as two spheres joined at a point.

## Main results

* `ofConnected`: the passage.
* `exists_nodes_ne_zero`: a stable curve of arithmetic genus zero with four marks and a node.
-/

open Function Set

noncomputable section

namespace ComplementaryLemmas.StableCurveGluing

variable {g m n : ℕ}

/-- Splitting the special points of a curve into marks and branches of nodes. -/
theorem card_special {X : Type*} {ι : Type*} [Finite ι] {k : ℕ} (mark : ι → X)
    (node : Fin k → X × X) (S : Set X) :
    Nat.card {p // nodalSpecialPoints mark node p ∈ S} = Nat.card {i // mark i ∈ S} +
      Nat.card {p : Fin k × Bool // (if p.2 then (node p.1).2 else (node p.1).1) ∈ S} := by
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.subtypeSum (p := fun p => nodalSpecialPoints mark node p ∈ S))

/-- A connected stable nodal curve with `m + n` marked points as a stable curve with `m` incoming
and `n` outgoing ones. -/
def ofConnected (C : StableNodalCurve g (m + n)) : StableCurve m n where
  carrier := C.carrier
  compactSpace := C.compactSpace
  nodes := C.nodes
  node := C.node
  mark := C.mark ∘ finSumFinEquiv
  injective_special := by
    rintro (i | p) (j | q) h
    · exact congrArg Sum.inl (finSumFinEquiv.injective (C.injective_mark h))
    · exact absurd h (C.mark_ne_branch _ q)
    · exact absurd h.symm (C.mark_ne_branch _ p)
    · exact congrArg Sum.inr (C.injective_branch h)
  stable x := by
    have h := C.stable x
    rw [card_special]
    have hm : Nat.card {i : Fin m ⊕ Fin n // (C.mark ∘ finSumFinEquiv) i ∈ connectedComponent x} =
        Nat.card {i // C.mark i ∈ connectedComponent x} :=
      Nat.card_congr (finSumFinEquiv.subtypeEquiv fun _ => Iff.rfl)
    rw [hm]
    omega

/-- **There is a stable curve of arithmetic genus zero with a node**, two incoming and two outgoing
marked points: two spheres joined at a point. -/
theorem exists_nodes_ne_zero : ∃ C : StableNodalCurve 0 (2 + 2), (ofConnected C).nodes ≠ 0 :=
  StableMappingClass.Moduli.exists_nodes_zero_four

end ComplementaryLemmas.StableCurveGluing
