import Canon.Jacobi.TangleSpace
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases

/-!
# Wheels

The wheel with `n` spokes is a circle of `n` trivalent vertices, the rim, each of which carries
one more edge, a spoke, that ends at a leg. Read with its legs free it is the wheel `w_n` of the
space of open diagrams; read with its legs on a circle, in the order of the rim, it is the wheel
of the space of closed diagrams.

## Main definitions

* `Jacobi.wheelDiagram n`: the wheel with `n` spokes as a diagram with one site.
* `Jacobi.wheel k n`: the wheel `w_n` in `Jacobi.OpenSpace k`.
* `Jacobi.closedWheel k n`: the wheel `w_n` in `Jacobi.ClosedSpace k`.
-/

namespace Jacobi

/-- The pairing of the wheel with `n` spokes. At the vertex `i` slot `0` carries the spoke, which
ends at the leg `i`; slot `1` carries the rim edge to the next vertex, where it enters slot `2`.
The next vertex after the last one is the first one. -/
def wheelFun (n : ℕ) : HalfEdge (Fin n) (Fin n) → HalfEdge (Fin n) (Fin n)
  | Sum.inl (i, j) =>
    if j = 0 then Sum.inr i
    else if j = 1 then Sum.inl (finRotate n i, 2)
    else Sum.inl ((finRotate n).symm i, 1)
  | Sum.inr i => Sum.inl (i, 0)

theorem wheelFun_involutive (n : ℕ) : Function.Involutive (wheelFun n) := by
  rintro (⟨i, j⟩ | i)
  · fin_cases j
    · rfl
    · simp only [wheelFun, Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.reduceEq,
        Equiv.symm_apply_apply]
    · simp only [wheelFun, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Equiv.apply_symm_apply]
  · rfl

theorem wheelFun_ne (n : ℕ) (x : HalfEdge (Fin n) (Fin n)) : wheelFun n x ≠ x := by
  rcases x with ⟨i, j⟩ | i
  · fin_cases j <;> simp [wheelFun]
  · simp [wheelFun]

/-- The graph of the wheel with `n` spokes: trivalent vertices `0, …, n - 1` joined in a circle,
the vertex `i` being joined to the leg `i`. -/
def wheelGraph (n : ℕ) : Diagram (Fin n) (Fin n) where
  pair := (wheelFun_involutive n).toPerm
  pair_pair := wheelFun_involutive n
  pair_ne := wheelFun_ne n

/-- The wheel with `n` spokes as a diagram with one site: its legs `0, …, n - 1` are listed in the
order in which the rim meets their spokes. Drawn in the plane with the rim run through
counterclockwise and the spokes pointing outwards, every vertex has the counterclockwise
orientation: spoke, rim edge to the next vertex, rim edge to the previous vertex. For `n = 0` it
is the empty diagram; for `n = 1` the rim is a loop at the only vertex. -/
def wheelDiagram (n : ℕ) : TangleDiagram Unit where
  V := Fin n
  L := Fin n
  graph := wheelGraph n
  legs := fun _ => List.finRange n
  legs_nodup := fun _ => List.nodup_finRange n
  legs_disjoint := fun s t h => absurd (Subsingleton.elim s t) h
  legs_cover := fun l => ⟨(), List.mem_finRange l⟩
  linked_leg := fun v => ⟨v, Relation.ReflTransGen.single ⟨Sum.inl (v, 0), rfl, rfl⟩⟩

/-- The wheel `w_n` with `n` spokes in the space `B` of open Jacobi diagrams over `k`: the class
of the diagram made of `n` trivalent vertices joined in a circle, each of which carries one more
edge that ends at a leg. It has `n` legs and degree `n`.

See more: cdm-vassiliev-book p.326, bar-natan-le-thurston-wheels p.5

Convention: the wheel without spokes is the empty diagram; at every vertex the cyclic order is spoke, edge to the next vertex, edge to the previous vertex, as in the planar picture with the spokes pointing outwards. -/
noncomputable def wheel (k : Type*) [CommRing k] (n : ℕ) : OpenSpace k :=
  TangleSpace.of k _ (wheelDiagram n)

/-- The wheel with `n` spokes lies in the part of degree `n`. -/
theorem wheel_mem_degreePart (k : Type*) [CommRing k] (n : ℕ) :
    wheel k n ∈ TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk) n :=
  Submodule.subset_span ⟨wheelDiagram n, by
    change (Fintype.card (Fin n) + Fintype.card (Fin n)) / 2 = n
    rw [Fintype.card_fin]
    omega, rfl⟩

/-- The wheel `w_n` with `n` spokes as an element of the space of closed diagrams over `k`: the
class of the diagram made of a circle of `n` trivalent vertices, each joined by a spoke to a leg
on the Wilson loop, the legs following each other on the Wilson loop in the order of their
vertices on the rim, and every vertex oriented as in the plane drawing with the wheel inside the
Wilson loop.

See more: cdm-vassiliev-book p.139
Convention: the wheel is drawn in the plane inside the Wilson loop: the legs follow each other on the loop in the order of the rim and every vertex has the orientation of the plane, which fixes the sign; for `n = 0`, where there is no wheel, the value is the class of the empty diagram. -/
noncomputable def closedWheel (k : Type*) [CommRing k] (n : ℕ) : ClosedSpace k :=
  TangleSpace.of k _ (wheelDiagram n)

end Jacobi
