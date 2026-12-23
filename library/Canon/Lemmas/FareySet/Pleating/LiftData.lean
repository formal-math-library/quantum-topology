/-
Lifts of the faces, the sides and the fans of corners of a triangulation on a Farey set.
-/
import Canon.FareySet.IdealTriangulation
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Lifts of the faces of a triangulation and the fans at their corners

For a triangulation on a Farey set without boundary edges, `FareySet.LiftData` chooses a lift of
every face, so that every corner is a translate of exactly one corner of a chosen face, and at
every corner of a chosen face the chain `(v, w i, w (i + 1))` of the corners round its cusp `v`.
-/

namespace FareySet

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- Chosen lifts of the faces, with the fan of corners at each of their corners. -/
structure LiftData (T : IdealTriangulation G p cusp ι) where
  /-- The number of faces. -/
  n : ℕ
  /-- The vertices of the lift of a face, counterclockwise. -/
  vertex : Fin n → Fin 3 → C
  /-- The chosen triples are lifts of faces. -/
  isCorner : ∀ φ k, IdealTriangulation.IsCorner T.label (vertex φ k) (vertex φ (k + 1))
    (vertex φ (k + 2))
  /-- A corner is the translate of one corner of a chosen face, by one element of the group. -/
  existsUnique : ∀ v x y : C, IdealTriangulation.IsCorner T.label v x y →
    ∃! q : G × (Fin n × Fin 3), q.1 • vertex q.2.1 q.2.2 = v ∧
      q.1 • vertex q.2.1 (q.2.2 + 1) = x ∧ q.1 • vertex q.2.1 (q.2.2 + 2) = y
  /-- The far ends of the edges at the cusp of a chosen corner. -/
  fan : Fin n × Fin 3 → ℤ → C
  /-- The fan starts with the first side of the corner. -/
  fan_zero : ∀ a, fan a 0 = vertex a.1 (a.2 + 1)
  /-- It goes on with the second side. -/
  fan_one : ∀ a, fan a 1 = vertex a.1 (a.2 + 2)
  /-- Consecutive members give the corners at the cusp. -/
  isCorner_fan : ∀ a i, IdealTriangulation.IsCorner T.label (vertex a.1 a.2) (fan a i)
    (fan a (i + 1))
  /-- No edge is met twice. -/
  fan_injective : ∀ a, Function.Injective (fan a)
  /-- All the corners at the cusp occur. -/
  exists_fan_eq : ∀ a x y, IdealTriangulation.IsCorner T.label (vertex a.1 a.2) x y →
    ∃ i, fan a i = x ∧ fan a (i + 1) = y
  /-- The passage to the next corner round a vertex of the surface. -/
  next : Equiv.Perm (Fin n × Fin 3)
  /-- The fan at the next corner is the translate of the fan moved by one step. -/
  exists_smul_fan : ∀ a, ∃ g : G, g • vertex (next a).1 (next a).2 = vertex a.1 a.2 ∧
    ∀ i, g • fan (next a) i = fan a (i + 1)
  /-- The side that starts at a corner is glued to a side of another chosen face, reversed. -/
  exists_smul_side : ∀ a : Fin n × Fin 3, ∃ (g : G) (b : Fin n × Fin 3), b ≠ a ∧
    g • vertex b.1 (b.2 + 1) = vertex a.1 a.2 ∧ g • vertex b.1 b.2 = vertex a.1 (a.2 + 1)
  /-- It is glued to one such side only. -/
  smul_side_unique : ∀ (a : Fin n × Fin 3) (g g' : G) (b b' : Fin n × Fin 3),
    g • vertex b.1 (b.2 + 1) = vertex a.1 a.2 → g • vertex b.1 b.2 = vertex a.1 (a.2 + 1) →
    g' • vertex b'.1 (b'.2 + 1) = vertex a.1 a.2 →
    g' • vertex b'.1 b'.2 = vertex a.1 (a.2 + 1) → g = g' ∧ b = b'
  /-- Every index labels two sides. -/
  ncard_label : ∀ i : ι, {a : Fin n × Fin 3 |
    T.label s(vertex a.1 a.2, vertex a.1 (a.2 + 1)) = some i}.ncard = 2

end FareySet
