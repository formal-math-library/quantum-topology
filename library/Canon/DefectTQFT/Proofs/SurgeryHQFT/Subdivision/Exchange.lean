/-
Exchanges of tetrahedra on five vertices in systems.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Glued

/-!
# Exchanges in systems

Some tetrahedra of a system may be read as faces of the simplex on five ordered vertices, each
named by the vertex that it misses.  An exchange puts the other faces in their place: the new
tetrahedra are glued to each other along their common triangles, and the outer faces keep what
they were glued to.

## Main definitions

* `DefectTQFT.TetraSystem.place`: the position of a vertex in a face of the simplex on five.
* `DefectTQFT.TetraSystem.Exchange`: one system is another after an exchange.
-/

open Function Set

noncomputable section

namespace DefectTQFT

namespace TetraSystem

/-- The position of the vertex `q` among the vertices other than `p` of five. -/
def place (p q : Fin 5) : Fin 4 :=
  (finSuccEquiv' p q).getD 0

theorem succAbove_place {p q : Fin 5} (h : q ≠ p) : p.succAbove (place p q) = q := by
  revert h
  revert p q
  decide

theorem place_succAbove (p : Fin 5) (j : Fin 4) : place p (p.succAbove j) = j := by
  simp [place]

/-- Two faces of the simplex on five vertices have their common vertices in one order. -/
theorem succAbove_place_comm {p q : Fin 5} (h : q ≠ p) (i : Fin 3) :
    p.succAbove ((place p q).succAbove i) = q.succAbove ((place q p).succAbove i) := by
  revert h
  revert p q i
  decide

variable {W : Type} [TopologicalSpace W] {B : Set W}

/-- The tetrahedra `old p`, `p ∈ P`, are faces of a simplex on five vertices in the system. -/
structure IsPattern (T : TetraSystem W B) (P : Finset (Fin 5)) (old : Fin 5 → Fin T.card) :
    Prop where
  /-- The tetrahedra are distinct. -/
  injOn : InjOn old P
  /-- Two of them are glued along their common triangle. -/
  mate_old : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    T.mate (old p, place p q) = some (old q, place q p)

/-- **`T'` is `T` after an exchange**: the tetrahedra `old p`, `p ∈ P`, give way to `new q`,
`q ∉ P`; the outer face of `old p` opposite `q` becomes that of `new q` opposite `p`. -/
structure Exchange (T T' : TetraSystem W B) (P : Finset (Fin 5)) (old : Fin 5 → Fin T.card)
    (new : Fin 5 → Fin T'.card) (outside : Fin T.card → Fin T'.card) : Prop where
  /-- The new tetrahedra are distinct. -/
  injOn_new : InjOn new ↑Pᶜ
  /-- The others stay. -/
  bijOn_outside : BijOn outside (old '' ↑P)ᶜ (new '' ↑Pᶜ)ᶜ
  /-- The new tetrahedra are glued along their common triangles. -/
  mate_new : ∀ p ∉ P, ∀ q ∉ P, p ≠ q → T'.mate (new p, place p q) = some (new q, place q p)
  /-- Faces outside keep their gluing. -/
  mate_outside : ∀ t j t' j', t ∉ old '' ↑P → t' ∉ old '' ↑P → T.mate (t, j) = some (t', j') →
    T'.mate (outside t, j) = some (outside t', j')
  /-- The outer faces keep what they are glued to outside. -/
  mate_outer : ∀ p ∈ P, ∀ q ∉ P, ∀ t j, t ∉ old '' ↑P →
    T.mate (old p, place p q) = some (t, j) → T'.mate (new q, place q p) = some (outside t, j)
  /-- Outer faces glued to each other stay so. -/
  mate_outer_outer : ∀ p ∈ P, ∀ q ∉ P, ∀ p' ∈ P, ∀ q' ∉ P,
    T.mate (old p, place p q) = some (old p', place p' q') →
      T'.mate (new q, place q p) = some (new q', place q' p')

end TetraSystem

end DefectTQFT

end
