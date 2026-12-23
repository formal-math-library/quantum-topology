/-
Explicit labellings of the pairs of vertices of a triangle and of a square, for a group with
one element, as lifts of the triangulations of the spaces glued from their faces.
-/
import Canon.FareySet.Basic
import Canon.Lemmas.FareySet.FiniteMarking
import Mathlib.Order.Circular.ZMod
import Mathlib.Algebra.Module.PUnit
import Mathlib.Data.Set.Finite.Basic

/-!
# Explicit labellings on a triangle and on a square

The disc with three or four marked points on its boundary has the finite cyclically ordered set
`Fin 3` or `Fin 4` as its Farey set, with a group with one element, and it is its own universal
cover.  This file gives the labellings of the pairs of marked points that record the triangle
and the square cut by the diagonal from `0` to `2`, with the properties that an ideal
triangulation asks of the lifts of its edges, stated on the labelling alone:

* `FareySet.triangleLabel`: the three sides of the triangle;
* `FareySet.squareLabel`: the four sides of the square and its diagonal from `0` to `2`.

The conditions on these finite sets are decided by evaluation, through
`FareySet.decidableSbtwFin`: the strict cyclic order of `Fin n` is decidable.

For each of them the faces are listed with their sides and their vertices
(`Canon/Lemmas/FareySet/FiniteMarking.lean`), the corners of the labelling are mapped to the
corners of the faces, and every face, which is its own lift through the identity, tends to the
cusps that the labelling names.  Nothing here depends on the structure of an ideal triangulation
on a Farey set, so the file serves examples in which one of its laws has been changed; the group
is any group with one element, so that the statements apply whatever its actions are.
-/

open Filter Topology Surface Surface.IdealRealization

namespace FareySet

/-- The strict cyclic order of `Fin n` is decidable: it is a condition on the order of the three
points. -/
@[reducible]
def decidableSbtwFin {n : ℕ} (a b c : Fin n) : Decidable (sbtw a b c) :=
  decidable_of_iff (a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b) Fin.sbtw_iff.symm

attribute [local instance] decidableSbtwFin

section Subsingleton

variable {G : Type*} [Group G] {X ι : Type*} [MulAction G X]

/-- Two equal pairs are translates of each other. -/
theorem exists_smul_eq_of_eq {s t : Sym2 X} (h : s = t) :
    ∃ g : G, Sym2.map (fun x => g • x) s = t :=
  ⟨1, by simp only [one_smul, Sym2.map_id', id, h]⟩

variable [Subsingleton G]

/-- A group with one element moves nothing. -/
theorem smul_eq_of_subsingleton (g : G) (x : X) : g • x = x := by
  rw [Subsingleton.elim g 1, one_smul]

/-- A labelling is invariant under a group with one element. -/
theorem label_smul_of_subsingleton (label : Sym2 X → Option ι) (g : G) (s : Sym2 X) :
    label (Sym2.map (fun x => g • x) s) = label s := by
  simp only [smul_eq_of_subsingleton, Sym2.map_id', id]

/-- For a group with one element, two points are translates of each other exactly when they are
equal. -/
theorem exists_smul_eq_iff_of_subsingleton {a b : X} : (∃ g : G, g • a = b) ↔ a = b := by
  simp only [smul_eq_of_subsingleton, exists_const]

/-- A group with one element preserves every filter. -/
theorem map_smul_of_subsingleton (g : G) (l : Filter X) : map (fun x => g • x) l = l := by
  simp only [smul_eq_of_subsingleton]
  exact map_id

end Subsingleton

/-! ### The triangle -/

open FiniteMarking

/-- The index of a pair of vertices of the triangle: the sum of the two vertices. -/
def triangleIndex (a b : Fin 3) : Option (Fin 3) :=
  if a = b then none else some (a + b)

/-- The labelling of the pairs of vertices of the triangle: each of the three sides has an
index. -/
def triangleLabel : Sym2 (Fin 3) → Option (Fin 3) :=
  Sym2.lift ⟨triangleIndex, by decide⟩

/-- The corner map of the triangle: the corner `(v, x, y)` goes to the vertex `v` of the only
face. -/
def triangleCorner (p : Fin 3 × Fin 3 × Fin 3) : Fin 1 × Fin 3 :=
  (0, p.1)

/-- Two pairs of vertices of the triangle with the same index are equal. -/
theorem eq_of_triangleLabel_eq {s t : Sym2 (Fin 3)} {i : Fin 3}
    (hs : triangleLabel s = some i) (ht : triangleLabel t = some i) : s = t := by
  induction s using Sym2.ind with
  | _ a b =>
    induction t using Sym2.ind with
    | _ c d =>
      rw [Sym2.eq_iff]
      exact (by decide : ∀ a b c d i : Fin 3, triangleIndex a b = some i →
        triangleIndex c d = some i → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) a b c d i hs ht

/-- Every index is the index of a pair of vertices of the triangle. -/
theorem exists_triangleLabel_eq (i : Fin 3) : ∃ s : Sym2 (Fin 3), triangleLabel s = some i := by
  obtain ⟨a, b, h⟩ := (by decide : ∀ i : Fin 3, ∃ a b : Fin 3, triangleIndex a b = some i) i
  exact ⟨s(a, b), h⟩

/-- A pair of equal vertices of the triangle has no index. -/
theorem triangleLabel_eq_none_of_isDiag (s : Sym2 (Fin 3)) (hs : s.IsDiag) :
    triangleLabel s = none := by
  induction s using Sym2.ind with
  | _ a b =>
    rw [Sym2.mk_isDiag_iff] at hs
    subst hs
    exact (by decide : ∀ a : Fin 3, triangleIndex a a = none) a

/-- No two pairs of vertices of the triangle cross. -/
theorem not_crosses_fin_three (s t : Sym2 (Fin 3)) : ¬ Crosses s t := by
  rintro ⟨a, b, c, d, rfl, rfl, h1, h2⟩
  rw [Fin.sbtw_iff] at h1 h2
  exact (by decide : ∀ a b c d : Fin 3, (a < c ∧ c < b ∨ c < b ∧ b < a ∨ b < a ∧ a < c) →
    (b < d ∧ d < a ∨ d < a ∧ a < b ∨ a < b ∧ b < d) → False) a b c d h1 h2

/-- Every pair of distinct vertices of the triangle has an index. -/
theorem triangleLabel_ne_none (s : Sym2 (Fin 3)) (hs : ¬ s.IsDiag) : triangleLabel s ≠ none := by
  induction s using Sym2.ind with
  | _ a b =>
    rw [Sym2.mk_isDiag_iff] at hs
    exact (by decide : ∀ a b : Fin 3, a ≠ b → triangleIndex a b ≠ none) a b hs

/-- **The triangle is the lift of its one face.**  For a group with one element and the identity
as covering map: the corner map sends the corners of the labelling onto the corners of the one
face of the glued triangle, the first side of a corner having the index of its image, the next
corner going to the next vertex, two corners having the same image exactly when they are
translates of each other; and the face, as its own lift, tends to the three cusps of each of its
corners. -/
theorem triangleLabel_lift (G : Type*) [Group G] [Subsingleton G] [MulAction G (Fin 3)] :
    ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation (IdealRealization triangleSide) (Fin n) (Fin 3))
      (π : Fin 3 × Fin 3 × Fin 3 → Fin n × Fin 3),
      (∀ v x y : Fin 3, (sbtw v x y ∧ (triangleLabel s(v, x)).isSome ∧
          (triangleLabel s(x, y)).isSome ∧ (triangleLabel s(y, v)).isSome) →
        triangleLabel s(v, x) = some (T₀.side (π (v, x, y)).1 (π (v, x, y)).2)) ∧
      (∀ v x y : Fin 3, (sbtw v x y ∧ (triangleLabel s(v, x)).isSome ∧
          (triangleLabel s(x, y)).isSome ∧ (triangleLabel s(y, v)).isSome) →
        π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1)) ∧
      (∀ c : Fin n × Fin 3, ∃ v x y : Fin 3, (sbtw v x y ∧ (triangleLabel s(v, x)).isSome ∧
          (triangleLabel s(x, y)).isSome ∧ (triangleLabel s(y, v)).isSome) ∧ π (v, x, y) = c) ∧
      (∀ v x y v' x' y' : Fin 3, (sbtw v x y ∧ (triangleLabel s(v, x)).isSome ∧
          (triangleLabel s(x, y)).isSome ∧ (triangleLabel s(y, v)).isSome) →
        (sbtw v' x' y' ∧ (triangleLabel s(v', x')).isSome ∧
          (triangleLabel s(x', y')).isSome ∧ (triangleLabel s(y', v')).isSome) →
        (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y'))) ∧
      ∀ v x y : Fin 3, (sbtw v x y ∧ (triangleLabel s(v, x)).isSome ∧
          (triangleLabel s(x, y)).isSome ∧ (triangleLabel s(y, v)).isSome) →
        ∃ L : idealTriangle → IdealRealization triangleSide, Continuous L ∧
          (∀ z, id (L z) = T₀.faceMap (π (v, x, y)).1 z) ∧
          Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (π (v, x, y)).2) (𝓝 1))
            (isVertexLabelling_triangle.cusp v) ∧
          Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, x, y)).2 + 1)) (𝓝 1))
            (isVertexLabelling_triangle.cusp x) ∧
          Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, x, y)).2 + 2)) (𝓝 1))
            (isVertexLabelling_triangle.cusp y) := by
  have hπ : ∀ v x y : Fin 3, (sbtw v x y ∧ (triangleLabel s(v, x)).isSome ∧
      (triangleLabel s(x, y)).isSome ∧ (triangleLabel s(y, v)).isSome) →
      triangleVertex (triangleCorner (v, x, y)).1 (triangleCorner (v, x, y)).2 = v ∧
      triangleVertex (triangleCorner (v, x, y)).1 ((triangleCorner (v, x, y)).2 + 1) = x ∧
      triangleVertex (triangleCorner (v, x, y)).1 ((triangleCorner (v, x, y)).2 + 2) = y := by
    decide
  refine ⟨1, IdealTriangulation.ofSide triangleSide (by decide) sideLeTwo_triangleSide,
    triangleCorner, by decide, by decide, by decide, fun v x y v' x' y' h h' => ?_,
    fun v x y hc => isVertexLabelling_triangle.exists_lift _ _ (hπ v x y hc).1 (hπ v x y hc).2.1
      (hπ v x y hc).2.2⟩
  rw [exists_smul_eq_iff_of_subsingleton]
  exact (by decide : ∀ v x y v' x' y' : Fin 3, (sbtw v x y ∧ (triangleLabel s(v, x)).isSome ∧
      (triangleLabel s(x, y)).isSome ∧ (triangleLabel s(y, v)).isSome) →
    (sbtw v' x' y' ∧ (triangleLabel s(v', x')).isSome ∧
      (triangleLabel s(x', y')).isSome ∧ (triangleLabel s(y', v')).isSome) →
    (triangleCorner (v, x, y) = triangleCorner (v', x', y') ↔ (v, x, y) = (v', x', y')))
    v x y v' x' y' h h'

/-! ### The square cut by a diagonal -/

/-- The index of a pair of vertices of the square cut by the diagonal from `0` to `2`: the side
from `k` to `k + 1` has the index `k` and the diagonal the index `4`. -/
def squareIndex (a b : Fin 4) : Option (Fin 5) :=
  if b = a + 1 then some (Fin.castSucc a) else if a = b + 1 then some (Fin.castSucc b)
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then some 4 else none

/-- The labelling of the pairs of vertices of the square cut by the diagonal from `0` to `2`:
the four sides and this diagonal have an index. -/
def squareLabel : Sym2 (Fin 4) → Option (Fin 5) :=
  Sym2.lift ⟨squareIndex, by decide⟩

/-- The corner map of the square: the corners of the triangle `0`, `1`, `2` go to the first
face, those of the triangle `2`, `3`, `0` to the second. -/
def squareCorner (p : Fin 4 × Fin 4 × Fin 4) : Fin 2 × Fin 3 :=
  if p.1 = 1 ∨ p.2.1 = 1 ∨ p.2.2 = 1 then (0, Fin.ofNat 3 p.1.val)
  else (1, Fin.ofNat 3 (p.1 - 2).val)

/-- Two pairs of vertices of the square with the same index are equal. -/
theorem eq_of_squareLabel_eq {s t : Sym2 (Fin 4)} {i : Fin 5}
    (hs : squareLabel s = some i) (ht : squareLabel t = some i) : s = t := by
  induction s using Sym2.ind with
  | _ a b =>
    induction t using Sym2.ind with
    | _ c d =>
      rw [Sym2.eq_iff]
      exact (by decide : ∀ (a b c d : Fin 4) (i : Fin 5), squareIndex a b = some i →
        squareIndex c d = some i → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) a b c d i hs ht

/-- Every index is the index of a pair of vertices of the square. -/
theorem exists_squareLabel_eq (i : Fin 5) : ∃ s : Sym2 (Fin 4), squareLabel s = some i := by
  obtain ⟨a, b, h⟩ := (by decide : ∀ i : Fin 5, ∃ a b : Fin 4, squareIndex a b = some i) i
  exact ⟨s(a, b), h⟩

/-- A pair of equal vertices of the square has no index. -/
theorem squareLabel_eq_none_of_isDiag (s : Sym2 (Fin 4)) (hs : s.IsDiag) :
    squareLabel s = none := by
  induction s using Sym2.ind with
  | _ a b =>
    rw [Sym2.mk_isDiag_iff] at hs
    subst hs
    exact (by decide : ∀ a : Fin 4, squareIndex a a = none) a

/-- No two pairs of vertices of the square with an index cross. -/
theorem not_crosses_squareLabel (s t : Sym2 (Fin 4)) (hs : (squareLabel s).isSome)
    (ht : (squareLabel t).isSome) : ¬ Crosses s t := by
  rintro ⟨a, b, c, d, rfl, rfl, h1, h2⟩
  rw [Fin.sbtw_iff] at h1 h2
  exact (by decide : ∀ a b c d : Fin 4, (squareIndex a b).isSome = true →
    (squareIndex c d).isSome = true → (a < c ∧ c < b ∨ c < b ∧ b < a ∨ b < a ∧ a < c) →
    (b < d ∧ d < a ∨ d < a ∧ a < b ∨ a < b ∧ b < d) → False) a b c d hs ht h1 h2

/-- A pair of distinct vertices of the square without an index crosses a pair with an index. -/
theorem exists_crosses_squareLabel (s : Sym2 (Fin 4)) (hs : ¬ s.IsDiag)
    (hn : squareLabel s = none) : ∃ t : Sym2 (Fin 4), (squareLabel t).isSome ∧ Crosses s t := by
  induction s using Sym2.ind with
  | _ a b =>
    rw [Sym2.mk_isDiag_iff] at hs
    obtain ⟨c, d, h, h1, h2⟩ := (by decide : ∀ a b : Fin 4, a ≠ b → squareIndex a b = none →
      ∃ c d : Fin 4, (squareIndex c d).isSome = true ∧
        (a < c ∧ c < b ∨ c < b ∧ b < a ∨ b < a ∧ a < c) ∧
        (b < d ∧ d < a ∨ d < a ∧ a < b ∨ a < b ∧ b < d)) a b hs hn
    exact ⟨s(c, d), h, a, b, c, d, rfl, rfl, Fin.sbtw_iff.mpr h1, Fin.sbtw_iff.mpr h2⟩

/-- **The square is the lift of its two faces.**  For a group with one element and the identity
as covering map: the corner map sends the corners of the labelling onto the corners of the two
faces of the glued square, the first side of a corner having the index of its image, the next
corner going to the next vertex, two corners having the same image exactly when they are
translates of each other; and each face, as its own lift, tends to the three cusps of each of
its corners. -/
theorem squareLabel_lift (G : Type*) [Group G] [Subsingleton G] [MulAction G (Fin 4)] :
    ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation (IdealRealization squareSide) (Fin n) (Fin 5))
      (π : Fin 4 × Fin 4 × Fin 4 → Fin n × Fin 3),
      (∀ v x y : Fin 4, (sbtw v x y ∧ (squareLabel s(v, x)).isSome ∧
          (squareLabel s(x, y)).isSome ∧ (squareLabel s(y, v)).isSome) →
        squareLabel s(v, x) = some (T₀.side (π (v, x, y)).1 (π (v, x, y)).2)) ∧
      (∀ v x y : Fin 4, (sbtw v x y ∧ (squareLabel s(v, x)).isSome ∧
          (squareLabel s(x, y)).isSome ∧ (squareLabel s(y, v)).isSome) →
        π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1)) ∧
      (∀ c : Fin n × Fin 3, ∃ v x y : Fin 4, (sbtw v x y ∧ (squareLabel s(v, x)).isSome ∧
          (squareLabel s(x, y)).isSome ∧ (squareLabel s(y, v)).isSome) ∧ π (v, x, y) = c) ∧
      (∀ v x y v' x' y' : Fin 4, (sbtw v x y ∧ (squareLabel s(v, x)).isSome ∧
          (squareLabel s(x, y)).isSome ∧ (squareLabel s(y, v)).isSome) →
        (sbtw v' x' y' ∧ (squareLabel s(v', x')).isSome ∧
          (squareLabel s(x', y')).isSome ∧ (squareLabel s(y', v')).isSome) →
        (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y'))) ∧
      ∀ v x y : Fin 4, (sbtw v x y ∧ (squareLabel s(v, x)).isSome ∧
          (squareLabel s(x, y)).isSome ∧ (squareLabel s(y, v)).isSome) →
        ∃ L : idealTriangle → IdealRealization squareSide, Continuous L ∧
          (∀ z, id (L z) = T₀.faceMap (π (v, x, y)).1 z) ∧
          Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (π (v, x, y)).2) (𝓝 1))
            (isVertexLabelling_square.cusp v) ∧
          Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, x, y)).2 + 1)) (𝓝 1))
            (isVertexLabelling_square.cusp x) ∧
          Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, x, y)).2 + 2)) (𝓝 1))
            (isVertexLabelling_square.cusp y) := by
  have hπ : ∀ v x y : Fin 4, (sbtw v x y ∧ (squareLabel s(v, x)).isSome ∧
      (squareLabel s(x, y)).isSome ∧ (squareLabel s(y, v)).isSome) →
      squareVertex (squareCorner (v, x, y)).1 (squareCorner (v, x, y)).2 = v ∧
      squareVertex (squareCorner (v, x, y)).1 ((squareCorner (v, x, y)).2 + 1) = x ∧
      squareVertex (squareCorner (v, x, y)).1 ((squareCorner (v, x, y)).2 + 2) = y := by
    decide
  refine ⟨2, IdealTriangulation.ofSide squareSide (by decide) sideLeTwo_squareSide,
    squareCorner, by decide, by decide, by decide, fun v x y v' x' y' h h' => ?_,
    fun v x y hc => isVertexLabelling_square.exists_lift _ _ (hπ v x y hc).1 (hπ v x y hc).2.1
      (hπ v x y hc).2.2⟩
  rw [exists_smul_eq_iff_of_subsingleton]
  exact (by decide : ∀ v x y v' x' y' : Fin 4, (sbtw v x y ∧ (squareLabel s(v, x)).isSome ∧
      (squareLabel s(x, y)).isSome ∧ (squareLabel s(y, v)).isSome) →
    (sbtw v' x' y' ∧ (squareLabel s(v', x')).isSome ∧
      (squareLabel s(x', y')).isSome ∧ (squareLabel s(y', v')).isSome) →
    (squareCorner (v, x, y) = squareCorner (v', x', y') ↔ (v, x, y) = (v', x', y')))
    v x y v' x' y' h h'

end FareySet
