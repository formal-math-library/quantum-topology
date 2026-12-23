/-
The lifted faces of an ideal triangulation on a Farey set form a tree, and their glued space is
simply connected.
-/
import Canon.Lemmas.FareySet.Faces
import Canon.Lemmas.FareySet.LiftedSection
import Canon.Lemmas.Surface.IdealRealization.SimplyConnected

/-!
# The tree of the lifted faces

Let `label` give an index to some pairs of points of a cyclically ordered set `C`, the lifts of
the edges of an ideal triangulation: pairs with an index do not cross, a pair crosses only
finitely many of them, and every other pair of distinct points crosses one.  The faces are the
triangles of cusps whose three sides have an index.  A pair with an index cuts the circle into
two closed arcs and every face lies on one of them, so that the faces are the vertices of a tree
whose edges are the pairs with an index.

The *rank* of a face is the number of pairs with an index that separate it from a fixed face.
Two faces with a common side have ranks that differ by one, a face other than the fixed one has
exactly one side across which the rank decreases, and only the fixed face has rank `0`.  By
`Surface.IdealRealization.simplyConnectedSpace_of_rank` the space glued from the faces is simply
connected: it is the universal covering space of the triangulated surface.

## Main definitions and statements

* `FareySet.OnArc p q v`, `FareySet.TripleOnArc p q A`: a point, a triple of points, on the
  closed arc from `p` to `q`.
* `FareySet.Separates t A B`, `FareySet.sepSet label A B`: a pair separates two triples; the set
  of the pairs with an index that separate them.
* `FareySet.finite_sepSet`: finitely many pairs with an index separate two faces.
* `FareySet.ncard_sepSet_adjacent`: across a common side, the number of pairs separating a face
  from a fixed face changes by one, and it decreases exactly when the fixed face lies beyond
  that side.
* `FareySet.simplyConnectedSpace_of_corners`: the space glued from a family of triangles of
  cusps that lists every face once is simply connected.
* `FareySet.simplyConnectedSpace_liftedSide`: the space glued from the translates of the chosen
  lifts of the faces of a triangulation is simply connected.
-/

namespace FareySet

open IdealTriangulation

/-! ### Arcs of a cyclically ordered set -/

section Arc

variable {C : Type*} [CircularOrder C]

/-- The point `v` lies on the closed arc that runs counterclockwise from `p` to `q`. -/
def OnArc (p q v : C) : Prop :=
  v = p ∨ v = q ∨ sbtw p v q

/-- The three points of the triple `A` lie on the closed arc that runs counterclockwise from `p`
to `q`. -/
def TripleOnArc (p q : C) (A : C × C × C) : Prop :=
  OnArc p q A.1 ∧ OnArc p q A.2.1 ∧ OnArc p q A.2.2

/-- The pair `t` *separates* the triples `A` and `B`: the points of `A` lie on one of the two
closed arcs bounded by the points of `t`, and the points of `B` on the other. -/
def Separates (t : Sym2 C) (A B : C × C × C) : Prop :=
  ∃ p q : C, t = s(p, q) ∧ TripleOnArc p q A ∧ TripleOnArc q p B

/-- The pair `{p, q}` separates two triples when one lies on the arc from `p` to `q` and the
other on the arc from `q` to `p`. -/
theorem separates_mk_iff {p q : C} {A B : C × C × C} :
    Separates s(p, q) A B ↔
      (TripleOnArc p q A ∧ TripleOnArc q p B) ∨ (TripleOnArc q p A ∧ TripleOnArc p q B) := by
  constructor
  · rintro ⟨p', q', h, h1, h2⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨p, q, rfl, h1, h2⟩
    · exact ⟨q, p, Sym2.eq_swap, h1, h2⟩

/-- A triangle none of whose sides crosses the pair `{p, q}` lies on one of the two closed arcs
bounded by `p` and `q`. -/
theorem tripleOnArc_or {p q a b c : C} (hA : sbtw a b c) (hpq : p ≠ q)
    (h1 : ¬ Crosses s(a, b) s(p, q)) (h2 : ¬ Crosses s(b, c) s(p, q))
    (h3 : ¬ Crosses s(c, a) s(p, q)) : TripleOnArc p q (a, b, c) ∨ TripleOnArc q p (a, b, c) := by
  rw [crosses_iff] at h1 h2 h3
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw p
  have := hbot a
  have := hbot b
  have := hbot c
  have := hbot q
  simp only [TripleOnArc, OnArc, hL] at *
  grind

/-- Three distinct points do not lie on both closed arcs bounded by two points. -/
theorem not_tripleOnArc_both {p q a b c : C} (hA : sbtw a b c) :
    ¬ (TripleOnArc p q (a, b, c) ∧ TripleOnArc q p (a, b, c)) := by
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw p
  have := hbot a
  have := hbot b
  have := hbot c
  have := hbot q
  simp only [TripleOnArc, OnArc, hL] at *
  grind

/-- Two triangles on the two sides of their common side `{p, p'}` that lie on the two closed
arcs bounded by `u` and `w`: then `{u, w}` is the common side. -/
theorem eq_of_tripleOnArc_adjacent {u w p p' z z' : C} (hX : sbtw p p' z) (hY : sbtw p' p z')
    (h1 : TripleOnArc u w (p, p', z)) (h2 : TripleOnArc w u (p', p, z')) : s(u, w) = s(p, p') := by
  rw [Sym2.eq_iff]
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw u
  have := hbot p
  have := hbot p'
  have := hbot z
  have := hbot z'
  have := hbot w
  simp only [TripleOnArc, OnArc, hL] at *
  grind

/-- A triangle `p p' z` lies on the closed arc from `p'` to `p`, the one that contains `z`. -/
theorem tripleOnArc_self {p p' z : C} (hX : sbtw p p' z) : TripleOnArc p' p (p, p', z) :=
  ⟨Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr (sbtw_cyclic_left hX))⟩

/-- A triangle `p p' z` does not lie on the closed arc from `p` to `p'`. -/
theorem not_tripleOnArc_self {p p' z : C} (hX : sbtw p p' z) : ¬ TripleOnArc p p' (p, p', z) :=
  fun h => not_tripleOnArc_both hX ⟨h, tripleOnArc_self hX⟩

/-- Three distinct points do not lie beyond two different sides of a triangle. -/
theorem not_tripleOnArc_two_sides {v x y a b c : C} (hX : sbtw v x y) (hA : sbtw a b c)
    (h1 : TripleOnArc v x (a, b, c)) (h2 : TripleOnArc x y (a, b, c)) : False := by
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
  have := hbot a
  have := hbot b
  have := hbot c
  have := hbot x
  have := hbot y
  simp only [TripleOnArc, OnArc, hL] at *
  grind

/-- A point that lies beyond no side of a triangle is one of its vertices. -/
theorem eq_of_onArc_three {v x y a : C} (hX : sbtw v x y) (h1 : OnArc x v a) (h2 : OnArc y x a)
    (h3 : OnArc v y a) : a = v ∨ a = x ∨ a = y := by
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
  have := hbot a
  have := hbot x
  have := hbot y
  simp only [OnArc, hL] at *
  grind

/-- A triangle that lies beyond no side of the triangle `v x y` is that triangle, up to the
choice of its first vertex. -/
theorem eq_rotation_of_tripleOnArc {v x y a b c : C} (hX : sbtw v x y) (hA : sbtw a b c)
    (h1 : TripleOnArc x v (a, b, c)) (h2 : TripleOnArc y x (a, b, c))
    (h3 : TripleOnArc v y (a, b, c)) :
    (a, b, c) = (v, x, y) ∨ (a, b, c) = (x, y, v) ∨ (a, b, c) = (y, v, x) := by
  have ha := eq_of_onArc_three hX h1.1 h2.1 h3.1
  have hb := eq_of_onArc_three hX h1.2.1 h2.2.1 h3.2.1
  have hc := eq_of_onArc_three hX h1.2.2 h2.2.2 h3.2.2
  simp only [Prod.mk.injEq]
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
  have := hbot x
  have := hbot y
  simp only [hL] at hX hA
  clear h1 h2 h3
  dsimp only at ha hb hc
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> grind

/-- Of three distinct points on the closed arc from `p` to `q`, one lies strictly between `p`
and `q`. -/
theorem exists_sbtw_of_tripleOnArc {p q a b c : C} (hA : sbtw a b c)
    (h : TripleOnArc p q (a, b, c)) : sbtw p a q ∨ sbtw p b q ∨ sbtw p c q := by
  have hab : a ≠ b := by rintro rfl; exact sbtw_irrefl_left hA
  have hbc : b ≠ c := by rintro rfl; exact sbtw_irrefl_right hA
  have hac : a ≠ c := by rintro rfl; exact sbtw_irrefl_left_right hA
  obtain ⟨h1 | h1 | h1, h2 | h2 | h2, h3 | h3 | h3⟩ := h <;> simp_all

/-- Two points strictly on the two sides of the pair `{p, q}` span a pair that crosses it. -/
theorem crosses_of_sbtw_of_sbtw {p q u w : C} (hu : sbtw p u q) (hw : sbtw q w p) :
    Crosses s(u, w) s(p, q) := by
  rw [crosses_iff]
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw p
  have := hbot u
  have := hbot w
  have := hbot q
  simp only [hL] at *
  grind

/-- A pair that separates two triangles crosses a pair spanned by a vertex of the first and a
vertex of the second. -/
theorem exists_crosses_of_tripleOnArc {p q a b c a' b' c' : C} (hA : sbtw a b c)
    (hB : sbtw a' b' c') (h1 : TripleOnArc p q (a, b, c)) (h2 : TripleOnArc q p (a', b', c')) :
    ∃ u ∈ ({a, b, c} : Set C), ∃ w ∈ ({a', b', c'} : Set C), Crosses s(u, w) s(p, q) := by
  have hu : ∃ u ∈ ({a, b, c} : Set C), sbtw p u q := by
    rcases exists_sbtw_of_tripleOnArc hA h1 with h | h | h
    · exact ⟨a, by simp, h⟩
    · exact ⟨b, by simp, h⟩
    · exact ⟨c, by simp, h⟩
  have hw : ∃ w ∈ ({a', b', c'} : Set C), sbtw q w p := by
    rcases exists_sbtw_of_tripleOnArc hB h2 with h | h | h
    · exact ⟨a', by simp, h⟩
    · exact ⟨b', by simp, h⟩
    · exact ⟨c', by simp, h⟩
  obtain ⟨u, hu, hu'⟩ := hu
  obtain ⟨w, hw, hw'⟩ := hw
  exact ⟨u, hu, w, hw, crosses_of_sbtw_of_sbtw hu' hw'⟩

/-- No pair separates a triangle from itself. -/
theorem not_separates_self {t : Sym2 C} {a b c : C} (hA : sbtw a b c) :
    ¬ Separates t (a, b, c) (a, b, c) := by
  rintro ⟨p, q, -, h1, h2⟩
  exact not_tripleOnArc_both hA ⟨h1, h2⟩

/-- The side `{p, p'}` of the triangle `p p' z` separates it from a triple exactly when the
triple lies on the closed arc from `p` to `p'`, beyond that side. -/
theorem separates_side_iff {p p' z : C} (hX : sbtw p p' z) (A : C × C × C) :
    Separates s(p, p') A (p, p', z) ↔ TripleOnArc p p' A := by
  rw [separates_mk_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact h
    · exact absurd h (not_tripleOnArc_self hX)
  · exact fun h => Or.inl ⟨h, tripleOnArc_self hX⟩

end Arc

/-! ### The pairs with an index that separate two faces -/

section Label

variable {C : Type*} [CircularOrder C] {ι : Type*} {label : Sym2 C → Option ι}

/-- The pairs with an index that separate the triples `A` and `B`. -/
def sepSet (label : Sym2 C → Option ι) (A B : C × C × C) : Set (Sym2 C) :=
  {t | (label t).isSome ∧ Separates t A B}

/-- Finitely many pairs with an index separate two triangles. -/
theorem finite_sepSet
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    {a b c a' b' c' : C} (hA : sbtw a b c) (hB : sbtw a' b' c') :
    (sepSet label (a, b, c) (a', b', c')).Finite := by
  have hfin : (⋃ u ∈ ({a, b, c} : Set C), ⋃ w ∈ ({a', b', c'} : Set C),
      {t : Sym2 C | (label t).isSome ∧ Crosses s(u, w) t}).Finite :=
    (Set.toFinite _).biUnion fun u _ => (Set.toFinite _).biUnion fun w _ => finite_crosses _
  refine hfin.subset ?_
  rintro t ⟨ht, p, q, rfl, h1, h2⟩
  obtain ⟨u, hu, w, hw, hc⟩ := exists_crosses_of_tripleOnArc hA hB h1 h2
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  exact ⟨u, hu, w, hw, ht, hc⟩

variable (hdiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
  (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)

include hdiag not_crosses

/-- A face lies on one of the two closed arcs bounded by the points of a pair with an index. -/
theorem IdealTriangulation.IsCorner.tripleOnArc_or {a b c u w : C} (hA : IsCorner label a b c)
    (ht : (label s(u, w)).isSome) : TripleOnArc u w (a, b, c) ∨ TripleOnArc w u (a, b, c) := by
  have huw : u ≠ w := by
    rintro rfl
    rw [hdiag _ (Sym2.mk_isDiag_iff.mpr rfl)] at ht
    exact Bool.false_ne_true ht
  exact FareySet.tripleOnArc_or hA.1 huw (not_crosses _ _ hA.2.1 ht)
    (not_crosses _ _ hA.2.2.1 ht) (not_crosses _ _ hA.2.2.2 ht)

/-- Two faces with the common side `{p, p'}` lie on the same closed arc bounded by the points of
any other pair with an index. -/
theorem tripleOnArc_adjacent_iff {p p' z z' u w : C} (hX : IsCorner label p p' z)
    (hY : IsCorner label p' p z') (ht : (label s(u, w)).isSome) (hne : s(u, w) ≠ s(p, p')) :
    TripleOnArc u w (p, p', z) ↔ TripleOnArc u w (p', p, z') := by
  constructor
  · intro h
    rcases hY.tripleOnArc_or hdiag not_crosses ht with h' | h'
    · exact h'
    · exact absurd (eq_of_tripleOnArc_adjacent hX.1 hY.1 h h') hne
  · intro h
    rcases hX.tripleOnArc_or hdiag not_crosses ht with h' | h'
    · exact h'
    · have := eq_of_tripleOnArc_adjacent hX.1 hY.1 h' h
      exact absurd (Sym2.eq_swap.trans this) hne

/-- A pair with an index other than the common side of two faces separates both of them, or
none, from a third triple. -/
theorem separates_adjacent_iff {p p' z z' : C} (hX : IsCorner label p p' z)
    (hY : IsCorner label p' p z') {t : Sym2 C} (ht : (label t).isSome) (hne : t ≠ s(p, p'))
    (A : C × C × C) : Separates t A (p, p', z) ↔ Separates t A (p', p, z') := by
  induction t using Sym2.ind with
  | _ u w =>
    have ht' : (label s(w, u)).isSome := by rwa [Sym2.eq_swap]
    have hne' : s(w, u) ≠ s(p, p') := fun h => hne (Sym2.eq_swap.trans h)
    rw [separates_mk_iff, separates_mk_iff,
      tripleOnArc_adjacent_iff hdiag not_crosses hX hY ht hne,
      tripleOnArc_adjacent_iff hdiag not_crosses hX hY ht' hne']

/-- **The rank changes by one across a side.**  Let `A` be a face and let the faces `p p' z` and
`p' p z'` have the common side `{p, p'}`.  Either `A` lies beyond that side of the first face, on
the closed arc from `p` to `p'`, and one more pair with an index separates `A` from the first
face than from the second; or `A` lies on the closed arc from `p'` to `p`, and one more pair
separates it from the second face than from the first. -/
theorem ncard_sepSet_adjacent
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    {a b c p p' z z' : C} (hA : IsCorner label a b c) (hX : IsCorner label p p' z)
    (hY : IsCorner label p' p z') :
    (TripleOnArc p p' (a, b, c) ∧
      (sepSet label (a, b, c) (p, p', z)).ncard = (sepSet label (a, b, c) (p', p, z')).ncard + 1) ∨
    (TripleOnArc p' p (a, b, c) ∧
      (sepSet label (a, b, c) (p', p, z')).ncard =
        (sepSet label (a, b, c) (p, p', z)).ncard + 1) := by
  have key : ∀ {p p' z z' : C}, IsCorner label p p' z → IsCorner label p' p z' →
      TripleOnArc p p' (a, b, c) →
      (sepSet label (a, b, c) (p, p', z)).ncard =
        (sepSet label (a, b, c) (p', p, z')).ncard + 1 := by
    intro p p' z z' hX hY h
    have hmem : s(p, p') ∈ sepSet label (a, b, c) (p, p', z) :=
      ⟨hX.2.1, (separates_side_iff hX.1 _).mpr h⟩
    have hnot : s(p, p') ∉ sepSet label (a, b, c) (p', p, z') := by
      rintro ⟨-, h'⟩
      rw [Sym2.eq_swap, separates_side_iff hY.1] at h'
      exact not_tripleOnArc_both hA.1 ⟨h, h'⟩
    have heq : sepSet label (a, b, c) (p', p, z') =
        sepSet label (a, b, c) (p, p', z) \ {s(p, p')} := by
      ext t
      by_cases hte : t = s(p, p')
      · subst hte
        simp [hnot]
      · simp only [sepSet, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, hte,
          not_false_eq_true, and_true]
        constructor
        · rintro ⟨ht, h'⟩
          exact ⟨ht, (separates_adjacent_iff hdiag not_crosses hX hY ht hte _).mpr h'⟩
        · rintro ⟨ht, h'⟩
          exact ⟨ht, (separates_adjacent_iff hdiag not_crosses hX hY ht hte _).mp h'⟩
    rw [heq, Set.ncard_sdiff_singleton_add_one hmem (finite_sepSet finite_crosses hA.1 hX.1)]
  rcases hA.tripleOnArc_or hdiag not_crosses hX.2.1 with h | h
  · exact Or.inl ⟨h, key hX hY h⟩
  · exact Or.inr ⟨h, key hY hX h⟩

end Label

/-! ### Triangles of cusps given by one of their corners -/

section Corner

variable {C : Type*}

/-- The three corners of a triangle with distinct vertices are different. -/
theorem eq_of_cornerAt_eq {p : C × C × C} (h1 : p.1 ≠ p.2.1) (h2 : p.2.1 ≠ p.2.2)
    (h3 : p.1 ≠ p.2.2) {k l : Fin 3} (h : cornerAt p k = cornerAt p l) : k = l := by
  have h' := congrArg Prod.fst h
  obtain ⟨v, x, y⟩ := p
  fin_cases k <;> fin_cases l <;> simp_all [cornerAt, cornerVertex]

variable [CircularOrder C] {ι : Type*} {label : Sym2 C → Option ι}

/-- A triple lies on an arc exactly when a triple with the same points in another order does. -/
theorem tripleOnArc_cornerAt {p q : C} (B : C × C × C) (k : Fin 3) :
    TripleOnArc p q (cornerAt B k) ↔ TripleOnArc p q B := by
  obtain ⟨v, x, y⟩ := B
  fin_cases k
  · rfl
  · exact ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩
  · exact ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩

/-- The pairs that separate a triple from a triangle do not depend on the corner by which the
triangle is given. -/
theorem sepSet_cornerAt (label : Sym2 C → Option ι) (A B : C × C × C) (k : Fin 3) :
    sepSet label A (cornerAt B k) = sepSet label A B := by
  ext t
  simp only [sepSet, Separates, Set.mem_ofPred_eq, tripleOnArc_cornerAt]

end Corner

/-! ### The tree of the faces -/

section Tree

variable {C : Type*} [CircularOrder C] {ι : Type*} {label : Sym2 C → Option ι} {F : Type*}
  {corner : F → C × C × C}

/-- A triple of distinct points lies beyond at most one side of a triangle. -/
theorem eq_of_tripleOnArc_cornerVertex {c A : C × C × C} (hc : sbtw c.1 c.2.1 c.2.2)
    (hA : sbtw A.1 A.2.1 A.2.2) {k k' : Fin 3}
    (h : TripleOnArc (cornerVertex c k) (cornerVertex c (k + 1)) A)
    (h' : TripleOnArc (cornerVertex c k') (cornerVertex c (k' + 1)) A) : k = k' := by
  obtain ⟨v, x, y⟩ := c
  obtain ⟨a, b, d⟩ := A
  have h1 : sbtw x y v := sbtw_cyclic_left hc
  have h2 : sbtw y v x := sbtw_cyclic_left h1
  fin_cases k <;> fin_cases k'
  · rfl
  · exact (not_tripleOnArc_two_sides hc hA h h').elim
  · exact (not_tripleOnArc_two_sides h2 hA h' h).elim
  · exact (not_tripleOnArc_two_sides hc hA h' h).elim
  · rfl
  · exact (not_tripleOnArc_two_sides h1 hA h h').elim
  · exact (not_tripleOnArc_two_sides h2 hA h h').elim
  · exact (not_tripleOnArc_two_sides h1 hA h' h).elim
  · rfl

variable (hdiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
  (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
  (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
  (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
    ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t)
  (hc : ∀ f, IsCorner label (corner f).1 (corner f).2.1 (corner f).2.2)
  (hinj : ∀ (f g : F) (k l : Fin 3), cornerAt (corner f) k = cornerAt (corner g) l → f = g)
  (hsurj : ∀ v x y : C, IsCorner label v x y →
    ∃ (f : F) (k : Fin 3), cornerAt (corner f) k = (v, x, y))

include not_crosses hc hinj in
/-- Two corners of the faces of a family that lists every face once, with the same first side in
the same direction, are the same corner of the same face. -/
theorem eq_of_cornerAt_fst_eq {f g : F} {k l : Fin 3}
    (h1 : (cornerAt (corner f) k).1 = (cornerAt (corner g) l).1)
    (h2 : (cornerAt (corner f) k).2.1 = (cornerAt (corner g) l).2.1) : (f, k) = (g, l) := by
  have hX := isCorner_cornerAt (hc f) k
  have hY := isCorner_cornerAt (hc g) l
  have h3 : (cornerAt (corner f) k).2.2 = (cornerAt (corner g) l).2.2 :=
    face_unique_of_label not_crosses hX.1.cyclic_left (by rw [h1, h2]; exact hY.1.cyclic_left)
      hX.2.2.1 hX.2.2.2 (by rw [h2]; exact hY.2.2.1) (by rw [h1]; exact hY.2.2.2)
  have he : cornerAt (corner f) k = cornerAt (corner g) l := Prod.ext h1 (Prod.ext h2 h3)
  obtain rfl := hinj f g k l he
  have hf := (hc f).1
  rw [eq_of_cornerAt_eq (fun h => sbtw_irrefl_left (h ▸ hf)) (fun h => sbtw_irrefl_right (h ▸ hf))
    (fun h => sbtw_irrefl_left_right (h ▸ hf)) he]

include not_crosses hc hinj in
/-- Two different sides of the faces that span the same pair of cusps are the first sides of two
corners `(p, p', z)` and `(p', p, z')`: the two faces lie on the two sides of the pair. -/
theorem exists_cornerAt_eq_of_cornerSide_eq {f g : F} {k l : Fin 3} (hne : (f, k) ≠ (g, l))
    (h : cornerSide (corner f) k = cornerSide (corner g) l) :
    ∃ p p' z z' : C, cornerAt (corner f) k = (p, p', z) ∧ cornerAt (corner g) l = (p', p, z') := by
  rw [cornerSide_eq_cornerAt, cornerSide_eq_cornerAt, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd (eq_of_cornerAt_fst_eq not_crosses hc hinj h1 h2) hne
  · exact ⟨_, _, _, (cornerAt (corner g) l).2.2, rfl, Prod.ext h2.symm (Prod.ext h1.symm rfl)⟩

include not_crosses hc hinj in
/-- No pair of cusps is a side of three faces. -/
theorem sideLeTwo_cornerSide : Surface.SideLeTwo fun f k => cornerSide (corner f) k := by
  intro p q r hpq hqr
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2, n3⟩ := hcon
  obtain ⟨a, b, z, z', e1, e2⟩ :=
    exists_cornerAt_eq_of_cornerSide_eq not_crosses hc hinj (f := p.1) (k := p.2) (g := q.1)
      (l := q.2) n1 hpq
  obtain ⟨a', b', w, w', e3, e4⟩ :=
    exists_cornerAt_eq_of_cornerSide_eq not_crosses hc hinj (f := q.1) (k := q.2) (g := r.1)
      (l := r.2) n2 hqr
  rw [e2] at e3
  obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj e3 |>.imp id Prod.mk.inj
  exact n3 (eq_of_cornerAt_fst_eq not_crosses hc hinj (by rw [e1, e4]) (by rw [e1, e4]))

variable (label corner) in
/-- The rank of the face `f` with respect to the face `f₀`: the number of pairs with an index
that separate them. -/
noncomputable def faceRank (f₀ f : F) : ℕ :=
  (sepSet label (corner f₀) (corner f)).ncard

include hc in
/-- The rank of the base face is `0`. -/
theorem faceRank_self (f₀ : F) : faceRank label corner f₀ f₀ = 0 := by
  have h : sepSet label (corner f₀) (corner f₀) = ∅ := by
    ext t
    simp only [sepSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun _ => not_separates_self (hc f₀).1
  rw [faceRank, h, Set.ncard_empty]

include hdiag not_crosses finite_crosses hc hinj in
/-- Across a common side the rank changes by one: it decreases from the face beyond whose side
the base face lies. -/
theorem faceRank_adjacent (f₀ : F) {f g : F} {k l : Fin 3} (hne : (f, k) ≠ (g, l))
    (h : cornerSide (corner f) k = cornerSide (corner g) l) :
    (TripleOnArc (cornerVertex (corner f) k) (cornerVertex (corner f) (k + 1)) (corner f₀) ∧
      faceRank label corner f₀ f = faceRank label corner f₀ g + 1) ∨
    (TripleOnArc (cornerVertex (corner g) l) (cornerVertex (corner g) (l + 1)) (corner f₀) ∧
      faceRank label corner f₀ g = faceRank label corner f₀ f + 1) := by
  obtain ⟨p, p', z, z', eX, eY⟩ := exists_cornerAt_eq_of_cornerSide_eq not_crosses hc hinj hne h
  have hX := isCorner_cornerAt (hc f) k
  have hY := isCorner_cornerAt (hc g) l
  rw [eX] at hX
  rw [eY] at hY
  have key := ncard_sepSet_adjacent hdiag not_crosses finite_crosses (hc f₀) hX hY
  have s1 : ∀ A, sepSet label A (p, p', z) = sepSet label A (corner f) := fun A => by
    rw [← eX, sepSet_cornerAt]
  have s2 : ∀ A, sepSet label A (p', p, z') = sepSet label A (corner g) := fun A => by
    rw [← eY, sepSet_cornerAt]
  rw [s1, s2] at key
  have e1 : cornerVertex (corner f) k = p := congrArg Prod.fst eX
  have e2 : cornerVertex (corner f) (k + 1) = p' := congrArg (fun q => q.2.1) eX
  have e3 : cornerVertex (corner g) l = p' := congrArg Prod.fst eY
  have e4 : cornerVertex (corner g) (l + 1) = p := congrArg (fun q => q.2.1) eY
  rw [e1, e2, e3, e4]
  exact key

include hdiag not_crosses finite_crosses exists_crosses hc hinj hsurj in
/-- A face other than the base face has a side across which the rank decreases by one. -/
theorem exists_faceRank_eq_add_one {f₀ f : F} (hne : f ≠ f₀) :
    ∃ (g : F) (k l : Fin 3), cornerSide (corner f) k = cornerSide (corner g) l ∧
      faceRank label corner f₀ f = faceRank label corner f₀ g + 1 := by
  have hf := hc f
  have hA := hc f₀
  -- the base face lies beyond some side of the face
  obtain ⟨k, hk⟩ : ∃ k : Fin 3,
      TripleOnArc (cornerVertex (corner f) k) (cornerVertex (corner f) (k + 1)) (corner f₀) := by
    by_contra hno
    push Not at hno
    have h0 := (hA.tripleOnArc_or hdiag not_crosses hf.2.1).resolve_left (hno 0)
    have h1 := (hA.tripleOnArc_or hdiag not_crosses hf.2.2.1).resolve_left (hno 1)
    have h2 := (hA.tripleOnArc_or hdiag not_crosses hf.2.2.2).resolve_left (hno 2)
    rcases eq_rotation_of_tripleOnArc hf.1 hA.1 h0 h1 h2 with e | e | e
    · exact hne (hinj f f₀ 0 0 e.symm)
    · exact hne (hinj f f₀ 1 0 e.symm)
    · exact hne (hinj f f₀ 2 0 e.symm)
  -- the face on the other side of that side
  have hX := isCorner_cornerAt hf k
  obtain ⟨u, hu⟩ : ∃ u : C,
      sbtw (cornerVertex (corner f) k) u (cornerVertex (corner f) (k + 1)) := by
    rcases exists_sbtw_of_tripleOnArc hA.1 hk with h | h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  obtain ⟨w, hw, hw1, hw2⟩ :=
    exists_face_of_label not_crosses finite_crosses exists_crosses hX.2.1 hu
  have hY : IsCorner label (cornerVertex (corner f) (k + 1)) (cornerVertex (corner f) k) w :=
    ⟨sbtw_cyclic_right hw, by rw [Sym2.eq_swap]; exact hX.2.1, hw1, hw2⟩
  obtain ⟨g, l, eY⟩ := hsurj _ _ _ hY
  have hside : cornerSide (corner f) k = cornerSide (corner g) l := by
    rw [cornerSide_eq_cornerAt (corner g), eY]
    exact Sym2.eq_swap
  have hfg : (f, k) ≠ (g, l) := by
    intro e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have e1 : cornerVertex (corner f) k = cornerVertex (corner f) (k + 1) :=
      congrArg Prod.fst eY
    have hs : sbtw (cornerVertex (corner f) k) (cornerVertex (corner f) (k + 1))
        (cornerVertex (corner f) (k + 2)) := hX.1
    rw [e1] at hs
    exact sbtw_irrefl_left hs
  refine ⟨g, k, l, hside, ?_⟩
  rcases faceRank_adjacent hdiag not_crosses finite_crosses hc hinj f₀ hfg hside with h | h
  · exact h.2
  · have e3 : cornerVertex (corner g) l = cornerVertex (corner f) (k + 1) := congrArg Prod.fst eY
    have e4 : cornerVertex (corner g) (l + 1) = cornerVertex (corner f) k :=
      congrArg (fun q => q.2.1) eY
    rw [e3, e4] at h
    exact absurd ⟨hk, h.1⟩ (not_tripleOnArc_both hA.1)

include hdiag not_crosses finite_crosses exists_crosses hc hinj hsurj in
/-- **The space glued from the faces is simply connected.**  Let `label` give an index to the
lifts of the edges of a triangulation: pairs with an index have distinct ends and do not cross,
a pair crosses finitely many of them, and a pair of distinct cusps without index crosses one.
Let `corner f` be a corner of a face for every `f`, every face being listed exactly once.  Then
the space obtained by gluing one ideal triangle for every face along the sides that span the
same pair of cusps is simply connected. -/
theorem simplyConnectedSpace_of_corners [Nonempty F] :
    SimplyConnectedSpace (Surface.IdealRealization fun f k => cornerSide (corner f) k) := by
  obtain ⟨f₀⟩ := ‹Nonempty F›
  refine Surface.IdealRealization.simplyConnectedSpace_of_rank
    (sideLeTwo_cornerSide not_crosses hc hinj) (faceRank label corner f₀) ?_ ?_ ?_ ?_
  · intro f g k l hne h
    exact (faceRank_adjacent hdiag not_crosses finite_crosses hc hinj f₀ hne h).imp
      And.right And.right
  · intro f g g' k k' l l' h h' hd hd'
    have hne : (f, k) ≠ (g, l) := by
      intro e
      rw [(Prod.mk.inj e).1] at hd
      omega
    have hne' : (f, k') ≠ (g', l') := by
      intro e
      rw [(Prod.mk.inj e).1] at hd'
      omega
    have a1 : TripleOnArc (cornerVertex (corner f) k) (cornerVertex (corner f) (k + 1))
        (corner f₀) := by
      rcases faceRank_adjacent hdiag not_crosses finite_crosses hc hinj f₀ hne h with h1 | h1
      · exact h1.1
      · omega
    have a2 : TripleOnArc (cornerVertex (corner f) k') (cornerVertex (corner f) (k' + 1))
        (corner f₀) := by
      rcases faceRank_adjacent hdiag not_crosses finite_crosses hc hinj f₀ hne' h' with h1 | h1
      · exact h1.1
      · omega
    exact eq_of_tripleOnArc_cornerVertex (hc f).1 (hc f₀).1 a1 a2
  · intro f hf
    have hne : f ≠ f₀ := by
      rintro rfl
      exact hf (faceRank_self hc f)
    exact exists_faceRank_eq_add_one hdiag not_crosses finite_crosses exists_crosses hc hinj hsurj
      hne
  · have key : ∀ f, faceRank label corner f₀ f = 0 → f = f₀ := by
      intro f hf
      by_contra hne
      obtain ⟨g, k, l, -, h⟩ := exists_faceRank_eq_add_one hdiag not_crosses finite_crosses
        exists_crosses hc hinj hsurj hne
      omega
    intro f g hf hg
    rw [key f hf, key g hg]

end Tree

/-! ### The translates of the chosen lifts of the faces -/

section Lifted

variable {C : Type*} [CircularOrder C] {ι : Type*} {label : Sym2 C → Option ι} {G F : Type*}
  [Group G] [MulAction G C]

/-- **The space glued from the lifted faces is simply connected.**  Let `label` give an index to
the lifts of the edges of a triangulation: pairs with an index have distinct ends and do not
cross, a pair crosses finitely many of them, and a pair of distinct cusps without index crosses
one.  Let `c0 f` be a lift of the face `f`, such that every corner of a lifted face is the corner
at a vertex `k` of a translate `g • c0 f` for exactly one `(g, f, k)`.  Then the space glued from
the translates of the triangles `c0 f` along the sides that span the same pair of cusps is simply
connected.  With `FareySet.isTranslateCover_liftedSide` it is the universal covering space of
the triangulated surface, and `G` is its group of deck transformations. -/
theorem simplyConnectedSpace_liftedSide [Nonempty F]
    (hdiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
    (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
      ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t)
    {c0 : F → C × C × C}
    (hc : ∀ (g : G) (f : F), IsCorner label (g • c0 f).1 (g • c0 f).2.1 (g • c0 f).2.2)
    (huniq : ∀ v x y : C, IsCorner label v x y →
      ∃! p : G × F × Fin 3, cornerAt (p.1 • c0 p.2.1) p.2.2 = (v, x, y)) :
    SimplyConnectedSpace (Surface.IdealRealization (liftedSide G c0)) := by
  refine simplyConnectedSpace_of_corners (corner := fun p : G × F => p.1 • c0 p.2) hdiag
    not_crosses finite_crosses exists_crosses (fun p => hc p.1 p.2) ?_ ?_
  · intro p q k l h
    have hcor := isCorner_cornerAt (hc p.1 p.2) k
    obtain ⟨r, -, hr⟩ := huniq _ _ _ hcor
    have h1 := hr (p.1, p.2, k) rfl
    have h2 := hr (q.1, q.2, l) h.symm
    have h3 : (p.1, p.2, k) = (q.1, q.2, l) := h1.trans h2.symm
    exact Prod.ext (congrArg (fun a : G × F × Fin 3 => a.1) h3)
      (congrArg (fun a : G × F × Fin 3 => a.2.1) h3)
  · intro v x y h
    obtain ⟨r, hr, -⟩ := huniq v x y h
    exact ⟨(r.1, r.2.1), r.2.2, hr⟩

end Lifted

end FareySet
