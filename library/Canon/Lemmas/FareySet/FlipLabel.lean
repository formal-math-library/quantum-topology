import Canon.Lemmas.FareySet.FlipUnique
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Basic

/-!
# The labelling of a diagonal exchange

Let `a b c d` be a square of an ideal triangulation `T` of a Farey set, cut by the diagonal `b d`,
a lift of the edge `k`, and suppose that no side of the square is a lift of the edge `k`. This
file defines the labelling of the diagonal exchange of `T` in the edge `k`, in which the lifts
of the edge `k` are the translates of the other diagonal `a c`, all other edges being those of
`T`, and proves the laws of an ideal triangulation for it that do not involve the surface.

## Main definitions and results

* `FareySet.IdealTriangulation.IsFlippableSquare`: the hypothesis on the square.
* `FareySet.IdealTriangulation.flipLabel`: the labelling of the new triangulation.
* `FareySet.IdealTriangulation.IsFlippableSquare.flipLabel_eq_some_iff`: the pairs of cusps with
  a given index in the new labelling.
* `FareySet.IdealTriangulation.IsFlippableSquare.exists_crosses_of_flipLabel_eq_none`,
  `FareySet.IdealTriangulation.IsFlippableSquare.finite_crosses_flipLabel`: a pair without an
  index in the new labelling crosses a pair with one, and finitely many of them.
-/

namespace FareySet

variable {S : Type*} [TopologicalSpace S] {C : Type*} [CircularOrder C]

/-- A pair crossing a diagonal of a square is the other diagonal or crosses a side. -/
theorem crosses_side_of_crosses_diagonal {a b c d p q : C} (h1 : sbtw a b c) (h2 : sbtw c d a)
    (h : Crosses s(p, q) s(a, c)) :
    s(p, q) = s(b, d) ∨ Crosses s(p, q) s(a, b) ∨ Crosses s(p, q) s(b, c) ∨
      Crosses s(p, q) s(c, d) ∨ Crosses s(p, q) s(d, a) := by
  rw [crosses_iff] at h
  simp only [crosses_iff, Sym2.eq_iff]
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
  have b1 := hbot b
  have b2 := hbot c
  have b3 := hbot d
  have b4 := hbot p
  have b5 := hbot q
  simp only [hL] at *
  grind

/-- In a Farey action, only finitely many translates of a pair of distinct cusps lie in a given
finite set of pairs. -/
theorem finite_setOf_smul_mem {G : Type*} [Group G] [MulAction G C] [IsFareyAction G C] {x y : C}
    (hxy : x ≠ y) {A : Set (Sym2 C)} (hA : A.Finite) : {g : G | s(g • x, g • y) ∈ A}.Finite := by
  have hinj : Function.Injective fun g : G => s(g • x, g • y) := by
    intro g g' hgg'
    have h1 : Sym2.map (fun z => (g'⁻¹ * g) • z) s(x, y) = s(x, y) := by
      have h2 := congrArg (Sym2.map fun z => g'⁻¹ • z) hgg'
      simp only [Sym2.map_mk, inv_smul_smul] at h2
      rw [Sym2.map_mk, mul_smul, mul_smul]
      exact h2
    have h3 := eq_one_of_map_smul_eq (by simpa using hxy) h1
    exact (inv_mul_eq_one.mp h3).symm
  exact hA.preimage hinj.injOn

namespace IdealTriangulation

variable {G : Type*} [Group G] [MulAction G C] [IsFareyAction G C] {ι : Type*}
variable {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E}

/-- The square `a b c d` of the triangulation `T` is cut by a lift `b d` of the edge `k`, and
none of its sides is a lift of the edge `k`. -/
def IsFlippableSquare (T : IdealTriangulation G p cusp ι) (k : ι) (a b c d : C) : Prop :=
  T.IsLiftedSquare a b c d ∧ T.label s(b, d) = some k ∧ T.label s(a, b) ≠ some k ∧
    T.label s(b, c) ≠ some k ∧ T.label s(c, d) ≠ some k ∧ T.label s(d, a) ≠ some k

open Classical in
/-- The labelling of the pairs of cusps after the diagonal exchange replacing the lifts of the
edge `k` of `T` by the translates of the pair `a c`. -/
noncomputable def flipLabel (T : IdealTriangulation G p cusp ι) (k : ι) (a c : C) (s : Sym2 C) :
    Option ι :=
  if ∃ g : G, s = s(g • a, g • c) then some k
  else if T.label s = some k then none else T.label s

variable {T : IdealTriangulation G p cusp ι} {k : ι} {a b c d : C}

omit [IsFareyAction G C] in
/-- The new labelling on a translate of the new diagonal. -/
theorem flipLabel_of_exists {s : Sym2 C} (h : ∃ g : G, s = s(g • a, g • c)) :
    T.flipLabel k a c s = some k := by
  unfold flipLabel
  rw [if_pos h]

omit [IsFareyAction G C] in
/-- The new labelling on a lift of the old edge that is not a translate of the new diagonal. -/
theorem flipLabel_of_label_eq {s : Sym2 C} (h : ¬ ∃ g : G, s = s(g • a, g • c))
    (hs : T.label s = some k) : T.flipLabel k a c s = none := by
  unfold flipLabel
  rw [if_neg h, if_pos hs]

omit [IsFareyAction G C] in
/-- The new labelling away from the translates of the new diagonal and the lifts of the old
edge. -/
theorem flipLabel_of_label_ne {s : Sym2 C} (h : ¬ ∃ g : G, s = s(g • a, g • c))
    (hs : T.label s ≠ some k) : T.flipLabel k a c s = T.label s := by
  unfold flipLabel
  rw [if_neg h, if_neg hs]

namespace IsFlippableSquare

/-- The translate of a square that can be exchanged can be exchanged. -/
theorem smul (h : T.IsFlippableSquare k a b c d) (g : G) :
    T.IsFlippableSquare k (g • a) (g • b) (g • c) (g • d) := by
  obtain ⟨⟨q1, q2, e1, e2, e3, e4, e5⟩, hk, n1, n2, n3, n4⟩ := h
  refine ⟨⟨(sbtw_smul_iff g).mpr q1, (sbtw_smul_iff g).mpr q2, (T.isEdge_smul_iff g).mpr e1,
    (T.isEdge_smul_iff g).mpr e2, (T.isEdge_smul_iff g).mpr e3, (T.isEdge_smul_iff g).mpr e4,
    (T.isEdge_smul_iff g).mpr e5⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
  rw [T.label_smul_mk] <;> assumption

omit [IsFareyAction G C] in
/-- The two diagonals of the square cross. -/
theorem crosses (h : T.IsFlippableSquare k a b c d) : Crosses s(a, c) s(b, d) :=
  crosses_iff.mpr (Or.inl ⟨h.1.1, h.1.2.1⟩)

omit [IsFareyAction G C] in
/-- The only edge crossing the new diagonal is the old one. -/
theorem eq_of_isEdge_of_crosses (h : T.IsFlippableSquare k a b c d) {t : Sym2 C}
    (ht : T.IsEdge t) (hc : Crosses t s(a, c)) : t = s(b, d) := by
  obtain ⟨⟨q1, q2, e1, e2, e3, e4, e5⟩, -⟩ := h
  induction t using Sym2.ind with
  | _ p q =>
    rcases crosses_side_of_crosses_diagonal q1 q2 hc with h0 | h0 | h0 | h0 | h0
    · exact h0
    · exact absurd h0 (ht.not_crosses e1)
    · exact absurd h0 (ht.not_crosses e2)
    · exact absurd h0 (ht.not_crosses e3)
    · exact absurd h0 (ht.not_crosses e4)

/-- The translates of the new diagonal are not edges. -/
theorem not_isEdge_smul (h : T.IsFlippableSquare k a b c d) (g : G) :
    ¬ T.IsEdge s(g • a, g • c) := by
  intro he
  have h1 := (h.smul g).crosses
  exact he.not_crosses (h.smul g).1.2.2.2.2.2.2 h1

/-- The new diagonal crosses none of its translates. -/
theorem not_crosses_smul (h : T.IsFlippableSquare k a b c d) (g : G) :
    ¬ Crosses s(a, c) s(g • a, g • c) := by
  intro hc
  obtain ⟨⟨q1, q2, e1, e2, e3, e4, e5⟩, hk, n1, n2, n3, n4⟩ := id h
  have key : ∀ t : Sym2 C, T.IsEdge t → T.label t ≠ some k → ¬ Crosses s(g • a, g • c) t := by
    intro t ht hn hct
    have h1 := (h.smul g).eq_of_isEdge_of_crosses ht hct.symm
    rw [h1, T.label_smul_mk] at hn
    exact hn hk
  rcases crosses_side_of_crosses_diagonal q1 q2 hc.symm with h0 | h0 | h0 | h0 | h0
  · apply h.not_isEdge_smul g
    rw [h0]
    exact e5
  · exact key _ e1 n1 h0
  · exact key _ e2 n2 h0
  · exact key _ e3 n3 h0
  · exact key _ e4 n4 h0

omit [IsFareyAction G C] in
/-- A square that can be exchanged, read from the other end of its diagonal. -/
theorem rotate (h : T.IsFlippableSquare k a b c d) : T.IsFlippableSquare k c d a b := by
  obtain ⟨hq, hk, n1, n2, n3, n4⟩ := h
  refine ⟨hq.rotate, ?_, n3, n4, n1, n2⟩
  rw [Sym2.eq_swap]
  exact hk

/-- The new labelling gives the index `k` to the translates of the new diagonal, and keeps the
other indices. -/
theorem flipLabel_eq_some_iff (h : T.IsFlippableSquare k a b c d) (s : Sym2 C) (i : ι) :
    T.flipLabel k a c s = some i ↔
      ((∃ g : G, s = s(g • a, g • c)) ∧ i = k) ∨ (i ≠ k ∧ T.label s = some i) := by
  by_cases hex : ∃ g : G, s = s(g • a, g • c)
  · rw [flipLabel_of_exists hex]
    constructor
    · intro h1
      exact Or.inl ⟨hex, (Option.some.inj h1).symm⟩
    · rintro (⟨-, rfl⟩ | ⟨-, h1⟩)
      · rfl
      · obtain ⟨g, rfl⟩ := hex
        exact absurd (T.isEdge_of_label_eq_some h1) (h.not_isEdge_smul g)
  · by_cases hs : T.label s = some k
    · rw [flipLabel_of_label_eq hex hs]
      constructor
      · intro h1
        exact absurd h1 (Option.some_ne_none _).symm
      · rintro (⟨h1, -⟩ | ⟨h1, h2⟩)
        · exact absurd h1 hex
        · rw [hs] at h2
          exact absurd (Option.some.inj h2).symm h1
    · rw [flipLabel_of_label_ne hex hs]
      constructor
      · intro h1
        refine Or.inr ⟨?_, h1⟩
        rintro rfl
        exact hs h1
      · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
        · exact absurd h1 hex
        · exact h2

/-- The pairs with an index for the new labelling are the translates of the new diagonal and
the edges of `T` that are not lifts of the edge `k`. -/
theorem isSome_flipLabel_iff (h : T.IsFlippableSquare k a b c d) (s : Sym2 C) :
    (T.flipLabel k a c s).isSome ↔
      (∃ g : G, s = s(g • a, g • c)) ∨ (T.IsEdge s ∧ T.label s ≠ some k) := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨i, hi⟩
    rcases (h.flipLabel_eq_some_iff s i).mp hi with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact Or.inl h1
    · refine Or.inr ⟨T.isEdge_of_label_eq_some h2, ?_⟩
      rw [h2]
      exact fun h3 => h1 (Option.some.inj h3)
  · rintro (h1 | ⟨h1, h2⟩)
    · exact ⟨k, (h.flipLabel_eq_some_iff s k).mpr (Or.inl ⟨h1, rfl⟩)⟩
    · obtain ⟨i, hi⟩ := T.isEdge_iff_exists.mp h1
      refine ⟨i, (h.flipLabel_eq_some_iff s i).mpr (Or.inr ⟨?_, hi⟩)⟩
      rintro rfl
      exact h2 hi

omit [IsFareyAction G C] in
/-- A pair from the vertex `a` of the square into the side of the diagonal `b d` opposite to
`a`, other than the new diagonal, crosses a side of the square. -/
theorem exists_crosses_of_sbtw (h : T.IsFlippableSquare k a b c d) {q : C} (hq : sbtw b q d)
    (hqc : q ≠ c) : ∃ t, T.IsEdge t ∧ T.label t ≠ some k ∧ Crosses s(a, q) t := by
  obtain ⟨⟨q1, q2, e1, e2, e3, e4, e5⟩, hk, n1, n2, n3, n4⟩ := h
  have hcases : sbtw b q c ∨ sbtw c q d := by
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
    have b1 := hbot b
    have b2 := hbot c
    have b3 := hbot d
    have b4 := hbot q
    simp only [hL] at *
    grind
  rcases hcases with h1 | h1
  · refine ⟨s(b, c), e2, n2, ?_⟩
    rw [crosses_iff]
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
    have b1 := hbot b
    have b2 := hbot c
    have b3 := hbot d
    have b4 := hbot q
    simp only [hL] at *
    grind
  · refine ⟨s(c, d), e3, n3, ?_⟩
    rw [crosses_iff]
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
    have b1 := hbot b
    have b2 := hbot c
    have b3 := hbot d
    have b4 := hbot q
    simp only [hL] at *
    grind

/-- Maximality of the new family of edges: a pair of distinct cusps without index for the new
labelling crosses a pair with an index. -/
theorem exists_crosses_of_flipLabel_eq_none (h : T.IsFlippableSquare k a b c d) {s : Sym2 C}
    (hs : ¬ s.IsDiag) (hn : T.flipLabel k a c s = none) :
    ∃ t, (T.flipLabel k a c t).isSome ∧ Crosses s t := by
  have hex : ¬ ∃ g : G, s = s(g • a, g • c) := by
    intro hex
    rw [flipLabel_of_exists hex] at hn
    exact Option.some_ne_none _ hn
  by_cases hsk : T.label s = some k
  · obtain ⟨g, rfl⟩ := (label_eq_some_iff_exists_smul h.2.1 s).mp hsk
    exact ⟨s(g • a, g • c), (h.isSome_flipLabel_iff _).mpr (Or.inl ⟨g, rfl⟩),
      (h.smul g).crosses.symm⟩
  · rw [flipLabel_of_label_ne hex hsk] at hn
    have hnot : ¬ T.IsEdge s := by simp [IsEdge, hn]
    induction s using Sym2.ind with
    | _ p q =>
      have hpq : p ≠ q := by simpa using hs
      obtain ⟨u, v, hu, hv, huv, hpu, hpv⟩ := T.exists_first_crossed hpq hnot
      by_cases hl : T.label s(u, v) = some k
      · have hvp : T.IsEdge s(v, p) := by rwa [Sym2.eq_swap]
        have huvp : sbtw u v p ∧ sbtw u q v := by
          obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw p
          have b1 := hbot u
          have b2 := hbot v
          have b3 := hbot q
          simp only [hL] at *
          grind
        obtain ⟨g, ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩⟩ :=
          h.1.exists_smul_face h.2.1 huvp.1 hl hvp hpu
        · -- the pair leaves the vertex `g • a` of the translated square
          have hqc : q ≠ g • c := by
            rintro rfl
            exact hex ⟨g, by rw [g3]⟩
          have hq' : sbtw (g • b) q (g • d) := by rw [g1, g2]; exact huvp.2
          obtain ⟨t, ht, htk, hc⟩ := (h.smul g).exists_crosses_of_sbtw hq' hqc
          refine ⟨t, (h.isSome_flipLabel_iff t).mpr (Or.inr ⟨ht, htk⟩), ?_⟩
          rwa [g3] at hc
        · -- the pair leaves the vertex `g • c` of the translated square
          have hqa : q ≠ g • a := by
            rintro rfl
            exact hex ⟨g, by rw [g3, Sym2.eq_swap]⟩
          have hq' : sbtw (g • d) q (g • b) := by rw [g1, g2]; exact huvp.2
          obtain ⟨t, ht, htk, hc⟩ := (h.smul g).rotate.exists_crosses_of_sbtw hq' hqa
          refine ⟨t, (h.isSome_flipLabel_iff t).mpr (Or.inr ⟨ht, htk⟩), ?_⟩
          rwa [g3] at hc
      · exact ⟨s(u, v), (h.isSome_flipLabel_iff _).mpr (Or.inr ⟨huv, hl⟩),
          crosses_iff.mpr (Or.inl ⟨hu, hv⟩)⟩

/-- Local finiteness of the new family of edges. -/
theorem finite_crosses_flipLabel (h : T.IsFlippableSquare k a b c d) (s : Sym2 C) :
    {t : Sym2 C | (T.flipLabel k a c t).isSome ∧ Crosses s t}.Finite := by
  have hF := T.finite_crosses s
  set F : Set (Sym2 C) := {t : Sym2 C | (T.label t).isSome ∧ Crosses s t} with hFdef
  obtain ⟨⟨q1, q2, e1, e2, e3, e4, e5⟩, hk, n1, n2, n3, n4⟩ := id h
  -- the translates of the new diagonal crossing `s`
  have hG : {g : G | Crosses s s(g • a, g • c)}.Finite := by
    have hsub : {g : G | Crosses s s(g • a, g • c)} ⊆
        {g : G | s(g • b, g • d) ∈ ({s} : Set (Sym2 C))} ∪ {g : G | s(g • a, g • b) ∈ F} ∪
          {g : G | s(g • b, g • c) ∈ F} ∪ {g : G | s(g • c, g • d) ∈ F} ∪
          {g : G | s(g • d, g • a) ∈ F} := by
      intro g hg
      have hg' : Crosses s s(g • a, g • c) := hg
      obtain ⟨⟨r1, r2, f1, f2, f3, f4, f5⟩, -⟩ := h.smul g
      induction s using Sym2.ind with
      | _ p q =>
        rcases crosses_side_of_crosses_diagonal r1 r2 hg' with h0 | h0 | h0 | h0 | h0
        · exact Or.inl (Or.inl (Or.inl (Or.inl h0.symm)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨f1, h0⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨f2, h0⟩))
        · exact Or.inl (Or.inr ⟨f3, h0⟩)
        · exact Or.inr ⟨f4, h0⟩
    refine Set.Finite.subset ?_ hsub
    exact ((((finite_setOf_smul_mem e5.ne (Set.finite_singleton s)).union
      (finite_setOf_smul_mem e1.ne hF)).union (finite_setOf_smul_mem e2.ne hF)).union
      (finite_setOf_smul_mem e3.ne hF)).union (finite_setOf_smul_mem e4.ne hF)
  refine Set.Finite.subset (hF.union (hG.image fun g : G => s(g • a, g • c))) ?_
  rintro t ⟨ht, hc⟩
  rcases (h.isSome_flipLabel_iff t).mp ht with ⟨g, rfl⟩ | ⟨h1, -⟩
  · exact Or.inr ⟨g, hc, rfl⟩
  · exact Or.inl ⟨h1, hc⟩

end IsFlippableSquare

end IdealTriangulation

end FareySet
