/-
The surface under a diagonal exchange of a lifted triangulation.
-/
import Canon.Lemmas.FareySet.FlipLabel
import Canon.Lemmas.FareySet.SurfaceUnique
import Canon.Lemmas.Surface.IdealRealization.DiagonalExchange

/-!
# A diagonal exchange does not change the surface

Let `T` be an ideal triangulation on a Farey set whose lifted faces modulo the group are the faces
of an ideal triangulation `T₀` of a space `S`, through a map `π` of corners.  Let `a b c d` be a
square of `T` cut by a lift `b d` of the edge `k`, none of whose sides is a lift of `k`.  The
labelling `T.flipLabel k a c` of the diagonal exchange is then the lift of an ideal triangulation
of the same space `S`: the diagonal exchange `T₀.diagonalExchange` of `T₀` in the square formed
by the two faces under the lifted faces `d a b` and `b c d`.  The corners of the two new lifted
faces `a b c` and `c d a` go to the corners of the two exchanged faces, and the corners away from
the translates of the square keep their images.

## Main definitions and results

* `FareySet.rotCorner`: the next corner of a triple of cusps.
* `FareySet.IdealTriangulation.newCorner`: the six corners of the two new faces of the square.
* `FareySet.IdealTriangulation.flipCorner`: the map of corners after the exchange.
* `FareySet.IdealTriangulation.IsFlippableSquare.corner_map_flipLabel`: the labelling of the
  diagonal exchange is the lift of the straight diagonal exchange, through the new map of corners.
* `FareySet.IdealTriangulation.IsFlippableSquare.exists_corner_map_flipLabel`: the labelling of the
  diagonal exchange is the lift of an ideal triangulation of the same space.
* `FareySet.IdealTriangulation.IsFlip.exists_corner_map`: a diagonal exchange of lifted
  triangulations lies over a diagonal exchange of ideal triangulations of the same space.
-/

namespace FareySet

/-- The next corner of the face spanned by a triple of cusps: the corner `(v, x, y)` at `v` is
followed by the corner `(x, y, v)` at `x`. -/
def rotCorner {C : Type*} (p : C × C × C) : C × C × C :=
  (p.2.1, p.2.2, p.1)

/-- The next corner of a translate is the translate of the next corner. -/
theorem rotCorner_smul {G C : Type*} [Group G] [MulAction G C] (g : G) (p : C × C × C) :
    rotCorner (g • p) = g • rotCorner p :=
  rfl

namespace IdealTriangulation

/-- The corners of the two faces `a b c` and `c d a` into which the diagonal `a c` cuts the square
`a b c d`: for `e = false` the corners `(c, a, b)`, `(a, b, c)`, `(b, c, a)` of the first face,
for `e = true` the corners `(a, c, d)`, `(c, d, a)`, `(d, a, c)` of the second one, the corner of
index `0` being the one whose first side is the diagonal. -/
def newCorner {C : Type*} (a b c d : C) (e : Bool) (i : Fin 3) : C × C × C :=
  rotCorner^[i.val] (if e then (a, c, d) else (c, a, b))

/-- The corner after the new corner of index `i` is the new corner of index `i + 1`. -/
theorem rotCorner_newCorner {C : Type*} (a b c d : C) (e : Bool) (i : Fin 3) :
    rotCorner (newCorner a b c d e i) = newCorner a b c d e (i + 1) := by
  fin_cases i <;> cases e <;> rfl

variable {S : Type*} [TopologicalSpace S] {C : Type*} [CircularOrder C] {G : Type*} [Group G]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The labelling of a diagonal exchange is invariant under the group. -/
theorem flipLabel_map_smul (T : IdealTriangulation G p cusp ι) (k : ι) (a c : C) (g : G)
    (s : Sym2 C) :
    T.flipLabel k a c (Sym2.map (fun x => g • x) s) = T.flipLabel k a c s := by
  have hiff : (∃ g' : G, Sym2.map (fun x => g • x) s = s(g' • a, g' • c)) ↔
      ∃ g' : G, s = s(g' • a, g' • c) := by
    constructor
    · rintro ⟨g', hg'⟩
      refine ⟨g⁻¹ * g', ?_⟩
      have h1 := congrArg (Sym2.map fun x => g⁻¹ • x) hg'
      rw [Sym2.map_map, Sym2.map_mk] at h1
      simp only [Function.comp_def, inv_smul_smul, Sym2.map_id', id] at h1
      rw [h1, mul_smul, mul_smul]
    · rintro ⟨g', rfl⟩
      exact ⟨g * g', by rw [Sym2.map_mk, mul_smul, mul_smul]⟩
  by_cases hex : ∃ g' : G, s = s(g' • a, g' • c)
  · rw [flipLabel_of_exists hex, flipLabel_of_exists (hiff.mpr hex)]
  · have hex' := fun h1 => hex (hiff.mp h1)
    by_cases hs : T.label s = some k
    · rw [flipLabel_of_label_eq hex hs,
        flipLabel_of_label_eq hex' (by rw [T.label_smul]; exact hs)]
    · rw [flipLabel_of_label_ne hex hs,
        flipLabel_of_label_ne hex' (by rw [T.label_smul]; exact hs), T.label_smul]

/-- The labelling of a diagonal exchange on a translate of a pair with named ends. -/
theorem flipLabel_smul_mk (T : IdealTriangulation G p cusp ι) (k : ι) (a c : C) (g : G) (x y : C) :
    T.flipLabel k a c s(g • x, g • y) = T.flipLabel k a c s(x, y) := by
  have h := flipLabel_map_smul T k a c g s(x, y)
  rwa [Sym2.map_mk] at h

variable [IsFareyAction G C]

/-- For a labelling invariant under the group, the translates of a corner are corners. -/
theorem isCorner_smul_iff {label : Sym2 C → Option ι}
    (hl : ∀ (g : G) (x y : C), label s(g • x, g • y) = label s(x, y)) (g : G) {v x y : C} :
    IsCorner label (g • v) (g • x) (g • y) ↔ IsCorner label v x y := by
  unfold IsCorner
  rw [sbtw_smul_iff, hl, hl, hl]

variable {T : IdealTriangulation G p cusp ι} {k : ι} {a b c d : C}

namespace IsFlippableSquare

/-- The new labelling agrees with the old one on the edges that are not lifts of the exchanged
edge. -/
theorem flipLabel_of_isEdge (h : T.IsFlippableSquare k a b c d) {s : Sym2 C} (hs : T.IsEdge s)
    (hk : T.label s ≠ some k) : T.flipLabel k a c s = T.label s := by
  refine flipLabel_of_label_ne ?_ hk
  rintro ⟨g, rfl⟩
  exact h.not_isEdge_smul g hs

/-- The pairs with an index for the new labelling do not cross. -/
theorem not_crosses_flipLabel (h : T.IsFlippableSquare k a b c d) (s t : Sym2 C)
    (hs : (T.flipLabel k a c s).isSome) (ht : (T.flipLabel k a c t).isSome) : ¬ Crosses s t := by
  intro hc
  rcases (h.isSome_flipLabel_iff s).mp hs with ⟨g, rfl⟩ | ⟨hs1, hs2⟩
  · rcases (h.isSome_flipLabel_iff t).mp ht with ⟨g', rfl⟩ | ⟨ht1, ht2⟩
    · have h1 := (crosses_map_smul_iff g⁻¹).mpr hc
      rw [Sym2.map_mk, Sym2.map_mk, inv_smul_smul, inv_smul_smul, ← mul_smul,
        ← mul_smul] at h1
      exact h.not_crosses_smul _ h1
    · have h1 := (h.smul g).eq_of_isEdge_of_crosses ht1 hc.symm
      rw [h1, T.label_smul_mk] at ht2
      exact ht2 h.2.1
  · rcases (h.isSome_flipLabel_iff t).mp ht with ⟨g', rfl⟩ | ⟨ht1, ht2⟩
    · have h1 := (h.smul g').eq_of_isEdge_of_crosses hs1 hc
      rw [h1, T.label_smul_mk] at hs2
      exact hs2 h.2.1
    · exact hs1.not_crosses ht1 hc

omit [IsFareyAction G C] in
/-- The new diagonal carries the index of the exchanged edge. -/
theorem flipLabel_diagonal (_h : T.IsFlippableSquare k a b c d) :
    T.flipLabel k a c s(a, c) = some k :=
  flipLabel_of_exists ⟨1, by rw [one_smul, one_smul]⟩

/-- The corner `(c, a, b)` of the first new face is a corner for the new labelling. -/
theorem isCorner_flipLabel_fst (h : T.IsFlippableSquare k a b c d) :
    IsCorner (T.flipLabel k a c) c a b := by
  obtain ⟨⟨q1, q2, e1, e2, e3, e4, e5⟩, hk, n1, n2, n3, n4⟩ := id h
  refine ⟨q1.cyclic_right, ?_, ?_, ?_⟩
  · rw [Sym2.eq_swap, h.flipLabel_diagonal]
    rfl
  · rw [h.flipLabel_of_isEdge e1 n1]
    exact e1
  · rw [h.flipLabel_of_isEdge e2 n2]
    exact e2

/-- The corner `(a, c, d)` of the second new face is a corner for the new labelling. -/
theorem isCorner_flipLabel_snd (h : T.IsFlippableSquare k a b c d) :
    IsCorner (T.flipLabel k a c) a c d := by
  obtain ⟨⟨q1, q2, e1, e2, e3, e4, e5⟩, hk, n1, n2, n3, n4⟩ := id h
  refine ⟨q2.cyclic_right, ?_, ?_, ?_⟩
  · rw [h.flipLabel_diagonal]
    rfl
  · rw [h.flipLabel_of_isEdge e3 n3]
    exact e3
  · rw [h.flipLabel_of_isEdge e4 n4]
    exact e4

/-- The translates of the corners of the two new faces are corners for the new labelling. -/
theorem isCorner_flipLabel_newCorner (h : T.IsFlippableSquare k a b c d) (e : Bool) (i : Fin 3)
    (g : G) :
    IsCorner (T.flipLabel k a c) (g • newCorner a b c d e i).1 (g • newCorner a b c d e i).2.1
      (g • newCorner a b c d e i).2.2 := by
  refine (isCorner_smul_iff (flipLabel_smul_mk T k a c) g).mpr ?_
  cases e <;> fin_cases i
  · exact h.isCorner_flipLabel_fst
  · exact h.isCorner_flipLabel_fst.rotate
  · exact h.isCorner_flipLabel_fst.rotate.rotate
  · exact h.isCorner_flipLabel_snd
  · exact h.isCorner_flipLabel_snd.rotate
  · exact h.isCorner_flipLabel_snd.rotate.rotate

/-- A corner for the new labelling whose first side is a translate of the new diagonal is a
translate of the corner `(c, a, b)` or of the corner `(a, c, d)`. -/
theorem eq_smul_of_isCorner_flipLabel (h : T.IsFlippableSquare k a b c d) {v x y : C}
    (hc : IsCorner (T.flipLabel k a c) v x y) (hd : ∃ g : G, s(v, x) = s(g • a, g • c)) :
    ∃ g : G, (v, x, y) = g • newCorner a b c d false 0 ∨
      (v, x, y) = g • newCorner a b c d true 0 := by
  obtain ⟨g, hg⟩ := hd
  have c1 := (isCorner_smul_iff (flipLabel_smul_mk T k a c) g).mpr h.isCorner_flipLabel_fst
  have c2 := (isCorner_smul_iff (flipLabel_smul_mk T k a c) g).mpr h.isCorner_flipLabel_snd
  refine ⟨g, ?_⟩
  rw [Sym2.eq_iff] at hg
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · right
    have hy : y = g • d := face_unique_of_label h.not_crosses_flipLabel hc.1.cyclic_left
      c2.1.cyclic_left hc.2.2.1 hc.2.2.2 c2.2.2.1 c2.2.2.2
    subst hy
    rfl
  · left
    have hy : y = g • b := face_unique_of_label h.not_crosses_flipLabel hc.1.cyclic_left
      c1.1.cyclic_left hc.2.2.1 hc.2.2.2 c1.2.2.1 c1.2.2.2
    subst hy
    rfl

/-- A corner for the new labelling is a translate of a corner of the two new faces, or a corner
of the triangulation none of whose sides is a lift of the exchanged edge. -/
theorem isCorner_flipLabel_cases (h : T.IsFlippableSquare k a b c d) {v x y : C}
    (hc : IsCorner (T.flipLabel k a c) v x y) :
    (∃ (e : Bool) (i : Fin 3) (g : G), (v, x, y) = g • newCorner a b c d e i) ∨
      (IsCorner T.label v x y ∧ T.label s(v, x) ≠ some k ∧ T.label s(x, y) ≠ some k ∧
        T.label s(y, v) ≠ some k) := by
  by_cases h0 : ∃ g : G, s(v, x) = s(g • a, g • c)
  · obtain ⟨g, hg | hg⟩ := h.eq_smul_of_isCorner_flipLabel hc h0
    · exact Or.inl ⟨false, 0, g, hg⟩
    · exact Or.inl ⟨true, 0, g, hg⟩
  by_cases h1 : ∃ g : G, s(x, y) = s(g • a, g • c)
  · obtain ⟨g, hg | hg⟩ := h.eq_smul_of_isCorner_flipLabel hc.rotate h1
    · exact Or.inl ⟨false, 2, g, congrArg (fun p => rotCorner (rotCorner p)) hg⟩
    · exact Or.inl ⟨true, 2, g, congrArg (fun p => rotCorner (rotCorner p)) hg⟩
  by_cases h2 : ∃ g : G, s(y, v) = s(g • a, g • c)
  · obtain ⟨g, hg | hg⟩ := h.eq_smul_of_isCorner_flipLabel hc.rotate.rotate h2
    · exact Or.inl ⟨false, 1, g, congrArg rotCorner hg⟩
    · exact Or.inl ⟨true, 1, g, congrArg rotCorner hg⟩
  · right
    have key : ∀ s : Sym2 C, (T.flipLabel k a c s).isSome →
        (¬ ∃ g : G, s = s(g • a, g • c)) → T.IsEdge s ∧ T.label s ≠ some k := by
      intro s hs hn
      rcases (h.isSome_flipLabel_iff s).mp hs with h3 | h3
      · exact absurd h3 hn
      · exact h3
    obtain ⟨a1, a2⟩ := key _ hc.2.1 h0
    obtain ⟨b1, b2⟩ := key _ hc.2.2.1 h1
    obtain ⟨c1, c2⟩ := key _ hc.2.2.2 h2
    exact ⟨⟨hc.1, a1, b1, c1⟩, a2, b2, c2⟩

/-- A translate of a corner of the two new faces is not a corner of the triangulation: one of
its sides is a translate of the new diagonal, which is not an edge. -/
theorem not_isCorner_smul_newCorner (h : T.IsFlippableSquare k a b c d) (e : Bool) (i : Fin 3)
    (g : G) {v x y : C} (hp : (v, x, y) = g • newCorner a b c d e i) :
    ¬ IsCorner T.label v x y := by
  intro hc
  have n := h.not_isEdge_smul g
  have n' : ¬ T.IsEdge s(g • c, g • a) := by
    rw [Sym2.eq_swap]
    exact n
  have hv : v = (g • newCorner a b c d e i).1 := congrArg Prod.fst hp
  have hx : x = (g • newCorner a b c d e i).2.1 := congrArg (fun p => p.2.1) hp
  have hy : y = (g • newCorner a b c d e i).2.2 := congrArg (fun p => p.2.2) hp
  subst hv hx hy
  cases e <;> fin_cases i
  · exact n' hc.2.1
  · exact n' hc.2.2.2
  · exact n' hc.2.2.1
  · exact n hc.2.1
  · exact n hc.2.2.2
  · exact n hc.2.2.1

/-- The first side of a translate of a corner of the two new faces carries the index of the
exchanged edge exactly when the corner has index `0`. -/
theorem flipLabel_fst_smul_newCorner (h : T.IsFlippableSquare k a b c d) (e : Bool) (i : Fin 3)
    (g : G) :
    T.flipLabel k a c s((g • newCorner a b c d e i).1, (g • newCorner a b c d e i).2.1) = some k ↔
      i = 0 := by
  obtain ⟨⟨q1, q2, e1, e2, e3, e4, e5⟩, hk, n1, n2, n3, n4⟩ := id h
  cases e <;> fin_cases i
  · change T.flipLabel k a c s(g • c, g • a) = some k ↔ _
    rw [flipLabel_smul_mk, Sym2.eq_swap, h.flipLabel_diagonal]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · change T.flipLabel k a c s(g • a, g • b) = some k ↔ _
    rw [flipLabel_smul_mk, h.flipLabel_of_isEdge e1 n1]
    exact ⟨fun h' => absurd h' n1, fun h' => absurd h' (by decide)⟩
  · change T.flipLabel k a c s(g • b, g • c) = some k ↔ _
    rw [flipLabel_smul_mk, h.flipLabel_of_isEdge e2 n2]
    exact ⟨fun h' => absurd h' n2, fun h' => absurd h' (by decide)⟩
  · change T.flipLabel k a c s(g • a, g • c) = some k ↔ _
    rw [flipLabel_smul_mk, h.flipLabel_diagonal]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · change T.flipLabel k a c s(g • c, g • d) = some k ↔ _
    rw [flipLabel_smul_mk, h.flipLabel_of_isEdge e3 n3]
    exact ⟨fun h' => absurd h' n3, fun h' => absurd h' (by decide)⟩
  · change T.flipLabel k a c s(g • d, g • a) = some k ↔ _
    rw [flipLabel_smul_mk, h.flipLabel_of_isEdge e4 n4]
    exact ⟨fun h' => absurd h' n4, fun h' => absurd h' (by decide)⟩

/-- Translates of two corners of the new faces are equal only for the same corner: the six
corners lie in six different orbits. -/
theorem newCorner_index_eq (h : T.IsFlippableSquare k a b c d) {e e' : Bool} {i i' : Fin 3}
    {g g' : G} (hp : g • newCorner a b c d e i = g' • newCorner a b c d e' i') :
    e = e' ∧ i = i' := by
  have hac : a ≠ c := by
    rintro rfl
    exact sbtw_irrefl_left_right h.1.1
  have shift : ∀ {e e' : Bool} {i i' : Fin 3},
      g • newCorner a b c d e i = g' • newCorner a b c d e' i' →
      g • newCorner a b c d e (i + 1) = g' • newCorner a b c d e' (i' + 1) := by
    intro e e' i i' hp
    have h1 := congrArg rotCorner hp
    rwa [rotCorner_smul, rotCorner_smul, rotCorner_newCorner, rotCorner_newCorner] at h1
  have zero : ∀ {e e' : Bool} {j : Fin 3},
      g • newCorner a b c d e 0 = g' • newCorner a b c d e' j → j = 0 ∧ e = e' := by
    intro e e' j hp
    have h0 : T.flipLabel k a c
        s((g • newCorner a b c d e 0).1, (g • newCorner a b c d e 0).2.1) = some k :=
      (h.flipLabel_fst_smul_newCorner e 0 g).mpr rfl
    rw [hp] at h0
    have hj := (h.flipLabel_fst_smul_newCorner e' j g').mp h0
    subst hj
    refine ⟨rfl, ?_⟩
    cases e <;> cases e'
    · rfl
    · exfalso
      have h1 : g • c = g' • a := congrArg Prod.fst hp
      have h2 : g • a = g' • c := congrArg (fun p => p.2.1) hp
      have e1 : (g'⁻¹ * g) • c = a := by rw [mul_smul, h1, inv_smul_smul]
      have e2 : (g'⁻¹ * g) • a = c := by rw [mul_smul, h2, inv_smul_smul]
      exact hac (eq_of_smul_eq_of_smul_eq e2 e1)
    · exfalso
      have h1 : g • a = g' • c := congrArg Prod.fst hp
      have h2 : g • c = g' • a := congrArg (fun p => p.2.1) hp
      have e1 : (g'⁻¹ * g) • a = c := by rw [mul_smul, h1, inv_smul_smul]
      have e2 : (g'⁻¹ * g) • c = a := by rw [mul_smul, h2, inv_smul_smul]
      exact hac (eq_of_smul_eq_of_smul_eq e1 e2)
    · rfl
  have e3 : ∀ j : Fin 3, j + 1 = 0 → j = 2 := by decide
  have e4 : ∀ j : Fin 3, j + 1 + 1 = 0 → j = 1 := by decide
  fin_cases i
  · obtain ⟨hj, he⟩ := zero hp
    exact ⟨he, hj.symm⟩
  · obtain ⟨hj, he⟩ := zero (shift (shift hp))
    exact ⟨he, (e4 _ hj).symm⟩
  · obtain ⟨hj, he⟩ := zero (shift hp)
    exact ⟨he, (e3 _ hj).symm⟩

end IsFlippableSquare

open Classical in
/-- The map of corners after the diagonal exchange in the square `a b c d`, whose old diagonal
is `b d`.  A translate of the corner of index `i` of the new face `a b c` goes to the corner
`i` places after the image of the old corner `(b, d, a)`, and a translate of the corner of index
`i` of the new face `c d a` to the corner `i` places after the image of the old corner
`(d, b, c)`; every other triple keeps its image under `π`. -/
noncomputable def flipCorner (G : Type*) [Group G] [MulAction G C] {n : ℕ}
    (π : C × C × C → Fin n × Fin 3) (a b c d : C) (p : C × C × C) : Fin n × Fin 3 :=
  if h : ∃ (e : Bool) (i : Fin 3) (g : G), p = g • newCorner a b c d e i then
    ((π (if h.choose then (d, b, c) else (b, d, a))).1,
      (π (if h.choose then (d, b, c) else (b, d, a))).2 + h.choose_spec.choose)
  else π p

omit [CircularOrder C] [IsFareyAction G C] in
/-- Away from the translates of the corners of the two new faces the map of corners is
unchanged. -/
theorem flipCorner_of_not {n : ℕ} (π : C × C × C → Fin n × Fin 3) {p : C × C × C}
    (hp : ¬ ∃ (e : Bool) (i : Fin 3) (g : G), p = g • newCorner a b c d e i) :
    flipCorner G π a b c d p = π p :=
  dif_neg hp

namespace IsFlippableSquare

/-- The new map of corners on the translates of the corners of the two new faces. -/
theorem flipCorner_smul_newCorner (h : T.IsFlippableSquare k a b c d) {n : ℕ}
    (π : C × C × C → Fin n × Fin 3) (e : Bool) (i : Fin 3) (g : G) :
    flipCorner G π a b c d (g • newCorner a b c d e i) =
      ((π (if e then (d, b, c) else (b, d, a))).1,
        (π (if e then (d, b, c) else (b, d, a))).2 + i) := by
  have hex : ∃ (e' : Bool) (i' : Fin 3) (g' : G),
      g • newCorner a b c d e i = g' • newCorner a b c d e' i' := ⟨e, i, g, rfl⟩
  obtain ⟨he, hi⟩ := h.newCorner_index_eq hex.choose_spec.choose_spec.choose_spec
  have he' : hex.choose = e := he.symm
  have hi' : hex.choose_spec.choose = i := hi.symm
  unfold flipCorner
  rw [dif_pos hex]
  refine Prod.ext ?_ ?_
  · change (π (if hex.choose = true then (d, b, c) else (b, d, a))).1 = _
    rw [he']
  · change (π (if hex.choose = true then (d, b, c) else (b, d, a))).2 + hex.choose_spec.choose = _
    rw [hi', he']

/-- **A diagonal exchange does not change the surface**, with the new triangulation and the new
map of corners made explicit.  Let the lifted faces of `T` modulo the group be the faces of the
ideal triangulation `T₀` of a space, through the map `π` of corners, in the sense of the four
clauses of a lift.  Let `a b c d` be a square of `T` cut by a lift `b d` of the edge `k`, none of
whose sides is a lift of `k`.  Then the two faces under the lifted faces `d a b` and `b c d` are
different faces with the edge `k` for common side, the corners of `T` without a side over `k`
lie over other faces, and the labelling `T.flipLabel k a c` of the diagonal exchange satisfies
the four clauses for the straight diagonal exchange `T₀.diagonalExchange` in these two faces and
the map of corners `FareySet.IdealTriangulation.flipCorner`. -/
theorem corner_map_flipLabel (h : T.IsFlippableSquare k a b c d) {S' : Type*}
    [TopologicalSpace S'] {n : ℕ} (T₀ : Surface.IdealTriangulation S' (Fin n) ι)
    (π : C × C × C → Fin n × Fin 3)
    (h1 : ∀ v x y : C, IsCorner T.label v x y →
      T.label s(v, x) = some (T₀.side (π (v, x, y)).1 (π (v, x, y)).2))
    (h2 : ∀ v x y : C, IsCorner T.label v x y →
      π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1))
    (h3 : ∀ q : Fin n × Fin 3, ∃ v x y : C, IsCorner T.label v x y ∧ π (v, x, y) = q)
    (h4 : ∀ v x y v' x' y' : C, IsCorner T.label v x y → IsCorner T.label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y'))) :
    ∃ (hf : (π (b, d, a)).1 ≠ (π (d, b, c)).1)
      (hd : T₀.side (π (b, d, a)).1 (π (b, d, a)).2 = T₀.side (π (d, b, c)).1 (π (d, b, c)).2),
      T₀.side (π (b, d, a)).1 (π (b, d, a)).2 = k ∧
      (∀ v x y : C, IsCorner T.label v x y → T.label s(v, x) ≠ some k →
        T.label s(x, y) ≠ some k → T.label s(y, v) ≠ some k →
        (π (v, x, y)).1 ≠ (π (b, d, a)).1 ∧ (π (v, x, y)).1 ≠ (π (d, b, c)).1) ∧
      (∀ v x y : C, IsCorner (T.flipLabel k a c) v x y →
        T.flipLabel k a c s(v, x) = some ((T₀.diagonalExchange hf hd).side
          (flipCorner G π a b c d (v, x, y)).1 (flipCorner G π a b c d (v, x, y)).2)) ∧
      (∀ v x y : C, IsCorner (T.flipLabel k a c) v x y →
        flipCorner G π a b c d (x, y, v) =
          ((flipCorner G π a b c d (v, x, y)).1, (flipCorner G π a b c d (v, x, y)).2 + 1)) ∧
      (∀ q : Fin n × Fin 3, ∃ v x y : C, IsCorner (T.flipLabel k a c) v x y ∧
        flipCorner G π a b c d (v, x, y) = q) ∧
      ∀ v x y v' x' y' : C, IsCorner (T.flipLabel k a c) v x y →
        IsCorner (T.flipLabel k a c) v' x' y' →
        (flipCorner G π a b c d (v, x, y) = flipCorner G π a b c d (v', x', y') ↔
          ∃ g : G, g • (v, x, y) = (v', x', y')) := by
  obtain ⟨⟨q1, q2, e1, e2, e3, e4, e5⟩, hk, n1, n2, n3, n4⟩ := id h
  obtain ⟨f1, f2⟩ := h.1.sbtw_faces
  have hk' : T.label s(d, b) = some k := by rw [Sym2.eq_swap]; exact hk
  have e5' : T.IsEdge s(d, b) := by rw [Sym2.eq_swap]; exact e5
  -- the corners of the two old faces of the square
  have o1 : IsCorner T.label b d a := ⟨f2.cyclic_right, e5, e4, e1⟩
  have o2 : IsCorner T.label d b c := ⟨f1.cyclic_right, e5', e2, e3⟩
  have p1 : π (d, a, b) = ((π (b, d, a)).1, (π (b, d, a)).2 + 1) := h2 b d a o1
  have p2 : π (a, b, d) = ((π (b, d, a)).1, (π (b, d, a)).2 + 2) := by
    rw [h2 d a b o1.rotate, p1, add_assoc]
    rfl
  have p3 : π (b, c, d) = ((π (d, b, c)).1, (π (d, b, c)).2 + 1) := h2 d b c o2
  have p4 : π (c, d, b) = ((π (d, b, c)).1, (π (d, b, c)).2 + 2) := by
    rw [h2 b c d o2.rotate, p3, add_assoc]
    rfl
  -- the labels of the sides of the two old faces
  have s1 : T₀.side (π (b, d, a)).1 (π (b, d, a)).2 = k :=
    (Option.some.inj ((h1 b d a o1).symm.trans hk)).symm ▸ rfl
  have s2 : T₀.side (π (d, b, c)).1 (π (d, b, c)).2 = k :=
    (Option.some.inj ((h1 d b c o2).symm.trans hk')).symm ▸ rfl
  have s3 : T.label s(d, a) = some (T₀.side (π (b, d, a)).1 ((π (b, d, a)).2 + 1)) := by
    have := h1 d a b o1.rotate
    rwa [p1] at this
  have s4 : T.label s(a, b) = some (T₀.side (π (b, d, a)).1 ((π (b, d, a)).2 + 2)) := by
    have := h1 a b d o1.rotate.rotate
    rwa [p2] at this
  have s5 : T.label s(b, c) = some (T₀.side (π (d, b, c)).1 ((π (d, b, c)).2 + 1)) := by
    have := h1 b c d o2.rotate
    rwa [p3] at this
  have s6 : T.label s(c, d) = some (T₀.side (π (d, b, c)).1 ((π (d, b, c)).2 + 2)) := by
    have := h1 c d b o2.rotate.rotate
    rwa [p4] at this
  -- a corner whose first side is a lift of the exchanged edge lies over one of the two faces
  have hkface : ∀ v x y : C, IsCorner T.label v x y → T.label s(v, x) = some k →
      π (v, x, y) = π (b, d, a) ∨ π (v, x, y) = π (d, b, c) := by
    intro v x y hc hl
    obtain ⟨g, ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩⟩ := h.1.exists_smul_face hk hc.1 hl hc.2.2.1 hc.2.2.2
    · left
      exact ((h4 b d a v x y o1 hc).mpr ⟨g, by rw [Prod.smul_mk, Prod.smul_mk, g1, g2, g3]⟩).symm
    · right
      exact ((h4 d b c v x y o2 hc).mpr ⟨g, by rw [Prod.smul_mk, Prod.smul_mk, g1, g2, g3]⟩).symm
  have hkside : ∀ v x y : C, IsCorner T.label v x y →
      (T.label s(v, x) = some k ∨ T.label s(x, y) = some k ∨ T.label s(y, v) = some k) →
      (π (v, x, y)).1 = (π (b, d, a)).1 ∨ (π (v, x, y)).1 = (π (d, b, c)).1 := by
    intro v x y hc hl
    rcases hl with hl | hl | hl
    · exact (hkface v x y hc hl).imp (congrArg Prod.fst) (congrArg Prod.fst)
    · have h5 := hkface x y v hc.rotate hl
      rw [h2 v x y hc] at h5
      rcases h5 with h5 | h5
      · have h6 := congrArg Prod.fst h5
        exact Or.inl h6
      · have h6 := congrArg Prod.fst h5
        exact Or.inr h6
    · have h5 := hkface y v x hc.rotate.rotate hl
      rw [h2 x y v hc.rotate, h2 v x y hc] at h5
      rcases h5 with h5 | h5
      · have h6 := congrArg Prod.fst h5
        exact Or.inl h6
      · have h6 := congrArg Prod.fst h5
        exact Or.inr h6
  -- a corner over one of the two faces has a side that is a lift of the exchanged edge
  have hface : ∀ (u w z : C), IsCorner T.label u w z → T.label s(u, w) = some k →
      ∀ v x y : C, IsCorner T.label v x y → (π (v, x, y)).1 = (π (u, w, z)).1 →
      ∃ g : G, g • (v, x, y) = (u, w, z) ∨ g • (v, x, y) = (w, z, u) ∨
        g • (v, x, y) = (z, u, w) := by
    intro u w z ho hl v x y hc hπ
    rcases Surface.fin_three_cases (π (u, w, z)).2 (π (v, x, y)).2 with hj | hj | hj
    · obtain ⟨g, hg⟩ := (h4 v x y u w z hc ho).mp (Prod.ext hπ hj)
      exact ⟨g, Or.inl hg⟩
    · have h5 : π (v, x, y) = π (w, z, u) := by
        rw [h2 u w z ho]
        exact Prod.ext hπ hj
      obtain ⟨g, hg⟩ := (h4 v x y w z u hc ho.rotate).mp h5
      exact ⟨g, Or.inr (Or.inl hg)⟩
    · have h5 : π (v, x, y) = π (z, u, w) := by
        rw [h2 w z u ho.rotate, h2 u w z ho, add_assoc]
        exact Prod.ext hπ hj
      obtain ⟨g, hg⟩ := (h4 v x y z u w hc ho.rotate.rotate).mp h5
      exact ⟨g, Or.inr (Or.inr hg)⟩
  -- the two faces of the square are different faces of the surface
  have hf : (π (b, d, a)).1 ≠ (π (d, b, c)).1 := by
    intro hff
    obtain ⟨g, hg | hg | hg⟩ := hface b d a o1 hk d b c o2 hff.symm
    · have g1 : g • d = b := congrArg Prod.fst hg
      have g2 : g • b = d := congrArg (fun p => p.2.1) hg
      exact e5.ne (eq_of_smul_eq_of_smul_eq g2 g1)
    · have g1 : g • d = d := congrArg Prod.fst hg
      have g2 : g • b = a := congrArg (fun p => p.2.1) hg
      apply n4
      rw [← g1, ← g2, T.label_smul_mk]
      exact hk'
    · have g1 : g • d = a := congrArg Prod.fst hg
      have g2 : g • b = b := congrArg (fun p => p.2.1) hg
      apply n1
      rw [← g1, ← g2, T.label_smul_mk]
      exact hk'
  have hd : T₀.side (π (b, d, a)).1 (π (b, d, a)).2 = T₀.side (π (d, b, c)).1 (π (d, b, c)).2 :=
    s1.trans s2.symm
  -- corners away from the two faces
  have hout : ∀ v x y : C, IsCorner T.label v x y → T.label s(v, x) ≠ some k →
      T.label s(x, y) ≠ some k → T.label s(y, v) ≠ some k →
      (π (v, x, y)).1 ≠ (π (b, d, a)).1 ∧ (π (v, x, y)).1 ≠ (π (d, b, c)).1 := by
    intro v x y hc m1 m2 m3
    constructor
    · intro hπ
      obtain ⟨g, hg | hg | hg⟩ := hface b d a o1 hk v x y hc hπ
      · apply m1
        have g1 : g • v = b := congrArg Prod.fst hg
        have g2 : g • x = d := congrArg (fun p => p.2.1) hg
        rw [← T.label_smul_mk g, g1, g2]
        exact hk
      · apply m3
        have g1 : g • v = d := congrArg Prod.fst hg
        have g3 : g • y = b := congrArg (fun p => p.2.2) hg
        rw [← T.label_smul_mk g, g1, g3]
        exact hk
      · apply m2
        have g2 : g • x = b := congrArg (fun p => p.2.1) hg
        have g3 : g • y = d := congrArg (fun p => p.2.2) hg
        rw [← T.label_smul_mk g, g2, g3]
        exact hk
    · intro hπ
      obtain ⟨g, hg | hg | hg⟩ := hface d b c o2 hk' v x y hc hπ
      · apply m1
        have g1 : g • v = d := congrArg Prod.fst hg
        have g2 : g • x = b := congrArg (fun p => p.2.1) hg
        rw [← T.label_smul_mk g, g1, g2]
        exact hk'
      · apply m3
        have g1 : g • v = b := congrArg Prod.fst hg
        have g3 : g • y = d := congrArg (fun p => p.2.2) hg
        rw [← T.label_smul_mk g, g1, g3]
        exact hk'
      · apply m2
        have g2 : g • x = d := congrArg (fun p => p.2.1) hg
        have g3 : g • y = b := congrArg (fun p => p.2.2) hg
        rw [← T.label_smul_mk g, g2, g3]
        exact hk'
  -- the new map of corners
  have hnew := h.flipCorner_smul_newCorner π
  have hold : ∀ v x y : C, IsCorner T.label v x y →
      flipCorner G π a b c d (v, x, y) = π (v, x, y) :=
    fun v x y hc => flipCorner_of_not π fun ⟨e, i, g, hp⟩ =>
      h.not_isCorner_smul_newCorner e i g hp hc
  refine ⟨hf, hd, s1, hout, ?_, ?_, ?_, ?_⟩
  · -- the label of the first side of a corner
    intro v x y hc
    rcases h.isCorner_flipLabel_cases hc with ⟨e, i, g, hp⟩ | ⟨hco, m1, m2, m3⟩
    · rw [hp, hnew]
      have hv : v = (g • newCorner a b c d e i).1 := congrArg Prod.fst hp
      have hx : x = (g • newCorner a b c d e i).2.1 := congrArg (fun p => p.2.1) hp
      subst hv hx
      change _ = some (Surface.flipSide T₀.side (π (b, d, a)).1 (π (b, d, a)).2 (π (d, b, c)).1
        (π (d, b, c)).2 _ _)
      cases e <;> fin_cases i
      · change T.flipLabel k a c s(g • c, g • a) = some (Surface.flipSide T₀.side _ _ _ _
          (π (b, d, a)).1 ((π (b, d, a)).2 + 0))
        rw [add_zero, Surface.flipSide_fst _ _ _ _ _ hf, s1, flipLabel_smul_mk, Sym2.eq_swap,
          h.flipLabel_diagonal]
      · change T.flipLabel k a c s(g • a, g • b) = some (Surface.flipSide T₀.side _ _ _ _
          (π (b, d, a)).1 ((π (b, d, a)).2 + 1))
        rw [Surface.flipSide_fst_add_one _ _ _ _ _ hf, flipLabel_smul_mk,
          h.flipLabel_of_isEdge e1 n1, s4]
      · change T.flipLabel k a c s(g • b, g • c) = some (Surface.flipSide T₀.side _ _ _ _
          (π (b, d, a)).1 ((π (b, d, a)).2 + 2))
        rw [Surface.flipSide_fst_add_two _ _ _ _ _ hf, flipLabel_smul_mk,
          h.flipLabel_of_isEdge e2 n2, s5]
      · change T.flipLabel k a c s(g • a, g • c) = some (Surface.flipSide T₀.side _ _ _ _
          (π (d, b, c)).1 ((π (d, b, c)).2 + 0))
        rw [add_zero, Surface.flipSide_snd _ _ _ _ _ hf, s2, flipLabel_smul_mk,
          h.flipLabel_diagonal]
      · change T.flipLabel k a c s(g • c, g • d) = some (Surface.flipSide T₀.side _ _ _ _
          (π (d, b, c)).1 ((π (d, b, c)).2 + 1))
        rw [Surface.flipSide_snd_add_one _ _ _ _ _ hf, flipLabel_smul_mk,
          h.flipLabel_of_isEdge e3 n3, s6]
      · change T.flipLabel k a c s(g • d, g • a) = some (Surface.flipSide T₀.side _ _ _ _
          (π (d, b, c)).1 ((π (d, b, c)).2 + 2))
        rw [Surface.flipSide_snd_add_two _ _ _ _ _ hf, flipLabel_smul_mk,
          h.flipLabel_of_isEdge e4 n4, s3]
    · obtain ⟨o3, o4⟩ := hout v x y hco m1 m2 m3
      rw [hold v x y hco, h.flipLabel_of_isEdge hco.2.1 m1, h1 v x y hco]
      change _ = some (Surface.flipSide T₀.side (π (b, d, a)).1 (π (b, d, a)).2 (π (d, b, c)).1
        (π (d, b, c)).2 _ _)
      rw [Surface.flipSide_of_ne _ _ _ _ _ o3 o4]
  · -- the next corner
    intro v x y hc
    rcases h.isCorner_flipLabel_cases hc with ⟨e, i, g, hp⟩ | ⟨hco, m1, m2, m3⟩
    · have hp' : (x, y, v) = g • newCorner a b c d e (i + 1) := by
        have h5 := congrArg rotCorner hp
        rwa [rotCorner_smul, rotCorner_newCorner] at h5
      rw [hp, hp', hnew, hnew, add_assoc]
    · rw [hold v x y hco, hold x y v hco.rotate]
      exact h2 v x y hco
  · -- every corner of a face is reached
    intro q
    by_cases hq1 : q.1 = (π (b, d, a)).1
    · refine ⟨_, _, _, h.isCorner_flipLabel_newCorner false (q.2 - (π (b, d, a)).2) 1, ?_⟩
      change flipCorner G π a b c d ((1 : G) • newCorner a b c d false (q.2 - (π (b, d, a)).2)) = q
      rw [hnew]
      exact Prod.ext hq1.symm (add_sub_cancel _ _)
    by_cases hq2 : q.1 = (π (d, b, c)).1
    · refine ⟨_, _, _, h.isCorner_flipLabel_newCorner true (q.2 - (π (d, b, c)).2) 1, ?_⟩
      change flipCorner G π a b c d ((1 : G) • newCorner a b c d true (q.2 - (π (d, b, c)).2)) = q
      rw [hnew]
      exact Prod.ext hq2.symm (add_sub_cancel _ _)
    · obtain ⟨v, x, y, hco, hπ⟩ := h3 q
      have hno : ¬ (T.label s(v, x) = some k ∨ T.label s(x, y) = some k ∨
          T.label s(y, v) = some k) := by
        intro hl
        rcases hkside v x y hco hl with h5 | h5
        · exact hq1 (by rw [← hπ]; exact h5)
        · exact hq2 (by rw [← hπ]; exact h5)
      have m1 : T.label s(v, x) ≠ some k := fun hl => hno (Or.inl hl)
      have m2 : T.label s(x, y) ≠ some k := fun hl => hno (Or.inr (Or.inl hl))
      have m3 : T.label s(y, v) ≠ some k := fun hl => hno (Or.inr (Or.inr hl))
      refine ⟨v, x, y, ⟨hco.1, ?_, ?_, ?_⟩, (hold v x y hco).trans hπ⟩
      · rw [h.flipLabel_of_isEdge hco.2.1 m1]
        exact hco.2.1
      · rw [h.flipLabel_of_isEdge hco.2.2.1 m2]
        exact hco.2.2.1
      · rw [h.flipLabel_of_isEdge hco.2.2.2 m3]
        exact hco.2.2.2
  · -- two corners have the same image exactly when they are translates of each other
    intro v x y v' x' y' hc hc'
    rcases h.isCorner_flipLabel_cases hc with ⟨e, i, g, hp⟩ | ⟨hco, m1, m2, m3⟩
    · rcases h.isCorner_flipLabel_cases hc' with ⟨e', i', g', hp'⟩ | ⟨hco', m1', m2', m3'⟩
      · rw [hp, hp', hnew, hnew]
        constructor
        · intro heq
          have he : e = e' := by
            have h5 := congrArg Prod.fst heq
            cases e <;> cases e'
            · rfl
            · exact absurd h5 hf
            · exact absurd h5.symm hf
            · rfl
          subst he
          have hi : i = i' := add_left_cancel (congrArg Prod.snd heq)
          subst hi
          exact ⟨g' * g⁻¹, by rw [mul_smul, inv_smul_smul]⟩
        · rintro ⟨γ, hγ⟩
          rw [← mul_smul] at hγ
          obtain ⟨he, hi⟩ := h.newCorner_index_eq hγ
          rw [he, hi]
      · rw [hp, hnew, hold v' x' y' hco']
        obtain ⟨o3, o4⟩ := hout v' x' y' hco' m1' m2' m3'
        constructor
        · intro heq
          have h5 := congrArg Prod.fst heq
          cases e
          · exact absurd h5.symm o3
          · exact absurd h5.symm o4
        · rintro ⟨γ, hγ⟩
          rw [← mul_smul] at hγ
          exact absurd hco' (h.not_isCorner_smul_newCorner e i (γ * g) hγ.symm)
    · rcases h.isCorner_flipLabel_cases hc' with ⟨e', i', g', hp'⟩ | ⟨hco', m1', m2', m3'⟩
      · rw [hp', hnew, hold v x y hco]
        obtain ⟨o3, o4⟩ := hout v x y hco m1 m2 m3
        constructor
        · intro heq
          have h5 := congrArg Prod.fst heq
          cases e'
          · exact absurd h5 o3
          · exact absurd h5 o4
        · rintro ⟨γ, hγ⟩
          have h6 : (v, x, y) = (γ⁻¹ * g') • newCorner a b c d e' i' := by
            rw [mul_smul, ← hγ, inv_smul_smul]
          exact absurd hco (h.not_isCorner_smul_newCorner e' i' (γ⁻¹ * g') h6)
      · rw [hold v x y hco, hold v' x' y' hco']
        exact h4 v x y v' x' y' hco hco'

/-- **A diagonal exchange does not change the surface.**  Let the lifted faces of `T` modulo the
group be the faces of the ideal triangulation `T₀` of the space `S`, through the map `π` of
corners, in the sense of the four clauses of `FareySet.IdealTriangulation.HasCornerMap`.  For
a square `a b c d` of `T` cut by a lift `b d` of the edge `k`, none of whose sides is a lift of
`k`, the labelling `T.flipLabel k a c` of the diagonal exchange satisfies the same four clauses
for an ideal triangulation of the same space `S` with the same number of faces: a diagonal
exchange of `T₀` in the two faces under the lifted faces `d a b` and `b c d`, which are different
faces with the edge `k` for common side. -/
theorem exists_corner_map_flipLabel (h : T.IsFlippableSquare k a b c d) {S' : Type*}
    [TopologicalSpace S'] {n : ℕ} (T₀ : Surface.IdealTriangulation S' (Fin n) ι)
    (π : C × C × C → Fin n × Fin 3)
    (h1 : ∀ v x y : C, IsCorner T.label v x y →
      T.label s(v, x) = some (T₀.side (π (v, x, y)).1 (π (v, x, y)).2))
    (h2 : ∀ v x y : C, IsCorner T.label v x y →
      π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1))
    (h3 : ∀ q : Fin n × Fin 3, ∃ v x y : C, IsCorner T.label v x y ∧ π (v, x, y) = q)
    (h4 : ∀ v x y v' x' y' : C, IsCorner T.label v x y → IsCorner T.label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y'))) :
    ∃ (T₀' : Surface.IdealTriangulation S' (Fin n) ι) (π' : C × C × C → Fin n × Fin 3),
      (π (b, d, a)).1 ≠ (π (d, b, c)).1 ∧ T₀.side (π (b, d, a)).1 (π (b, d, a)).2 = k ∧
      T₀.IsDiagonalExchange T₀' (π (b, d, a)).1 (π (b, d, a)).2 (π (d, b, c)).1 (π (d, b, c)).2 ∧
      (∀ v x y : C, IsCorner (T.flipLabel k a c) v x y →
        T.flipLabel k a c s(v, x) = some (T₀'.side (π' (v, x, y)).1 (π' (v, x, y)).2)) ∧
      (∀ v x y : C, IsCorner (T.flipLabel k a c) v x y →
        π' (x, y, v) = ((π' (v, x, y)).1, (π' (v, x, y)).2 + 1)) ∧
      (∀ q : Fin n × Fin 3, ∃ v x y : C, IsCorner (T.flipLabel k a c) v x y ∧ π' (v, x, y) = q) ∧
      ∀ v x y v' x' y' : C, IsCorner (T.flipLabel k a c) v x y →
        IsCorner (T.flipLabel k a c) v' x' y' →
        (π' (v, x, y) = π' (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')) := by
  obtain ⟨hf, hd, s1, -, c1, c2, c3, c4⟩ := h.corner_map_flipLabel T₀ π h1 h2 h3 h4
  exact ⟨T₀.diagonalExchange hf hd, flipCorner G π a b c d, hf, s1,
    T₀.isDiagonalExchange_diagonalExchange hf hd, c1, c2, c3, c4⟩

end IsFlippableSquare

omit [IsFareyAction G C] in
/-- A diagonal exchange in the edge `i` is the exchange in a square: there is a square `a b c d`
of `T` cut by a lift `b d` of the edge `i`, none of whose sides is a lift of `i`, such that the
new triangulation has the labelling `T.flipLabel i a c`. -/
theorem IsFlip.exists_isFlippableSquare {T T' : IdealTriangulation G p cusp ι} {i : ι}
    (hf : T.IsFlip T' i) :
    ∃ a b c d : C, T.IsFlippableSquare i a b c d ∧ T'.label = T.flipLabel i a c := by
  have := T.isFareyAction
  obtain ⟨s₀, hs₀⟩ := T.exists_label_eq i
  induction s₀ using Sym2.ind with
  | _ b d =>
    obtain ⟨a, c, hq, -, hl⟩ := hf.exists_isLiftedSquare hs₀
    obtain ⟨n1, n2, n3, n4⟩ := hf.label_side_ne hq hs₀
    have h : T.IsFlippableSquare i a b c d := ⟨hq, hs₀, n1, n2, n3, n4⟩
    refine ⟨a, b, c, d, h, ?_⟩
    funext s
    refine Option.ext fun j => ?_
    rw [h.flipLabel_eq_some_iff]
    by_cases hji : j = i
    · subst hji
      rw [label_eq_some_iff_exists_smul hl]
      simp
    · rw [← hf.2 s j hji]
      simp [hji]

omit [IsFareyAction G C] in
/-- A diagonal exchange of lifted triangulations is a diagonal exchange on the surface.  Let the
lifted faces of `T` modulo the group be the faces of the ideal triangulation `T₀` of the space
`S`, through the map `π` of corners, in the sense of the four clauses of
`FareySet.IdealTriangulation.HasCornerMap`, and let `T'` differ from `T` by a diagonal exchange
in the edge `i`.  Then the lifted faces of `T'` modulo the group are the faces of an ideal
triangulation `T₀'` of the same space `S`, which is obtained from `T₀` by the diagonal exchange
in two different faces along their common side `i`. -/
theorem IsFlip.exists_corner_map {T T' : IdealTriangulation G p cusp ι} {i : ι} (hf : T.IsFlip T' i)
    {S' : Type*} [TopologicalSpace S'] {n : ℕ} (T₀ : Surface.IdealTriangulation S' (Fin n) ι)
    (π : C × C × C → Fin n × Fin 3)
    (h1 : ∀ v x y : C, IsCorner T.label v x y →
      T.label s(v, x) = some (T₀.side (π (v, x, y)).1 (π (v, x, y)).2))
    (h2 : ∀ v x y : C, IsCorner T.label v x y →
      π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1))
    (h3 : ∀ q : Fin n × Fin 3, ∃ v x y : C, IsCorner T.label v x y ∧ π (v, x, y) = q)
    (h4 : ∀ v x y v' x' y' : C, IsCorner T.label v x y → IsCorner T.label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y'))) :
    ∃ (T₀' : Surface.IdealTriangulation S' (Fin n) ι) (π' : C × C × C → Fin n × Fin 3)
      (f₁ f₂ : Fin n) (k₁ k₂ : Fin 3),
      f₁ ≠ f₂ ∧ T₀.side f₁ k₁ = i ∧ T₀.IsDiagonalExchange T₀' f₁ k₁ f₂ k₂ ∧
      (∀ v x y : C, IsCorner T'.label v x y →
        T'.label s(v, x) = some (T₀'.side (π' (v, x, y)).1 (π' (v, x, y)).2)) ∧
      (∀ v x y : C, IsCorner T'.label v x y →
        π' (x, y, v) = ((π' (v, x, y)).1, (π' (v, x, y)).2 + 1)) ∧
      (∀ q : Fin n × Fin 3, ∃ v x y : C, IsCorner T'.label v x y ∧ π' (v, x, y) = q) ∧
      ∀ v x y v' x' y' : C, IsCorner T'.label v x y → IsCorner T'.label v' x' y' →
        (π' (v, x, y) = π' (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')) := by
  have := T.isFareyAction
  obtain ⟨a, b, c, d, h, hlab⟩ := hf.exists_isFlippableSquare
  obtain ⟨T₀', π', hne, hside, hex, c1, c2, c3, c4⟩ :=
    h.exists_corner_map_flipLabel T₀ π h1 h2 h3 h4
  rw [← hlab] at c1 c2 c3 c4
  exact ⟨T₀', π', _, _, _, _, hne, hside, hex, c1, c2, c3, c4⟩

end IdealTriangulation

end FareySet
