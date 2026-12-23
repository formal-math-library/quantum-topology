import Canon.Lemmas.FareySet.Faces

/-!
# The square of a diagonal exchange

Let two ideal triangulations `T`, `T'` on a Farey set differ by a diagonal exchange in the edge of
index `i`. This file recovers the geometric picture from the combinatorial definition: the lifts
of the edge `i` of `T` are not edges of `T'`, the two faces of `T` along such a lift form a square
whose four sides are common edges of `T` and `T'`, and the other diagonal of the square is a lift
of the edge `i` of `T'`.

The main point is that the exchanged edge is not the inner edge of a triangle folded on itself:
no face has two sides that are lifts of it. This uses that a Farey action is free on pairs and on
triples of distinct cusps.

## Main results

* `FareySet.eq_of_smul_eq_of_smul_eq`, `FareySet.eq_of_smul_cycle`: no element of the group
  exchanges two cusps or permutes three cusps cyclically.
* `FareySet.IdealTriangulation.not_label_three_sides`: the three sides of a face are not lifts of
  one edge.
* `FareySet.IdealTriangulation.IsFlip.label_eq_none`: the exchanged edge disappears.
* `FareySet.IdealTriangulation.IsFlip.not_label_two_sides`: no face has two sides that are lifts
  of the exchanged edge.
* `FareySet.IdealTriangulation.IsFlip.exists_isLiftedSquare`: the square.
-/

namespace FareySet

section Action

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E}

/-- An element of the group that exchanges two cusps does not exist: the two cusps are equal. -/
theorem eq_of_smul_eq_of_smul_eq
    [IsFareyAction G C] {g : G} {a b : C} (h1 : g • a = b) (h2 : g • b = a) : a = b := by
  by_contra hab
  have ha : (g ^ 2) • a = a := by rw [pow_two, mul_smul, h1, h2]
  have hb : (g ^ 2) • b = b := by rw [pow_two, mul_smul, h2, h1]
  have h := IsFareyAction.eq_one_of_smul_eq (g ^ 2) a b hab ha hb
  have hg := IsFareyAction.eq_one_of_pow_eq_one C g 2 two_ne_zero h
  rw [hg, one_smul] at h1
  exact hab h1

/-- An element of the group that permutes three cusps cyclically does not exist: the cusps are
equal. -/
theorem eq_of_smul_cycle
    [IsFareyAction G C] {g : G} {a b c : C} (h1 : g • a = b) (h2 : g • b = c) (h3 : g • c = a) :
    a = b := by
  by_contra hab
  have ha : (g ^ 3) • a = a := by rw [pow_succ, pow_two, mul_smul, mul_smul, h1, h2, h3]
  have hb : (g ^ 3) • b = b := by rw [pow_succ, pow_two, mul_smul, mul_smul, h2, h3, h1]
  have h := IsFareyAction.eq_one_of_smul_eq (g ^ 3) a b hab ha hb
  have hg := IsFareyAction.eq_one_of_pow_eq_one C g 3 three_ne_zero h
  rw [hg, one_smul] at h1
  exact hab h1

end Action

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- Two ideal triangulations with the same labelling of the pairs of cusps are equal. -/
theorem ext_label {T T' : IdealTriangulation G p cusp ι} (h : T.label = T'.label) : T = T' := by
  cases T
  cases T'
  simp only at h
  subst h
  rfl

variable (T : IdealTriangulation G p cusp ι)

/-- The index of a translate of a pair, for a pair of named ends. -/
theorem label_smul_mk (g : G) (a b : C) : T.label s(g • a, g • b) = T.label s(a, b) := by
  have h := T.label_smul g s(a, b)
  rwa [Sym2.map_mk] at h

/-- Two lifts of the same edge differ by an element of the group, which maps the ends of the first
to the ends of the second in one of the two possible ways. -/
theorem exists_smul_eq_mk {a b c d : C} {i : ι} (h1 : T.label s(a, b) = some i)
    (h2 : T.label s(c, d) = some i) :
    ∃ g : G, (g • a = c ∧ g • b = d) ∨ (g • a = d ∧ g • b = c) := by
  obtain ⟨g, hg⟩ := T.exists_smul_eq s(a, b) s(c, d) i h1 h2
  refine ⟨g, ?_⟩
  rw [Sym2.map_mk, Sym2.eq_iff] at hg
  exact hg

/-- No element of the group maps a face to itself by a rotation: if `a b c` is a face, listed
counterclockwise, no element maps `a` to `b` and `c` to `a`. -/
theorem not_smul_rotate_face
    [IsFareyAction G C] {a b c : C} (habc : sbtw a b c) (hab : T.IsEdge s(a, b))
    (hbc : T.IsEdge s(b, c)) (hca : T.IsEdge s(c, a)) (g : G) (h1 : g • a = b) (h2 : g • c = a) :
    False := by
  have hs : sbtw b (g • b) a := by
    have := (sbtw_smul_iff g).mpr habc
    rwa [h1, h2] at this
  have e1 : T.IsEdge s(b, g • b) := by
    have := (T.isEdge_smul_iff g).mpr hab
    rwa [h1] at this
  have e2 : T.IsEdge s(g • b, a) := by
    have := (T.isEdge_smul_iff g).mpr hbc
    rwa [h2] at this
  have hgb : c = g • b := T.face_unique habc.cyclic_left hs hbc hca e1 e2
  have hab' : a = b := eq_of_smul_cycle h1 hgb.symm h2
  subst hab'
  exact sbtw_irrefl_left habc

/-- The three sides of a face are not lifts of the same edge. -/
theorem not_label_three_sides [IsFareyAction G C] {a b c : C} {i : ι} (habc : sbtw a b c)
    (hab : T.label s(a, b) = some i) (hbc : T.label s(b, c) = some i)
    (hca : T.label s(c, a) = some i) : False := by
  have eab := T.isEdge_of_label_eq_some hab
  have ebc := T.isEdge_of_label_eq_some hbc
  have eca := T.isEdge_of_label_eq_some hca
  have hac : T.label s(a, c) = some i := by rw [Sym2.eq_swap]; exact hca
  have hba : T.label s(b, a) = some i := by rw [Sym2.eq_swap]; exact hab
  have hcb : T.label s(c, b) = some i := by rw [Sym2.eq_swap]; exact hbc
  obtain ⟨g, hg⟩ := T.exists_smul_eq_mk hac hab
  obtain ⟨h, hh⟩ := T.exists_smul_eq_mk hba hbc
  obtain ⟨k, hk⟩ := T.exists_smul_eq_mk hcb hca
  rcases hg with ⟨g1, g2⟩ | ⟨g1, g2⟩
  swap
  · exact T.not_smul_rotate_face habc eab ebc eca g g1 g2
  rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
  swap
  · exact T.not_smul_rotate_face habc.cyclic_left ebc eca eab h h1 h2
  rcases hk with ⟨k1, k2⟩ | ⟨k1, k2⟩
  swap
  · exact T.not_smul_rotate_face habc.cyclic_right eca eab ebc k k1 k2
  have e1 : (k * h * g) • a = c := by rw [mul_smul, mul_smul, g1, h2, k1]
  have e2 : (k * h * g) • c = a := by rw [mul_smul, mul_smul, g2, h1, k2]
  have hac' := eq_of_smul_eq_of_smul_eq e1 e2
  subst hac'
  exact sbtw_irrefl_left_right habc

section Flip

variable {T} {T' : IdealTriangulation G p cusp ι} {i : ι}

/-- The relation of differing by a diagonal exchange in the edge `i` is symmetric. -/
theorem IsFlip.symm (hf : T.IsFlip T' i) : T'.IsFlip T i :=
  ⟨fun h => hf.1 h.symm, fun s j hj => (hf.2 s j hj).symm⟩

/-- A lift of the exchanged edge of the first triangulation is not an edge of the second. -/
theorem IsFlip.label_eq_none (hf : T.IsFlip T' i) {s : Sym2 C} (h : T.label s = some i) :
    T'.label s = none := by
  by_contra hne
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hne
  have hji : j = i := by
    by_contra hji
    have h2 := (hf.2 s j hji).mpr hj
    rw [h] at h2
    exact hji (Option.some.inj h2).symm
  subst hji
  apply hf.1
  apply ext_label
  funext t
  cases ht : T.label t with
  | none =>
    cases ht' : T'.label t with
    | none => rfl
    | some k =>
      exfalso
      by_cases hk : k = j
      · subst hk
        obtain ⟨g, hg⟩ := T'.exists_smul_eq s t k hj ht'
        rw [← hg, T.label_smul, h] at ht
        exact Option.some_ne_none _ ht
      · have h2 := (hf.2 t k hk).mpr ht'
        rw [ht] at h2
        exact Option.some_ne_none _ h2.symm
  | some k =>
    by_cases hk : k = j
    · subst hk
      obtain ⟨g, hg⟩ := T.exists_smul_eq s t k h ht
      rw [← hg, T'.label_smul, hj]
    · exact ((hf.2 t k hk).mp ht).symm

/-- An edge common to the two triangulations is not a lift of the exchanged edge. -/
theorem IsFlip.label_ne_of_isEdge (hf : T.IsFlip T' i) {s : Sym2 C} (h' : T'.IsEdge s) :
    T.label s ≠ some i := by
  intro h
  have h2 := hf.label_eq_none h
  simp [IsEdge, h2] at h'

/-- An edge of the first triangulation that is not a lift of the exchanged edge is an edge of
the second, with the same index. -/
theorem IsFlip.label_eq_of_label_ne (hf : T.IsFlip T' i) {s : Sym2 C} (h : T.IsEdge s)
    (hi : T.label s ≠ some i) : T'.label s = T.label s := by
  obtain ⟨j, hj⟩ := T.isEdge_iff_exists.mp h
  have hji : j ≠ i := by
    rintro rfl
    exact hi hj
  rw [hj]
  exact (hf.2 s j hji).mp hj

/-- An edge of the first triangulation that is not a lift of the exchanged edge is an edge of
the second. -/
theorem IsFlip.isEdge_of_label_ne (hf : T.IsFlip T' i) {s : Sym2 C} (h : T.IsEdge s)
    (hi : T.label s ≠ some i) : T'.IsEdge s := by
  have h2 := hf.label_eq_of_label_ne h hi
  unfold IsEdge at h ⊢
  rwa [h2]

/-- An edge of the first triangulation crossed by an edge of the second is a lift of the
exchanged edge. -/
theorem IsFlip.label_eq_of_crosses (hf : T.IsFlip T' i) {s t : Sym2 C} (hs : T.IsEdge s)
    (ht : T'.IsEdge t) (hc : Crosses s t) : T.label s = some i := by
  by_contra hne
  exact (hf.isEdge_of_label_ne hs hne).not_crosses ht hc

/-- A face of the first triangulation does not have two sides that are lifts of the exchanged
edge: the edge in which a diagonal exchange is possible is not the inner edge of a triangle
folded on itself. -/
theorem IsFlip.not_label_two_sides
    [IsFareyAction G C] (hf : T.IsFlip T' i) {p z r : C} (hpzr : sbtw p z r)
    (hpr : T.label s(p, r) = some i) (hpz : T.label s(p, z) = some i)
    (hzr : T.IsEdge s(z, r)) : False := by
  have epr := T.isEdge_of_label_eq_some hpr
  have epz := T.isEdge_of_label_eq_some hpz
  have erp : T.IsEdge s(r, p) := by rwa [Sym2.eq_swap]
  obtain ⟨g, hg⟩ := T.exists_smul_eq_mk hpr hpz
  rcases hg with ⟨g1, g2⟩ | ⟨g1, g2⟩
  swap
  · exact T.not_smul_rotate_face hpzr epz hzr erp g g1 g2
  have hne : p ≠ r := epr.ne
  have hnot : ¬ T'.IsEdge s(p, r) := by
    simp [IsEdge, hf.label_eq_none hpr]
  obtain ⟨u, v, hu, hv, huv, hpu, hpv⟩ := T'.exists_first_crossed hne hnot
  have hu' : sbtw p (g • u) z := by
    have := (sbtw_smul_iff g).mpr hu
    rwa [g1, g2] at this
  have hv' : sbtw z (g • v) p := by
    have := (sbtw_smul_iff g).mpr hv
    rwa [g1, g2] at this
  have huv' : T'.IsEdge s(g • u, g • v) := (T'.isEdge_smul_iff g).mpr huv
  have hpu' : T'.IsEdge s(p, g • u) := by
    have := (T'.isEdge_smul_iff g).mpr hpu
    rwa [g1] at this
  have hgu : g • u ≠ u := by
    intro hgu
    have hpu_ne : p ≠ u := hpu.ne
    have h1 := IsFareyAction.eq_one_of_smul_eq g p u hpu_ne g1 hgu
    rw [h1, one_smul] at g2
    subst g2
    exact sbtw_irrefl_right hpzr
  have hn1 := hpu'.not_crosses huv
  have hn3 := hpu.not_crosses huv'
  have hcr : Crosses s(z, r) s(p, u) := by
    rw [crosses_iff] at hn1 hn3 ⊢
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw p
    have b1 := hbot u
    have b2 := hbot v
    have b3 := hbot z
    have b4 := hbot r
    have b5 := hbot (g • u)
    have b6 := hbot (g • v)
    simp only [hL] at *
    grind
  have hzr' := hf.label_eq_of_crosses hzr hpu hcr
  have hrp : T.label s(r, p) = some i := by rw [Sym2.eq_swap]; exact hpr
  exact T.not_label_three_sides hpzr hpz hzr' hrp

/-- The square of a diagonal exchange. Let the triangulations `T` and `T'` differ by a diagonal
exchange in the edge `i`, and let the pair `v₂ v₄` be a lift of the edge `i` of `T`. Then there
are cusps `v₁`, `v₃` such that `v₁ v₂ v₃ v₄` is a square of `T` cut by the diagonal `v₂ v₄`, and
`v₂ v₃ v₄ v₁` is a square of `T'` cut by the diagonal `v₃ v₁`, which is a lift of the edge `i` of
`T'`. -/
theorem IsFlip.exists_isLiftedSquare [IsFareyAction G C] (hf : T.IsFlip T' i) {v₂ v₄ : C}
    (h : T.label s(v₂, v₄) = some i) :
    ∃ v₁ v₃, T.IsLiftedSquare v₁ v₂ v₃ v₄ ∧ T'.IsLiftedSquare v₂ v₃ v₄ v₁ ∧
      T'.label s(v₁, v₃) = some i := by
  have epr := T.isEdge_of_label_eq_some h
  have erp : T.IsEdge s(v₄, v₂) := by rwa [Sym2.eq_swap]
  have hrp : T.label s(v₄, v₂) = some i := by rw [Sym2.eq_swap]; exact h
  have hne : v₂ ≠ v₄ := epr.ne
  have hnot : ¬ T'.IsEdge s(v₂, v₄) := by
    simp [IsEdge, hf.label_eq_none h]
  obtain ⟨u, v, hu, hv, huv, hpu, hpv⟩ := T'.exists_first_crossed hne hnot
  obtain ⟨z, hz, hpz, hzr⟩ := T.exists_face epr hu
  obtain ⟨w, hw, hrw, hwp⟩ := T.exists_face erp hv
  have hzp : T.IsEdge s(z, v₂) := by rwa [Sym2.eq_swap]
  have hpw : T.IsEdge s(v₂, w) := by rwa [Sym2.eq_swap]
  -- the four sides are not lifts of the exchanged edge
  have n1 : T.label s(v₂, z) ≠ some i := fun h1 => hf.not_label_two_sides hz h h1 hzr
  have n2 : T.label s(z, v₄) ≠ some i := by
    intro h1
    have h1' : T.label s(v₄, z) = some i := by rw [Sym2.eq_swap]; exact h1
    exact hf.not_label_two_sides hz.cyclic_right h1' hrp hpz
  have n3 : T.label s(v₄, w) ≠ some i := fun h1 => hf.not_label_two_sides hw hrp h1 hwp
  have n4 : T.label s(w, v₂) ≠ some i := by
    intro h1
    have h1' : T.label s(v₂, w) = some i := by rw [Sym2.eq_swap]; exact h1
    exact hf.not_label_two_sides hw.cyclic_right h1' h hrw
  have e1 := hf.isEdge_of_label_ne hpz n1
  have e2 := hf.isEdge_of_label_ne hzr n2
  have e3 := hf.isEdge_of_label_ne hrw n3
  have e4 := hf.isEdge_of_label_ne hwp n4
  -- the first edge of `T'` crossed from `v₂` is the other diagonal
  have c1 := huv.not_crosses e1
  have c2 := huv.not_crosses e2
  have c3 := huv.not_crosses e3
  have c4 := huv.not_crosses e4
  rw [crosses_iff] at c1 c2 c3 c4
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v₂
  have b1 := hbot u
  have b2 := hbot v
  have b3 := hbot z
  have b4 := hbot v₄
  have b5 := hbot w
  have huz : u = z := by
    simp only [hL] at *
    grind
  have hvw : v = w := by
    simp only [hL] at *
    grind
  subst huz hvw
  have hcr : Crosses s(u, v) s(v₂, v₄) := by
    rw [crosses_iff]
    simp only [hL] at *
    grind
  have hlab := hf.symm.label_eq_of_crosses huv epr hcr
  refine ⟨v, u, ⟨?_, ?_, hwp, hpz, hzr, hrw, epr⟩, ⟨hz, hw, e1, e2, e3, e4, huv⟩, ?_⟩
  · simp only [hL] at *
    grind
  · simp only [hL] at *
    grind
  · rw [Sym2.eq_swap]; exact hlab

end Flip

end IdealTriangulation

end FareySet
