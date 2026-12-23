import Canon.FareySet.IdealTriangulation
import Canon.Lemmas.FareySet.Circular
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Preorder.Finite

/-!
# Faces of an ideal triangulation on the Farey set

The lifted triangulation of the universal cover is read off the set of lifted edges. A pair of
cusps that is not an edge crosses finitely many edges; the one met first when leaving an end `x`
forms a triangle with `x`. From this one gets the face on each side of an edge.

The three facts are first proved for a bare labelling of the pairs of cusps that satisfies the
laws of the structure used in the proof (`FareySet.exists_first_crossed_of_label`,
`FareySet.exists_face_of_label`, `FareySet.face_unique_of_label`): in this form they serve to
show that such a labelling is the lift of an ideal triangulation of a surface, the last law of
the structure.

## Main results

* `FareySet.IdealTriangulation.exists_first_crossed`: the first edge crossed by a pair that is not
  an edge, with the triangle it spans with the starting point.
* `FareySet.IdealTriangulation.exists_face`: the face of the triangulation on a given side of an
  edge, provided some cusp lies on that side.
* `FareySet.IdealTriangulation.face_unique`: that face is unique.
-/

namespace FareySet

/-! ### Labelled pairs of cusps

The lemmas of this section are stated for a bare labelling of the pairs of cusps and the laws of
the structure `FareySet.IdealTriangulation` that they use, so that they also serve to construct
its terms. -/

section Label

variable {C : Type*} [CircularOrder C] {ι : Type*} {label : Sym2 C → Option ι}

/-- A pair of distinct cusps without index is crossed by a pair with an index, whose ends lie on
the two sides of the pair. -/
theorem exists_isSome_crosses
    (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
      ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t)
    {x y : C} (hxy : x ≠ y) (h : label s(x, y) = none) :
    ∃ u v, (label s(u, v)).isSome ∧ sbtw x u y ∧ sbtw y v x := by
  obtain ⟨t, ht, hc⟩ := exists_crosses s(x, y) (by simpa using hxy) h
  induction t using Sym2.ind with
  | _ c d =>
    rcases crosses_iff.mp hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨c, d, ht, h1, h2⟩
    · exact ⟨d, c, by rw [Sym2.eq_swap]; exact ht, h1, h2⟩

/-- The cusps that are ends of pairs with an index crossing a given pair form a finite set. -/
theorem finite_ends_of_crossing_of_label
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    (x y : C) : {u : C | ∃ v, (label s(u, v)).isSome ∧ Crosses s(x, y) s(u, v)}.Finite := by
  have hfin := finite_crosses s(x, y)
  refine (hfin.biUnion (t := fun t : Sym2 C => {c | c ∈ t}) ?_).subset ?_
  · intro t _
    induction t using Sym2.ind with
    | _ a b =>
      refine (Set.toFinite {a, b}).subset ?_
      intro c hc
      simpa [Sym2.mem_iff] using hc
  · rintro u ⟨v, hv, hc⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨s(u, v), ⟨hv, hc⟩, Sym2.mem_mk_left u v⟩

/-- The first crossed pair. Let `x`, `y` be distinct cusps whose pair has no index, for a
labelling in which pairs with an index do not cross, a pair crosses finitely many of them, and a
pair of distinct cusps without index crosses one. Among the pairs with an index crossing the pair
there is one, `{u, v}` with `u` on the side from `x` to `y` and `v` on the side from `y` to `x`,
that forms a triangle with `x`: the pairs `{x, u}` and `{x, v}` have an index. -/
theorem exists_first_crossed_of_label
    (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
      ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t)
    {x y : C} (hxy : x ≠ y) (h : label s(x, y) = none) :
    ∃ u v, sbtw x u y ∧ sbtw y v x ∧ (label s(u, v)).isSome ∧ (label s(x, u)).isSome ∧
      (label s(x, v)).isSome := by
  classical
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw x
  -- the ends, on the side from `x` to `y`, of the edges crossing the pair
  set U : Set C := {u | sbtw x u y ∧ ∃ v, sbtw y v x ∧ (label s(u, v)).isSome} with hU
  have hUfin : U.Finite := by
    refine (finite_ends_of_crossing_of_label finite_crosses x y).subset ?_
    rintro u ⟨hu, v, hv, he⟩
    exact ⟨v, he, crosses_iff.mpr (Or.inl ⟨hu, hv⟩)⟩
  have hUne : U.Nonempty := by
    obtain ⟨u, v, he, hu, hv⟩ := exists_isSome_crosses exists_crosses hxy h
    exact ⟨u, hu, v, hv, he⟩
  obtain ⟨u, ⟨hu, hu'⟩, humin⟩ := Set.exists_min_image U id hUfin hUne
  -- the other ends of the edges from `u` crossing the pair
  set V : Set C := {v | sbtw y v x ∧ (label s(u, v)).isSome} with hV
  have hVfin : V.Finite := by
    have h2 := finite_ends_of_crossing_of_label finite_crosses y x
    refine h2.subset ?_
    rintro v ⟨hv, he⟩
    refine ⟨u, by rw [Sym2.eq_swap]; exact he, ?_⟩
    rw [crosses_iff]
    exact Or.inl ⟨hv, hu⟩
  have hVne : V.Nonempty := by
    obtain ⟨v, hv, he⟩ := hu'
    exact ⟨v, hv, he⟩
  obtain ⟨v, ⟨hv, he⟩, hvmax⟩ := Set.exists_max_image V id hVfin hVne
  refine ⟨u, v, hu, hv, he, ?_, ?_⟩
  · -- `{x, u}` is an edge: an edge crossing it would cross `{x, y}` nearer to `x`
    by_contra hxu
    have hne : x ≠ u := by rintro rfl; exact sbtw_irrefl_left hu
    obtain ⟨a, b, hab, ha, hb⟩ :=
      exists_isSome_crosses exists_crosses hne (Option.not_isSome_iff_eq_none.mp hxu)
    have hnc := not_crosses _ _ hab he
    rw [crosses_iff] at hnc
    have hbx := hbot b
    have hax := hbot a
    have hyx := hbot y
    have hvx := hbot v
    have haU : a ∈ U := by
      refine ⟨?_, b, ?_, hab⟩
      · simp only [hL] at *
        grind
      · simp only [hL] at *
        grind
    have := humin a haU
    simp only [hL, id] at *
    grind
  · -- `{x, v}` is an edge: an edge crossing it would cross `{x, y}` nearer to `x`
    by_contra hxv
    have hne : x ≠ v := by rintro rfl; exact sbtw_irrefl_right hv
    obtain ⟨a, b, hab, ha, hb⟩ :=
      exists_isSome_crosses exists_crosses hne (Option.not_isSome_iff_eq_none.mp hxv)
    have hnc := not_crosses _ _ hab he
    rw [crosses_iff] at hnc
    have hbx := hbot b
    have hax := hbot a
    have hyx := hbot y
    have hvx := hbot v
    have hux := hbot u
    have haU : a ∈ U := by
      refine ⟨?_, b, ?_, hab⟩
      · simp only [hL] at *
        grind
      · simp only [hL] at *
        grind
    have h1 := humin a haU
    have hau : a = u := by
      simp only [hL, id] at *
      grind
    subst hau
    have hbV : b ∈ V := by
      refine ⟨?_, hab⟩
      simp only [hL] at *
      grind
    have h2 := hvmax b hbV
    simp only [hL, id] at *
    grind

/-- The triangle on a side of a pair with an index, for a labelling in which pairs with an index
do not cross, a pair crosses finitely many of them, and a pair of distinct cusps without index
crosses one. Let `{x, y}` have an index and let some cusp `c` lie strictly between `x` and `y`
(counterclockwise from `x`). Then there is a cusp `z` strictly between `x` and `y` such that
`{x, z}` and `{z, y}` have an index. -/
theorem exists_face_of_label
    (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
      ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t)
    {x y c : C} (h : (label s(x, y)).isSome) (hc : sbtw x c y) :
    ∃ z, sbtw x z y ∧ (label s(x, z)).isSome ∧ (label s(z, y)).isSome := by
  -- first an edge from `x` into that side
  obtain ⟨w, hw, hxw⟩ : ∃ w, sbtw x w y ∧ (label s(x, w)).isSome := by
    by_cases hxc : (label s(x, c)).isSome
    · exact ⟨c, hc, hxc⟩
    · have hne : x ≠ c := by rintro rfl; exact sbtw_irrefl_left hc
      obtain ⟨u, v, hu, hv, -, hxu, -⟩ := exists_first_crossed_of_label not_crosses
        finite_crosses exists_crosses hne (Option.not_isSome_iff_eq_none.mp hxc)
      refine ⟨u, ?_, hxu⟩
      obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw x
      have h1 := hbot u
      have h2 := hbot c
      have h3 := hbot y
      simp only [hL] at *
      grind
  by_cases hwy : (label s(w, y)).isSome
  · exact ⟨w, hw, hxw, hwy⟩
  · have hne : y ≠ w := by rintro rfl; exact sbtw_irrefl_right hw
    have hyw : label s(y, w) = none := by
      rw [Sym2.eq_swap]
      exact Option.not_isSome_iff_eq_none.mp hwy
    obtain ⟨u, v, hu, hv, huv, hyu, hyv⟩ := exists_first_crossed_of_label not_crosses
      finite_crosses exists_crosses hne hyw
    have hn1 := not_crosses _ _ huv h
    have hn2 := not_crosses _ _ huv hxw
    rw [crosses_iff] at hn1 hn2
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw x
    have h1 := hbot u
    have h2 := hbot v
    have h3 := hbot y
    have h4 := hbot w
    have hux : u = x := by
      simp only [hL] at *
      grind
    subst hux
    refine ⟨v, ?_, huv, ?_⟩
    · simp only [hL] at *
      grind
    · rwa [Sym2.eq_swap]

/-- The triangle on a given side of a pair with an index is unique, when pairs with an index do
not cross. -/
theorem face_unique_of_label
    (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
    {x y z z' : C} (hz : sbtw x z y) (hz' : sbtw x z' y)
    (h1 : (label s(x, z)).isSome) (h2 : (label s(z, y)).isSome) (h1' : (label s(x, z')).isSome)
    (h2' : (label s(z', y)).isSome) : z = z' := by
  have hn1 := not_crosses _ _ h1 h2'
  have hn2 := not_crosses _ _ h1' h2
  rw [crosses_iff] at hn1 hn2
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw x
  have h3 := hbot z
  have h4 := hbot z'
  have h5 := hbot y
  simp only [hL] at *
  grind

end Label

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The action of the group on the cusps of an ideal triangulation is a Farey action: these are
three laws of the structure. -/
theorem isFareyAction (T : IdealTriangulation G p cusp ι) : IsFareyAction G C :=
  ⟨T.btw_smul, T.eq_one_of_smul_eq, T.eq_one_of_pow_eq_one⟩

variable (T : IdealTriangulation G p cusp ι)

/-- A pair is an edge exactly when it carries an index. -/
theorem isEdge_iff_exists {s : Sym2 C} : T.IsEdge s ↔ ∃ i, T.label s = some i :=
  Option.isSome_iff_exists

/-- A pair that is not an edge has no index. -/
theorem label_eq_none_of_not_isEdge {s : Sym2 C} (h : ¬ T.IsEdge s) : T.label s = none := by
  simpa [IsEdge] using h

/-- A pair with an index is an edge. -/
theorem isEdge_of_label_eq_some {s : Sym2 C} {i : ι} (h : T.label s = some i) : T.IsEdge s := by
  simp [IsEdge, h]

/-- The translate of an edge is an edge. -/
theorem isEdge_map_smul_iff (g : G) {s : Sym2 C} :
    T.IsEdge (Sym2.map (fun x => g • x) s) ↔ T.IsEdge s := by
  simp [IsEdge, T.label_smul]

/-- The translate of an edge is an edge, for a pair of named ends. -/
theorem isEdge_smul_iff (g : G) {a b : C} : T.IsEdge s(g • a, g • b) ↔ T.IsEdge s(a, b) := by
  have h := T.isEdge_map_smul_iff g (s := s(a, b))
  rwa [Sym2.map_mk] at h

/-- The ends of an edge are distinct. -/
theorem IsEdge.ne {T : IdealTriangulation G p cusp ι} {a b : C} (h : T.IsEdge s(a, b)) : a ≠ b := by
  rintro rfl
  have h0 := T.label_eq_none_of_isDiag s(a, a) (Sym2.mk_isDiag_iff.mpr rfl)
  simp [IsEdge, h0] at h

/-- Two edges do not cross. -/
theorem IsEdge.not_crosses {T : IdealTriangulation G p cusp ι} {s t : Sym2 C} (hs : T.IsEdge s)
    (ht : T.IsEdge t) : ¬ Crosses s t :=
  T.not_crosses s t hs ht

/-- The order of the two ends of an edge does not matter. -/
theorem isEdge_comm {a b : C} : T.IsEdge s(a, b) ↔ T.IsEdge s(b, a) := by
  rw [Sym2.eq_swap]

/-- A pair of distinct cusps that is not an edge is crossed by an edge, whose ends lie on the two
sides of the pair. -/
theorem exists_isEdge_crosses {x y : C} (hxy : x ≠ y) (h : ¬ T.IsEdge s(x, y)) :
    ∃ u v, T.IsEdge s(u, v) ∧ sbtw x u y ∧ sbtw y v x :=
  exists_isSome_crosses T.exists_crosses hxy (T.label_eq_none_of_not_isEdge h)

/-- The first crossed edge. Let `x`, `y` be distinct cusps whose pair is not an edge. Among the
edges crossing the pair there is one, `{u, v}` with `u` on the side from `x` to `y` and `v` on
the side from `y` to `x`, that forms a triangle with `x`: the pairs `{x, u}` and `{x, v}` are
edges. -/
theorem exists_first_crossed {x y : C} (hxy : x ≠ y) (h : ¬ T.IsEdge s(x, y)) :
    ∃ u v, sbtw x u y ∧ sbtw y v x ∧ T.IsEdge s(u, v) ∧ T.IsEdge s(x, u) ∧ T.IsEdge s(x, v) :=
  exists_first_crossed_of_label T.not_crosses T.finite_crosses T.exists_crosses hxy
    (T.label_eq_none_of_not_isEdge h)

/-- The face on a side of an edge. Let `{x, y}` be an edge and let some cusp `c` lie strictly
between `x` and `y` (counterclockwise from `x`). Then there is a cusp `z` strictly between `x` and
`y` such that `{x, z}` and `{z, y}` are edges: the triangle `x z y` is the face of the
triangulation along `{x, y}` on that side. -/
theorem exists_face {x y c : C} (h : T.IsEdge s(x, y)) (hc : sbtw x c y) :
    ∃ z, sbtw x z y ∧ T.IsEdge s(x, z) ∧ T.IsEdge s(z, y) :=
  exists_face_of_label T.not_crosses T.finite_crosses T.exists_crosses h hc

/-- The face on a given side of an edge is unique. -/
theorem face_unique {x y z z' : C} (hz : sbtw x z y) (hz' : sbtw x z' y)
    (h1 : T.IsEdge s(x, z)) (h2 : T.IsEdge s(z, y)) (h1' : T.IsEdge s(x, z'))
    (h2' : T.IsEdge s(z', y)) : z = z' :=
  face_unique_of_label T.not_crosses hz hz' h1 h2 h1' h2'

end IdealTriangulation

end FareySet
