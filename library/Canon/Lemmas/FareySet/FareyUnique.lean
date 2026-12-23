import Canon.Lemmas.FareySet.LiftedCusp

/-!
# The lift of an ideal triangulation is unique

Let `T₀` be an ideal triangulation of a space, with faces indexed by `Fin n`.  A *lift* of `T₀`
is a labelling of the pairs of points of a cyclically ordered set `C` on which a group `G` acts,
with the laws of the lifted edges of an ideal triangulation, and with a map `π` from the corners
of the labelling onto the corners of the faces of `T₀` which respects the indices of the first
sides and the order of the corners of a face, two corners having the same image exactly when
they are translates of each other.  This file shows that any two lifts of the same `T₀` are
isomorphic: there are an isomorphism of the groups and a bijection of the cusps, compatible with
the actions, with the cyclic orders, with the labellings and with the maps of corners.  So the
cyclically ordered set of cusps with the action of the group is determined by the triangulated
space: it is its Farey set.

The bijection is the developing map.  Beyond a directed edge `(v, x)` of a lift, in the arc from
`v` to `x`, lies at most one face `x v w`.  A cusp `z` of that arc other than `w` lies beyond
`(v, w)` or beyond `(w, x)`, and fewer edges separate it from these two sides than from
`(v, x)`.  Following a cusp in this way in one lift and the corresponding faces in the other
defines the map on the two arcs cut out by the ends of a first edge.

## Main definitions

* `FareySet.IdealTriangulation.IsLabelling`: the laws of the lifted edges, as a structure.
* `FareySet.IdealTriangulation.IsCornerMap`: the four properties of the map of corners of a
  lift, as a structure.
* `FareySet.IdealTriangulation.apex`: the third vertex of the face beyond a directed edge.
* `FareySet.IdealTriangulation.develop`: the developing map beyond a directed edge.
* `FareySet.IdealTriangulation.developFrom`: the developing map on the two sides of an edge.

## Main results

* `FareySet.IdealTriangulation.IsLabelling.eq_of_forall_isCorner`: two maps that send corners to
  corners and agree at the ends of an edge are equal.
* `FareySet.IdealTriangulation.exists_equiv_of_isCornerMap`: two lifts of one triangulated space
  are isomorphic.

The laws and the four properties are hypotheses in the form of the two structures, so that the
results apply to a bare labelling: the anonymous constructor takes the laws in the order of the
fields of `FareySet.IdealTriangulation`.
-/

namespace FareySet

open IdealTriangulation

/-! ### The calculus of cyclic orders -/

section Cyclic

variable {C : Type*} [CircularOrder C]

/-- A point of an arc lies before, at or after any given point. -/
theorem sbtw_or_eq_or_sbtw_of_sbtw {v x z : C} (w : C) (hz : sbtw v z x) :
    sbtw v z w ∨ z = w ∨ sbtw w z x := by
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
  have h1 := hbot z
  have h2 := hbot w
  have h3 := hbot x
  simp only [hL] at hz ⊢
  grind

/-- A point of the first part of an arc is a point of the arc. -/
theorem sbtw_of_sbtw_left {v w x z : C} (hw : sbtw v w x) (hz : sbtw v z w) : sbtw v z x := by
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
  have h1 := hbot z
  have h2 := hbot w
  have h3 := hbot x
  simp only [hL] at *
  grind

/-- A point of the second part of an arc is a point of the arc. -/
theorem sbtw_of_sbtw_right {v w x z : C} (hw : sbtw v w x) (hz : sbtw w z x) : sbtw v z x := by
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
  have h1 := hbot z
  have h2 := hbot w
  have h3 := hbot x
  simp only [hL] at *
  grind

/-- The two parts of an arc have no common point. -/
theorem not_sbtw_of_sbtw_right {v w x z : C} (hw : sbtw v w x) (hz : sbtw w z x) :
    ¬ sbtw v z w := by
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
  have h1 := hbot z
  have h2 := hbot w
  have h3 := hbot x
  simp only [hL] at *
  grind

/-- The positions of two consecutive points of an arc with respect to a third point of the
arc. -/
theorem arc_position {v w x a b : C} (h0 : sbtw v w x) (ha : sbtw v a b) (hb : sbtw v b x) :
    (sbtw v a w ∧ sbtw v b w) ∨ (sbtw v a w ∧ b = w) ∨ (sbtw v a w ∧ sbtw w b x) ∨
      (a = w ∧ sbtw w b x) ∨ (sbtw w a b ∧ sbtw w b x) := by
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
  have h1 := hbot a
  have h2 := hbot b
  have h3 := hbot w
  have h4 := hbot x
  simp only [hL] at *
  grind

/-- A point of the first part of an arc comes before a point of the second part. -/
theorem sbtw_of_sbtw_of_sbtw {v w x p q : C} (h0 : sbtw v w x) (hp : sbtw v p w)
    (hq : sbtw w q x) : sbtw v p q := by
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
  have h1 := hbot p
  have h2 := hbot q
  have h3 := hbot w
  have h4 := hbot x
  simp only [hL] at *
  grind

/-- The point that cuts an arc comes before the points of the second part. -/
theorem sbtw_mid_of_sbtw_right {v w x q : C} (h0 : sbtw v w x) (hq : sbtw w q x) :
    sbtw v w q := by
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
  have h2 := hbot q
  have h3 := hbot w
  have h4 := hbot x
  simp only [hL] at *
  grind

/-- Two consecutive points of the second part of an arc are consecutive points of the arc. -/
theorem sbtw_of_sbtw_right_right {v w x p q : C} (h0 : sbtw v w x) (hp : sbtw w p q)
    (hq : sbtw w q x) : sbtw v p q := by
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
  have h1 := hbot p
  have h2 := hbot q
  have h3 := hbot w
  have h4 := hbot x
  simp only [hL] at *
  grind

/-- A map between two cyclically ordered sets that is increasing on each of the two arcs cut
out by two points `v` and `x`, and sends each arc into the corresponding arc cut out by the
images of `v` and `x`, preserves the cyclic order. -/
theorem sbtw_map_of_arcs {C' : Type*} [CircularOrder C'] {F : C → C'} {v x : C} (hvx : v ≠ x)
    (hvx' : F v ≠ F x) (h1 : ∀ z, sbtw v z x → sbtw (F v) (F z) (F x))
    (h2 : ∀ z, sbtw x z v → sbtw (F x) (F z) (F v))
    (h3 : ∀ a b, sbtw v a b → sbtw v b x → sbtw (F v) (F a) (F b))
    (h4 : ∀ a b, sbtw x a b → sbtw x b v → sbtw (F x) (F a) (F b)) {a b c : C}
    (h : sbtw a b c) : sbtw (F a) (F b) (F c) := by
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
  obtain ⟨L', hbot', hL'⟩ := exists_linearOrder_sbtw (F v)
  have key : ∀ p q : C, p < q → F p < F q := by
    intro p q hpq
    have e1 := h1 p
    have e2 := h1 q
    have e3 := h2 p
    have e4 := h2 q
    have e5 := h3 p q
    have e6 := h4 p q
    have b1 := hbot p
    have b2 := hbot q
    have b3 := hbot x
    have b4 := hbot' (F p)
    have b5 := hbot' (F q)
    have b6 := hbot' (F x)
    clear h1 h2 h3 h4 h
    simp only [hL, hL'] at *
    clear hL hL' hbot hbot'
    have d1 : v < x := lt_of_le_of_ne b3 hvx
    have d2 : F v < F x := lt_of_le_of_ne b6 hvx'
    rcases b1.eq_or_lt with c0 | c0 <;> rcases lt_trichotomy p x with c1 | c1 | c1 <;>
      rcases lt_trichotomy q x with c2 | c2 | c2 <;> grind (splits := 20)
  have k1 := key a b
  have k2 := key b c
  have k3 := key c a
  have k4 := key a c
  have k5 := key b a
  have k6 := key c b
  simp only [hL, hL'] at *
  grind

end Cyclic

namespace IdealTriangulation

variable {G : Type*} {C : Type*} [Group G] [CircularOrder C] [MulAction G C] {ι : Type*}

/-- The laws of the lifted edges of an ideal triangulation, for a labelling `label` of the pairs
of cusps: the laws on the labelling in the structure `FareySet.IdealTriangulation`, but for the
use of every index.  The group permutes the pairs with an index, two pairs with the same index
are translates of each other, the two cusps of a pair with an index are distinct, two pairs with
an index do not cross, a pair crosses finitely many of them, a pair of distinct cusps without
index crosses one, and there are three cusps. -/
structure IsLabelling (G : Type*) {C ι : Type*} [Group G] [CircularOrder C] [MulAction G C]
    (label : Sym2 C → Option ι) : Prop where
  /-- The pairs of cusps with an index are permuted by the group. -/
  label_smul : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s
  /-- Two pairs of cusps with the same index are translates of each other. -/
  exists_smul_eq : ∀ (s t : Sym2 C) (i : ι), label s = some i → label t = some i →
    ∃ g : G, Sym2.map (fun x => g • x) s = t
  /-- The two cusps of a pair with an index are distinct. -/
  label_eq_none_of_isDiag : ∀ s : Sym2 C, s.IsDiag → label s = none
  /-- Two pairs of cusps with an index do not cross. -/
  not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t
  /-- A pair of cusps crosses only finitely many pairs with an index. -/
  finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite
  /-- A pair of distinct cusps without index crosses a pair with an index. -/
  exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
    ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t
  /-- There are at least three cusps. -/
  exists_three : ∃ a b c : C, a ≠ b ∧ b ≠ c ∧ a ≠ c

/-- The four properties of the map of corners of a lift, for a labelling `label` of the pairs of
cusps, a table `side` of the indices of the sides of `n` triangles and a map `π` of the corners
of the labelling to the corners of the triangles: the first side of a corner has the index of
the side under it, the next corner of a lifted face goes to the next corner of the triangle,
every corner of a triangle is under a lifted corner, and two lifted corners are over the same
corner exactly when an element of the group maps one to the other. -/
structure IsCornerMap (G : Type*) {C ι : Type*} [Group G] [CircularOrder C] [MulAction G C]
    (label : Sym2 C → Option ι) {n : ℕ} (side : Fin n → Fin 3 → ι)
    (π : C × C × C → Fin n × Fin 3) : Prop where
  /-- The first side of a corner has the index of the side under it. -/
  label_eq : ∀ v x y : C, IsCorner label v x y →
    label s(v, x) = some (side (π (v, x, y)).1 (π (v, x, y)).2)
  /-- The next corner of a lifted face goes to the next corner of the triangle. -/
  rotate : ∀ v x y : C, IsCorner label v x y →
    π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1)
  /-- Every corner of a triangle is under a lifted corner. -/
  surj : ∀ c : Fin n × Fin 3, ∃ v x y : C, IsCorner label v x y ∧ π (v, x, y) = c
  /-- Two lifted corners are over the same corner exactly when they are translates. -/
  eq_iff : ∀ v x y v' x' y' : C, IsCorner label v x y → IsCorner label v' x' y' →
    (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y'))

/-! ### Corners and the face beyond a directed edge -/

section Corner

variable {label : Sym2 C → Option ι}

/-- The first two cusps of a corner are distinct. -/
theorem IsCorner.ne_fst_snd {v x y : C} (h : IsCorner label v x y) : v ≠ x := by
  rintro rfl
  exact sbtw_irrefl_left h.1

/-- The last two cusps of a corner are distinct. -/
theorem IsCorner.ne_snd_thd {v x y : C} (h : IsCorner label v x y) : x ≠ y := by
  rintro rfl
  exact sbtw_irrefl_right h.1

/-- The first and the last cusp of a corner are distinct. -/
theorem IsCorner.ne_fst_thd {v x y : C} (h : IsCorner label v x y) : v ≠ y := by
  rintro rfl
  exact sbtw_irrefl_left_right h.1

open Classical in
/-- The third vertex of the face beyond the directed edge `(v, x)`: a cusp `w` such that
`x v w` is a corner of the labelling, and `v` if there is none. -/
noncomputable def apex (label : Sym2 C → Option ι) (v x : C) : C :=
  if h : ∃ w, IsCorner label x v w then h.choose else v

/-- The number of pairs with an index that cross the pair of the cusps `a` and `b`. -/
noncomputable def crossCount (label : Sym2 C → Option ι) (a b : C) : ℕ :=
  {t : Sym2 C | (label t).isSome ∧ Crosses s(a, b) t}.ncard

/-- The number of edges that separate the cusp `z` from the ends of the directed edge `(v, x)`:
those crossing the pair `{v, z}` and those crossing the pair `{z, x}`. -/
noncomputable def depth (label : Sym2 C → Option ι) (v x z : C) : ℕ :=
  crossCount label v z + crossCount label z x

/-- No pair crosses a degenerate pair. -/
theorem crossCount_self (label : Sym2 C → Option ι) (a : C) : crossCount label a a = 0 := by
  have hempty : {t : Sym2 C | (label t).isSome ∧ Crosses s(a, a) t} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun _ hc => hc.not_isDiag_left (Sym2.mk_isDiag_iff.mpr rfl)
  rw [crossCount, hempty, Set.ncard_empty]

end Corner

namespace IsLabelling

variable {label : Sym2 C → Option ι}

/-- The two cusps of a pair with an index are distinct. -/
theorem ne (hT : IsLabelling G label) {a b : C} (h : (label s(a, b)).isSome) : a ≠ b := by
  rintro rfl
  rw [hT.label_eq_none_of_isDiag s(a, a) (Sym2.mk_isDiag_iff.mpr rfl)] at h
  exact absurd h (by simp)

/-- Beyond a directed edge `(v, x)`, in the arc from `v` to `x`, lies a face as soon as that arc
has a cusp: a corner `x v w`. -/
theorem exists_isCorner_beyond (hT : IsLabelling G label) {v x z : C}
    (he : (label s(v, x)).isSome) (hz : sbtw v z x) : ∃ w, IsCorner label x v w := by
  obtain ⟨w, hw, h1, h2⟩ :=
    exists_face_of_label hT.not_crosses hT.finite_crosses hT.exists_crosses he hz
  exact ⟨w, hw.cyclic_right, by rwa [Sym2.eq_swap], h1, h2⟩

/-- A pair with an index is the first side of a corner, in one of its two directions. -/
theorem exists_isCorner_of_isSome (hT : IsLabelling G label) {a b : C}
    (he : (label s(a, b)).isSome) : ∃ z, IsCorner label a b z ∨ IsCorner label b a z := by
  have hab : a ≠ b := hT.ne he
  obtain ⟨c, hca, hcb⟩ : ∃ c, c ≠ a ∧ c ≠ b := by
    obtain ⟨p, q, r, hpq, hqr, hpr⟩ := hT.exists_three
    by_contra hcon
    push Not at hcon
    have key : ∀ c : C, c = a ∨ c = b := fun c => by
      by_cases h : c = a
      · exact Or.inl h
      · exact Or.inr (hcon c h)
    rcases key p with hp | hp <;> rcases key q with hq | hq <;> rcases key r with hr | hr <;>
      simp_all
  rcases sbtw_or_sbtw hca.symm hab hcb with h | h
  · obtain ⟨w, hw⟩ := hT.exists_isCorner_beyond he h
    exact ⟨w, Or.inr hw⟩
  · obtain ⟨w, hw⟩ := hT.exists_isCorner_beyond (by rwa [Sym2.eq_swap]) h.cyclic_left
    exact ⟨w, Or.inl hw⟩

/-- A lifted triangulation has a corner. -/
theorem exists_isCorner (hT : IsLabelling G label) : ∃ v x y, IsCorner label v x y := by
  obtain ⟨a, -⟩ := hT.exists_three
  obtain ⟨v, x, y, h, -⟩ := exists_isCorner_of_cusp hT.not_crosses hT.finite_crosses
    hT.exists_crosses hT.exists_three a
  exact ⟨v, x, y, h⟩

/-- The third vertex of the face beyond a directed edge is the third cusp of its corner. -/
theorem apex_eq (hT : IsLabelling G label) {v x w : C} (h : IsCorner label x v w) :
    apex label v x = w := by
  have hex : ∃ w, IsCorner label x v w := ⟨w, h⟩
  rw [apex, dif_pos hex]
  exact IsCorner.unique hT.not_crosses hex.choose_spec h

/-- No pair with an index crosses a pair with an index. -/
theorem crossCount_eq_zero (hT : IsLabelling G label) {a b : C} (h : (label s(a, b)).isSome) :
    crossCount label a b = 0 := by
  have hempty : {t : Sym2 C | (label t).isSome ∧ Crosses s(a, b) t} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun ht => hT.not_crosses _ _ h ht
  rw [crossCount, hempty, Set.ncard_empty]

/-- Let `x v w` be a corner and `z` a cusp between `v` and `w`.  Fewer edges cross the pair
`{z, w}` than the pair `{z, x}`. -/
theorem crossCount_lt_left (hT : IsLabelling G label) {v x w z : C} (hw : IsCorner label x v w)
    (hz : sbtw v z w) : crossCount label z w < crossCount label z x := by
  have hvw : (label s(v, w)).isSome := hw.2.2.1
  have hwx : (label s(w, x)).isSome := hw.2.2.2
  have h0 : sbtw v w x := hw.1.cyclic_left
  refine Set.ncard_lt_ncard ⟨?_, fun hsub => ?_⟩ (hT.finite_crosses s(z, x))
  · rintro t ⟨ht, hc⟩
    refine ⟨ht, ?_⟩
    induction t using Sym2.ind with
    | _ a b =>
      have hn1 := hT.not_crosses _ _ hvw ht
      have hn2 := hT.not_crosses _ _ hwx ht
      rw [crosses_iff] at hc hn1 hn2 ⊢
      obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
      have h1 := hbot z
      have h2 := hbot w
      have h3 := hbot x
      have h4 := hbot a
      have h5 := hbot b
      simp only [hL] at *
      grind
  · have hmem : s(v, w) ∈ {t : Sym2 C | (label t).isSome ∧ Crosses s(z, x) t} := by
      refine ⟨hvw, ?_⟩
      rw [crosses_iff]
      obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
      have h1 := hbot z
      have h2 := hbot w
      have h3 := hbot x
      simp only [hL] at *
      grind
    exact not_crosses_of_mem (Sym2.mem_mk_right z w) (Sym2.mem_mk_right v w) (hsub hmem).2

/-- Let `x v w` be a corner and `z` a cusp between `w` and `x`.  Fewer edges cross the pair
`{w, z}` than the pair `{v, z}`. -/
theorem crossCount_lt_right (hT : IsLabelling G label) {v x w z : C} (hw : IsCorner label x v w)
    (hz : sbtw w z x) : crossCount label w z < crossCount label v z := by
  have hvw : (label s(v, w)).isSome := hw.2.2.1
  have hwx : (label s(w, x)).isSome := hw.2.2.2
  have h0 : sbtw v w x := hw.1.cyclic_left
  refine Set.ncard_lt_ncard ⟨?_, fun hsub => ?_⟩ (hT.finite_crosses s(v, z))
  · rintro t ⟨ht, hc⟩
    refine ⟨ht, ?_⟩
    induction t using Sym2.ind with
    | _ a b =>
      have hn1 := hT.not_crosses _ _ hvw ht
      have hn2 := hT.not_crosses _ _ hwx ht
      rw [crosses_iff] at hc hn1 hn2 ⊢
      obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
      have h1 := hbot z
      have h2 := hbot w
      have h3 := hbot x
      have h4 := hbot a
      have h5 := hbot b
      simp only [hL] at *
      grind
  · have hmem : s(w, x) ∈ {t : Sym2 C | (label t).isSome ∧ Crosses s(v, z) t} := by
      refine ⟨hwx, ?_⟩
      rw [crosses_iff]
      obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
      have h1 := hbot z
      have h2 := hbot w
      have h3 := hbot x
      simp only [hL] at *
      grind
    exact not_crosses_of_mem (Sym2.mem_mk_left w z) (Sym2.mem_mk_left w x) (hsub hmem).2

/-- The second end of a directed edge has depth zero. -/
theorem depth_right (hT : IsLabelling G label) {v x : C} (he : (label s(v, x)).isSome) :
    depth label v x x = 0 := by
  rw [depth, hT.crossCount_eq_zero he, crossCount_self]

/-- The first end of a directed edge has depth zero. -/
theorem depth_left (hT : IsLabelling G label) {v x : C} (he : (label s(v, x)).isSome) :
    depth label v x v = 0 := by
  rw [depth, hT.crossCount_eq_zero he, crossCount_self]

/-- Beyond the side `(v, w)` of the face beyond `(v, x)`, a cusp is less deep. -/
theorem depth_lt_left (hT : IsLabelling G label) {v x w z : C} (hw : IsCorner label x v w)
    (hz : sbtw v z w) : depth label v w z < depth label v x z :=
  Nat.add_lt_add_left (hT.crossCount_lt_left hw hz) _

/-- Beyond the side `(w, x)` of the face beyond `(v, x)`, a cusp is less deep. -/
theorem depth_lt_right (hT : IsLabelling G label) {v x w z : C} (hw : IsCorner label x v w)
    (hz : sbtw w z x) : depth label w x z < depth label v x z :=
  Nat.add_lt_add_right (hT.crossCount_lt_right hw hz) _

/-- On the closed arc beyond the side `(v, w)` of the face beyond `(v, x)`, a cusp is not
deeper. -/
theorem depth_le_left (hT : IsLabelling G label) {v x w z : C} (hw : IsCorner label x v w)
    (hz : z = v ∨ z = w ∨ sbtw v z w) : depth label v w z ≤ depth label v x z := by
  rcases hz with rfl | rfl | hz
  · rw [hT.depth_left hw.2.2.1]; exact Nat.zero_le _
  · rw [hT.depth_right hw.2.2.1]; exact Nat.zero_le _
  · exact (hT.depth_lt_left hw hz).le

/-- On the closed arc beyond the side `(w, x)` of the face beyond `(v, x)`, a cusp is not
deeper. -/
theorem depth_le_right (hT : IsLabelling G label) {v x w z : C} (hw : IsCorner label x v w)
    (hz : z = w ∨ z = x ∨ sbtw w z x) : depth label w x z ≤ depth label v x z := by
  rcases hz with rfl | rfl | hz
  · rw [hT.depth_left hw.2.2.2]; exact Nat.zero_le _
  · rw [hT.depth_right hw.2.2.2]; exact Nat.zero_le _
  · exact (hT.depth_lt_right hw hz).le

/-- Let `x v w` be the face beyond the directed edge `(v, x)`.  A corner with its three cusps on
the closed arc from `v` to `x` has them on the closed arc from `v` to `w`, with one of them
strictly inside, or on the closed arc from `w` to `x`, with one of them strictly inside, or it
is one of the three corners of the face `x v w`. -/
theorem isCorner_trichotomy (hT : IsLabelling G label) {v x w a b c : C}
    (hw : IsCorner label x v w) (h : IsCorner label a b c) (ha : a = v ∨ a = x ∨ sbtw v a x)
    (hb : b = v ∨ b = x ∨ sbtw v b x) (hc : c = v ∨ c = x ∨ sbtw v c x) :
    ((a = v ∨ a = w ∨ sbtw v a w) ∧ (b = v ∨ b = w ∨ sbtw v b w) ∧
        (c = v ∨ c = w ∨ sbtw v c w) ∧ (sbtw v a w ∨ sbtw v b w ∨ sbtw v c w)) ∨
      ((a = w ∨ a = x ∨ sbtw w a x) ∧ (b = w ∨ b = x ∨ sbtw w b x) ∧
        (c = w ∨ c = x ∨ sbtw w c x) ∧ (sbtw w a x ∨ sbtw w b x ∨ sbtw w c x)) ∨
      (a = x ∧ b = v ∧ c = w) ∨ (a = v ∧ b = w ∧ c = x) ∨ (a = w ∧ b = x ∧ c = v) := by
  have hvw : (label s(v, w)).isSome := hw.2.2.1
  have hwx : (label s(w, x)).isSome := hw.2.2.2
  have h0 : sbtw v w x := hw.1.cyclic_left
  have hs : sbtw a b c := h.1
  have n1 := hT.not_crosses _ _ hvw h.2.1
  have n2 := hT.not_crosses _ _ hvw h.2.2.1
  have n3 := hT.not_crosses _ _ hvw h.2.2.2
  have n4 := hT.not_crosses _ _ hwx h.2.1
  have n5 := hT.not_crosses _ _ hwx h.2.2.1
  have n6 := hT.not_crosses _ _ hwx h.2.2.2
  rw [crosses_iff] at n1 n2 n3 n4 n5 n6
  clear hvw hwx hw h hT
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
  have h1 := hbot a
  have h2 := hbot b
  have h3 := hbot c
  have h4 := hbot w
  have h5 := hbot x
  simp only [hL] at *
  clear hL hbot
  rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb <;>
    rcases hc with rfl | rfl | hc <;> grind (splits := 30)

/-- A corner has its three cusps on one of the two closed arcs cut out by the ends of a pair
with an index. -/
theorem isCorner_dichotomy (hT : IsLabelling G label) {v x a b c : C}
    (he : (label s(v, x)).isSome) (h : IsCorner label a b c) :
    ((a = v ∨ a = x ∨ sbtw v a x) ∧ (b = v ∨ b = x ∨ sbtw v b x) ∧
        (c = v ∨ c = x ∨ sbtw v c x)) ∨
      ((a = x ∨ a = v ∨ sbtw x a v) ∧ (b = x ∨ b = v ∨ sbtw x b v) ∧
        (c = x ∨ c = v ∨ sbtw x c v)) := by
  have hvx : v ≠ x := hT.ne he
  have hs : sbtw a b c := h.1
  have n1 := hT.not_crosses _ _ he h.2.1
  have n2 := hT.not_crosses _ _ he h.2.2.1
  have n3 := hT.not_crosses _ _ he h.2.2.2
  rw [crosses_iff] at n1 n2 n3
  clear he h hT
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
  have h1 := hbot a
  have h2 := hbot b
  have h3 := hbot c
  have h5 := hbot x
  simp only [hL] at *
  clear hL hbot
  grind (splits := 30)

end IsLabelling

/-! ### The developing map beyond a directed edge -/

section Develop

variable {G' : Type*} {C' : Type*} [Group G'] [CircularOrder C'] [MulAction G' C']

open Classical in
/-- The developing map beyond a directed edge, with a bound on the number of steps.  The cusps
`v` and `x` go to `v'` and `x'`.  Another cusp `z` is compared with the third vertex `w` of the
face beyond `(v, x)`: if it lies between `v` and `w` it is developed beyond `(v, w)` and
`(v', w')`, otherwise beyond `(w, x)` and `(w', x')`, where `w'` is the third vertex of the face
beyond `(v', x')`.  When the bound is reached the value is `x'`. -/
noncomputable def developAux (label : Sym2 C → Option ι) (label' : Sym2 C' → Option ι) :
    ℕ → C → C → C' → C' → C → C'
  | 0, v, _, v', x', z => if z = v then v' else x'
  | n + 1, v, x, v', x', z =>
    if z = v then v' else if z = x then x' else
      if sbtw v z (apex label v x) then
        developAux label label' n v (apex label v x) v' (apex label' v' x') z
      else developAux label label' n (apex label v x) x (apex label' v' x') x' z

/-- The developing map sends the first end of the directed edge to the first end. -/
theorem developAux_left (label : Sym2 C → Option ι) (label' : Sym2 C' → Option ι) (n : ℕ)
    (v x : C) (v' x' : C') : developAux label label' n v x v' x' v = v' := by
  cases n <;> simp [developAux]

/-- The developing map sends the second end of the directed edge to the second end. -/
theorem developAux_right (label : Sym2 C → Option ι) (label' : Sym2 C' → Option ι) (n : ℕ)
    {v x : C} (h : v ≠ x) (v' x' : C') : developAux label label' n v x v' x' x = x' := by
  cases n <;> simp [developAux, h.symm]

/-- The *developing map* beyond the directed edge `(v, x)` of a lifted triangulation, onto the
arc beyond the directed edge `(v', x')` of another: the cusps `v`, `x` go to `v'`, `x'`, the
third vertex `w` of the face beyond `(v, x)` goes to the third vertex `w'` of the face beyond
`(v', x')`, and the cusps beyond `(v, w)` and `(w, x)` are developed beyond `(v', w')` and
`(w', x')`. -/
noncomputable def develop (label : Sym2 C → Option ι) (label' : Sym2 C' → Option ι) (v x : C)
    (v' x' : C') (z : C) : C' :=
  developAux label label' (depth label v x z + 1) v x v' x' z

/-- The developing map sends the first end of the directed edge to the first end. -/
theorem develop_left (label : Sym2 C → Option ι) (label' : Sym2 C' → Option ι) (v x : C)
    (v' x' : C') : develop label label' v x v' x' v = v' :=
  developAux_left _ _ _ _ _ _ _

/-- The developing map sends the second end of the directed edge to the second end. -/
theorem develop_right (label : Sym2 C → Option ι) (label' : Sym2 C' → Option ι) {v x : C}
    (h : v ≠ x) (v' x' : C') : develop label label' v x v' x' x = x' :=
  developAux_right _ _ _ h _ _

variable {label : Sym2 C → Option ι} {label' : Sym2 C' → Option ι}

namespace IsLabelling

/-- The value of the developing map does not depend on the bound on the number of steps, once
the bound exceeds the depth of the cusp. -/
theorem developAux_eq_of_depth_lt (hT : IsLabelling G label) (label' : Sym2 C' → Option ι)
    (n : ℕ) : ∀ (m : ℕ) (v x : C) (v' x' : C') (z : C),
    (label s(v, x)).isSome → (z = v ∨ z = x ∨ sbtw v z x) → depth label v x z < n →
    depth label v x z < m →
    developAux label label' n v x v' x' z = developAux label label' m v x v' x' z := by
  induction n with
  | zero => intro m v x v' x' z _ _ hn _; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro m v x v' x' z he hz hn hm
    have hvx : v ≠ x := hT.ne he
    rcases hz with rfl | rfl | hz
    · rw [developAux_left, developAux_left]
    · rw [developAux_right _ _ _ hvx, developAux_right _ _ _ hvx]
    · obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hzv : z ≠ v := by rintro rfl; exact sbtw_irrefl_left hz
      have hzx : z ≠ x := by rintro rfl; exact sbtw_irrefl_right hz
      have hw : IsCorner label x v (apex label v x) := by
        obtain ⟨w, hw⟩ := hT.exists_isCorner_beyond he hz
        rw [hT.apex_eq hw]
        exact hw
      simp only [developAux, if_neg hzv, if_neg hzx]
      generalize apex label v x = w at hw ⊢
      have h0 : sbtw v w x := hw.1.cyclic_left
      rcases sbtw_or_eq_or_sbtw_of_sbtw w hz with h | rfl | h
      · rw [if_pos h, if_pos h]
        have hd := hT.depth_lt_left hw h
        exact ih m v w v' _ z hw.2.2.1 (Or.inr (Or.inr h)) (by omega) (by omega)
      · rw [if_neg sbtw_irrefl_right, if_neg sbtw_irrefl_right, developAux_left, developAux_left]
      · rw [if_neg (not_sbtw_of_sbtw_right h0 h), if_neg (not_sbtw_of_sbtw_right h0 h)]
        have hd := hT.depth_lt_right hw h
        exact ih m w x _ x' z hw.2.2.2 (Or.inr (Or.inr h)) (by omega) (by omega)

/-- The developing map beyond `(v, x)` is, between `v` and the third vertex `w` of the face
beyond `(v, x)`, the developing map beyond `(v, w)`. -/
theorem develop_of_sbtw_left (hT : IsLabelling G label) (hT' : IsLabelling G' label')
    {v x w z : C} {v' x' w' : C'} (hw : IsCorner label x v w) (hw' : IsCorner label' x' v' w')
    (hz : sbtw v z w) : develop label label' v x v' x' z = develop label label' v w v' w' z := by
  have h0 : sbtw v w x := hw.1.cyclic_left
  have hzx : sbtw v z x := sbtw_of_sbtw_left h0 hz
  have hzv : z ≠ v := by rintro rfl; exact sbtw_irrefl_left hz
  have hzx' : z ≠ x := by rintro rfl; exact sbtw_irrefl_right hzx
  have hd := hT.depth_lt_left hw hz
  rw [develop, developAux, if_neg hzv, if_neg hzx', hT.apex_eq hw, hT'.apex_eq hw', if_pos hz,
    develop]
  exact hT.developAux_eq_of_depth_lt label' _ _ v w v' w' z hw.2.2.1 (Or.inr (Or.inr hz))
    (by omega) (by omega)

/-- The developing map beyond `(v, x)` is, between the third vertex `w` of the face beyond
`(v, x)` and `x`, the developing map beyond `(w, x)`. -/
theorem develop_of_sbtw_right (hT : IsLabelling G label) (hT' : IsLabelling G' label')
    {v x w z : C} {v' x' w' : C'} (hw : IsCorner label x v w) (hw' : IsCorner label' x' v' w')
    (hz : sbtw w z x) : develop label label' v x v' x' z = develop label label' w x w' x' z := by
  have h0 : sbtw v w x := hw.1.cyclic_left
  have hzx : sbtw v z x := sbtw_of_sbtw_right h0 hz
  have hzv : z ≠ v := by rintro rfl; exact sbtw_irrefl_left hzx
  have hzx' : z ≠ x := by rintro rfl; exact sbtw_irrefl_right hz
  have hd := hT.depth_lt_right hw hz
  rw [develop, developAux, if_neg hzv, if_neg hzx', hT.apex_eq hw, hT'.apex_eq hw',
    if_neg (not_sbtw_of_sbtw_right h0 hz), develop]
  exact hT.developAux_eq_of_depth_lt label' _ _ w x w' x' z hw.2.2.2 (Or.inr (Or.inr hz))
    (by omega) (by omega)

/-- The developing map sends the third vertex of the face beyond `(v, x)` to the third vertex
of the face beyond `(v', x')`. -/
theorem develop_apex (hT : IsLabelling G label) (hT' : IsLabelling G' label') {v x w : C}
    {v' x' w' : C'} (hw : IsCorner label x v w) (hw' : IsCorner label' x' v' w') :
    develop label label' v x v' x' w = w' := by
  have h0 : sbtw v w x := hw.1.cyclic_left
  have hzv : w ≠ v := by rintro rfl; exact sbtw_irrefl_left h0
  have hzx : w ≠ x := by rintro rfl; exact sbtw_irrefl_right h0
  rw [develop, developAux, if_neg hzv, if_neg hzx, hT.apex_eq hw, hT'.apex_eq hw',
    if_neg sbtw_irrefl_right, developAux_left]

/-- The developing map beyond `(v, x)` is, on the closed arc from `v` to the third vertex `w` of
the face beyond `(v, x)`, the developing map beyond `(v, w)`. -/
theorem develop_of_mem_left (hT : IsLabelling G label) (hT' : IsLabelling G' label')
    {v x w z : C} {v' x' w' : C'} (hw : IsCorner label x v w) (hw' : IsCorner label' x' v' w')
    (hz : z = v ∨ z = w ∨ sbtw v z w) :
    develop label label' v x v' x' z = develop label label' v w v' w' z := by
  rcases hz with rfl | rfl | hz
  · rw [develop_left, develop_left]
  · rw [hT.develop_apex hT' hw hw', develop_right _ _ (isCorner_next hw).ne_fst_snd]
  · exact hT.develop_of_sbtw_left hT' hw hw' hz

/-- The developing map beyond `(v, x)` is, on the closed arc from the third vertex `w` of the
face beyond `(v, x)` to `x`, the developing map beyond `(w, x)`. -/
theorem develop_of_mem_right (hT : IsLabelling G label) (hT' : IsLabelling G' label')
    {v x w z : C} {v' x' w' : C'} (hw : IsCorner label x v w) (hw' : IsCorner label' x' v' w')
    (hz : z = w ∨ z = x ∨ sbtw w z x) :
    develop label label' v x v' x' z = develop label label' w x w' x' z := by
  rcases hz with rfl | rfl | hz
  · rw [hT.develop_apex hT' hw hw', develop_left]
  · rw [develop_right _ _ hw.ne_fst_snd.symm, develop_right _ _ hw.ne_fst_thd.symm]
  · exact hT.develop_of_sbtw_right hT' hw hw' hz

/-- **The developing map is unique.**  A map of the cusps of a lifted triangulation to the cusps
of another that sends corners to corners is, on the arc beyond a directed edge `(v, x)`, the
developing map beyond `(v, x)` and the images of `v` and `x`. -/
theorem eq_develop_of_forall_isCorner (hT : IsLabelling G label) (hT' : IsLabelling G' label')
    {h : C → C'} (hh : ∀ a b c, IsCorner label a b c → IsCorner label' (h a) (h b) (h c))
    (v x z : C) (he : (label s(v, x)).isSome) (hz : z = v ∨ z = x ∨ sbtw v z x) :
    h z = develop label label' v x (h v) (h x) z := by
  induction hN : depth label v x z using Nat.strong_induction_on generalizing v x z with
  | _ N ih =>
    rcases hz with rfl | rfl | hz
    · rw [develop_left]
    · rw [develop_right _ _ (hT.ne he)]
    · obtain ⟨w, hw⟩ := hT.exists_isCorner_beyond he hz
      have hw' : IsCorner label' (h x) (h v) (h w) := hh x v w hw
      have h0 : sbtw v w x := hw.1.cyclic_left
      rcases sbtw_or_eq_or_sbtw_of_sbtw w hz with hzw | rfl | hzw
      · rw [hT.develop_of_sbtw_left hT' hw hw' hzw]
        exact ih _ (hN ▸ hT.depth_lt_left hw hzw) v w z hw.2.2.1 (Or.inr (Or.inr hzw)) rfl
      · rw [hT.develop_apex hT' hw hw']
      · rw [hT.develop_of_sbtw_right hT' hw hw' hzw]
        exact ih _ (hN ▸ hT.depth_lt_right hw hzw) w x z hw.2.2.2 (Or.inr (Or.inr hzw)) rfl

/-- Two maps of the cusps of a lifted triangulation to the cusps of another that send corners to
corners and agree at the two ends of an edge are equal. -/
theorem eq_of_forall_isCorner (hT : IsLabelling G label) (hT' : IsLabelling G' label')
    {h₁ h₂ : C → C'}
    (hh₁ : ∀ a b c, IsCorner label a b c → IsCorner label' (h₁ a) (h₁ b) (h₁ c))
    (hh₂ : ∀ a b c, IsCorner label a b c → IsCorner label' (h₂ a) (h₂ b) (h₂ c)) {v x : C}
    (he : (label s(v, x)).isSome) (hv : h₁ v = h₂ v) (hx : h₁ x = h₂ x) : h₁ = h₂ := by
  funext z
  have hvx : v ≠ x := hT.ne he
  by_cases hz : sbtw v z x
  · rw [hT.eq_develop_of_forall_isCorner hT' hh₁ v x z he (Or.inr (Or.inr hz)),
      hT.eq_develop_of_forall_isCorner hT' hh₂ v x z he (Or.inr (Or.inr hz)), hv, hx]
  · have hz' : z = x ∨ z = v ∨ sbtw x z v := by
      by_cases h1 : z = x
      · exact Or.inl h1
      by_cases h2 : z = v
      · exact Or.inr (Or.inl h2)
      rcases sbtw_or_sbtw (Ne.symm h2) hvx (fun h => h1 h) with h | h
      · exact absurd h hz
      · exact Or.inr (Or.inr h.cyclic_left)
    have he' : (label s(x, v)).isSome := by rwa [Sym2.eq_swap]
    rw [hT.eq_develop_of_forall_isCorner hT' hh₁ x v z he' hz',
      hT.eq_develop_of_forall_isCorner hT' hh₂ x v z he' hz', hv, hx]

end IsLabelling

end Develop

/-! ### Corner maps and matched directed edges -/

section Matched

variable {G' : Type*} {C' : Type*} [Group G'] [CircularOrder C'] [MulAction G' C']
  {label : Sym2 C → Option ι} {label' : Sym2 C' → Option ι} {n : ℕ} {side : Fin n → Fin 3 → ι}
  {π : C × C × C → Fin n × Fin 3} {π' : C' × C' × C' → Fin n × Fin 3}

/-- Crossing a side in two lifts of the same triangles.  Let `a b c` and `b a d` be the corners
of the first lift on the two sides of the edge `{a, b}`, and let `a' b' c'` be a corner of the
second lift over the same corner of the triangles as `a b c`.  Then the second lift has a corner
`b' a' d'` on the other side of `{a', b'}`, over the same corner of the triangles as `b a d`. -/
theorem IsCornerMap.exists_isCorner_across [IsFareyAction G C] [IsFareyAction G' C']
    (hT' : IsLabelling G' label') (hπ : IsCornerMap G label side π)
    (hπ' : IsCornerMap G' label' side π') {a b c d : C} {a' b' c' : C'}
    (h : IsCorner label a b c) (hd : IsCorner label b a d) (h' : IsCorner label' a' b' c')
    (he : π' (a', b', c') = π (a, b, c)) :
    ∃ d', IsCorner label' b' a' d' ∧ π' (b', a', d') = π (b, a, d) := by
  obtain ⟨u', v', w', hp', hπp'⟩ := hπ'.surj (π (b, a, d))
  have hl : label' s(u', v') = label' s(a', b') := by
    rw [hπ'.label_eq u' v' w' hp', hπp', ← hπ.label_eq b a d hd, Sym2.eq_swap,
      hπ.label_eq a b c h, ← he, ← hπ'.label_eq a' b' c' h']
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h'.2.1
  obtain ⟨g', hg'⟩ := hT'.exists_smul_eq s(u', v') s(a', b') i (hl.trans hi) hi
  have hc' : IsCorner label' (g' • u') (g' • v') (g' • w') := isCorner_smul hT'.label_smul g' hp'
  have hπg : π' (g' • u', g' • v', g' • w') = π (b, a, d) := by
    rw [← hπp']
    exact ((hπ'.eq_iff u' v' w' _ _ _ hp' hc').mpr ⟨g', rfl⟩).symm
  rw [Sym2.map_mk, Sym2.eq_iff] at hg'
  rcases hg' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exfalso
    rw [h1, h2] at hc' hπg
    have hw : g' • w' = c' := IsCorner.unique hT'.not_crosses hc' h'
    rw [hw, he] at hπg
    obtain ⟨g, hg⟩ := (hπ.eq_iff a b c b a d h hd).mp hπg
    have hga : g • a = b := congrArg Prod.fst hg
    have hgb : g • b = a := congrArg (fun p : C × C × C => p.2.1) hg
    have hg1 : g = 1 := by
      refine eq_one_of_map_smul_eq (s := s(a, b)) (by simpa using h.ne_fst_snd) ?_
      rw [Sym2.map_mk, hga, hgb, Sym2.eq_swap]
    rw [hg1, one_smul] at hga
    exact h.ne_fst_snd hga
  · rw [h1, h2] at hc' hπg
    exact ⟨g' • w', hc', hπg⟩

/-- The directed edge `(v, x)` of a lift and the directed edge `(v', x')` of another lift are
*matched* by the maps of corners `π` and `π'`: if the first lift has a face `x v w` beyond
`(v, x)`, then the second has a face `x' v' w'` beyond `(v', x')`, and the corners `x v w` and
`x' v' w'` lie over the same corner of the triangles. -/
def Matched (label : Sym2 C → Option ι) (label' : Sym2 C' → Option ι)
    (π : C × C × C → Fin n × Fin 3) (π' : C' × C' × C' → Fin n × Fin 3) (v x : C) (v' x' : C') :
    Prop :=
  (label s(v, x)).isSome ∧ (label' s(v', x')).isSome ∧
    ∀ w, IsCorner label x v w → ∃ w', IsCorner label' x' v' w' ∧ π' (x', v', w') = π (x, v, w)

/-- The first sides of two corners over the same corner of the triangles are matched. -/
theorem IsCornerMap.matched [IsFareyAction G C] [IsFareyAction G' C']
    (hT' : IsLabelling G' label') (hπ : IsCornerMap G label side π)
    (hπ' : IsCornerMap G' label' side π') {a b c : C} {a' b' c' : C'}
    (h : IsCorner label a b c) (h' : IsCorner label' a' b' c')
    (he : π' (a', b', c') = π (a, b, c)) : Matched label label' π π' a b a' b' :=
  ⟨h.2.1, h'.2.1, fun _ hd => hπ.exists_isCorner_across hT' hπ' h hd h' he⟩

/-- The first sides, reversed, of two corners over the same corner of the triangles are
matched. -/
theorem IsLabelling.matched_swap (hT : IsLabelling G label) {a b c : C} {a' b' c' : C'}
    (h : IsCorner label a b c) (h' : IsCorner label' a' b' c')
    (he : π' (a', b', c') = π (a, b, c)) : Matched label label' π π' b a b' a' := by
  refine ⟨by rw [Sym2.eq_swap]; exact h.2.1, by rw [Sym2.eq_swap]; exact h'.2.1,
    fun w hw => ⟨c', h', ?_⟩⟩
  rw [he, IsCorner.unique hT.not_crosses hw h]

/-- The next corners of two corners over the same corner of the triangles lie over the same
corner of the triangles. -/
theorem IsCornerMap.rotate_eq (hπ : IsCornerMap G label side π)
    (hπ' : IsCornerMap G' label' side π') {a b c : C} {a' b' c' : C'}
    (h : IsCorner label a b c) (h' : IsCorner label' a' b' c')
    (he : π' (a', b', c') = π (a, b, c)) : π' (b', c', a') = π (b, c, a) := by
  rw [hπ'.rotate a' b' c' h', hπ.rotate a b c h, he]

variable [IsFareyAction G C] [IsFareyAction G' C']

/-- The two other sides of the face beyond a matched directed edge are matched. -/
theorem Matched.sides (hT' : IsLabelling G' label') (hπ : IsCornerMap G label side π)
    (hπ' : IsCornerMap G' label' side π') {v x w : C} {v' x' w' : C'}
    (hw : IsCorner label x v w) (hw' : IsCorner label' x' v' w')
    (he : π' (x', v', w') = π (x, v, w)) :
    Matched label label' π π' v w v' w' ∧ Matched label label' π π' w x w' x' := by
  have h1 := hπ.rotate_eq hπ' hw hw' he
  have h2 := hπ.rotate_eq hπ' (isCorner_next hw) (isCorner_next hw') h1
  exact ⟨hπ.matched hT' hπ' (isCorner_next hw) (isCorner_next hw') h1,
    hπ.matched hT' hπ' (isCorner_next (isCorner_next hw)) (isCorner_next (isCorner_next hw')) h2⟩

/-- The developing map beyond a matched directed edge sends the cusps between its ends to cusps
between the ends of the other directed edge. -/
theorem Matched.sbtw_develop (hT : IsLabelling G label) (hT' : IsLabelling G' label')
    (hπ : IsCornerMap G label side π) (hπ' : IsCornerMap G' label' side π') (v x : C)
    (v' x' : C') (z : C) (hM : Matched label label' π π' v x v' x') (hz : sbtw v z x) :
    sbtw v' (develop label label' v x v' x' z) x' := by
  induction hN : depth label v x z using Nat.strong_induction_on generalizing v x v' x' z with
  | _ N ih =>
    obtain ⟨w, hw⟩ := hT.exists_isCorner_beyond hM.1 hz
    obtain ⟨w', hw', hπw⟩ := hM.2.2 w hw
    obtain ⟨hM1, hM2⟩ := Matched.sides hT' hπ hπ' hw hw' hπw
    have h0 : sbtw v w x := hw.1.cyclic_left
    have h0' : sbtw v' w' x' := hw'.1.cyclic_left
    rcases sbtw_or_eq_or_sbtw_of_sbtw w hz with hzw | rfl | hzw
    · rw [hT.develop_of_sbtw_left hT' hw hw' hzw]
      exact sbtw_of_sbtw_left h0'
        (ih _ (hN ▸ hT.depth_lt_left hw hzw) v w v' w' z hM1 hzw rfl)
    · rw [hT.develop_apex hT' hw hw']
      exact h0'
    · rw [hT.develop_of_sbtw_right hT' hw hw' hzw]
      exact sbtw_of_sbtw_right h0'
        (ih _ (hN ▸ hT.depth_lt_right hw hzw) w x w' x' z hM2 hzw rfl)

/-- The developing map beyond a matched directed edge preserves the order of the cusps between
its ends. -/
theorem Matched.sbtw_develop_develop (hT : IsLabelling G label) (hT' : IsLabelling G' label')
    (hπ : IsCornerMap G label side π) (hπ' : IsCornerMap G' label' side π') (v x : C)
    (v' x' : C') (a b : C) (hM : Matched label label' π π' v x v' x') (ha : sbtw v a b)
    (hb : sbtw v b x) :
    sbtw v' (develop label label' v x v' x' a) (develop label label' v x v' x' b) := by
  induction hN : depth label v x a using Nat.strong_induction_on generalizing v x v' x' a b with
  | _ N ih =>
    obtain ⟨w, hw⟩ := hT.exists_isCorner_beyond hM.1 hb
    obtain ⟨w', hw', hπw⟩ := hM.2.2 w hw
    obtain ⟨hM1, hM2⟩ := Matched.sides hT' hπ hπ' hw hw' hπw
    have h0 : sbtw v w x := hw.1.cyclic_left
    have h0' : sbtw v' w' x' := hw'.1.cyclic_left
    rcases arc_position h0 ha hb with ⟨h1, h2⟩ | ⟨h1, rfl⟩ | ⟨h1, h2⟩ | ⟨rfl, h2⟩ | ⟨h1, h2⟩
    · rw [hT.develop_of_sbtw_left hT' hw hw' h1, hT.develop_of_sbtw_left hT' hw hw' h2]
      exact ih _ (hN ▸ hT.depth_lt_left hw h1) v w v' w' a b hM1 ha h2 rfl
    · rw [hT.develop_of_sbtw_left hT' hw hw' h1, hT.develop_apex hT' hw hw']
      exact hM1.sbtw_develop hT hT' hπ hπ' v b v' w' a h1
    · rw [hT.develop_of_sbtw_left hT' hw hw' h1, hT.develop_of_sbtw_right hT' hw hw' h2]
      exact sbtw_of_sbtw_of_sbtw h0' (hM1.sbtw_develop hT hT' hπ hπ' v w v' w' a h1)
        (hM2.sbtw_develop hT hT' hπ hπ' w x w' x' b h2)
    · rw [hT.develop_apex hT' hw hw', hT.develop_of_sbtw_right hT' hw hw' h2]
      exact sbtw_mid_of_sbtw_right h0' (hM2.sbtw_develop hT hT' hπ hπ' a x w' x' b h2)
    · have h3 : sbtw w a x := sbtw_of_sbtw_left h2 h1
      rw [hT.develop_of_sbtw_right hT' hw hw' h3, hT.develop_of_sbtw_right hT' hw hw' h2]
      exact sbtw_of_sbtw_right_right h0'
        (ih _ (hN ▸ hT.depth_lt_right hw h3) w x w' x' a b hM2 h1 h2 rfl)
        (hM2.sbtw_develop hT hT' hπ hπ' w x w' x' b h2)

/-- The developing map beyond a matched directed edge sends the corners with their three cusps
on the closed arc between the ends of the edge to corners, over the same corner of the
triangles. -/
theorem Matched.isCorner_develop (hT : IsLabelling G label) (hT' : IsLabelling G' label')
    (hπ : IsCornerMap G label side π) (hπ' : IsCornerMap G' label' side π') (v x : C)
    (v' x' : C') (a b c : C) (hM : Matched label label' π π' v x v' x')
    (h : IsCorner label a b c) (ha : a = v ∨ a = x ∨ sbtw v a x)
    (hb : b = v ∨ b = x ∨ sbtw v b x) (hc : c = v ∨ c = x ∨ sbtw v c x) :
    IsCorner label' (develop label label' v x v' x' a) (develop label label' v x v' x' b)
        (develop label label' v x v' x' c) ∧
      π' (develop label label' v x v' x' a, develop label label' v x v' x' b,
        develop label label' v x v' x' c) = π (a, b, c) := by
  induction hN : depth label v x a + depth label v x b + depth label v x c
    using Nat.strong_induction_on generalizing v x v' x' a b c with
  | _ N ih =>
    obtain ⟨z, hz⟩ : ∃ z, sbtw v z x := by
      have n1 := h.ne_fst_snd
      have n2 := h.ne_snd_thd
      have n3 := h.ne_fst_thd
      by_contra hno
      push Not at hno
      have m1 := hno a
      have m2 := hno b
      have m3 := hno c
      grind
    obtain ⟨w, hw⟩ := hT.exists_isCorner_beyond hM.1 hz
    obtain ⟨w', hw', hπw⟩ := hM.2.2 w hw
    obtain ⟨hM1, hM2⟩ := Matched.sides hT' hπ hπ' hw hw' hπw
    have hvx : v ≠ x := hT.ne hM.1
    rcases hT.isCorner_trichotomy hw h ha hb hc with ⟨ha1, hb1, hc1, hs⟩ | ⟨ha1, hb1, hc1, hs⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [hT.develop_of_mem_left hT' hw hw' ha1, hT.develop_of_mem_left hT' hw hw' hb1,
        hT.develop_of_mem_left hT' hw hw' hc1]
      have d1 := hT.depth_le_left hw ha1
      have d2 := hT.depth_le_left hw hb1
      have d3 := hT.depth_le_left hw hc1
      have d4 : depth label v w a + depth label v w b + depth label v w c < N := by
        rcases hs with hs | hs | hs <;> have := hT.depth_lt_left hw hs <;> omega
      exact ih _ d4 v w v' w' a b c hM1 h ha1 hb1 hc1 rfl
    · rw [hT.develop_of_mem_right hT' hw hw' ha1, hT.develop_of_mem_right hT' hw hw' hb1,
        hT.develop_of_mem_right hT' hw hw' hc1]
      have d1 := hT.depth_le_right hw ha1
      have d2 := hT.depth_le_right hw hb1
      have d3 := hT.depth_le_right hw hc1
      have d4 : depth label w x a + depth label w x b + depth label w x c < N := by
        rcases hs with hs | hs | hs <;> have := hT.depth_lt_right hw hs <;> omega
      exact ih _ d4 w x w' x' a b c hM2 h ha1 hb1 hc1 rfl
    · rw [develop_right _ _ hvx, develop_left, hT.develop_apex hT' hw hw']
      exact ⟨hw', hπw⟩
    · rw [develop_left, hT.develop_apex hT' hw hw', develop_right _ _ hvx]
      exact ⟨isCorner_next hw', hπ.rotate_eq hπ' hw hw' hπw⟩
    · rw [hT.develop_apex hT' hw hw', develop_right _ _ hvx, develop_left]
      exact ⟨isCorner_next (isCorner_next hw'),
        hπ.rotate_eq hπ' (isCorner_next hw) (isCorner_next hw')
          (hπ.rotate_eq hπ' hw hw' hπw)⟩

end Matched

/-! ### The developing map on the two sides of an edge -/

section DevelopFrom

variable {G' : Type*} {C' : Type*} [Group G'] [CircularOrder C'] [MulAction G' C']

open Classical in
/-- The developing map on the two sides of the edge `{v, x}` of a lifted triangulation: the
developing map beyond `(v, x)` between `v` and `x`, and the developing map beyond `(x, v)`
elsewhere. -/
noncomputable def developFrom (label : Sym2 C → Option ι) (label' : Sym2 C' → Option ι) (v x : C)
    (v' x' : C') (z : C) : C' :=
  if sbtw v z x then develop label label' v x v' x' z else develop label label' x v x' v' z

/-- The developing map sends the first end of the edge to the first end. -/
theorem developFrom_left (label : Sym2 C → Option ι) (label' : Sym2 C' → Option ι) {v x : C}
    (h : v ≠ x) (v' x' : C') : developFrom label label' v x v' x' v = v' := by
  rw [developFrom, if_neg sbtw_irrefl_left, develop_right _ _ h.symm]

/-- The developing map sends the second end of the edge to the second end. -/
theorem developFrom_right (label : Sym2 C → Option ι) (label' : Sym2 C' → Option ι) (v x : C)
    (v' x' : C') : developFrom label label' v x v' x' x = x' := by
  rw [developFrom, if_neg sbtw_irrefl_right, develop_left]

/-- On the closed arc from `v` to `x` the developing map on the two sides of `{v, x}` is the
developing map beyond `(v, x)`. -/
theorem developFrom_of_mem (label : Sym2 C → Option ι) (label' : Sym2 C' → Option ι) {v x : C}
    (h : v ≠ x) (v' x' : C') {z : C} (hz : z = v ∨ z = x ∨ sbtw v z x) :
    developFrom label label' v x v' x' z = develop label label' v x v' x' z := by
  rcases hz with rfl | rfl | hz
  · rw [developFrom_left _ _ h, develop_left]
  · rw [developFrom_right, develop_right _ _ h]
  · rw [developFrom, if_pos hz]

/-- On the closed arc from `x` to `v` the developing map on the two sides of `{v, x}` is the
developing map beyond `(x, v)`. -/
theorem developFrom_of_mem_swap (label : Sym2 C → Option ι) (label' : Sym2 C' → Option ι)
    {v x : C} (h : v ≠ x) (v' x' : C') {z : C} (hz : z = x ∨ z = v ∨ sbtw x z v) :
    developFrom label label' v x v' x' z = develop label label' x v x' v' z := by
  rcases hz with rfl | rfl | hz
  · rw [developFrom_right, develop_left]
  · rw [developFrom_left _ _ h, develop_right _ _ h.symm]
  · rw [developFrom, if_neg (sbtw_asymm hz)]

variable {label : Sym2 C → Option ι} {label' : Sym2 C' → Option ι} {n : ℕ}
  {side : Fin n → Fin 3 → ι} {π : C × C × C → Fin n × Fin 3}
  {π' : C' × C' × C' → Fin n × Fin 3} [IsFareyAction G C] [IsFareyAction G' C']

/-- **The developing map sends corners to corners.**  Let `v x y` and `v' x' y'` be corners of
two lifts over the same corner of the triangles.  The developing map on the two sides of
`{v, x}` sends every corner of the first lift to a corner of the second, over the same corner of
the triangles. -/
theorem IsCornerMap.isCorner_developFrom (hT : IsLabelling G label)
    (hT' : IsLabelling G' label') (hπ : IsCornerMap G label side π)
    (hπ' : IsCornerMap G' label' side π') {v x y : C} {v' x' y' : C'}
    (h₀ : IsCorner label v x y) (h₀' : IsCorner label' v' x' y')
    (he : π' (v', x', y') = π (v, x, y)) {a b c : C} (h : IsCorner label a b c) :
    IsCorner label' (developFrom label label' v x v' x' a) (developFrom label label' v x v' x' b)
        (developFrom label label' v x v' x' c) ∧
      π' (developFrom label label' v x v' x' a, developFrom label label' v x v' x' b,
        developFrom label label' v x v' x' c) = π (a, b, c) := by
  have hvx : v ≠ x := h₀.ne_fst_snd
  rcases hT.isCorner_dichotomy h₀.2.1 h with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · rw [developFrom_of_mem _ _ hvx _ _ ha, developFrom_of_mem _ _ hvx _ _ hb,
      developFrom_of_mem _ _ hvx _ _ hc]
    exact (hπ.matched hT' hπ' h₀ h₀' he).isCorner_develop hT hT' hπ hπ' v x v' x' a b c h ha hb hc
  · rw [developFrom_of_mem_swap _ _ hvx _ _ ha, developFrom_of_mem_swap _ _ hvx _ _ hb,
      developFrom_of_mem_swap _ _ hvx _ _ hc]
    exact (hT.matched_swap h₀ h₀' he).isCorner_develop hT hT' hπ hπ' x v x' v' a b c h ha hb hc

/-- **The developing map preserves the cyclic order.** -/
theorem IsCornerMap.sbtw_developFrom (hT : IsLabelling G label) (hT' : IsLabelling G' label')
    (hπ : IsCornerMap G label side π) (hπ' : IsCornerMap G' label' side π') {v x y : C}
    {v' x' y' : C'} (h₀ : IsCorner label v x y) (h₀' : IsCorner label' v' x' y')
    (he : π' (v', x', y') = π (v, x, y)) {a b c : C} (h : sbtw a b c) :
    sbtw (developFrom label label' v x v' x' a) (developFrom label label' v x v' x' b)
      (developFrom label label' v x v' x' c) := by
  have hvx : v ≠ x := h₀.ne_fst_snd
  have hM₁ : Matched label label' π π' v x v' x' := hπ.matched hT' hπ' h₀ h₀' he
  have hM₂ : Matched label label' π π' x v x' v' := hT.matched_swap h₀ h₀' he
  have e1 : developFrom label label' v x v' x' v = v' := developFrom_left _ _ hvx _ _
  have e2 : developFrom label label' v x v' x' x = x' := developFrom_right _ _ _ _ _ _
  refine sbtw_map_of_arcs hvx ?_ ?_ ?_ ?_ ?_ h
  · rw [e1, e2]
    exact h₀'.ne_fst_snd
  · intro z hz
    rw [e1, e2, developFrom, if_pos hz]
    exact hM₁.sbtw_develop hT hT' hπ hπ' v x v' x' z hz
  · intro z hz
    rw [e1, e2, developFrom, if_neg (sbtw_asymm hz)]
    exact hM₂.sbtw_develop hT hT' hπ hπ' x v x' v' z hz
  · intro p q hp hq
    rw [e1, developFrom, if_pos (sbtw_of_sbtw_left hq hp), developFrom, if_pos hq]
    exact hM₁.sbtw_develop_develop hT hT' hπ hπ' v x v' x' p q hp hq
  · intro p q hp hq
    rw [e2, developFrom, if_neg (sbtw_asymm (sbtw_of_sbtw_left hq hp)), developFrom,
      if_neg (sbtw_asymm hq)]
    exact hM₂.sbtw_develop_develop hT hT' hπ hπ' x v x' v' p q hp hq

end DevelopFrom

/-! ### Two lifts of the same triangles are isomorphic -/

section Unique

variable {G' : Type*} {C' : Type*} [Group G'] [CircularOrder C'] [MulAction G' C']
  {label : Sym2 C → Option ι} {label' : Sym2 C' → Option ι} {n : ℕ} {side : Fin n → Fin 3 → ι}
  {π : C × C × C → Fin n × Fin 3} {π' : C' × C' × C' → Fin n × Fin 3}

/-- The action of the group on the cusps of a lifted triangulation is faithful. -/
theorem IsLabelling.eq_of_forall_smul_eq [IsFareyAction G C] (hT : IsLabelling G label)
    {g₁ g₂ : G} (h : ∀ z : C, g₁ • z = g₂ • z) : g₁ = g₂ := by
  obtain ⟨a, b, -, hab, -, -⟩ := hT.exists_three
  have h1 : g₂⁻¹ * g₁ = 1 := by
    refine IsFareyAction.eq_one_of_smul_eq _ a b hab ?_ ?_
    · rw [mul_smul, h a, inv_smul_smul]
    · rw [mul_smul, h b, inv_smul_smul]
  rw [inv_mul_eq_one] at h1
  exact h1.symm

/-- A map of the cusps of a lift to the cusps of another lift of the same triangles, compatible
with the maps of corners, respects the indices of the pairs with an index. -/
theorem IsCornerMap.label_map (hT : IsLabelling G label) (hπ : IsCornerMap G label side π)
    (hπ' : IsCornerMap G' label' side π') {f : C → C'}
    (hf : ∀ a b c, IsCorner label a b c →
      IsCorner label' (f a) (f b) (f c) ∧ π' (f a, f b, f c) = π (a, b, c)) {a b : C}
    (he : (label s(a, b)).isSome) : label' s(f a, f b) = label s(a, b) := by
  obtain ⟨z, hz | hz⟩ := hT.exists_isCorner_of_isSome he
  · rw [hπ.label_eq a b z hz, hπ'.label_eq _ _ _ (hf a b z hz).1, (hf a b z hz).2]
  · rw [Sym2.eq_swap, Sym2.eq_swap (a := a), hπ.label_eq b a z hz,
      hπ'.label_eq _ _ _ (hf b a z hz).1, (hf b a z hz).2]

variable [IsFareyAction G C] [IsFareyAction G' C']

/-- A map of the cusps of a lift to the cusps of another lift of the same triangles, compatible
with the maps of corners, is compatible with the actions of the groups: every element of the
first group acts through it as an element of the second group. -/
theorem IsCornerMap.exists_smul_eq (hT : IsLabelling G label) (hT' : IsLabelling G' label')
    (hπ : IsCornerMap G label side π) (hπ' : IsCornerMap G' label' side π') {f : C → C'}
    (hf : ∀ a b c, IsCorner label a b c →
      IsCorner label' (f a) (f b) (f c) ∧ π' (f a, f b, f c) = π (a, b, c)) (g : G) :
    ∃ g' : G', ∀ z, f (g • z) = g' • f z := by
  obtain ⟨v, x, y, h₀⟩ := hT.exists_isCorner
  have hg : IsCorner label (g • v) (g • x) (g • y) := isCorner_smul hT.label_smul g h₀
  have e1 : π (g • v, g • x, g • y) = π (v, x, y) :=
    ((hπ.eq_iff v x y _ _ _ h₀ hg).mpr ⟨g, rfl⟩).symm
  have e2 : π' (f v, f x, f y) = π' (f (g • v), f (g • x), f (g • y)) := by
    rw [(hf v x y h₀).2, (hf _ _ _ hg).2, e1]
  obtain ⟨g', hg'⟩ := (hπ'.eq_iff _ _ _ _ _ _ (hf v x y h₀).1 (hf _ _ _ hg).1).mp e2
  refine ⟨g', fun z => ?_⟩
  have key : (fun z => f (g • z)) = fun z => g' • f z := by
    refine hT.eq_of_forall_isCorner hT' (fun a b c h => ?_) (fun a b c h => ?_) h₀.2.1 ?_ ?_
    · exact (hf _ _ _ (isCorner_smul hT.label_smul g h)).1
    · exact isCorner_smul hT'.label_smul g' (hf a b c h).1
    · exact (congrArg Prod.fst hg').symm
    · exact (congrArg (fun p : C' × C' × C' => p.2.1) hg').symm
  exact congrFun key z

/-- **The lift of an ideal triangulation is unique.**  Let `label` and `label'` be two lifts of
the same triangles: labellings of the pairs of cusps of two cyclically ordered sets `C` and `C'`
with actions of groups `G` and `G'`, with the laws of the lifted edges of an ideal
triangulation, and with maps `π` and `π'` of their corners onto the corners of the same
triangles, with the same table `side` of indices of the sides, which have the four properties of
the map of corners of a lift.  Then there are an isomorphism `φ` of `G` onto `G'` and a
bijection `f` of `C` onto `C'` such that `f (g • z) = φ g • f z`, such that `f` preserves the
cyclic order in both directions and the indices of the pairs, and such that `f` sends every
corner to a corner over the same corner of the triangles. -/
theorem exists_equiv_of_isCornerMap (hT : IsLabelling G label) (hT' : IsLabelling G' label')
    (hπ : IsCornerMap G label side π) (hπ' : IsCornerMap G' label' side π') :
    ∃ (φ : G ≃* G') (f : C ≃ C'),
      (∀ (g : G) (z : C), f (g • z) = φ g • f z) ∧
      (∀ a b c : C, sbtw (f a) (f b) (f c) ↔ sbtw a b c) ∧
      (∀ s : Sym2 C, label' (Sym2.map f s) = label s) ∧
      ∀ v x y : C, IsCorner label v x y →
        IsCorner label' (f v) (f x) (f y) ∧ π' (f v, f x, f y) = π (v, x, y) := by
  obtain ⟨v, x, y, h₀⟩ := hT.exists_isCorner
  obtain ⟨v', x', y', h₀', he⟩ := hπ'.surj (π (v, x, y))
  have hvx : v ≠ x := h₀.ne_fst_snd
  have hvx' : v' ≠ x' := h₀'.ne_fst_snd
  set f : C → C' := developFrom label label' v x v' x' with hf_def
  set f' : C' → C := developFrom label' label v' x' v x with hf'_def
  have hf : ∀ a b c, IsCorner label a b c →
      IsCorner label' (f a) (f b) (f c) ∧ π' (f a, f b, f c) = π (a, b, c) :=
    fun a b c h => hπ.isCorner_developFrom hT hT' hπ' h₀ h₀' he h
  have hf' : ∀ a b c, IsCorner label' a b c →
      IsCorner label (f' a) (f' b) (f' c) ∧ π (f' a, f' b, f' c) = π' (a, b, c) :=
    fun a b c h => hπ'.isCorner_developFrom hT' hT hπ h₀' h₀ he.symm h
  have hs : ∀ a b c, sbtw a b c → sbtw (f a) (f b) (f c) :=
    fun a b c h => hπ.sbtw_developFrom hT hT' hπ' h₀ h₀' he h
  have hs' : ∀ a b c, sbtw a b c → sbtw (f' a) (f' b) (f' c) :=
    fun a b c h => hπ'.sbtw_developFrom hT' hT hπ h₀' h₀ he.symm h
  have fv : f v = v' := developFrom_left _ _ hvx _ _
  have fx : f x = x' := developFrom_right _ _ _ _ _ _
  have fv' : f' v' = v := developFrom_left _ _ hvx' _ _
  have fx' : f' x' = x := developFrom_right _ _ _ _ _ _
  have hl : ∀ z, f' (f z) = z := by
    have key : (fun z => f' (f z)) = fun z => z := by
      refine hT.eq_of_forall_isCorner hT (fun a b c h => (hf' _ _ _ (hf a b c h).1).1)
        (fun a b c h => h) h₀.2.1 ?_ ?_
      · simp only [fv, fv']
      · simp only [fx, fx']
    exact fun z => congrFun key z
  have hr : ∀ z, f (f' z) = z := by
    have key : (fun z => f (f' z)) = fun z => z := by
      refine hT'.eq_of_forall_isCorner hT' (fun a b c h => (hf _ _ _ (hf' a b c h).1).1)
        (fun a b c h => h) h₀'.2.1 ?_ ?_
      · simp only [fv, fv']
      · simp only [fx, fx']
    exact fun z => congrFun key z
  choose φ hφ using fun g => hπ.exists_smul_eq hT hT' hπ' hf g
  choose ψ hψ using fun g => hπ'.exists_smul_eq hT' hT hπ hf' g
  have hψφ : ∀ g, ψ (φ g) = g := by
    intro g
    refine hT.eq_of_forall_smul_eq (fun z => ?_)
    calc ψ (φ g) • z = ψ (φ g) • f' (f z) := by rw [hl]
      _ = f' (φ g • f z) := (hψ _ _).symm
      _ = f' (f (g • z)) := by rw [hφ]
      _ = g • z := hl _
  have hφψ : ∀ g, φ (ψ g) = g := by
    intro g
    refine hT'.eq_of_forall_smul_eq (fun z => ?_)
    calc φ (ψ g) • z = φ (ψ g) • f (f' z) := by rw [hr]
      _ = f (ψ g • f' z) := (hφ _ _).symm
      _ = f (f' (g • z)) := by rw [hψ]
      _ = g • z := hr _
  have hmul : ∀ g h, φ (g * h) = φ g * φ h := by
    intro g h
    refine hT'.eq_of_forall_smul_eq (fun z => ?_)
    calc φ (g * h) • z = φ (g * h) • f (f' z) := by rw [hr]
      _ = f ((g * h) • f' z) := (hφ _ _).symm
      _ = f (g • h • f' z) := by rw [mul_smul]
      _ = φ g • φ h • f (f' z) := by rw [hφ, hφ]
      _ = (φ g * φ h) • z := by rw [hr, mul_smul]
  refine ⟨{ toFun := φ, invFun := ψ, left_inv := hψφ, right_inv := hφψ, map_mul' := hmul },
    { toFun := f, invFun := f', left_inv := hl, right_inv := hr }, fun g z => hφ g z,
    fun a b c => ⟨fun h => ?_, hs a b c⟩, fun s => ?_, fun v x y h => hf v x y h⟩
  · have h' := hs' _ _ _ h
    simpa only [Equiv.coe_fn_mk, hl] using h'
  · induction s using Sym2.ind with
    | _ a b =>
      rw [Sym2.map_mk]
      by_cases he' : (label s(a, b)).isSome
      · exact hπ.label_map hT hπ' hf he'
      · rw [Option.not_isSome_iff_eq_none] at he'
        rw [he']
        by_contra hne
        have h1 : (label' s(f a, f b)).isSome := Option.isSome_iff_ne_none.mpr hne
        have h2 := hπ'.label_map hT' hπ hf' h1
        rw [hl, hl, he'] at h2
        rw [← h2] at h1
        exact absurd h1 (by simp)

end Unique

end IdealTriangulation

end FareySet
