import Canon.Lemmas.FareySet.CornerQuotient
import Canon.Lemmas.FareySet.FlipAdjacency
import Canon.Surface.IdealTriangulation
import Canon.Surface.IdealTriangulation.EdgeForm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The surface glued from an ideal triangulation on a Farey set

An ideal triangulation `T` on a Farey set `C` with group `G` (`FareySet.IdealTriangulation`)
records the lift to the universal cover of an ideal triangulation of a surface.  This file
recovers from `T` the combinatorics of the triangulation of the surface, in the form used by
`Surface.IdealTriangulation`: finitely many triangles whose sides are labelled by the edges, the
sides with the same label being glued.

A *corner* of the lifted triangulation is a triple `(v, x, y)` of cusps, in counterclockwise
order, that spans a face; it is the corner of that face at `v`, and `vx` is its first side.  The
group permutes the corners, and no element of the group rotates a face, so the passage to the
next corner of the same face, `(v, x, y) ↦ (x, y, v)`, is a fixed point free map of order three
on the set `T.CornerOrbit` of corners modulo the group.  When there are finitely many edges this
set is finite, because an edge is the first side of at most two corners modulo the group.  It is
therefore in bijection with `Fin n × Fin 3`, where `n` is the number of faces of the surface,
in such a way that the passage to the next corner is `(f, k) ↦ (f, k + 1)`; the label of the
first side of the corner `(f, k)` is the edge `side f k`.

## Main results

* `FareySet.IdealTriangulation.exists_surface_lift`: the labelling `side`, the ideal
  triangulation of the glued surface `Surface.IdealRealization side` that it defines, the map
  from the corners of the lifted triangulation onto the corners of the triangles, and the
  equality of the adjacency matrix of `T` with the edge form of `side`.
* `Surface.edgeForm_single_eq_ncard_sub`: the matrix of the edge form of a side labelling
  counts corners.
-/

namespace Surface

variable {F E : Type*} [Fintype F]

/-- The value of the edge form on the basis weights of two edges is the number of corners in
which the first edge comes first counterclockwise and the second edge second, minus the number
of corners in which they come in the other order.  The corner `(f, k)`, at the vertex `k` of
the triangle `f`, lies between the side `k`, which comes first, and the side `k + 2`. -/
theorem edgeForm_single_eq_ncard_sub [DecidableEq E] (side : F → Fin 3 → E) (i j : E) :
    edgeForm side (Pi.single i 1) (Pi.single j 1) =
      ({c : F × Fin 3 | side c.1 c.2 = i ∧ side c.1 (c.2 + 2) = j}.ncard : ℤ) -
        ({c : F × Fin 3 | side c.1 c.2 = j ∧ side c.1 (c.2 + 2) = i}.ncard : ℤ) := by
  have key : ∀ a b : E,
      ({c : F × Fin 3 | side c.1 c.2 = a ∧ side c.1 (c.2 + 2) = b}.ncard : ℤ) =
        ∑ f, ∑ k : Fin 3, if side f k = a ∧ side f (k + 2) = b then (1 : ℤ) else 0 := by
    intro a b
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.natCast_card_filter,
      Fintype.sum_prod_type]
  rw [key, key, ← Finset.sum_sub_distrib]
  show ∑ f, ∑ k : Fin 3, ((Pi.single i (1 : ℤ) : E → ℤ) (side f (k + 1)) *
    (Pi.single j (1 : ℤ) : E → ℤ) (side f k) - (Pi.single i (1 : ℤ) : E → ℤ) (side f k) *
      (Pi.single j (1 : ℤ) : E → ℤ) (side f (k + 1))) = _
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Fin.sum_univ_three, Pi.single_apply]
  have e01 : (0 : Fin 3) + 1 = 1 := rfl
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e02 : (0 : Fin 3) + 2 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  rw [e01, e11, e21, e02, e12, e22]
  have hand : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      (if P ∧ Q then (1 : ℤ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
    intro P Q _ _
    by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
  simp only [hand]
  ring

end Surface

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} [IsFareyAction G C] {ι : Type*}
variable (T : IdealTriangulation G p cusp ι)

/-- The corners of the faces of the lifted triangulation: the triples `(v, x, y)` of cusps, in
counterclockwise order, that span a face.  Each face gives three corners, one at each vertex. -/
def faceCorners : Set (C × C × C) :=
  {p | ∃ i j, p ∈ T.cornerSet i j}

omit [IsFareyAction G C] in
/-- A triple is a corner exactly when it is counterclockwise and its three pairs are edges. -/
theorem mem_faceCorners_iff {v x y : C} :
    (v, x, y) ∈ T.faceCorners ↔
      sbtw v x y ∧ T.IsEdge s(v, x) ∧ T.IsEdge s(x, y) ∧ T.IsEdge s(y, v) := by
  constructor
  · rintro ⟨i, j, h⟩
    rw [mem_cornerSet_iff] at h
    refine ⟨h.1, T.isEdge_of_label_eq_some h.2.1, h.2.2.2, ?_⟩
    rw [Sym2.eq_swap]
    exact T.isEdge_of_label_eq_some h.2.2.1
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨i, hi⟩ := T.isEdge_iff_exists.mp h2
    rw [Sym2.eq_swap] at h4
    obtain ⟨j, hj⟩ := T.isEdge_iff_exists.mp h4
    exact ⟨i, j, T.mem_cornerSet_iff.mpr ⟨h1, hi, hj, h3⟩⟩

/-- The group permutes the corners. -/
theorem smul_mem_faceCorners_iff (g : G) {q : C × C × C} :
    g • q ∈ T.faceCorners ↔ q ∈ T.faceCorners := by
  obtain ⟨v, x, y⟩ := q
  simp only [faceCorners, Set.mem_ofPred_eq, Prod.smul_mk, smul_mem_cornerSet_iff]

omit [IsFareyAction G C] in
/-- The next corner of the same face, counterclockwise. -/
theorem rotate_mem_faceCorners {v x y : C} (h : (v, x, y) ∈ T.faceCorners) :
    (x, y, v) ∈ T.faceCorners := by
  rw [mem_faceCorners_iff] at h ⊢
  exact ⟨h.1.cyclic_left, h.2.2.1, h.2.2.2, h.2.1⟩

omit [IsFareyAction G C] in
/-- A corner is determined by its first two cusps. -/
theorem eq_of_mem_faceCorners {v x y y' : C} (h : (v, x, y) ∈ T.faceCorners)
    (h' : (v, x, y') ∈ T.faceCorners) : y = y' := by
  rw [mem_faceCorners_iff] at h h'
  exact T.corner_unique h.1 h'.1 h.2.2.1 h.2.2.2 h'.2.2.1 h'.2.2.2

/-- Two corners whose first sides are lifts of the same edge: an element of the group maps the
first corner to the second, or maps the first side of the first to the first side of the second
with its ends exchanged. -/
theorem exists_smul_of_label_eq {v x y v' x' y' : C} {i : ι} (h : (v, x, y) ∈ T.faceCorners)
    (h' : (v', x', y') ∈ T.faceCorners) (hi : T.label s(v, x) = some i)
    (hi' : T.label s(v', x') = some i) :
    ∃ g : G, g • (v, x, y) = (v', x', y') ∨ (g • v = x' ∧ g • x = v') := by
  obtain ⟨g, hg | hg⟩ := T.exists_smul_eq_mk hi hi'
  · refine ⟨g, Or.inl ?_⟩
    have h1 : g • (v, x, y) ∈ T.faceCorners := (T.smul_mem_faceCorners_iff g).mpr h
    rw [Prod.smul_mk, Prod.smul_mk, hg.1, hg.2] at h1
    rw [Prod.smul_mk, Prod.smul_mk, hg.1, hg.2, T.eq_of_mem_faceCorners h1 h']
  · exact ⟨g, Or.inr hg⟩

omit [IsFareyAction G C] in
/-- Every index is the index of the first side of a corner. -/
theorem exists_mem_faceCorners_label (i : ι) :
    ∃ v x y, (v, x, y) ∈ T.faceCorners ∧ T.label s(v, x) = some i := by
  obtain ⟨s, hs⟩ := T.exists_label_eq i
  induction s using Sym2.ind with
  | _ a b =>
    have hedge : T.IsEdge s(a, b) := T.isEdge_of_label_eq_some hs
    have hab : a ≠ b := hedge.ne
    obtain ⟨c, hca, hcb⟩ : ∃ c, c ≠ a ∧ c ≠ b := by
      obtain ⟨p, q, r, hpq, hqr, hpr⟩ := T.exists_three
      by_contra hcon
      push Not at hcon
      have key : ∀ c : C, c = a ∨ c = b := fun c => by
        by_cases h : c = a
        · exact Or.inl h
        · exact Or.inr (hcon c h)
      rcases key p with hp | hp <;> rcases key q with hq | hq <;> rcases key r with hr | hr
      · exact hpq (hp.trans hq.symm)
      · exact hpq (hp.trans hq.symm)
      · exact hpr (hp.trans hr.symm)
      · exact hqr (hq.trans hr.symm)
      · exact hqr (hq.trans hr.symm)
      · exact hpr (hp.trans hr.symm)
      · exact hpq (hp.trans hq.symm)
      · exact hpq (hp.trans hq.symm)
    rcases sbtw_or_sbtw (o := a) (a := c) (b := b) hca.symm hab hcb with h | h
    · obtain ⟨z, hz, h1, h2⟩ := T.exists_face hedge h
      refine ⟨b, a, z, T.mem_faceCorners_iff.mpr ⟨hz.cyclic_right, ?_, h1, h2⟩, ?_⟩
      · rwa [Sym2.eq_swap]
      · rwa [Sym2.eq_swap]
    · have hedge' : T.IsEdge s(b, a) := by rwa [Sym2.eq_swap]
      obtain ⟨z, hz, h1, h2⟩ := T.exists_face hedge' h.cyclic_left
      exact ⟨a, b, z, T.mem_faceCorners_iff.mpr ⟨hz.cyclic_right, hedge, h1, h2⟩, hs⟩

omit [IsFareyAction G C] in
/-- The index set of an ideal triangulation is not empty. -/
theorem nonempty_index (T : IdealTriangulation G p cusp ι) : Nonempty ι := by
  obtain ⟨a, b, c, hab, -, -⟩ := T.exists_three
  by_cases h : T.IsEdge s(a, b)
  · obtain ⟨i, -⟩ := T.isEdge_iff_exists.mp h
    exact ⟨i⟩
  · obtain ⟨u, v, huv, -, -⟩ := T.exists_isEdge_crosses hab h
    obtain ⟨i, -⟩ := T.isEdge_iff_exists.mp huv
    exact ⟨i⟩

/-- Two corners are equivalent when an element of the group maps the first to the second. -/
def cornerSetoid : Setoid T.faceCorners where
  r p q := ∃ g : G, g • (p : C × C × C) = q
  iseqv :=
    { refl := fun p => ⟨1, one_smul _ _⟩
      symm := by
        rintro p q ⟨g, h⟩
        exact ⟨g⁻¹, by rw [← h, inv_smul_smul]⟩
      trans := by
        rintro p q r ⟨g, h⟩ ⟨g', h'⟩
        exact ⟨g' * g, by rw [mul_smul, h, h']⟩ }

/-- The next corner of the same face, as a map of the set of corners. -/
def rotateCorner (p : T.faceCorners) : T.faceCorners :=
  ⟨(p.1.2.1, p.1.2.2, p.1.1), T.rotate_mem_faceCorners p.2⟩

/-- The corners of the faces of the triangulation of the surface: the corners of the lifted
faces modulo the group. -/
abbrev CornerOrbit : Type _ :=
  Quotient T.cornerSetoid

/-- The next corner of the same face, on the corners modulo the group. -/
def CornerOrbit.rotate : T.CornerOrbit → T.CornerOrbit :=
  Quotient.map T.rotateCorner (by
    rintro p q ⟨g, h⟩
    refine ⟨g, ?_⟩
    obtain ⟨⟨v, x, y⟩, hp⟩ := p
    obtain ⟨⟨v', x', y'⟩, hq⟩ := q
    simp only [Prod.smul_mk, Prod.mk.injEq] at h
    simp only [rotateCorner, Prod.smul_mk, Prod.mk.injEq]
    exact ⟨h.2.1, h.2.2, h.1⟩)

omit [IsFareyAction G C] in
/-- Three steps around a face lead back to the corner one started from. -/
theorem CornerOrbit.rotate_rotate_rotate (c : T.CornerOrbit) :
    CornerOrbit.rotate T (CornerOrbit.rotate T (CornerOrbit.rotate T c)) = c := by
  induction c using Quotient.inductionOn with
  | _ p => rfl

/-- No corner is its own successor around its face: the group does not rotate a face. -/
theorem CornerOrbit.rotate_ne (c : T.CornerOrbit) : CornerOrbit.rotate T c ≠ c := by
  induction c using Quotient.inductionOn with
  | _ p =>
    intro h
    obtain ⟨g, hg⟩ := Quotient.exact h
    obtain ⟨⟨v, x, y⟩, hp⟩ := p
    simp only [rotateCorner, Prod.smul_mk, Prod.mk.injEq] at hg
    have hp' := T.mem_faceCorners_iff.mp hp
    exact T.not_smul_rotate_face hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2 g⁻¹
      (by rw [← hg.1, inv_smul_smul]) (by rw [← hg.2.2, inv_smul_smul])

/-- The index of the first side of a corner, on the corners modulo the group, as an optional
value. -/
def CornerOrbit.optLabel : T.CornerOrbit → Option ι :=
  Quotient.lift (fun p : T.faceCorners => T.label s(p.1.1, p.1.2.1)) (by
    rintro p q ⟨g, h⟩
    obtain ⟨⟨v, x, y⟩, hp⟩ := p
    obtain ⟨⟨v', x', y'⟩, hq⟩ := q
    simp only [Prod.smul_mk, Prod.mk.injEq] at h
    show T.label s(v, x) = T.label s(v', x')
    rw [← h.1, ← h.2.1, T.label_smul_mk])

omit [IsFareyAction G C] in
/-- The first side of a corner is an edge, so it has an index. -/
theorem CornerOrbit.isSome_optLabel (c : T.CornerOrbit) :
    (CornerOrbit.optLabel T c).isSome = true := by
  induction c using Quotient.inductionOn with
  | _ p => exact (T.mem_faceCorners_iff.mp p.2).2.1

/-- The index of the first side of a corner, on the corners modulo the group. -/
def CornerOrbit.label (c : T.CornerOrbit) : ι :=
  (CornerOrbit.optLabel T c).get (CornerOrbit.isSome_optLabel T c)

omit [IsFareyAction G C] in
/-- The first side of a corner is a lift of the edge whose index is the label of the corner. -/
theorem CornerOrbit.label_mk {v x y : C} (h : (v, x, y) ∈ T.faceCorners) :
    T.label s(v, x) = some (CornerOrbit.label T (Quotient.mk T.cornerSetoid ⟨(v, x, y), h⟩)) :=
  (Option.some_get _).symm

/-- An edge is the first side of at most two corners of the triangulation of the surface: of
three corners with the same label two are equal. -/
theorem CornerOrbit.eq_or_eq_of_label_eq (a b c : T.CornerOrbit)
    (hab : CornerOrbit.label T a = CornerOrbit.label T b)
    (hbc : CornerOrbit.label T b = CornerOrbit.label T c) : a = b ∨ b = c ∨ a = c := by
  induction a using Quotient.inductionOn with
  | _ p =>
    induction b using Quotient.inductionOn with
    | _ q =>
      induction c using Quotient.inductionOn with
      | _ r =>
        obtain ⟨⟨v, x, y⟩, hp⟩ := p
        obtain ⟨⟨v', x', y'⟩, hq⟩ := q
        obtain ⟨⟨v'', x'', y''⟩, hr⟩ := r
        have lp := CornerOrbit.label_mk T hp
        have lq := CornerOrbit.label_mk T hq
        have lr := CornerOrbit.label_mk T hr
        rw [hab] at lp
        rw [← hbc] at lr
        obtain ⟨g, hg | hg⟩ := T.exists_smul_of_label_eq hp hq lp lq
        · exact Or.inl (Quotient.sound ⟨g, hg⟩)
        · obtain ⟨g', hg' | hg'⟩ := T.exists_smul_of_label_eq hr hq lr lq
          · refine Or.inr (Or.inl (Quotient.sound ⟨g'⁻¹, ?_⟩))
            show g'⁻¹ • (v', x', y') = (v'', x'', y'')
            rw [← hg', inv_smul_smul]
          · refine Or.inr (Or.inr (Quotient.sound ⟨g'⁻¹ * g, ?_⟩))
            have h1 : (g'⁻¹ * g) • v = v'' := by
              rw [mul_smul, hg.1, ← hg'.1, inv_smul_smul]
            have h2 : (g'⁻¹ * g) • x = x'' := by
              rw [mul_smul, hg.2, ← hg'.2, inv_smul_smul]
            have h3 : (g'⁻¹ * g) • (v, x, y) ∈ T.faceCorners :=
              (T.smul_mem_faceCorners_iff _).mpr hp
            rw [Prod.smul_mk, Prod.smul_mk, h1, h2] at h3
            show (g'⁻¹ * g) • (v, x, y) = (v'', x'', y'')
            rw [Prod.smul_mk, Prod.smul_mk, h1, h2, T.eq_of_mem_faceCorners h3 hr]

/-- For a finite set of indices there are finitely many corners modulo the group. -/
theorem CornerOrbit.finite [Finite ι] : Finite T.CornerOrbit :=
  Finite.of_forall_eq_or_eq (CornerOrbit.label T) (CornerOrbit.eq_or_eq_of_label_eq T)

omit [IsFareyAction G C] in
/-- A corner lies between a lift of the edge `i`, first, and a lift of the edge `j`, second,
exactly when its class has label `i` and the class of the corner before it around the face has
label `j`. -/
theorem mem_cornerSet_iff_label {i j : ι} {v x y : C} (h : (v, x, y) ∈ T.faceCorners) :
    (v, x, y) ∈ T.cornerSet i j ↔
      CornerOrbit.label T (Quotient.mk T.cornerSetoid ⟨(v, x, y), h⟩) = i ∧
        CornerOrbit.label T (CornerOrbit.rotate T (CornerOrbit.rotate T
          (Quotient.mk T.cornerSetoid ⟨(v, x, y), h⟩))) = j := by
  have h1 := CornerOrbit.label_mk T h
  have hyvx : (y, v, x) ∈ T.faceCorners :=
    T.rotate_mem_faceCorners (T.rotate_mem_faceCorners h)
  have h2 := CornerOrbit.label_mk T hyvx
  have hrr : CornerOrbit.rotate T (CornerOrbit.rotate T
      (Quotient.mk T.cornerSetoid ⟨(v, x, y), h⟩)) =
      Quotient.mk T.cornerSetoid ⟨(y, v, x), hyvx⟩ := rfl
  rw [hrr, mem_cornerSet_iff]
  have h' := T.mem_faceCorners_iff.mp h
  rw [Sym2.eq_swap] at h2
  constructor
  · rintro ⟨-, hi, hj, -⟩
    exact ⟨Option.some_injective _ (h1.symm.trans hi), Option.some_injective _ (h2.symm.trans hj)⟩
  · rintro ⟨hi, hj⟩
    exact ⟨h'.1, by rw [h1, hi], by rw [h2, hj], h'.2.2.1⟩

/-- The orbit of a corner under the group, as a function of its class. -/
def CornerOrbit.toTripleOrbit : T.CornerOrbit → Quotient (MulAction.orbitRel G (C × C × C)) :=
  Quotient.lift (fun p : T.faceCorners => tripleOrbit G (p : C × C × C)) (by
    rintro ⟨⟨v, x, y⟩, hp⟩ ⟨⟨v', x', y'⟩, hq⟩ ⟨g, h⟩
    simp only [Prod.smul_mk, Prod.mk.injEq] at h
    exact tripleOrbit_eq_iff.mpr ⟨g, h⟩)

omit [IsFareyAction G C] in
/-- Two classes of corners with the same orbit are equal. -/
theorem CornerOrbit.toTripleOrbit_injective :
    Function.Injective (CornerOrbit.toTripleOrbit T) := by
  intro a b hab
  induction a using Quotient.inductionOn with
  | _ p =>
    induction b using Quotient.inductionOn with
    | _ q =>
      obtain ⟨⟨v, x, y⟩, hp⟩ := p
      obtain ⟨⟨v', x', y'⟩, hq⟩ := q
      obtain ⟨g, h1, h2, h3⟩ := tripleOrbit_eq_iff.mp hab
      exact Quotient.sound ⟨g, by rw [Prod.smul_mk, Prod.smul_mk, h1, h2, h3]⟩

omit [IsFareyAction G C] in
/-- The number of corners between the edges `i` and `j` is the number of classes of corners with
label `i` whose predecessor around the face has label `j`. -/
theorem cornerCount_eq_ncard_cornerOrbit (i j : ι) :
    T.cornerCount i j = {c : T.CornerOrbit | CornerOrbit.label T c = i ∧
      CornerOrbit.label T (CornerOrbit.rotate T (CornerOrbit.rotate T c)) = j}.ncard := by
  rw [cornerCount_eq, ← Set.ncard_image_of_injective _ (CornerOrbit.toTripleOrbit_injective T)]
  congr 1
  ext o
  constructor
  · rintro ⟨⟨v, x, y⟩, hp, rfl⟩
    have h : (v, x, y) ∈ T.faceCorners := ⟨i, j, hp⟩
    exact ⟨Quotient.mk T.cornerSetoid ⟨(v, x, y), h⟩, (T.mem_cornerSet_iff_label h).mp hp, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    induction c using Quotient.inductionOn with
    | _ p =>
      obtain ⟨⟨v, x, y⟩, h⟩ := p
      exact ⟨(v, x, y), (T.mem_cornerSet_iff_label h).mpr hc, rfl⟩

/-- **An ideal triangulation on a Farey set covers an ideal triangulation of a surface.**
Let `T` be an ideal triangulation on the Farey set `C`, with finitely many edges.  The corners
of its faces modulo the group are the corners of `n` triangles, whose sides are labelled by the
edges through `side`; the surface `Surface.IdealRealization side` glued from these triangles
carries the ideal triangulation `T₀` with this labelling, and the adjacency matrix of `T` is the
matrix of the edge form of `side`.

The map `π` sends a corner `(v, x, y)` of the lifted triangulation to the corner `(f, k)` of a
triangle that it covers: the side `k` of `f` has the index of `vx` and the side `k + 2` that of
`vy`; the map is invariant under the group; it commutes with the passage to the next corner of
a face; it reaches every corner; two corners with the same image differ by an element of the
group; and when two corners with different images have first sides with the same index, an
element of the group maps the first side of one to the first side of the other with its ends
exchanged, which is how `Surface.IdealRealization` glues the two sides. -/
theorem exists_surface_lift [Finite ι] [DecidableEq ι] (T : IdealTriangulation G p cusp ι) :
    ∃ (n : ℕ) (side : Fin n → Fin 3 → ι)
      (T₀ : Surface.IdealTriangulation (Surface.IdealRealization side) (Fin n) ι)
      (π : C × C × C → Fin n × Fin 3),
      T₀.side = side ∧
      (∀ i j, T.adjacency i j = Surface.edgeForm side (Pi.single i 1) (Pi.single j 1)) ∧
      (∀ i j p, p ∈ T.cornerSet i j →
        side (π p).1 (π p).2 = i ∧ side (π p).1 ((π p).2 + 2) = j) ∧
      (∀ i j p (g : G), p ∈ T.cornerSet i j → π (g • p) = π p) ∧
      (∀ i j v x y, (v, x, y) ∈ T.cornerSet i j →
        π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1)) ∧
      (∀ c, ∃ i j, ∃ p ∈ T.cornerSet i j, π p = c) ∧
      (∀ i j i' j' p p', p ∈ T.cornerSet i j → p' ∈ T.cornerSet i' j' → π p = π p' →
        ∃ g : G, g • p = p') ∧
      ∀ i j j' v x y v' x' y', (v, x, y) ∈ T.cornerSet i j → (v', x', y') ∈ T.cornerSet i j' →
        π (v, x, y) ≠ π (v', x', y') → ∃ g : G, g • v = x' ∧ g • x = v' := by
  classical
  have hfin : Finite T.CornerOrbit := CornerOrbit.finite T
  obtain ⟨n, e, he⟩ := Finite.exists_equiv_prod_fin_three (CornerOrbit.rotate T)
    (CornerOrbit.rotate_rotate_rotate T) (CornerOrbit.rotate_ne T)
  obtain ⟨i₀⟩ := T.nonempty_index
  obtain ⟨v₀, x₀, y₀, h₀, -⟩ := T.exists_mem_faceCorners_label i₀
  -- the labelling of the sides and the corner map
  let side : Fin n → Fin 3 → ι := fun f k => CornerOrbit.label T (e.symm (f, k))
  let π : C × C × C → Fin n × Fin 3 := fun p =>
    if h : p ∈ T.faceCorners then e (Quotient.mk T.cornerSetoid ⟨p, h⟩)
    else e (Quotient.mk T.cornerSetoid ⟨(v₀, x₀, y₀), h₀⟩)
  have hπ : ∀ (p : C × C × C) (h : p ∈ T.faceCorners),
      π p = e (Quotient.mk T.cornerSetoid ⟨p, h⟩) := fun p h => dif_pos h
  have hside : ∀ c : T.CornerOrbit, side (e c).1 (e c).2 = CornerOrbit.label T c := by
    intro c
    show CornerOrbit.label T (e.symm ((e c).1, (e c).2)) = _
    rw [Prod.mk.eta, Equiv.symm_apply_apply]
  have hside2 : ∀ c : T.CornerOrbit, side (e c).1 ((e c).2 + 2) =
      CornerOrbit.label T (CornerOrbit.rotate T (CornerOrbit.rotate T c)) := by
    intro c
    rw [← hside (CornerOrbit.rotate T (CornerOrbit.rotate T c)), he, he, add_assoc]
    rfl
  have hle : ∀ p q r : Fin n × Fin 3, side p.1 p.2 = side q.1 q.2 →
      side q.1 q.2 = side r.1 r.2 → p = q ∨ q = r ∨ p = r := by
    intro p q r hpq hqr
    rcases CornerOrbit.eq_or_eq_of_label_eq T (e.symm p) (e.symm q) (e.symm r) hpq hqr
      with h | h | h
    · exact Or.inl (e.symm.injective h)
    · exact Or.inr (Or.inl (e.symm.injective h))
    · exact Or.inr (Or.inr (e.symm.injective h))
  have hsurj : ∀ i : ι, ∃ f k, side f k = i := by
    intro i
    obtain ⟨v, x, y, h, hi⟩ := T.exists_mem_faceCorners_label i
    refine ⟨(e (Quotient.mk T.cornerSetoid ⟨(v, x, y), h⟩)).1,
      (e (Quotient.mk T.cornerSetoid ⟨(v, x, y), h⟩)).2, ?_⟩
    rw [hside]
    exact Option.some_injective _ ((CornerOrbit.label_mk T h).symm.trans hi)
  have hcount : ∀ i j, T.cornerCount i j =
      {c : Fin n × Fin 3 | side c.1 c.2 = i ∧ side c.1 (c.2 + 2) = j}.ncard := by
    intro i j
    rw [cornerCount_eq_ncard_cornerOrbit, ← Set.ncard_image_of_injective _ e.injective]
    congr 1
    ext c
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨(hside d).trans hd.1, (hside2 d).trans hd.2⟩
    · intro hc
      refine ⟨e.symm c, ⟨?_, ?_⟩, e.apply_symm_apply c⟩
      · rw [← hside, e.apply_symm_apply]
        exact hc.1
      · rw [← hside2, e.apply_symm_apply]
        exact hc.2
  have hinv : ∀ (p : C × C × C) (g : G), p ∈ T.faceCorners → π (g • p) = π p := by
    intro p g h
    rw [hπ _ h, hπ _ ((T.smul_mem_faceCorners_iff g).mpr h)]
    exact congrArg e (Quotient.sound ⟨g⁻¹, inv_smul_smul g _⟩)
  refine ⟨n, side, ⟨side, inferInstance, hsurj, hle, Homeomorph.refl _⟩, π, rfl, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro i j
    rw [Surface.edgeForm_single_eq_ncard_sub, ← hcount, ← hcount]
    rfl
  · rintro i j ⟨v, x, y⟩ hp
    have h : (v, x, y) ∈ T.faceCorners := ⟨i, j, hp⟩
    rw [hπ _ h, hside, hside2]
    exact (T.mem_cornerSet_iff_label h).mp hp
  · intro i j p g hp
    exact hinv p g ⟨i, j, hp⟩
  · intro i j v x y hp
    have h : (v, x, y) ∈ T.faceCorners := ⟨i, j, hp⟩
    rw [hπ _ h, hπ _ (T.rotate_mem_faceCorners h), ← he]
    rfl
  · intro c
    obtain ⟨⟨p, hp⟩, hc⟩ := Quotient.exists_rep (e.symm c)
    obtain ⟨i, j, hij⟩ := hp
    refine ⟨i, j, p, hij, ?_⟩
    rw [hπ p ⟨i, j, hij⟩, hc, e.apply_symm_apply]
  · intro i j i' j' p p' hp hp' hpp
    rw [hπ p ⟨i, j, hp⟩, hπ p' ⟨i', j', hp'⟩] at hpp
    exact Quotient.exact (e.injective hpp)
  · intro i j j' v x y v' x' y' hp hp' hne
    have h : (v, x, y) ∈ T.faceCorners := ⟨i, j, hp⟩
    have h' : (v', x', y') ∈ T.faceCorners := ⟨i, j', hp'⟩
    obtain ⟨g, hg | hg⟩ := T.exists_smul_of_label_eq h h' hp.2.1 hp'.2.1
    · exact absurd (by rw [← hg, hinv _ g h]) hne
    · exact ⟨g, hg⟩

end IdealTriangulation

end FareySet
