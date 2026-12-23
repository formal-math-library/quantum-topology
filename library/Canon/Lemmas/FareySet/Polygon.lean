import Canon.Lemmas.FareySet.ModelSurface
import Mathlib.Order.Circular.ZMod
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Algebra.Group.Action.End
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Triangulations of polygons

A disc with marked points on its boundary is its own universal cover, so its Farey set is the
cyclically ordered set of the marked points, acted on by the trivial group, and its ideal
triangulations are the triangulations of a polygon by diagonals. This file constructs them for
the triangle, the square and the pentagon, and computes their corner numbers.

The trivial group is realised as the trivial subgroup of the group of permutations of the set of
cusps, with the action that Mathlib provides.

## Main definitions

* `FareySet.IdealTriangulation.ofPairs`: an ideal triangulation from a symmetric labelling of the
  ordered pairs of cusps.
* `FareySet.IdealTriangulation.ofPolygon`: the case of a polygon.
* `FareySet.Polygon.triangle`, `FareySet.Polygon.square`, `FareySet.Polygon.pentagon`: the
  triangulations of the triangle, of the square and of the pentagon.

## Main results

* `FareySet.isFareyAction_bot`: the trivial group acting on a cyclically ordered set is a Farey
  action.
* `FareySet.IdealTriangulation.cornerCount_eq_card`: for the trivial group the corner numbers
  count corners.
-/

namespace FareySet

/-- The trivial group acting on a cyclically ordered set is a Farey action: for a finite set
with at least three points this is the Farey set of a polygon. -/
instance isFareyAction_bot (C : Type*) [CircularOrder C] :
    IsFareyAction (⊥ : Subgroup (Equiv.Perm C)) C where
  btw_smul g a b c habc := by
    have hg : g = 1 := Subsingleton.elim _ _
    subst hg
    simpa using habc
  eq_one_of_smul_eq g _ _ _ _ _ := Subsingleton.elim _ _
  eq_one_of_pow_eq_one g _ _ _ := Subsingleton.elim _ _

/-- Every element of the trivial group of deck transformations of a polygon fixes every
cusp. -/
theorem bot_smul_eq {C : Type*} (g : (⊥ : Subgroup (Equiv.Perm C))) (x : C) : g • x = x := by
  have hg : g = 1 := Subsingleton.elim _ _
  subst hg
  simp

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] [IsFareyAction G C] {ι : Type*}
variable {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E}

/-- An ideal triangulation from a labelling of the ordered pairs of cusps. The labelling `f` is
symmetric and invariant under the group; two pairs with the same index are translates of each
other; every index is used; the pairs `(a, a)` have no index; indexed pairs do not cross; a pair
crosses finitely many indexed pairs; and a pair of distinct cusps without index crosses an
indexed pair.  It is a triangulation of the model surface of the Farey set. -/
noncomputable def ofPairs [Finite ι] (f : C → C → Option ι) (hsymm : ∀ a b, f a b = f b a)
    (hsmul : ∀ (g : G) (a b : C), f (g • a) (g • b) = f a b)
    (horbit : ∀ (a b c d : C) (i : ι), f a b = some i → f c d = some i →
      ∃ g : G, s(g • a, g • b) = s(c, d))
    (hsurj : ∀ i : ι, ∃ a b : C, f a b = some i) (hdiag : ∀ a : C, f a a = none)
    (hnc : ∀ a b c d : C, (f a b).isSome → (f c d).isSome → sbtw a c b → sbtw b d a → False)
    (hfin : ∀ a b : C, {p : C × C | (f p.1 p.2).isSome ∧ sbtw a p.1 b ∧ sbtw b p.2 a}.Finite)
    (hmax : ∀ a b : C, a ≠ b → f a b = none → ∃ c d : C, (f c d).isSome ∧ sbtw a c b ∧ sbtw b d a)
    (h3 : ∃ a b c : C, a ≠ b ∧ b ≠ c ∧ a ≠ c) : ModelTriangulation G C ι :=
  ModelMarking.ofLaws (label := Sym2.lift ⟨f, hsymm⟩)
    (eq_one_of_smul_eq := IsFareyAction.eq_one_of_smul_eq)
    (eq_one_of_pow_eq_one := IsFareyAction.eq_one_of_pow_eq_one (C := C))
    (btw_smul := IsFareyAction.btw_smul)
    (label_smul := fun g s => by
      induction s using Sym2.ind with
      | _ a b => simp only [Sym2.map_mk, Sym2.lift_mk, hsmul])
    (exists_smul_eq := fun s t i hs ht => by
      induction s using Sym2.ind with
      | _ a b =>
        induction t using Sym2.ind with
        | _ c d =>
          obtain ⟨g, hg⟩ := horbit a b c d i hs ht
          exact ⟨g, by simpa only [Sym2.map_mk] using hg⟩)
    (exists_label_eq := fun i => by
      obtain ⟨a, b, h⟩ := hsurj i
      exact ⟨s(a, b), h⟩)
    (label_eq_none_of_isDiag := fun s hs => by
      induction s using Sym2.ind with
      | _ a b =>
        rw [Sym2.mk_isDiag_iff] at hs
        subst hs
        exact hdiag a)
    (not_crosses := fun s t hs ht h => by
      obtain ⟨a, b, c, d, rfl, rfl, h1, h2⟩ := h
      exact hnc a b c d hs ht h1 h2)
    (finite_crosses := fun s => by
      induction s using Sym2.ind with
      | _ a b =>
        refine ((hfin a b).image (fun p : C × C => s(p.1, p.2))).subset ?_
        rintro t ⟨ht, hc⟩
        induction t using Sym2.ind with
        | _ c d =>
          rcases crosses_iff.mp hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨(c, d), ⟨ht, h1, h2⟩, rfl⟩
          · refine ⟨(d, c), ⟨?_, h1, h2⟩, Sym2.eq_swap⟩
            change (f d c).isSome
            rw [hsymm]
            exact ht)
    (exists_crosses := fun s hs hn => by
      induction s using Sym2.ind with
      | _ a b =>
        obtain ⟨c, d, h, h1, h2⟩ := hmax a b (by simpa using hs) hn
        exact ⟨s(c, d), h, a, b, c, d, rfl, rfl, h1, h2⟩)
    (exists_three := h3)

/-- A triangulation of the polygon with `N` vertices from a labelling `f` of the ordered pairs of
vertices: the labelling is symmetric, different pairs have different indices, every index is
used, the pairs `(a, a)` have no index, indexed pairs do not cross, and a pair of distinct
vertices without index crosses an indexed pair. -/
noncomputable def ofPolygon [Finite ι] (N : ℕ) (f : Fin N → Fin N → Option ι)
    (hsymm : ∀ a b, f a b = f b a)
    (hinj : ∀ (a b c d : Fin N) (i : ι), f a b = some i → f c d = some i →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c))
    (hsurj : ∀ i : ι, ∃ a b : Fin N, f a b = some i) (hdiag : ∀ a : Fin N, f a a = none)
    (hnc : ∀ a b c d : Fin N, (f a b).isSome → (f c d).isSome → sbtw a c b → sbtw b d a → False)
    (hmax : ∀ a b : Fin N, a ≠ b → f a b = none →
      ∃ c d : Fin N, (f c d).isSome ∧ sbtw a c b ∧ sbtw b d a)
    (h3 : ∃ a b c : Fin N, a ≠ b ∧ b ≠ c ∧ a ≠ c) :
    ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin N))) (Fin N) ι :=
  ofPairs f hsymm (fun g a b => by rw [bot_smul_eq, bot_smul_eq])
    (fun a b c d i h1 h2 => ⟨1, by
      rw [one_smul, one_smul, Sym2.eq_iff]
      exact hinj a b c d i h1 h2⟩)
    hsurj hdiag hnc (fun _ _ => Set.toFinite _) hmax h3

omit [CircularOrder C] in
/-- For the trivial group, two triples of cusps in the same orbit are equal. -/
theorem quotient_mk_injective_of_subsingleton [Subsingleton G] :
    Function.Injective
      (fun p : C × C × C => (Quotient.mk (MulAction.orbitRel G (C × C × C)) p)) := by
  intro p q h
  have h' : (MulAction.orbitRel G (C × C × C)).r p q := Quotient.exact h
  obtain ⟨g, hg⟩ := h'
  have hg1 : g = 1 := Subsingleton.elim _ _
  subst hg1
  have hg' : (1 : G) • q = p := hg
  rw [one_smul] at hg'
  exact hg'.symm

omit [IsFareyAction G C] in
/-- For the trivial group, the corner number between two edges is the number of corners of the
triangulation between them. -/
theorem cornerCount_eq_ncard [Subsingleton G] (T : IdealTriangulation G p cusp ι) (i j : ι) :
    T.cornerCount i j = (T.cornerSet i j).ncard :=
  Set.ncard_image_of_injective _ quotient_mk_injective_of_subsingleton

omit [IsFareyAction G C] in
/-- For the trivial group acting on a finite set of cusps, the corner number between two edges
is the number of triples of cusps that are corners between them. -/
theorem cornerCount_eq_card [Subsingleton G] [Fintype C] [DecidableEq ι]
    [∀ a b c : C, Decidable (sbtw a b c)] (T : IdealTriangulation G p cusp ι) (i j : ι) :
    T.cornerCount i j = (Finset.univ.filter (fun p : C × C × C => sbtw p.1 p.2.1 p.2.2 ∧
      T.label s(p.1, p.2.1) = some i ∧ T.label s(p.1, p.2.2) = some j ∧
      (T.label s(p.2.1, p.2.2)).isSome = true)).card := by
  rw [cornerCount_eq_ncard, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp [cornerSet, IsEdge]

omit [IsFareyAction G C] in
/-- Two triangulations differ by a diagonal exchange in the edge `i` as soon as some pair of cusps
has different indices in the two, and the pairs of every index other than `i` are the same. -/
theorem isFlip_of_label {T T' : IdealTriangulation G p cusp ι} {i : ι} {a b : C}
    (h1 : T.label s(a, b) ≠ T'.label s(a, b))
    (h2 : ∀ (c d : C) (j : ι), j ≠ i → (T.label s(c, d) = some j ↔ T'.label s(c, d) = some j)) :
    T.IsFlip T' i := by
  refine ⟨fun h => h1 (by rw [h]), fun s j hj => ?_⟩
  induction s using Sym2.ind with
  | _ c d => exact h2 c d j hj

end IdealTriangulation

/-! ### The triangle, the square and the pentagon -/

namespace Polygon

open IdealTriangulation

/-- The cyclic order of the vertices of a polygon is decidable. -/
@[reducible]
def sbtwDecidable {N : ℕ} (a b c : Fin N) : Decidable (sbtw a b c) :=
  decidable_of_iff _ Fin.sbtw_iff.symm

attribute [local instance] sbtwDecidable

/-- The labelling of the sides of the triangle: the side from `k` to `k + 1` has index `k`. -/
def triangleLabel (a b : Fin 3) : Option (Fin 3) :=
  if b = a + 1 then some a else if a = b + 1 then some b else none

/-- The triangle: three cusps, the trivial group, and the three sides as edges. The side from
the vertex `k` to the vertex `k + 1` has index `k`. -/
noncomputable def triangle :
    ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 3))) (Fin 3) (Fin 3) :=
  ofPolygon 3 triangleLabel (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨0, 1, 2, by decide, by decide, by decide⟩

/-- The indices of the pairs of vertices of the triangle. -/
theorem triangle_label (a b : Fin 3) : triangle.label s(a, b) = triangleLabel a b :=
  rfl

/-- The corner numbers of the triangle: the side `k + 1` comes first counterclockwise and the
side `k` second at the vertex `k + 1`, and there is no other corner. -/
theorem triangle_cornerCount (i j : Fin 3) :
    triangle.cornerCount i j = if i = j + 1 then 1 else 0 := by
  rw [cornerCount_eq_card]
  revert i j
  decide

/-- The adjacency matrix of the triangle. -/
theorem triangle_adjacency (i j : Fin 3) :
    triangle.adjacency i j = if i = j + 1 then 1 else if j = i + 1 then -1 else 0 := by
  rw [adjacency, triangle_cornerCount, triangle_cornerCount]
  revert i j
  decide

/-- The labelling of a square cut by a diagonal: the side from `k` to `k + 1` has index `k`, and
the diagonal has index `4`; it joins `0` to `2` if `d` is true and `1` to `3` if `d` is
false. -/
def squareLabel (d : Bool) (a b : Fin 4) : Option (Fin 5) :=
  if b = a + 1 then some (Fin.castSucc a) else if a = b + 1 then some (Fin.castSucc b)
  else if d then (if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then some 4 else none)
  else (if (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then some 4 else none)

/-- The square cut by a diagonal: four cusps, the trivial group, the four sides with the indices
`0` to `3` and one diagonal with the index `4`, from `0` to `2` if `d` is true and from `1` to
`3` if `d` is false. -/
noncomputable def square (d : Bool) :
    ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5) :=
  ofPolygon 4 (squareLabel d) (by revert d; decide) (by revert d; decide) (by revert d; decide)
    (by revert d; decide) (by revert d; decide) (by revert d; decide)
    ⟨0, 1, 2, by decide, by decide, by decide⟩

/-- The indices of the pairs of vertices of the square. -/
theorem square_label (d : Bool) (a b : Fin 4) : (square d).label s(a, b) = squareLabel d a b :=
  rfl

/-- The two triangulations of the square differ by a diagonal exchange in the diagonal. -/
theorem square_isFlip : (square true).IsFlip (square false) 4 := by
  refine isFlip_of_label (a := 0) (b := 2) ?_ ?_
  · rw [square_label, square_label]
    decide
  · intro c d j hj
    rw [square_label, square_label]
    revert c d j
    decide

/-- The corner numbers of the square cut by the diagonal from `0` to `2`: six corners, three in
each of the faces `0 1 2` and `0 2 3`. -/
theorem square_cornerCount (i j : Fin 5) :
    (square true).cornerCount i j =
      if (i, j) ∈ [((0 : Fin 5), (4 : Fin 5)), (1, 0), (4, 1), (4, 3), (2, 4), (3, 2)] then 1
      else 0 := by
  rw [cornerCount_eq_card]
  revert i j
  decide

/-- The labelling of a triangulated pentagon: the side from `k` to `k + 1` has index `k`, and
the two diagonals from the vertex `v`, to `v + 2` and to `v + 3`, have the indices `5` and `6`
if `b` is true, and `6` and `5` if `b` is false. -/
def pentagonLabel (v : Fin 5) (b : Bool) (x y : Fin 5) : Option (Fin 7) :=
  if y = x + 1 then some (Fin.castLE (by decide) x)
  else if x = y + 1 then some (Fin.castLE (by decide) y)
  else if (x = v ∧ y = v + 2) ∨ (x = v + 2 ∧ y = v) then some (if b then 5 else 6)
  else if (x = v ∧ y = v + 3) ∨ (x = v + 3 ∧ y = v) then some (if b then 6 else 5)
  else none

/-- Pairs of vertices of the pentagon with the same index are equal up to order. -/
theorem pentagonLabel_injective : ∀ (v : Fin 5) (b : Bool) (x y z w : Fin 5),
    (pentagonLabel v b x y).isSome → pentagonLabel v b x y = pentagonLabel v b z w →
      (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  decide

/-- The pentagon cut by the two diagonals from the vertex `v`: five cusps, the trivial group,
the five sides with the indices `0` to `4`, and the diagonals to `v + 2` and to `v + 3` with the
indices `5` and `6` if `b` is true, `6` and `5` if `b` is false. -/
noncomputable def pentagon (v : Fin 5) (b : Bool) :
    ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7) :=
  ofPolygon 5 (pentagonLabel v b) (by revert v b; decide)
    (fun x y z w _ h h' => pentagonLabel_injective v b x y z w
      (Option.isSome_of_eq_some h) (h.trans h'.symm))
    (by revert v b; decide) (by revert v b; decide) (by revert v b; decide)
    (by revert v b; decide) ⟨0, 1, 2, by decide, by decide, by decide⟩

/-- The indices of the pairs of vertices of the pentagon. -/
theorem pentagon_label (v : Fin 5) (b : Bool) (x y : Fin 5) :
    (pentagon v b).label s(x, y) = pentagonLabel v b x y :=
  rfl

/-- A diagonal exchange in the pentagon: exchanging the diagonal from `v` to `v + 2`, of index
`5` or `6`, gives the triangulation by the two diagonals from `v + 3`, with the same indices
on the diagonals. -/
theorem pentagon_isFlip (v : Fin 5) (b : Bool) :
    (pentagon v b).IsFlip (pentagon (v + 3) (!b)) (if b then 5 else 6) := by
  refine isFlip_of_label (a := v) (b := v + 2) ?_ ?_
  · rw [pentagon_label, pentagon_label]
    revert v b
    decide
  · intro c d j hj
    rw [pentagon_label, pentagon_label]
    revert v b c d j
    decide

/-- Re-indexing the triangulation of the pentagon by the two diagonals from `v` by the
transposition of the indices `5` and `6` exchanges the indices of the two diagonals. -/
theorem pentagon_reindex_swap (v : Fin 5) (b : Bool) :
    (pentagon v b).reindex (Equiv.swap 5 6) = pentagon v (!b) := by
  have h : ∀ s : Sym2 (Fin 5), ((pentagon v b).reindex (Equiv.swap 5 6)).label s =
      (pentagon v (!b)).label s := by
    intro s
    induction s using Sym2.ind with
    | _ x y =>
      change ((pentagon v b).label s(x, y)).map (Equiv.swap (5 : Fin 7) 6).symm =
        (pentagon v (!b)).label s(x, y)
      rw [pentagon_label, pentagon_label]
      revert v b x y
      decide
  have h' : ((pentagon v b).reindex (Equiv.swap 5 6)).label = (pentagon v (!b)).label :=
    funext h
  revert h'
  generalize (pentagon v b).reindex (Equiv.swap 5 6) = T
  generalize pentagon v (!b) = T'
  intro h'
  cases T
  cases T'
  simp only at h'
  subst h'
  rfl

end Polygon

end FareySet
