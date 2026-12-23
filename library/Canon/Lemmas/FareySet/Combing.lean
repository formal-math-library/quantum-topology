import Canon.Lemmas.FareySet.FlipUnique
import Mathlib.Order.WellFounded
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Group.Action.Basic

/-!
# Combing ideal triangulations towards a base triangulation

Fix a base ideal triangulation on a Farey set, an oriented lift `src j`, `tgt j` of each of its
edges, and an enumeration `rank` of the indices. A triangulation `T` that does not contain all
the edges of the base has a first missing edge `j`; the geodesic from `src j` to `tgt j` leaves
`src j` through a face of `T`, the *first triangle*, and the *step* of `T` is the diagonal
exchange of `T` in the side of that face opposite to `src j`. Steps lead from every triangulation
to a re-indexing of the base.

This file defines the combing and proves its local confluence: two triangulations that differ by
a diagonal exchange are either one the step of the other, or their steps differ again by a
diagonal exchange in a distant edge (a square of diagonal exchanges), or their steps are joined
through two further diagonal exchanges and a transposition of two indices (a pentagon).

## Main definitions and results

* `FareySet.IdealTriangulation.IsFirstTriangle`: the face through which a geodesic leaves its
  origin.
* `FareySet.IdealTriangulation.Combing`: the data of a combing; `Combing.Step`: its steps.
* `FareySet.IdealTriangulation.Combing.step_unique`, `Combing.exists_reindex_of_not_missing`,
  `Combing.Step.reindex`: steps are deterministic, end at re-indexings of the base, and are
  compatible with re-indexing.
* `FareySet.IdealTriangulation.crosses_inv_smul_of_fixed`: the winding argument.
* `FareySet.IdealTriangulation.IsFirstTriangle.label_side_ne`: the sides of the square around the
  first edge crossed by a simple geodesic are not lifts of that edge.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {S' : Type*} [TopologicalSpace S'] {G : Type*} {C : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [IsFareyAction G C] {ι : Type*}
variable {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {E' : Type*} [TopologicalSpace E'] [MulAction G E']
  [SimplyConnectedSpace E'] {p' : E' → S'} {cusp' : C → Filter E'}

/-- The triangle `x u v` is the *first triangle* of the triangulation `T` met by the geodesic
from `x` to `y`: it is a face of `T`, and the geodesic leaves it through the side `u v`, the cusp
`u` lying on the side from `x` to `y` and the cusp `v` on the side from `y` to `x`. -/
def IsFirstTriangle (T : IdealTriangulation G p cusp ι) (x y u v : C) : Prop :=
  sbtw x u y ∧ sbtw y v x ∧ T.IsEdge s(u, v) ∧ T.IsEdge s(x, u) ∧ T.IsEdge s(x, v)

section FirstTriangle

variable {T : IdealTriangulation G p cusp ι} {x y u v : C}

omit [IsFareyAction G C] in
/-- The first triangle is unique. -/
theorem IsFirstTriangle.unique {u' v' : C} (h : T.IsFirstTriangle x y u v)
    (h' : T.IsFirstTriangle x y u' v') : u = u' ∧ v = v' := by
  obtain ⟨h1, h2, e1, e2, e3⟩ := h
  obtain ⟨h1', h2', e1', e2', e3'⟩ := h'
  have c1 := e2.not_crosses e1'
  have c2 := e2'.not_crosses e1
  have c3 := e3.not_crosses e1'
  have c4 := e3'.not_crosses e1
  rw [crosses_iff] at c1 c2 c3 c4
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw x
  have b1 := hbot u
  have b2 := hbot v
  have b3 := hbot u'
  have b4 := hbot v'
  have b5 := hbot y
  simp only [hL] at *
  grind

omit [IsFareyAction G C] in
/-- The geodesic crosses the far side of its first triangle. -/
theorem IsFirstTriangle.crosses (h : T.IsFirstTriangle x y u v) : Crosses s(x, y) s(u, v) :=
  crosses_iff.mpr (Or.inl ⟨h.1, h.2.1⟩)

omit [IsFareyAction G C] in
/-- A pair of distinct cusps that is not an edge has a first triangle. -/
theorem exists_isFirstTriangle (T : IdealTriangulation G p cusp ι) (hxy : x ≠ y)
    (h : ¬ T.IsEdge s(x, y)) : ∃ u v, T.IsFirstTriangle x y u v :=
  T.exists_first_crossed hxy h

omit [IsFareyAction G C] in
/-- The first triangle and the face behind its far side form a square, and the end of the
geodesic lies behind one of the two far sides of the square or is its far vertex. -/
theorem IsFirstTriangle.exists_isLiftedSquare (h : T.IsFirstTriangle x y u v) :
    ∃ w, T.IsLiftedSquare x u w v ∧ (sbtw u y w ∨ y = w ∨ sbtw w y v) := by
  obtain ⟨h1, h2, e1, e2, e3⟩ := h
  have hy : sbtw u y v := by
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw x
    have b1 := hbot u
    have b2 := hbot v
    have b5 := hbot y
    simp only [hL] at *
    grind
  obtain ⟨w, hw, e4, e5⟩ := T.exists_face e1 hy
  have e3' : T.IsEdge s(v, x) := by rwa [Sym2.eq_swap]
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw x
  have b1 := hbot u
  have b2 := hbot v
  have b3 := hbot w
  have b5 := hbot y
  refine ⟨w, ⟨?_, ?_, e2, e4, e5, e3', e1⟩, ?_⟩
  · simp only [hL] at *
    grind
  · simp only [hL] at *
    grind
  · simp only [hL] at *
    grind

end FirstTriangle

omit [IsFareyAction G C] in
/-- Two triangulations with the same edges, of two surfaces with the same Farey set, have the same
labelling up to a permutation of the indices. -/
theorem exists_perm_label_eq_of_isEdge_iff {T : IdealTriangulation G p cusp ι}
    {T' : IdealTriangulation G p' cusp' ι} (h : ∀ s, T.IsEdge s ↔ T'.IsEdge s) :
    ∃ α : Equiv.Perm ι, ∀ s, T.label s = (T'.reindex α).label s := by
  have key : ∀ (l : ι), ∃ m : ι, ∀ s, T.label s = some l → T'.label s = some m := by
    intro l
    obtain ⟨s₀, hs₀⟩ := T.exists_label_eq l
    obtain ⟨m, hm⟩ := T'.isEdge_iff_exists.mp ((h s₀).mp (T.isEdge_of_label_eq_some hs₀))
    refine ⟨m, fun s hs => ?_⟩
    obtain ⟨g, rfl⟩ := T.exists_smul_eq s₀ s l hs₀ hs
    rw [T'.label_smul, hm]
  have key' : ∀ (m : ι), ∃ l : ι, ∀ s, T'.label s = some m → T.label s = some l := by
    intro m
    obtain ⟨s₀, hs₀⟩ := T'.exists_label_eq m
    obtain ⟨l, hl⟩ := T.isEdge_iff_exists.mp ((h s₀).mpr (T'.isEdge_of_label_eq_some hs₀))
    refine ⟨l, fun s hs => ?_⟩
    obtain ⟨g, rfl⟩ := T'.exists_smul_eq s₀ s m hs₀ hs
    rw [T.label_smul, hl]
  choose f hf using key
  choose f' hf' using key'
  have h1 : ∀ l, f' (f l) = l := by
    intro l
    obtain ⟨s, hs⟩ := T.exists_label_eq l
    have h2 := hf' (f l) s (hf l s hs)
    rw [hs] at h2
    exact (Option.some.inj h2).symm
  have h2 : ∀ m, f (f' m) = m := by
    intro m
    obtain ⟨s, hs⟩ := T'.exists_label_eq m
    have h3 := hf (f' m) s (hf' m s hs)
    rw [hs] at h3
    exact (Option.some.inj h3).symm
  refine ⟨⟨f, f', h1, h2⟩, fun s => ?_⟩
  cases hs : T.label s with
  | none =>
    have h3 : T'.label s = none := by
      by_contra hn
      have h4 : T.IsEdge s := (h s).mpr (Option.isSome_iff_ne_none.mpr hn)
      simp [IsEdge, hs] at h4
    refine ((T'.reindex _).label_eq_none_of_not_isEdge fun he => ?_).symm
    have h4 := (isEdge_reindex_iff T' _ s).mp he
    simp [IsEdge, h3] at h4
  | some l =>
    symm
    rw [label_reindex_eq_some_iff]
    exact hf l s hs

/-- The data of a *combing* of the ideal triangulations of a Farey set: a base triangulation and
an oriented lift, from `src j` to `tgt j`, of each of its edges.  The base may be a triangulation
of another surface `S'`, in its universal cover `p' : E' → S'`, with the same Farey set as the
triangulations that are combed. -/
structure Combing {S' E' : Type*} [TopologicalSpace S'] [TopologicalSpace E'] (G : Type*)
    {C : Type*} [Group G] [CircularOrder C] [MulAction G C] [IsFareyAction G C] [MulAction G E']
    [SimplyConnectedSpace E'] (p' : E' → S') (cusp' : C → Filter E') (ι : Type*) where
  /-- The base triangulation. -/
  base : IdealTriangulation G p' cusp' ι
  /-- The origin of the chosen lift of an edge of the base. -/
  src : ι → C
  /-- The end of the chosen lift of an edge of the base. -/
  tgt : ι → C
  /-- The chosen lift of the edge `j` is a lift of the edge `j`. -/
  label_base : ∀ j, base.label s(src j, tgt j) = some j
  /-- The place of an index in the enumeration of the edges of the base. -/
  rank : ι → ℕ
  /-- Different indices have different places. -/
  rank_injective : Function.Injective rank

/-- Every triangulation with countably many edges is the base of a combing. -/
theorem exists_combing [Countable ι] (T₀ : IdealTriangulation G p' cusp' ι) :
    ∃ D : Combing G p' cusp' ι, D.base = T₀ := by
  have h : ∀ j : ι, ∃ p : C × C, T₀.label s(p.1, p.2) = some j := by
    intro j
    obtain ⟨s, hs⟩ := T₀.exists_label_eq j
    induction s using Sym2.ind with
    | _ a b => exact ⟨(a, b), hs⟩
  choose p hp using h
  obtain ⟨r, hr⟩ := exists_injective_nat ι
  exact ⟨⟨T₀, fun j => (p j).1, fun j => (p j).2, hp, r, hr⟩, rfl⟩

namespace Combing

variable (D : Combing G p' cusp' ι)

/-- The edge `j` of the base is *missing* in the triangulation `T`. -/
def Missing (T : IdealTriangulation G p cusp ι) (j : ι) : Prop :=
  ¬ T.IsEdge s(D.src j, D.tgt j)

/-- The index `j` is the first edge of the base missing in the triangulation `T`. -/
def IsStage (T : IdealTriangulation G p cusp ι) (j : ι) : Prop :=
  D.Missing T j ∧ ∀ l, D.rank l < D.rank j → ¬ D.Missing T l

/-- The triangulation `T'` is the *step* of the triangulation `T`: the diagonal exchange of `T`
in the far side of the first triangle met by the chosen lift of the first missing edge of the
base. -/
def Step (T T' : IdealTriangulation G p cusp ι) : Prop :=
  ∃ j u v k, D.IsStage T j ∧ T.IsFirstTriangle (D.src j) (D.tgt j) u v ∧
    T.label s(u, v) = some k ∧ T.IsFlip T' k

variable {D} {T T' T₁ : IdealTriangulation G p cusp ι} {i j k : ι}

/-- The ends of a lift of an edge are distinct. -/
theorem src_ne_tgt (D : Combing G p' cusp' ι) (j : ι) : D.src j ≠ D.tgt j :=
  (D.base.isEdge_of_label_eq_some (D.label_base j)).ne

/-- Re-indexing does not change the missing edges. -/
theorem missing_reindex_iff (D : Combing G p' cusp' ι) (T : IdealTriangulation G p cusp ι)
    (α : Equiv.Perm ι) (j : ι) : D.Missing (T.reindex α) j ↔ D.Missing T j := by
  unfold Missing
  rw [isEdge_reindex_iff]

section Action

/-- The chosen lifts of the edges of the base do not cross each other's translates. -/
theorem not_crosses_smul (D : Combing G p' cusp' ι) (j l : ι) (g : G) :
    ¬ Crosses s(D.src j, D.tgt j) s(g • D.src l, g • D.tgt l) := by
  have e1 := D.base.isEdge_of_label_eq_some (D.label_base j)
  have e2 := (D.base.isEdge_smul_iff g).mpr (D.base.isEdge_of_label_eq_some (D.label_base l))
  exact e1.not_crosses e2

/-- A pair crossing a chosen lift of an edge of the base is not a translate of such a lift. -/
theorem ne_smul_of_crosses (D : Combing G p' cusp' ι) {j l : ι} {u v : C}
    (h : Crosses s(D.src j, D.tgt j) s(u, v)) (g : G) :
    s(D.src l, D.tgt l) ≠ s(g • u, g • v) := by
  intro he
  have h2 := (crosses_map_smul_iff g).mpr h
  rw [Sym2.map_mk, Sym2.map_mk, ← he] at h2
  exact D.not_crosses_smul l j g h2.symm

/-- A diagonal exchange in an edge crossing a chosen lift of an edge of the base keeps the edges
of the base that are not missing. -/
theorem not_missing_of_isFlip (hf : T.IsFlip T₁ k) {u v : C} (huv : T.label s(u, v) = some k)
    (hc : Crosses s(D.src j, D.tgt j) s(u, v)) {l : ι} (hl : ¬ D.Missing T l) :
    ¬ D.Missing T₁ l := by
  have he : T.IsEdge s(D.src l, D.tgt l) := not_not.mp hl
  refine not_not.mpr (hf.isEdge_of_label_ne he ?_)
  intro h
  obtain ⟨g, hg⟩ := (label_eq_some_iff_exists_smul huv _).mp h
  exact D.ne_smul_of_crosses hc g hg

/-- A triangulation in which no edge of the base is missing has the same edges as the base. -/
theorem isEdge_iff_of_not_missing (h : ∀ j, ¬ D.Missing T j) (s : Sym2 C) :
    T.IsEdge s ↔ D.base.IsEdge s := by
  have hb : ∀ t, D.base.IsEdge t → T.IsEdge t := by
    intro t ht
    obtain ⟨j, hj⟩ := D.base.isEdge_iff_exists.mp ht
    obtain ⟨g, rfl⟩ := (label_eq_some_iff_exists_smul (D.label_base j) t).mp hj
    exact (T.isEdge_smul_iff g).mpr (not_not.mp (h j))
  refine ⟨fun hs => ?_, hb s⟩
  by_contra hn
  induction s using Sym2.ind with
  | _ a b =>
    obtain ⟨t, ht, hc⟩ := D.base.exists_crosses s(a, b) (by simpa using hs.ne)
      (D.base.label_eq_none_of_not_isEdge hn)
    exact hs.not_crosses (hb t ht) hc

end Action

/-- A triangulation in which some edge of the base is missing has a first missing edge. -/
theorem exists_isStage (h : ∃ j, D.Missing T j) : ∃ j, D.IsStage T j := by
  classical
  have h' : ∃ n, ∃ j, D.Missing T j ∧ D.rank j = n := by
    obtain ⟨j, hj⟩ := h
    exact ⟨D.rank j, j, hj, rfl⟩
  obtain ⟨j, hj, hn⟩ := Nat.find_spec h'
  refine ⟨j, hj, fun l hl hm => ?_⟩
  rw [hn] at hl
  exact Nat.find_min h' hl ⟨l, hm, rfl⟩

/-- The first missing edge is unique. -/
theorem IsStage.unique {j' : ι} (h : D.IsStage T j) (h' : D.IsStage T j') : j = j' := by
  apply D.rank_injective
  rcases lt_trichotomy (D.rank j) (D.rank j') with hlt | heq | hgt
  · exact absurd h.1 (h'.2 j hlt)
  · exact heq
  · exact absurd h'.1 (h.2 j' hgt)

/-- The step of a triangulation is the diagonal exchange in the far side of the first triangle
of the first missing edge. -/
theorem Step.isFlip (hs : D.Step T T₁) (hj : D.IsStage T j) {u v : C}
    (hft : T.IsFirstTriangle (D.src j) (D.tgt j) u v) (hk : T.label s(u, v) = some k) :
    T.IsFlip T₁ k := by
  obtain ⟨j', u', v', k', hj', hft', hk', hf⟩ := hs
  obtain rfl := hj.unique hj'
  obtain ⟨rfl, rfl⟩ := hft.unique hft'
  rw [hk] at hk'
  obtain rfl := Option.some.inj hk'
  exact hf

/-- Steps are compatible with re-indexing. -/
theorem Step.reindex (h : D.Step T T₁) (α : Equiv.Perm ι) :
    D.Step (T.reindex α) (T₁.reindex α) := by
  obtain ⟨j, u, v, k, hj, hft, hk, hf⟩ := h
  refine ⟨j, u, v, α.symm k, ⟨?_, fun l hl => ?_⟩, ?_, ?_, hf.reindex α⟩
  · rw [missing_reindex_iff]
    exact hj.1
  · rw [missing_reindex_iff]
    exact hj.2 l hl
  · obtain ⟨h1, h2, e1, e2, e3⟩ := hft
    exact ⟨h1, h2, (isEdge_reindex_iff T α _).mpr e1, (isEdge_reindex_iff T α _).mpr e2,
      (isEdge_reindex_iff T α _).mpr e3⟩
  · rw [label_reindex_eq_some_iff, Equiv.apply_symm_apply]
    exact hk

section Action

/-- The step of a triangulation is unique. -/
theorem step_unique {T₂ : IdealTriangulation G p cusp ι} (h : D.Step T T₁) (h' : D.Step T T₂) :
    T₁ = T₂ := by
  obtain ⟨j, u, v, k, hj, hft, hk, hf⟩ := h
  exact hf.unique (h'.isFlip hj hft hk)

/-- A triangulation in which no edge of the base is missing has the labelling of a re-indexing
of the base. -/
theorem exists_perm_label_eq_of_not_missing (h : ∀ j, ¬ D.Missing T j) :
    ∃ α : Equiv.Perm ι, ∀ s, T.label s = (D.base.reindex α).label s :=
  exists_perm_label_eq_of_isEdge_iff (isEdge_iff_of_not_missing h)

/-- A triangulation in which no edge of the base is missing is a re-indexing of the base, when
the base is a triangulation of the same surface. -/
theorem exists_reindex_of_not_missing {D : Combing G p cusp ι} (h : ∀ j, ¬ D.Missing T j) :
    ∃ α : Equiv.Perm ι, T = D.base.reindex α :=
  exists_reindex_of_isEdge_iff (isEdge_iff_of_not_missing h)

/-- If the first missing edge of `T` is an edge of the diagonal exchange `T'` of `T`, then `T'`
is the step of `T`. -/
theorem step_of_not_missing (hf : T.IsFlip T' i) (hj : D.IsStage T j) (hn : ¬ D.Missing T' j) :
    D.Step T T' := by
  obtain ⟨u, v, hft⟩ := T.exists_isFirstTriangle (D.src_ne_tgt j) hj.1
  have he' : T'.IsEdge s(D.src j, D.tgt j) := not_not.mp hn
  have hk := hf.label_eq_of_crosses hft.2.2.1 he' hft.crosses.symm
  exact ⟨j, u, v, i, hj, hft, hk, hf⟩

/-- Of two triangulations that differ by a diagonal exchange, one misses an edge of the base. -/
theorem exists_missing_of_isFlip (hf : T.IsFlip T' i) (h : ∀ j, ¬ D.Missing T j) :
    ∃ j, D.Missing T' j := by
  by_contra hn
  have hn' : ∀ j, ¬ D.Missing T' j := fun j hj => hn ⟨j, hj⟩
  obtain ⟨s, hs⟩ := T.exists_label_eq i
  have h1 : T.IsEdge s := T.isEdge_of_label_eq_some hs
  have h2 : T'.IsEdge s :=
    (isEdge_iff_of_not_missing hn' s).mpr ((isEdge_iff_of_not_missing h s).mp h1)
  have h3 := hf.label_eq_none hs
  simp [IsEdge, h3] at h2

/-- The first missing edge stays the first missing edge after a step, as long as it is
missing. -/
theorem IsStage.of_isFlip (hj : D.IsStage T j) (hf : T.IsFlip T₁ k) {u v : C}
    (huv : T.label s(u, v) = some k) (hc : Crosses s(D.src j, D.tgt j) s(u, v))
    (hm : D.Missing T₁ j) : D.IsStage T₁ j :=
  ⟨hm, fun l hl => not_missing_of_isFlip hf huv hc (hj.2 l hl)⟩

end Action

end Combing

omit [IsFareyAction G C] in
/-- A first triangle whose sides are kept by a diagonal exchange is a first triangle of the
new triangulation. -/
theorem IsFirstTriangle.of_isFlip {T T' : IdealTriangulation G p cusp ι} {i : ι} {x y u v : C}
    (hf : T.IsFlip T' i) (hft : T.IsFirstTriangle x y u v) (h1 : T.label s(u, v) ≠ some i)
    (h2 : T.label s(x, u) ≠ some i) (h3 : T.label s(x, v) ≠ some i) :
    T'.IsFirstTriangle x y u v :=
  ⟨hft.1, hft.2.1, hf.isEdge_of_label_ne hft.2.2.1 h1, hf.isEdge_of_label_ne hft.2.2.2.1 h2,
    hf.isEdge_of_label_ne hft.2.2.2.2 h3⟩

end IdealTriangulation

end FareySet

/-!
## The first edge crossed by a simple geodesic can be exchanged

Let `x y` be a pair of cusps of a Farey set that crosses none of its translates, and let `x u v`
be the first triangle of an ideal triangulation `T` met by the geodesic from `x` to `y`. The two
faces of `T` along `u v` have no other side that is a lift of the same edge as `u v`: that edge
is not the inner edge of a triangle folded on itself.

The reason is that a geodesic entering such a folded triangle through its outer vertex either
winds around the inner cusp for ever, crossing infinitely many lifts of the inner edge, or comes
out and crosses one of its own translates.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {S' : Type*} [TopologicalSpace S'] {G : Type*} {C : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [IsFareyAction G C] {ι : Type*}
variable {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {E' : Type*} [TopologicalSpace E'] [MulAction G E']
  [SimplyConnectedSpace E'] {p' : E' → S'} {cusp' : C → Filter E'}

/-- The winding argument. Let `g` fix the cusp `u` and move the cusp `v`, where `u v` is an edge
of the triangulation `T`. A pair from `g • v` to a cusp `y` that crosses `u v` also crosses its
translate by the inverse of `g`: otherwise it would cross infinitely many translates of the edge
`u v`. -/
theorem crosses_inv_smul_of_fixed (T : IdealTriangulation G p cusp ι) {g : G} {u v y : C}
    (hgu : g • u = u) (huv : T.IsEdge s(u, v)) (hgv : g • v ≠ v)
    (hc : Crosses s(g • v, y) s(u, v)) : Crosses s(g • v, y) s(v, g⁻¹ • y) := by
  by_contra hnc
  have hg1 : g ≠ 1 := by
    rintro rfl
    exact hgv (one_smul _ _)
  have hginv : g⁻¹ • u = u := by rw [inv_smul_eq_iff, hgu]
  have hfix : ∀ a : C, a ≠ u → g • a ≠ a := fun a ha h =>
    hg1 (IsFareyAction.eq_one_of_smul_eq g u a (Ne.symm ha) hgu h)
  have hne : ∀ a : C, a ≠ u → g • a ≠ u := by
    intro a ha h
    rw [← hgu] at h
    exact ha (smul_left_cancel g h)
  have hne' : ∀ a : C, a ≠ u → g⁻¹ • a ≠ u := by
    intro a ha h
    rw [← hginv] at h
    exact ha (smul_left_cancel _ h)
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw u
  have hmono : ∀ a b : C, a ≠ u → b ≠ u → (a < b ↔ g • a < g • b) := by
    intro a b ha hb
    have h1 : sbtw u (g • a) (g • b) ↔ sbtw u a b := by
      have h2 := sbtw_smul_iff g (a := u) (b := a) (c := b)
      rwa [hgu] at h2
    have b1 := hbot a
    have b2 := hbot b
    have b3 := hbot (g • a)
    have b4 := hbot (g • b)
    have n1 := hne a ha
    have n2 := hne b hb
    simp only [hL] at h1
    grind
  have hmono' : ∀ a b : C, a ≠ u → b ≠ u → (a < b ↔ g⁻¹ • a < g⁻¹ • b) := by
    intro a b ha hb
    rw [hmono (g⁻¹ • a) (g⁻¹ • b) (hne' a ha) (hne' b hb), smul_inv_smul, smul_inv_smul]
  have hv : v ≠ u := huv.ne.symm
  have hy : y ≠ u := by
    rintro rfl
    exact not_crosses_of_mem (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) hc
  have hgv' : g • v ≠ u := hne v hv
  have hgy : g⁻¹ • y ≠ u := hne' y hy
  have hgy' : g⁻¹ • y ≠ y := by
    intro h
    apply hfix y hy
    rw [← h, smul_inv_smul, h]
  -- the translates of `v`
  have hpu : ∀ n : ℕ, (g⁻¹) ^ n • v ≠ u := by
    intro n
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      rw [pow_succ', mul_smul]
      exact hne' _ ih
  have hpe : ∀ n : ℕ, T.IsEdge s(u, (g⁻¹) ^ n • v) := by
    intro n
    have h1 : (g⁻¹) ^ n • u = u := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_smul, ih, hginv]
    have h2 := (T.isEdge_smul_iff ((g⁻¹) ^ n) (a := u) (b := v)).mpr huv
    rwa [h1] at h2
  have hcr := hc
  rw [crosses_iff] at hcr hnc
  have b1 := hbot v
  have b2 := hbot y
  have b3 := hbot (g • v)
  have b4 := hbot (g⁻¹ • y)
  rcases lt_or_gt_of_ne (Ne.symm hgv) with hlt | hlt
  · -- the translates of `v` decrease
    have h1 : y < v := by
      simp only [hL] at hcr
      grind
    have h2 : y < g⁻¹ • y := by
      simp only [hL] at hnc
      grind
    have hdec : ∀ n : ℕ, (g⁻¹) ^ (n + 1) • v < (g⁻¹) ^ n • v := by
      intro n
      induction n with
      | zero =>
        rw [zero_add, pow_one, pow_zero, one_smul, hmono _ _ (hne' v hv) hv, smul_inv_smul]
        exact hlt
      | succ n ih =>
        rw [pow_succ' _ (n + 1), mul_smul, pow_succ' _ n, mul_smul]
        rw [pow_succ', mul_smul] at ih
        exact (hmono' _ _ (hne' _ (hpu n)) (hpu n)).mp ih
    have key : ∀ n : ℕ, y < (g⁻¹) ^ n • v ∧ (g⁻¹) ^ n • v ≤ v := by
      intro n
      induction n with
      | zero => simpa using h1
      | succ n ih =>
        constructor
        · have h3 := (hmono' _ _ hy (hpu n)).mp ih.1
          rw [pow_succ', mul_smul]
          exact lt_trans h2 h3
        · exact le_trans (le_of_lt (hdec n)) ih.2
    have hanti : StrictAnti fun n : ℕ => (g⁻¹) ^ n • v := strictAnti_nat_of_succ_lt hdec
    have hinj : Function.Injective fun n : ℕ => s(u, (g⁻¹) ^ n • v) := by
      intro m n hmn
      simp only [Sym2.eq_iff] at hmn
      rcases hmn with ⟨-, h⟩ | ⟨h, -⟩
      · exact hanti.injective h
      · exact absurd h.symm (hpu n)
    have hmem : ∀ n : ℕ, s(u, (g⁻¹) ^ n • v) ∈
        {t : Sym2 C | (T.label t).isSome ∧ Crosses s(g • v, y) t} := by
      intro n
      refine ⟨hpe n, ?_⟩
      rw [crosses_iff]
      have k1 := (key n).1
      have k2 := (key n).2
      have b5 := hbot ((g⁻¹) ^ n • v)
      simp only [hL]
      grind
    exact Set.infinite_of_injective_forall_mem hinj hmem (T.finite_crosses _)
  · -- the translates of `v` increase
    have h1 : v < y := by
      simp only [hL] at hcr
      grind
    have h2 : g⁻¹ • y < y := by
      simp only [hL] at hnc
      grind
    have hinc : ∀ n : ℕ, (g⁻¹) ^ n • v < (g⁻¹) ^ (n + 1) • v := by
      intro n
      induction n with
      | zero =>
        rw [zero_add, pow_one, pow_zero, one_smul, hmono _ _ hv (hne' v hv), smul_inv_smul]
        exact hlt
      | succ n ih =>
        rw [pow_succ' _ (n + 1), mul_smul, pow_succ' _ n, mul_smul]
        rw [pow_succ', mul_smul] at ih
        exact (hmono' _ _ (hpu n) (hne' _ (hpu n))).mp ih
    have key : ∀ n : ℕ, (g⁻¹) ^ n • v < y ∧ v ≤ (g⁻¹) ^ n • v := by
      intro n
      induction n with
      | zero => simpa using h1
      | succ n ih =>
        constructor
        · have h3 := (hmono' _ _ (hpu n) hy).mp ih.1
          rw [pow_succ', mul_smul]
          exact lt_trans h3 h2
        · exact le_trans ih.2 (le_of_lt (hinc n))
    have hmonoS : StrictMono fun n : ℕ => (g⁻¹) ^ n • v := strictMono_nat_of_lt_succ hinc
    have hinj : Function.Injective fun n : ℕ => s(u, (g⁻¹) ^ n • v) := by
      intro m n hmn
      simp only [Sym2.eq_iff] at hmn
      rcases hmn with ⟨-, h⟩ | ⟨h, -⟩
      · exact hmonoS.injective h
      · exact absurd h.symm (hpu n)
    have hmem : ∀ n : ℕ, s(u, (g⁻¹) ^ n • v) ∈
        {t : Sym2 C | (T.label t).isSome ∧ Crosses s(g • v, y) t} := by
      intro n
      refine ⟨hpe n, ?_⟩
      rw [crosses_iff]
      have k1 := (key n).1
      have k2 := (key n).2
      have b5 := hbot ((g⁻¹) ^ n • v)
      simp only [hL]
      grind
    exact Set.infinite_of_injective_forall_mem hinj hmem (T.finite_crosses _)

/-- The first edge crossed by a pair that crosses none of its translates is not the inner edge
of a folded triangle: the four sides of the square around it are not lifts of the same edge. -/
theorem IsFirstTriangle.label_side_ne {T : IdealTriangulation G p cusp ι} {x y u v w : C} {k : ι}
    (hft : T.IsFirstTriangle x y u v) (hsimple : ∀ g : G, ¬ Crosses s(x, y) s(g • x, g • y))
    (hk : T.label s(u, v) = some k) (hq : T.IsLiftedSquare x u w v) :
    T.label s(x, u) ≠ some k ∧ T.label s(u, w) ≠ some k ∧ T.label s(w, v) ≠ some k ∧
      T.label s(v, x) ≠ some k := by
  obtain ⟨hxuy, hyvx, e_uv, e_xu, e_xv⟩ := id hft
  obtain ⟨f1, f2⟩ := hq.sbtw_faces
  obtain ⟨q1, q2, -, e_uw, e_wv, e_vx, -⟩ := id hq
  have e_vu : T.IsEdge s(v, u) := by rwa [Sym2.eq_swap]
  have e_ux : T.IsEdge s(u, x) := by rwa [Sym2.eq_swap]
  have e_wu : T.IsEdge s(w, u) := by rwa [Sym2.eq_swap]
  have hc : Crosses s(x, y) s(u, v) := hft.crosses
  have hc' : Crosses s(x, y) s(v, u) := by
    have h3 := hc
    rwa [Sym2.eq_swap (a := u) (b := v)] at h3
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · -- the near side `x u`
    have h' : T.label s(u, x) = some k := by rw [Sym2.eq_swap]; exact h
    obtain ⟨g, ⟨g1, g2⟩ | ⟨g1, g2⟩⟩ := T.exists_smul_eq_mk hk h'
    · have hgv : g • v ≠ v := by rw [g2]; exact e_xv.ne
      have h3 := T.crosses_inv_smul_of_fixed g1 e_uv hgv (by rw [g2]; exact hc)
      rw [g2] at h3
      have h4 : v = g⁻¹ • x := by rw [eq_inv_smul_iff, g2]
      rw [h4] at h3
      exact hsimple g⁻¹ h3
    · refine T.not_smul_rotate_face f2.cyclic_right e_uv e_vx e_xu g⁻¹ ?_ ?_
      · rw [inv_smul_eq_iff, g2]
      · rw [inv_smul_eq_iff, g1]
  · -- the far side `u w`
    obtain ⟨g, ⟨g1, g2⟩ | ⟨g1, g2⟩⟩ := T.exists_smul_eq_mk hk h
    · have hs : sbtw w (g • x) u := by
        have h3 := (sbtw_smul_iff g).mpr f2
        rwa [g1, g2] at h3
      have e1 : T.IsEdge s(w, g • x) := by
        have h3 := (T.isEdge_smul_iff g).mpr e_vx
        rwa [g2] at h3
      have e2 : T.IsEdge s(g • x, u) := by
        have h3 := (T.isEdge_smul_iff g).mpr e_xu
        rwa [g1] at h3
      have hv : v = g • x := T.face_unique f1.cyclic_left hs e_wv e_vu e1 e2
      have hx : g⁻¹ • v = x := by rw [inv_smul_eq_iff, hv]
      have hginv : g⁻¹ • u = u := by rw [inv_smul_eq_iff, g1]
      have hgv : g⁻¹ • v ≠ v := by rw [hx]; exact e_xv.ne
      have h3 := T.crosses_inv_smul_of_fixed hginv e_uv hgv (by rw [hx]; exact hc)
      rw [hx, inv_inv, hv] at h3
      exact hsimple g h3
    · exact T.not_smul_rotate_face f1 e_uw e_wv e_vu g g1 g2
  · -- the far side `w v`
    obtain ⟨g, ⟨g1, g2⟩ | ⟨g1, g2⟩⟩ := T.exists_smul_eq_mk hk h
    · have hs : sbtw v (g • x) w := by
        have h3 := (sbtw_smul_iff g).mpr f2
        rwa [g1, g2] at h3
      have e1 : T.IsEdge s(v, g • x) := by
        have h3 := (T.isEdge_smul_iff g).mpr e_vx
        rwa [g2] at h3
      have e2 : T.IsEdge s(g • x, w) := by
        have h3 := (T.isEdge_smul_iff g).mpr e_xu
        rwa [g1] at h3
      have hu : u = g • x := T.face_unique f1.cyclic_right hs e_vu e_uw e1 e2
      have hx : g⁻¹ • u = x := by rw [inv_smul_eq_iff, hu]
      have hginv : g⁻¹ • v = v := by rw [inv_smul_eq_iff, g2]
      have hgu : g⁻¹ • u ≠ u := by rw [hx]; exact e_xu.ne
      have h3 := T.crosses_inv_smul_of_fixed hginv e_vu hgu (by rw [hx]; exact hc')
      rw [hx, inv_inv, hu] at h3
      exact hsimple g h3
    · refine T.not_smul_rotate_face f1.cyclic_right e_vu e_uw e_wv g⁻¹ ?_ ?_
      · rw [inv_smul_eq_iff, g1]
      · rw [inv_smul_eq_iff, g2]
  · -- the near side `v x`
    obtain ⟨g, ⟨g1, g2⟩ | ⟨g1, g2⟩⟩ := T.exists_smul_eq_mk hk h
    · exact T.not_smul_rotate_face f2 e_vx e_xu e_uv g g2 g1
    · have hgu : g • u ≠ u := by rw [g1]; exact e_xu.ne
      have h3 := T.crosses_inv_smul_of_fixed g2 e_vu hgu (by rw [g1]; exact hc')
      rw [g1] at h3
      have h4 : u = g⁻¹ • x := by rw [eq_inv_smul_iff, g1]
      rw [h4] at h3
      exact hsimple g⁻¹ h3

end IdealTriangulation

end FareySet
