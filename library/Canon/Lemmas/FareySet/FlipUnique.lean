import Canon.Lemmas.FareySet.FlipSquare
import Mathlib.Algebra.Group.End

/-!
# Uniqueness of diagonal exchanges and re-indexing

A diagonal exchange of an ideal triangulation on a Farey set in the edge of a given index is
determined by the triangulation and the index: the new edge is the other diagonal of the square
formed by the two faces along the old one. This file proves it, together with the elementary
properties of the re-indexing of triangulations that are used with it.

## Main results

* `FareySet.IdealTriangulation.IsLiftedSquare.unique`: the square cut by a given diagonal.
* `FareySet.IdealTriangulation.IsLiftedSquare.isQuadrilateral`: a lifted square lies over a square
  of the surface if two sides of one face are not lifts of the edge under its diagonal.
* `FareySet.IdealTriangulation.IsFlip.label_diagonal`: the other diagonal of a square is a lift of
  the exchanged edge of the second triangulation.
* `FareySet.IdealTriangulation.IsFlip.unique`, `FareySet.IdealTriangulation.IsFlip.index_unique`:
  the result of a diagonal exchange is determined by the index, and conversely.
* `FareySet.IdealTriangulation.reindex_reindex`, `FareySet.IdealTriangulation.IsFlip.reindex`:
  re-indexing composes, and is compatible with diagonal exchanges.
* `FareySet.IdealTriangulation.exists_reindex_of_isEdge_iff`: two triangulations with the same
  edges differ by a re-indexing.
* `FareySet.IdealTriangulation.Distant`: no face has a side of index `i` and a side of index `k`.
* `FareySet.IdealTriangulation.IsPentagon`: five cusps span a pentagon cut by the two diagonals
  from the first; `FareySet.IdealTriangulation.IsPentagonOf`: the two diagonals are lifts of two
  given edges and the sides are not.
* `FareySet.IdealTriangulation.IsLiftedSquare.exists_smul_face`: the faces along the lifts of an
  edge.
* `FareySet.IdealTriangulation.IsLiftedSquare.distant`: an edge that is not a side of the square
  around another edge is distant from it.
* `FareySet.IdealTriangulation.Distant.cornerCount_eq_zero`: distant edges have no corner between
  them.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}
variable {T T' T'' : IdealTriangulation G p cusp ι} {i j : ι}

/-- Two ideal triangulations with the same indexed edges are equal. -/
theorem ext_label_iff (h : ∀ (s : Sym2 C) (l : ι), T.label s = some l ↔ T'.label s = some l) :
    T = T' := by
  apply ext_label
  funext s
  cases h1 : T.label s with
  | none =>
    cases h2 : T'.label s with
    | none => rfl
    | some l =>
      have h3 := (h s l).mpr h2
      rw [h1] at h3
      exact h3
  | some l => exact ((h s l).mp h1).symm

/-- The lifts of one edge are the translates of any one of them. -/
theorem label_eq_some_iff_exists_smul {a b : C} (h : T.label s(a, b) = some i) (t : Sym2 C) :
    T.label t = some i ↔ ∃ g : G, t = s(g • a, g • b) := by
  constructor
  · intro ht
    obtain ⟨g, hg⟩ := T.exists_smul_eq s(a, b) t i h ht
    exact ⟨g, by rw [← hg, Sym2.map_mk]⟩
  · rintro ⟨g, rfl⟩
    rw [T.label_smul_mk, h]

/-- In a square cut by a diagonal, the two faces along the diagonal are listed
counterclockwise. -/
theorem IsLiftedSquare.sbtw_faces {v₁ v₂ v₃ v₄ : C} (h : T.IsLiftedSquare v₁ v₂ v₃ v₄) :
    sbtw v₂ v₃ v₄ ∧ sbtw v₄ v₁ v₂ := by
  obtain ⟨h1, h2, -⟩ := h
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v₁
  have b2 := hbot v₂
  have b3 := hbot v₃
  have b4 := hbot v₄
  simp only [hL] at *
  grind

/-- The square cut by a given diagonal is unique. -/
theorem IsLiftedSquare.unique {v₁ v₂ v₃ v₄ w₁ w₃ : C} (h : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (h' : T.IsLiftedSquare w₁ v₂ w₃ v₄) : v₁ = w₁ ∧ v₃ = w₃ := by
  obtain ⟨f1, f2⟩ := h.sbtw_faces
  obtain ⟨f1', f2'⟩ := h'.sbtw_faces
  obtain ⟨-, -, e12, e23, e34, e41, -⟩ := h
  obtain ⟨-, -, e12', e23', e34', e41', -⟩ := h'
  exact ⟨T.face_unique f2 f2' e41 e12 e41' e12', T.face_unique f1 f1' e23 e34 e23' e34'⟩

/-- A square cut by a diagonal is also a square cut by the same diagonal read from its other
end. -/
theorem IsLiftedSquare.rotate {v₁ v₂ v₃ v₄ : C} (h : T.IsLiftedSquare v₁ v₂ v₃ v₄) :
    T.IsLiftedSquare v₃ v₄ v₁ v₂ := by
  obtain ⟨h1, h2, e12, e23, e34, e41, e24⟩ := h
  refine ⟨h2, h1, e34, e41, e12, e23, ?_⟩
  rwa [Sym2.eq_swap]


/-- A lifted square whose first and last sides, those of the face `v₄v₁v₂`, are not lifts of
the edge under its diagonal lies over a square of the surface: no deck transformation maps one of the two faces onto the other. -/
theorem IsLiftedSquare.isQuadrilateral [IsFareyAction G C] {v₁ v₂ v₃ v₄ : C}
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hi : T.label s(v₂, v₄) = some i)
    (h₁ : T.label s(v₁, v₂) ≠ some i) (h₄ : T.label s(v₄, v₁) ≠ some i) :
    T.IsQuadrilateral v₁ v₂ v₃ v₄ := by
  refine ⟨hq, fun g hg => ?_⟩
  obtain ⟨s1, s2, -, e23, e34, -, e24⟩ := hq
  have mem : ∀ x, x = v₂ ∨ x = v₃ ∨ x = v₄ → g • x = v₄ ∨ g • x = v₁ ∨ g • x = v₂ := by
    intro x hx
    have h : g • x ∈ (fun y => g • y) '' ({v₂, v₃, v₄} : Set C) := ⟨x, hx, rfl⟩
    rw [hg] at h
    exact h
  -- the image of the diagonal would be a side of the square, or the diagonal itself
  have hl : ∀ a b, g • v₂ = a → g • v₄ = b → T.label s(a, b) = some i := by
    rintro a b rfl rfl
    rw [T.label_smul_mk, hi]
  have h24 : v₂ ≠ v₄ := e24.ne
  rcases mem v₂ (Or.inl rfl) with h | h | h <;> rcases mem v₄ (Or.inr (Or.inr rfl)) with h' | h' | h'
  · exact h24 (MulAction.injective g (h.trans h'.symm))
  · exact h₄ (hl _ _ h h')
  · exact h24 (eq_of_smul_eq_of_smul_eq h h')
  · exact h₄ (by rw [Sym2.eq_swap]; exact hl _ _ h h')
  · exact h24 (MulAction.injective g (h.trans h'.symm))
  · exact h₁ (hl _ _ h h')
  · -- `g` fixes the diagonal, hence is the identity, and the two faces would be equal
    have h1 := IsFareyAction.eq_one_of_smul_eq g v₂ v₄ h24 h h'
    subst h1
    have h3 := mem v₃ (Or.inr (Or.inl rfl))
    simp only [one_smul] at h3
    rcases h3 with h3 | h3 | h3
    · exact e34.ne h3
    · rw [h3] at s1
      exact sbtw_irrefl_left_right s1
    · exact e23.ne h3.symm
  · exact h₁ (by rw [Sym2.eq_swap]; exact hl _ _ h h')
  · exact h24 (MulAction.injective g (h.trans h'.symm))

/-- A square of the surface is a square when read from the other end of its diagonal. -/
theorem IsQuadrilateral.rotate {v₁ v₂ v₃ v₄ : C} (h : T.IsQuadrilateral v₁ v₂ v₃ v₄) :
    T.IsQuadrilateral v₃ v₄ v₁ v₂ := by
  refine ⟨h.1.rotate, fun g hg => h.2 g⁻¹ ?_⟩
  rw [← hg, Set.image_image]
  simp

section Flip

/-- The other diagonal of a square of the first triangulation cut by a lift of the exchanged
edge is a lift of the exchanged edge of the second triangulation. -/
theorem IsFlip.label_diagonal [IsFareyAction G C] (hf : T.IsFlip T' i) {v₁ v₂ v₃ v₄ : C}
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (h : T.label s(v₂, v₄) = some i) :
    T'.label s(v₁, v₃) = some i := by
  obtain ⟨w₁, w₃, hq', -, hl⟩ := hf.exists_isLiftedSquare h
  obtain ⟨rfl, rfl⟩ := hq.unique hq'
  exact hl

/-- A square of the first triangulation cut by a lift of the exchanged edge is a square of the
second triangulation cut by the other diagonal. -/
theorem IsFlip.isLiftedSquare [IsFareyAction G C] (hf : T.IsFlip T' i) {v₁ v₂ v₃ v₄ : C}
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (h : T.label s(v₂, v₄) = some i) :
    T'.IsLiftedSquare v₂ v₃ v₄ v₁ := by
  obtain ⟨w₁, w₃, hq', hq'', -⟩ := hf.exists_isLiftedSquare h
  obtain ⟨rfl, rfl⟩ := hq.unique hq'
  exact hq''

/-- The sides of a square cut by a lift of the exchanged edge are not lifts of that edge. -/
theorem IsFlip.label_side_ne [IsFareyAction G C] (hf : T.IsFlip T' i) {v₁ v₂ v₃ v₄ : C}
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (h : T.label s(v₂, v₄) = some i) :
    T.label s(v₁, v₂) ≠ some i ∧ T.label s(v₂, v₃) ≠ some i ∧ T.label s(v₃, v₄) ≠ some i ∧
      T.label s(v₄, v₁) ≠ some i := by
  obtain ⟨-, -, e23, e34, e41, e12, -⟩ := hf.isLiftedSquare hq h
  exact ⟨hf.label_ne_of_isEdge e12, hf.label_ne_of_isEdge e23, hf.label_ne_of_isEdge e34,
    hf.label_ne_of_isEdge e41⟩

/-- A lifted square cut by a lift of an edge that can be exchanged lies over a square of the
surface: such an edge has two different faces on its two sides. -/
theorem IsFlip.isQuadrilateral [IsFareyAction G C] (hf : T.IsFlip T' i) {v₁ v₂ v₃ v₄ : C}
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (h : T.label s(v₂, v₄) = some i) :
    T.IsQuadrilateral v₁ v₂ v₃ v₄ :=
  have hs := hf.label_side_ne hq h
  hq.isQuadrilateral h hs.1 hs.2.2.2

/-- The result of a diagonal exchange in the edge of a given index is unique. -/
theorem IsFlip.unique
    [IsFareyAction G C] (hf : T.IsFlip T' i) (hf' : T.IsFlip T'' i) : T' = T'' := by
  obtain ⟨s₀, hs₀⟩ := T.exists_label_eq i
  induction s₀ using Sym2.ind with
  | _ a b =>
    obtain ⟨v₁, v₃, hq, -, hl⟩ := hf.exists_isLiftedSquare hs₀
    have hl' := hf'.label_diagonal hq hs₀
    have key : ∀ U U' : IdealTriangulation G p cusp ι, T.IsFlip U i → T.IsFlip U' i →
        U.label s(v₁, v₃) = some i → U'.label s(v₁, v₃) = some i →
        ∀ (s : Sym2 C) (l : ι), U.label s = some l → U'.label s = some l := by
      intro U U' hU hU' h1 h2 s l hsl
      by_cases hli : l = i
      · subst hli
        obtain ⟨g, rfl⟩ := (label_eq_some_iff_exists_smul h1 s).mp hsl
        rw [U'.label_smul_mk, h2]
      · exact (hU'.2 s l hli).mp ((hU.2 s l hli).mpr hsl)
    exact ext_label_iff fun s l => ⟨key T' T'' hf hf' hl hl' s l, key T'' T' hf' hf hl' hl s l⟩

/-- Two triangulations differ by a diagonal exchange in the edge of at most one index. -/
theorem IsFlip.index_unique (hf : T.IsFlip T' i) (hf' : T.IsFlip T' j) : i = j := by
  by_contra hij
  apply hf.1
  refine ext_label_iff fun s l => ?_
  by_cases hl : l = i
  · subst hl
    exact hf'.2 s l hij
  · exact hf.2 s l hl

end Flip

section Reindex

/-- The index of a pair in a re-indexed triangulation. -/
theorem label_reindex_eq_some_iff (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
    (s : Sym2 C)
    (l : ι) : (T.reindex α).label s = some l ↔ T.label s = some (α l) := by
  change (T.label s).map α.symm = some l ↔ _
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [hm, Equiv.apply_symm_apply]
  · intro h
    exact ⟨α l, h, Equiv.symm_apply_apply _ _⟩

/-- A re-indexed triangulation has the same edges. -/
theorem isEdge_reindex_iff (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (s : Sym2 C) :
    (T.reindex α).IsEdge s ↔ T.IsEdge s := by
  change ((T.label s).map α.symm).isSome ↔ _
  rw [Option.isSome_map]
  rfl

/-- Re-indexing twice is re-indexing by the product. -/
theorem reindex_reindex (T : IdealTriangulation G p cusp ι) (α β : Equiv.Perm ι) :
    (T.reindex α).reindex β = T.reindex (α * β) := by
  refine ext_label_iff fun s l => ?_
  rw [label_reindex_eq_some_iff, label_reindex_eq_some_iff, label_reindex_eq_some_iff]
  rfl

/-- Re-indexing by the identity does nothing. -/
theorem reindex_one (T : IdealTriangulation G p cusp ι) : T.reindex 1 = T := by
  refine ext_label_iff fun s l => ?_
  rw [label_reindex_eq_some_iff]
  rfl

/-- Re-indexing by a permutation is injective. -/
theorem reindex_injective (α : Equiv.Perm ι) (h : T.reindex α = T'.reindex α) : T = T' := by
  have h2 := congrArg (fun U => U.reindex α⁻¹) h
  simp only [reindex_reindex, mul_inv_cancel, reindex_one] at h2
  exact h2

/-- A triangulation is re-indexed to the same triangulation by at most one permutation. -/
theorem reindex_eq_reindex_iff (T : IdealTriangulation G p cusp ι) (α β : Equiv.Perm ι) :
    T.reindex α = T.reindex β ↔ α = β := by
  constructor
  · intro h
    ext l
    obtain ⟨s, hs⟩ := (T.reindex α).exists_label_eq l
    have h1 := (label_reindex_eq_some_iff T α s l).mp hs
    rw [h] at hs
    have h2 := (label_reindex_eq_some_iff T β s l).mp hs
    rw [h1] at h2
    exact Option.some.inj h2
  · rintro rfl
    rfl

/-- Re-indexing is compatible with diagonal exchanges. -/
theorem IsFlip.reindex (hf : T.IsFlip T' i) (α : Equiv.Perm ι) :
    (T.reindex α).IsFlip (T'.reindex α) (α.symm i) := by
  refine ⟨fun h => hf.1 (reindex_injective α h), fun s l hl => ?_⟩
  rw [label_reindex_eq_some_iff, label_reindex_eq_some_iff]
  apply hf.2
  intro h
  apply hl
  rw [← h, Equiv.symm_apply_apply]

/-- Two triangulations with the same edges differ by a re-indexing. -/
theorem exists_reindex_of_isEdge_iff {T T' : IdealTriangulation G p cusp ι}
    (h : ∀ s, T.IsEdge s ↔ T'.IsEdge s) : ∃ α : Equiv.Perm ι, T = T'.reindex α := by
  have key : ∀ U U' : IdealTriangulation G p cusp ι, (∀ s, U.IsEdge s → U'.IsEdge s) →
      ∀ l : ι, ∃ m : ι, ∀ s, U.label s = some l → U'.label s = some m := by
    intro U U' hUU' l
    obtain ⟨s₀, hs₀⟩ := U.exists_label_eq l
    obtain ⟨m, hm⟩ := U'.isEdge_iff_exists.mp (hUU' s₀ (U.isEdge_of_label_eq_some hs₀))
    refine ⟨m, fun s hs => ?_⟩
    obtain ⟨g, rfl⟩ := U.exists_smul_eq s₀ s l hs₀ hs
    rw [U'.label_smul, hm]
  choose f hf using key T T' fun s => (h s).mp
  choose f' hf' using key T' T fun s => (h s).mpr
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
  refine ⟨⟨f, f', h1, h2⟩, ext_label_iff fun s l => ?_⟩
  rw [label_reindex_eq_some_iff]
  constructor
  · exact hf l s
  · intro hs
    have h3 := hf' (f l) s hs
    rwa [h1] at h3

end Reindex

end IdealTriangulation

end FareySet

/-!
## Configurations of two edges: distant edges and pentagons

The relations between diagonal exchanges of ideal triangulations involve two edges of a
triangulation in one of two positions: either no face has a side on each of them (the two
exchanges then commute), or the faces along them form a pentagon cut by two diagonals from one
vertex (the pentagon relation). This section defines the two configurations on a Farey set and
proves that a face along a lift of an edge is a translate of a face of any square cut by a lift
of that edge.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}
variable {T : IdealTriangulation G p cusp ι} {i k : ι}

/-- The edges of indices `i` and `k` of the triangulation `T` are *distant*: no face of `T` has a
side that is a lift of the edge `i` and a side that is a lift of the edge `k`. -/
def Distant (T : IdealTriangulation G p cusp ι) (i k : ι) : Prop :=
  ∀ a b c : C, T.label s(a, b) = some i → T.label s(a, c) = some k → ¬ T.IsEdge s(b, c)

/-- The cusps `p₁`, …, `p₅` span a *pentagon* of the triangulation `T` cut by the two diagonals
from `p₁`: they occur in this order counterclockwise, and the five sides and the diagonals
`p₁ p₃` and `p₁ p₄` are lifts of edges. -/
def IsPentagon (T : IdealTriangulation G p cusp ι) (p₁ p₂ p₃ p₄ p₅ : C) : Prop :=
  sbtw p₁ p₂ p₃ ∧ sbtw p₁ p₃ p₄ ∧ sbtw p₁ p₄ p₅ ∧ T.IsEdge s(p₁, p₂) ∧ T.IsEdge s(p₂, p₃) ∧
    T.IsEdge s(p₃, p₄) ∧ T.IsEdge s(p₄, p₅) ∧ T.IsEdge s(p₅, p₁) ∧ T.IsEdge s(p₁, p₃) ∧
    T.IsEdge s(p₁, p₄)

/-- The cusps `p₁`, …, `p₅` span a pentagon of the triangulation `T` whose two diagonals from `p₁`
are lifts of the edges of indices `i` and `k`, in one order or the other, and whose five sides
are lifts of neither. -/
def IsPentagonOf (T : IdealTriangulation G p cusp ι) (i k : ι) (p₁ p₂ p₃ p₄ p₅ : C) : Prop :=
  T.IsPentagon p₁ p₂ p₃ p₄ p₅ ∧
    ((T.label s(p₁, p₃) = some i ∧ T.label s(p₁, p₄) = some k) ∨
      (T.label s(p₁, p₃) = some k ∧ T.label s(p₁, p₄) = some i)) ∧
    ∀ l, l = i ∨ l = k → T.label s(p₁, p₂) ≠ some l ∧ T.label s(p₂, p₃) ≠ some l ∧
      T.label s(p₃, p₄) ≠ some l ∧ T.label s(p₄, p₅) ≠ some l ∧ T.label s(p₅, p₁) ≠ some l

/-- Distant edges have no corner between them, in either order. -/
theorem Distant.cornerCount_eq_zero (h : T.Distant i k) :
    T.cornerCount i k = 0 ∧ T.cornerCount k i = 0 := by
  have h1 : T.cornerSet i k = ∅ := by
    ext p
    simp only [cornerSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, hi, hk, he⟩
    exact h _ _ _ hi hk he
  have h2 : T.cornerSet k i = ∅ := by
    ext p
    simp only [cornerSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, hk, hi, he⟩
    refine h _ _ _ hi hk ?_
    rwa [Sym2.eq_swap]
  unfold cornerCount
  rw [h1, h2]
  simp

/-- A face with a side that is a lift of the edge `k` is a translate of one of the two faces of
any square cut by a lift of the edge `k`. -/
theorem IsLiftedSquare.exists_smul_face
    [IsFareyAction G C] {a b c d p q r : C} (hq : T.IsLiftedSquare a b c d)
    (hk : T.label s(b, d) = some k) (hpqr : sbtw p q r) (hpq : T.label s(p, q) = some k)
    (hqr : T.IsEdge s(q, r)) (hrp : T.IsEdge s(r, p)) :
    ∃ g : G, (g • b = p ∧ g • d = q ∧ g • a = r) ∨ (g • d = p ∧ g • b = q ∧ g • c = r) := by
  obtain ⟨f1, f2⟩ := hq.sbtw_faces
  obtain ⟨-, -, eab, ebc, ecd, eda, -⟩ := hq
  obtain ⟨g, hg⟩ := T.exists_smul_eq_mk hk hpq
  refine ⟨g, ?_⟩
  rcases hg with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · left
    refine ⟨g1, g2, ?_⟩
    have hs : sbtw q (g • a) p := by
      have := (sbtw_smul_iff g).mpr f2
      rwa [g1, g2] at this
    have e1 : T.IsEdge s(q, g • a) := by
      have := (T.isEdge_smul_iff g).mpr eda
      rwa [g2] at this
    have e2 : T.IsEdge s(g • a, p) := by
      have := (T.isEdge_smul_iff g).mpr eab
      rwa [g1] at this
    exact (T.face_unique hpqr.cyclic_left hs hqr hrp e1 e2).symm
  · right
    refine ⟨g2, g1, ?_⟩
    have hs : sbtw q (g • c) p := by
      have := (sbtw_smul_iff g).mpr f1
      rwa [g1, g2] at this
    have e1 : T.IsEdge s(q, g • c) := by
      have := (T.isEdge_smul_iff g).mpr ebc
      rwa [g1] at this
    have e2 : T.IsEdge s(g • c, p) := by
      have := (T.isEdge_smul_iff g).mpr ecd
      rwa [g2] at this
    exact (T.face_unique hpqr.cyclic_left hs hqr hrp e1 e2).symm

/-- If no side of a square cut by a lift of the edge `k` is a lift of the edge `i`, then the
edges `i` and `k` are distant. -/
theorem IsLiftedSquare.distant [IsFareyAction G C] {a b c d : C} (hq : T.IsLiftedSquare a b c d)
    (hk : T.label s(b, d) = some k) (h1 : T.label s(a, b) ≠ some i)
    (h2 : T.label s(b, c) ≠ some i) (h3 : T.label s(c, d) ≠ some i)
    (h4 : T.label s(d, a) ≠ some i) : T.Distant i k := by
  intro p q r hpq hpr hqr
  have epq := T.isEdge_of_label_eq_some hpq
  have epr := T.isEdge_of_label_eq_some hpr
  have hrq : T.IsEdge s(r, q) := by rwa [Sym2.eq_swap]
  have hqp : T.IsEdge s(q, p) := by rwa [Sym2.eq_swap]
  rcases sbtw_or_sbtw epr.ne epq.ne hqr.ne.symm with hs | hs
  · -- the face `p r q`
    obtain ⟨g, ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩⟩ := hq.exists_smul_face hk hs hpr hrq hqp
    · apply h1
      rw [← g1, ← g3, T.label_smul_mk, Sym2.eq_swap] at hpq
      exact hpq
    · apply h3
      rw [← g1, ← g3, T.label_smul_mk, Sym2.eq_swap] at hpq
      exact hpq
  · -- the face `r p q`
    have hrp : T.label s(r, p) = some k := by rw [Sym2.eq_swap]; exact hpr
    obtain ⟨g, ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩⟩ :=
      hq.exists_smul_face hk hs.cyclic_right hrp epq hqr
    · apply h4
      rw [← g2, ← g3, T.label_smul_mk] at hpq
      exact hpq
    · apply h2
      rw [← g2, ← g3, T.label_smul_mk] at hpq
      exact hpq

end IdealTriangulation

end FareySet
