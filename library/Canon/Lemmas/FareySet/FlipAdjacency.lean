import Canon.Lemmas.FareySet.FlipUnique
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Corners of faces and the adjacency matrix under a diagonal exchange

The number `a i j` of corners between two edges of an ideal triangulation on a Farey set is a
number of orbits of corners of the lifted triangulation. This file computes it around a square:
the corners that touch a lift of the diagonal are, up to the group, the six corners of the two
faces of the square. For two triangulations `T`, `T'` that differ by a diagonal exchange in the
edge `i`, the corners away from the exchanged edge are the same, and this gives the mutation rule
for the adjacency matrices `σ = T.adjacency` and `σ' = T'.adjacency`:

* `σ' h i = - σ h i`;
* `σ' h k = σ h k + a i k * σ h i - a i h * σ k i` for `h`, `k` other than `i`.

The rule holds whether or not sides of the square are lifts of the same edge.

## Main results

* `FareySet.IdealTriangulation.finite_image_cornerSet`: corners between two edges lie in finitely
  many orbits.
* `FareySet.IdealTriangulation.cornerCount_le_two`,
  `FareySet.IdealTriangulation.adjacency_bounds`,
  `FareySet.IdealTriangulation.sum_cornerCount_le_two`: there are at most two corners between
  two edges, the entries of the adjacency matrix lie between `-2` and `2`, and an edge is the
  first side of at most two corners.
* `FareySet.IdealTriangulation.IsLiftedSquare.cornerCount_right`,
  `FareySet.IdealTriangulation.IsLiftedSquare.cornerCount_left`: the numbers of corners between
  the diagonal of a square and another edge, read on the sides of the square.
* `FareySet.IdealTriangulation.IsFlip.exists_square`: the square of a diagonal exchange with the
  indices of its sides.
* `FareySet.IdealTriangulation.IsFlip.cornerCount_right`,
  `FareySet.IdealTriangulation.IsFlip.adjacency_right`,
  `FareySet.IdealTriangulation.IsFlip.adjacency_of_ne`: the mutation rule.
* `FareySet.IdealTriangulation.IsFlip.not_three_sides`: no index is carried by three sides of the
  square of a diagonal exchange.
-/

namespace FareySet

/-- The orbit of a triple of cusps under the group. -/
def tripleOrbit (G : Type*) {C : Type*} [Group G] [MulAction G C] (p : C × C × C) :
    Quotient (MulAction.orbitRel G (C × C × C)) :=
  Quotient.mk _ p

/-- Two triples of cusps have the same orbit exactly when an element of the group maps the first
to the second. -/
theorem tripleOrbit_eq_iff {G : Type*} {C : Type*} [Group G] [MulAction G C] {a b c a' b' c' : C} :
    tripleOrbit G (a, b, c) = tripleOrbit G (a', b', c') ↔
      ∃ g : G, g • a = a' ∧ g • b = b' ∧ g • c = c' := by
  unfold tripleOrbit
  rw [Quotient.eq, ← Setoid.comm']
  change (a', b', c') ∈ MulAction.orbit G (a, b, c) ↔ _
  rw [MulAction.mem_orbit_iff]
  simp only [Prod.smul_mk, Prod.mk.injEq]

/-- The number of elements of a set with at most two given distinct elements, each present under
a condition. -/
theorem ncard_setOf_and_or {α : Type*} {x y : α} (hxy : x ≠ y) (P Q : Prop) [Decidable P]
    [Decidable Q] :
    {q : α | (P ∧ q = x) ∨ (Q ∧ q = y)}.ncard = (if P then 1 else 0) + (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp only [hP, hQ, true_and, false_and, or_false,
    false_or, if_true, if_false, Set.ofPred_false, Set.ncard_empty, Set.ofPred_eq_eq_singleton,
    Set.ncard_singleton]
  have : {q : α | q = x ∨ q = y} = {x, y} := by
    ext q
    simp
  rw [this, Set.ncard_pair hxy]

/-- The indicator of a conjunction is the product of the indicators. -/
theorem ite_and_eq_mul (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P ∧ Q then 1 else 0 : ℕ) = (if P then 1 else 0) * (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} [IsFareyAction G C] {ι : Type*}
variable (T : IdealTriangulation G p cusp ι)

omit [IsFareyAction G C] in
/-- The number of corners between two edges is the number of orbits of corners of the lifted
triangulation. -/
theorem cornerCount_eq (i j : ι) :
    T.cornerCount i j = (tripleOrbit G '' T.cornerSet i j).ncard :=
  rfl

omit [IsFareyAction G C] in
/-- Membership in the set of corners between two edges. -/
theorem mem_cornerSet_iff {i j : ι} {v x y : C} :
    (v, x, y) ∈ T.cornerSet i j ↔
      sbtw v x y ∧ T.label s(v, x) = some i ∧ T.label s(v, y) = some j ∧ T.IsEdge s(x, y) :=
  Iff.rfl

omit [IsFareyAction G C] in
/-- A face is determined by two of its vertices taken in order: the third vertex of the corner
at `v` that starts with the side `v x` is unique. -/
theorem corner_unique {v x y y' : C} (h : sbtw v x y) (h' : sbtw v x y')
    (e1 : T.IsEdge s(x, y)) (e2 : T.IsEdge s(y, v)) (e1' : T.IsEdge s(x, y'))
    (e2' : T.IsEdge s(y', v)) : y = y' :=
  T.face_unique h.cyclic_left h'.cyclic_left e1 e2 e1' e2'

omit [IsFareyAction G C] in
/-- The corners of a re-indexed triangulation. -/
theorem cornerSet_reindex (α : Equiv.Perm ι) (h k : ι) :
    (T.reindex α).cornerSet h k = T.cornerSet (α h) (α k) := by
  ext ⟨v, x, y⟩
  simp only [mem_cornerSet_iff, label_reindex_eq_some_iff, isEdge_reindex_iff]

omit [IsFareyAction G C] in
/-- The numbers of corners of a re-indexed triangulation. -/
theorem cornerCount_reindex (α : Equiv.Perm ι) (h k : ι) :
    (T.reindex α).cornerCount h k = T.cornerCount (α h) (α k) := by
  unfold cornerCount
  rw [cornerSet_reindex]

omit [IsFareyAction G C] in
/-- The adjacency matrix of a re-indexed triangulation. -/
theorem adjacency_reindex (α : Equiv.Perm ι) (h k : ι) :
    (T.reindex α).adjacency h k = T.adjacency (α h) (α k) := by
  unfold adjacency
  rw [cornerCount_reindex, cornerCount_reindex]

/-- The set of corners between two edges is invariant under the group. -/
theorem smul_mem_cornerSet_iff (g : G) {i j : ι} {v x y : C} :
    (g • v, g • x, g • y) ∈ T.cornerSet i j ↔ (v, x, y) ∈ T.cornerSet i j := by
  simp only [mem_cornerSet_iff, sbtw_smul_iff, label_smul_mk, isEdge_smul_iff]

omit [IsFareyAction G C] in
/-- The corners that start with a given ordered pair of cusps lie in at most one orbit. -/
theorem subsingleton_corner (h k : ι) (a₀ b₀ : C) :
    {q | ∃ y, (a₀, b₀, y) ∈ T.cornerSet h k ∧ q = tripleOrbit G (a₀, b₀, y)}.Subsingleton := by
  rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
  rw [mem_cornerSet_iff] at hy hy'
  have e2 : T.IsEdge s(y, a₀) := by
    rw [Sym2.eq_swap]
    exact T.isEdge_of_label_eq_some hy.2.2.1
  have e2' : T.IsEdge s(y', a₀) := by
    rw [Sym2.eq_swap]
    exact T.isEdge_of_label_eq_some hy'.2.2.1
  have hyy : y = y' := T.corner_unique hy.1 hy'.1 hy.2.2.2 e2 hy'.2.2.2 e2'
  rw [hyy]

/-- The corners between two edges lie in the orbits of the corners that start with a given lift
of the first edge, in one direction or the other. -/
theorem image_cornerSet_subset {h : ι} (k : ι) {a₀ b₀ : C} (hs₀ : T.label s(a₀, b₀) = some h) :
    tripleOrbit G '' T.cornerSet h k ⊆
      {q | ∃ y, (a₀, b₀, y) ∈ T.cornerSet h k ∧ q = tripleOrbit G (a₀, b₀, y)} ∪
        {q | ∃ y, (b₀, a₀, y) ∈ T.cornerSet h k ∧ q = tripleOrbit G (b₀, a₀, y)} := by
  rintro _ ⟨⟨v, x, y⟩, hp, rfl⟩
  have hp' := hp
  rw [mem_cornerSet_iff] at hp'
  obtain ⟨g, hg⟩ := T.exists_smul_eq_mk hs₀ hp'.2.1
  rcases hg with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · left
    refine ⟨g⁻¹ • y, ?_, ?_⟩
    · rw [← T.smul_mem_cornerSet_iff g, g1, g2, smul_inv_smul]
      exact hp
    · rw [tripleOrbit_eq_iff]
      exact ⟨g⁻¹, by rw [← g1, inv_smul_smul], by rw [← g2, inv_smul_smul], rfl⟩
  · right
    refine ⟨g⁻¹ • y, ?_, ?_⟩
    · rw [← T.smul_mem_cornerSet_iff g, g1, g2, smul_inv_smul]
      exact hp
    · rw [tripleOrbit_eq_iff]
      exact ⟨g⁻¹, by rw [← g2, inv_smul_smul], by rw [← g1, inv_smul_smul], rfl⟩

/-- The corners between two edges lie in finitely many orbits (at most two). -/
theorem finite_image_cornerSet (h k : ι) : (tripleOrbit G '' T.cornerSet h k).Finite := by
  obtain ⟨s₀, hs₀⟩ := T.exists_label_eq h
  induction s₀ using Sym2.ind with
  | _ a₀ b₀ =>
    exact ((T.subsingleton_corner h k a₀ b₀).finite.union
      (T.subsingleton_corner h k b₀ a₀).finite).subset (T.image_cornerSet_subset k hs₀)

/-- There are at most two corners between two edges. -/
theorem cornerCount_le_two (h k : ι) : T.cornerCount h k ≤ 2 := by
  obtain ⟨s₀, hs₀⟩ := T.exists_label_eq h
  induction s₀ using Sym2.ind with
  | _ a₀ b₀ =>
    have hA := T.subsingleton_corner h k a₀ b₀
    have hB := T.subsingleton_corner h k b₀ a₀
    have h1 := Set.ncard_le_ncard (T.image_cornerSet_subset k hs₀) (hA.finite.union hB.finite)
    have h2 := Set.ncard_union_le
      {q | ∃ y, (a₀, b₀, y) ∈ T.cornerSet h k ∧ q = tripleOrbit G (a₀, b₀, y)}
      {q | ∃ y, (b₀, a₀, y) ∈ T.cornerSet h k ∧ q = tripleOrbit G (b₀, a₀, y)}
    have h3 := (Set.ncard_le_one hA.finite).mpr fun x hx y hy => hA hx hy
    have h4 := (Set.ncard_le_one hB.finite).mpr fun x hx y hy => hB hx hy
    rw [cornerCount_eq]
    omega

omit [IsFareyAction G C] in
/-- At most one index `k` has a corner from a given ordered pair of cusps to a lift of the edge
`k`. -/
theorem eq_of_mem_cornerSet {h k k' : ι} {a₀ b₀ y y' : C} (hy : (a₀, b₀, y) ∈ T.cornerSet h k)
    (hy' : (a₀, b₀, y') ∈ T.cornerSet h k') : k = k' := by
  rw [mem_cornerSet_iff] at hy hy'
  have e2 : T.IsEdge s(y, a₀) := by
    rw [Sym2.eq_swap]
    exact T.isEdge_of_label_eq_some hy.2.2.1
  have e2' : T.IsEdge s(y', a₀) := by
    rw [Sym2.eq_swap]
    exact T.isEdge_of_label_eq_some hy'.2.2.1
  have hyy : y = y' := T.corner_unique hy.1 hy'.1 hy.2.2.2 e2 hy'.2.2.2 e2'
  have h1 := hy.2.2.1
  rw [hyy, hy'.2.2.1] at h1
  exact (Option.some.inj h1).symm

/-- An edge is the first side of at most two corners: the numbers of corners from the edge `h`
to the other edges add up to at most `2`. -/
theorem sum_cornerCount_le_two [Fintype ι] (h : ι) : ∑ k, T.cornerCount h k ≤ 2 := by
  classical
  obtain ⟨s₀, hs₀⟩ := T.exists_label_eq h
  induction s₀ using Sym2.ind with
  | _ a₀ b₀ =>
    have hs₀' : T.label s(b₀, a₀) = some h := by rw [Sym2.eq_swap]; exact hs₀
    have key : ∀ (a b : C) (k : ι),
        {q | ∃ y, (a, b, y) ∈ T.cornerSet h k ∧ q = tripleOrbit G (a, b, y)}.ncard ≤
          if ∃ y, (a, b, y) ∈ T.cornerSet h k then 1 else 0 := by
      intro a b k
      have hA := T.subsingleton_corner h k a b
      by_cases hP : ∃ y, (a, b, y) ∈ T.cornerSet h k
      · rw [if_pos hP]
        exact (Set.ncard_le_one hA.finite).mpr fun x hx y hy => hA hx hy
      · rw [if_neg hP]
        have he : {q | ∃ y, (a, b, y) ∈ T.cornerSet h k ∧ q = tripleOrbit G (a, b, y)} = ∅ := by
          refine Set.eq_empty_of_forall_notMem ?_
          rintro q ⟨y, hy, -⟩
          exact hP ⟨y, hy⟩
        rw [he, Set.ncard_empty]
    have one : ∀ a b : C,
        (∑ k, if ∃ y, (a, b, y) ∈ T.cornerSet h k then 1 else 0) ≤ 1 := by
      intro a b
      rw [← Finset.card_filter]
      refine Finset.card_le_one.mpr ?_
      intro k hk k' hk'
      rw [Finset.mem_filter] at hk hk'
      obtain ⟨y, hy⟩ := hk.2
      obtain ⟨y', hy'⟩ := hk'.2
      exact T.eq_of_mem_cornerSet hy hy'
    have le : ∀ k, T.cornerCount h k ≤
        (if ∃ y, (a₀, b₀, y) ∈ T.cornerSet h k then 1 else 0) +
          (if ∃ y, (b₀, a₀, y) ∈ T.cornerSet h k then 1 else 0) := by
      intro k
      have hA := T.subsingleton_corner h k a₀ b₀
      have hB := T.subsingleton_corner h k b₀ a₀
      have h1 := Set.ncard_le_ncard (T.image_cornerSet_subset k hs₀) (hA.finite.union hB.finite)
      have h2 := Set.ncard_union_le
        {q | ∃ y, (a₀, b₀, y) ∈ T.cornerSet h k ∧ q = tripleOrbit G (a₀, b₀, y)}
        {q | ∃ y, (b₀, a₀, y) ∈ T.cornerSet h k ∧ q = tripleOrbit G (b₀, a₀, y)}
      have h3 := key a₀ b₀ k
      have h4 := key b₀ a₀ k
      rw [cornerCount_eq]
      omega
    calc ∑ k, T.cornerCount h k
        ≤ ∑ k, ((if ∃ y, (a₀, b₀, y) ∈ T.cornerSet h k then 1 else 0) +
          (if ∃ y, (b₀, a₀, y) ∈ T.cornerSet h k then 1 else 0)) :=
          Finset.sum_le_sum fun k _ => le k
      _ = (∑ k, if ∃ y, (a₀, b₀, y) ∈ T.cornerSet h k then 1 else 0) +
          ∑ k, if ∃ y, (b₀, a₀, y) ∈ T.cornerSet h k then 1 else 0 := Finset.sum_add_distrib
      _ ≤ 1 + 1 := add_le_add (one a₀ b₀) (one b₀ a₀)

/-- The entries of the adjacency matrix lie between `-2` and `2`. -/
theorem adjacency_bounds (h k : ι) : -2 ≤ T.adjacency h k ∧ T.adjacency h k ≤ 2 := by
  have h1 := T.cornerCount_le_two h k
  have h2 := T.cornerCount_le_two k h
  unfold adjacency
  omega

section Square

variable {T} {v₁ v₂ v₃ v₄ : C} {i a b c d : ι}

/-- No element of the group exchanges the two ends of the diagonal of a square. -/
theorem IsLiftedSquare.not_smul_swap (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (g : G)
    (h1 : g • v₂ = v₄) (h2 : g • v₄ = v₂) : False :=
  hq.2.2.2.2.2.2.ne (eq_of_smul_eq_of_smul_eq h1 h2)

/-- The corners that end with a lift of the diagonal of a square: up to the group they are the
corners of the two faces of the square at the two ends of the diagonal. -/
theorem IsLiftedSquare.image_cornerSet_right (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (hi : T.label s(v₂, v₄) = some i) (hb : T.label s(v₂, v₃) = some b)
    (hd : T.label s(v₄, v₁) = some d) (h : ι) :
    tripleOrbit G '' T.cornerSet h i =
      {q | (h = b ∧ q = tripleOrbit G (v₂, v₃, v₄)) ∨
        (h = d ∧ q = tripleOrbit G (v₄, v₁, v₂))} := by
  ext q
  constructor
  · rintro ⟨⟨v, x, y⟩, hp, rfl⟩
    rw [mem_cornerSet_iff] at hp
    obtain ⟨hs, hvx, hvy, hxy⟩ := hp
    have hyv : T.label s(y, v) = some i := by rw [Sym2.eq_swap]; exact hvy
    obtain ⟨g, hg⟩ := hq.exists_smul_face hi hs.cyclic_right hyv
      (T.isEdge_of_label_eq_some hvx) hxy
    rcases hg with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
    · right
      have hlab := T.label_smul_mk g v₄ v₁
      rw [g2, g3, hvx, hd] at hlab
      refine ⟨Option.some.inj hlab, ?_⟩
      exact (tripleOrbit_eq_iff.mpr ⟨g, g2, g3, g1⟩).symm
    · left
      have hlab := T.label_smul_mk g v₂ v₃
      rw [g2, g3, hvx, hb] at hlab
      refine ⟨Option.some.inj hlab, ?_⟩
      exact (tripleOrbit_eq_iff.mpr ⟨g, g2, g3, g1⟩).symm
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨_, ⟨hq.sbtw_faces.1, hb, hi, hq.2.2.2.2.1⟩, rfl⟩
    · refine ⟨_, ⟨hq.sbtw_faces.2, hd, ?_, hq.2.2.1⟩, rfl⟩
      rw [Sym2.eq_swap]
      exact hi

/-- The corners that start with a lift of the diagonal of a square: up to the group they are the
corners of the two faces of the square at the two ends of the diagonal. -/
theorem IsLiftedSquare.image_cornerSet_left (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (hi : T.label s(v₂, v₄) = some i) (ha : T.label s(v₁, v₂) = some a)
    (hc : T.label s(v₃, v₄) = some c) (k : ι) :
    tripleOrbit G '' T.cornerSet i k =
      {q | (k = a ∧ q = tripleOrbit G (v₂, v₄, v₁)) ∨
        (k = c ∧ q = tripleOrbit G (v₄, v₂, v₃))} := by
  have ha' : T.label s(v₂, v₁) = some a := by rw [Sym2.eq_swap]; exact ha
  have hc' : T.label s(v₄, v₃) = some c := by rw [Sym2.eq_swap]; exact hc
  have hi' : T.label s(v₄, v₂) = some i := by rw [Sym2.eq_swap]; exact hi
  ext q
  constructor
  · rintro ⟨⟨v, x, y⟩, hp, rfl⟩
    rw [mem_cornerSet_iff] at hp
    obtain ⟨hs, hvx, hvy, hxy⟩ := hp
    have eyv : T.IsEdge s(y, v) := by
      rw [Sym2.eq_swap]
      exact T.isEdge_of_label_eq_some hvy
    obtain ⟨g, hg⟩ := hq.exists_smul_face hi hs hvx hxy eyv
    rcases hg with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
    · left
      have hlab := T.label_smul_mk g v₂ v₁
      rw [g1, g3, hvy, ha'] at hlab
      refine ⟨Option.some.inj hlab, ?_⟩
      exact (tripleOrbit_eq_iff.mpr ⟨g, g1, g2, g3⟩).symm
    · right
      have hlab := T.label_smul_mk g v₄ v₃
      rw [g1, g3, hvy, hc'] at hlab
      refine ⟨Option.some.inj hlab, ?_⟩
      exact (tripleOrbit_eq_iff.mpr ⟨g, g1, g2, g3⟩).symm
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨_, ⟨hq.sbtw_faces.2.cyclic_right, hi, ha', hq.2.2.2.2.2.1⟩, rfl⟩
    · exact ⟨_, ⟨hq.sbtw_faces.1.cyclic_right, hi', hc', hq.2.2.2.1⟩, rfl⟩

/-- The corners that face a lift of the diagonal of a square: up to the group they are the
corners of the two faces of the square opposite to the diagonal. -/
theorem IsLiftedSquare.image_cornerSet_opposite (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (hi : T.label s(v₂, v₄) = some i) (ha : T.label s(v₁, v₂) = some a)
    (hb : T.label s(v₂, v₃) = some b) (hc : T.label s(v₃, v₄) = some c)
    (hd : T.label s(v₄, v₁) = some d) (h k : ι) :
    tripleOrbit G '' {p | p ∈ T.cornerSet h k ∧ T.label s(p.2.1, p.2.2) = some i} =
      {q | ((h = a ∧ k = d) ∧ q = tripleOrbit G (v₁, v₂, v₄)) ∨
        ((h = c ∧ k = b) ∧ q = tripleOrbit G (v₃, v₄, v₂))} := by
  have hb' : T.label s(v₃, v₂) = some b := by rw [Sym2.eq_swap]; exact hb
  have hd' : T.label s(v₁, v₄) = some d := by rw [Sym2.eq_swap]; exact hd
  have hi' : T.label s(v₄, v₂) = some i := by rw [Sym2.eq_swap]; exact hi
  ext q
  constructor
  · rintro ⟨⟨v, x, y⟩, ⟨hp, hpi⟩, rfl⟩
    rw [mem_cornerSet_iff] at hp
    obtain ⟨hs, hvx, hvy, hxy⟩ := hp
    have eyv : T.IsEdge s(y, v) := by
      rw [Sym2.eq_swap]
      exact T.isEdge_of_label_eq_some hvy
    obtain ⟨g, hg⟩ := hq.exists_smul_face hi hs.cyclic_left hpi eyv
      (T.isEdge_of_label_eq_some hvx)
    rcases hg with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
    · left
      have hlab1 := T.label_smul_mk g v₁ v₂
      rw [g1, g3, hvx, ha] at hlab1
      have hlab2 := T.label_smul_mk g v₁ v₄
      rw [g2, g3, hvy, hd'] at hlab2
      refine ⟨⟨Option.some.inj hlab1, Option.some.inj hlab2⟩, ?_⟩
      exact (tripleOrbit_eq_iff.mpr ⟨g, g3, g1, g2⟩).symm
    · right
      have hlab1 := T.label_smul_mk g v₃ v₄
      rw [g1, g3, hvx, hc] at hlab1
      have hlab2 := T.label_smul_mk g v₃ v₂
      rw [g2, g3, hvy, hb'] at hlab2
      refine ⟨⟨Option.some.inj hlab1, Option.some.inj hlab2⟩, ?_⟩
      exact (tripleOrbit_eq_iff.mpr ⟨g, g3, g1, g2⟩).symm
  · rintro (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩)
    · exact ⟨_, ⟨⟨hq.sbtw_faces.2.cyclic_left, ha, hd', hq.2.2.2.2.2.2⟩, hi⟩, rfl⟩
    · refine ⟨_, ⟨⟨hq.sbtw_faces.1.cyclic_left, hc, hb', ?_⟩, hi'⟩, rfl⟩
      rw [Sym2.eq_swap]
      exact hq.2.2.2.2.2.2

variable [DecidableEq ι]

/-- The number of corners that end with the diagonal of a square, read on the square. -/
theorem IsLiftedSquare.cornerCount_right (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (hi : T.label s(v₂, v₄) = some i) (hb : T.label s(v₂, v₃) = some b)
    (hd : T.label s(v₄, v₁) = some d) (h : ι) :
    T.cornerCount h i = (if h = b then 1 else 0) + (if h = d then 1 else 0) := by
  rw [cornerCount_eq, hq.image_cornerSet_right hi hb hd, ncard_setOf_and_or]
  intro he
  obtain ⟨g, g1, -, g3⟩ := tripleOrbit_eq_iff.mp he
  exact hq.not_smul_swap g g1 g3

/-- The number of corners that start with the diagonal of a square, read on the square. -/
theorem IsLiftedSquare.cornerCount_left (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (hi : T.label s(v₂, v₄) = some i) (ha : T.label s(v₁, v₂) = some a)
    (hc : T.label s(v₃, v₄) = some c) (k : ι) :
    T.cornerCount i k = (if k = a then 1 else 0) + (if k = c then 1 else 0) := by
  rw [cornerCount_eq, hq.image_cornerSet_left hi ha hc, ncard_setOf_and_or]
  intro he
  obtain ⟨g, g1, g2, -⟩ := tripleOrbit_eq_iff.mp he
  exact hq.not_smul_swap g g1 g2

/-- The diagonal of a square is the first side of exactly two corners. -/
theorem IsLiftedSquare.sum_cornerCount_left [Fintype ι] (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (hi : T.label s(v₂, v₄) = some i) : ∑ k, T.cornerCount i k = 2 := by
  obtain ⟨a, ha⟩ := T.isEdge_iff_exists.mp hq.2.2.1
  obtain ⟨c, hc⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.1
  simp only [hq.cornerCount_left hi ha hc]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ a),
    if_pos (Finset.mem_univ c)]

/-- The diagonal of a square is the second side of exactly two corners. -/
theorem IsLiftedSquare.sum_cornerCount_right [Fintype ι] (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (hi : T.label s(v₂, v₄) = some i) : ∑ h, T.cornerCount h i = 2 := by
  obtain ⟨b, hb⟩ := T.isEdge_iff_exists.mp hq.2.2.2.1
  obtain ⟨d, hd⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.2.1
  simp only [hq.cornerCount_right hi hb hd]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ b),
    if_pos (Finset.mem_univ d)]

end Square

/-- The corners between two edges that do not face a lift of the edge `i`. -/
def outerCornerSet (i h k : ι) : Set (C × C × C) :=
  {p | p ∈ T.cornerSet h k ∧ T.label s(p.2.1, p.2.2) ≠ some i}

section Square

variable {T} {v₁ v₂ v₃ v₄ : C} {i a b c d : ι} [DecidableEq ι]

/-- The number of corners between two edges, read on a square: the corners that do not face a
lift of the diagonal, plus the corners of the two faces of the square opposite to the diagonal. -/
theorem IsLiftedSquare.cornerCount_eq_add (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (hi : T.label s(v₂, v₄) = some i) (ha : T.label s(v₁, v₂) = some a)
    (hb : T.label s(v₂, v₃) = some b) (hc : T.label s(v₃, v₄) = some c)
    (hd : T.label s(v₄, v₁) = some d) (h k : ι) :
    T.cornerCount h k = (tripleOrbit G '' T.outerCornerSet i h k).ncard +
      ((if h = a then 1 else 0) * (if k = d then 1 else 0) +
        (if h = c then 1 else 0) * (if k = b then 1 else 0)) := by
  have hU : T.cornerSet h k = T.outerCornerSet i h k ∪
      {p | p ∈ T.cornerSet h k ∧ T.label s(p.2.1, p.2.2) = some i} := by
    ext p
    simp only [outerCornerSet, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hfin := T.finite_image_cornerSet h k
  rw [hU, Set.image_union] at hfin
  have hdisj : Disjoint (tripleOrbit G '' T.outerCornerSet i h k)
      (tripleOrbit G '' {p | p ∈ T.cornerSet h k ∧ T.label s(p.2.1, p.2.2) = some i}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨v, x, y⟩, ⟨-, hp⟩, rfl⟩ ⟨⟨v', x', y'⟩, ⟨-, hp'⟩, he⟩
    obtain ⟨g, -, g2, g3⟩ := tripleOrbit_eq_iff.mp he
    apply hp
    have hlab := T.label_smul_mk g x' y'
    rw [g2, g3] at hlab
    rw [hlab]
    exact hp'
  rw [cornerCount_eq, hU, Set.image_union,
    Set.ncard_union_eq hdisj (hfin.subset Set.subset_union_left)
      (hfin.subset Set.subset_union_right),
    hq.image_cornerSet_opposite hi ha hb hc hd, ncard_setOf_and_or, ite_and_eq_mul,
    ite_and_eq_mul]
  intro he
  obtain ⟨g, -, g2, g3⟩ := tripleOrbit_eq_iff.mp he
  exact hq.not_smul_swap g g2 g3

end Square

section Flip

variable {T} {T' : IdealTriangulation G p cusp ι} {i : ι}

omit [IsFareyAction G C] in
/-- A common edge of two triangulations that differ by a diagonal exchange has the same index in
both. -/
theorem IsFlip.label_eq_of_isEdge (hf : T.IsFlip T' i) {s : Sym2 C} (h : T.IsEdge s)
    (h' : T'.IsEdge s) : T'.label s = T.label s :=
  hf.label_eq_of_label_ne h (hf.label_ne_of_isEdge h')

omit [IsFareyAction G C] in
/-- A corner that does not touch the exchanged edge is a corner of the other triangulation. -/
theorem IsFlip.outerCornerSet_subset (hf : T.IsFlip T' i) {h k : ι} (hh : h ≠ i) (hk : k ≠ i) :
    T.outerCornerSet i h k ⊆ T'.outerCornerSet i h k := by
  rintro ⟨v, x, y⟩ ⟨hp, hpi⟩
  rw [mem_cornerSet_iff] at hp
  obtain ⟨hs, hvx, hvy, hxy⟩ := hp
  exact ⟨⟨hs, (hf.2 _ h hh).mp hvx, (hf.2 _ k hk).mp hvy, hf.isEdge_of_label_ne hxy hpi⟩,
    hf.symm.label_ne_of_isEdge hxy⟩

omit [IsFareyAction G C] in
/-- Two triangulations that differ by a diagonal exchange have the same corners away from the
exchanged edge. -/
theorem IsFlip.outerCornerSet_eq (hf : T.IsFlip T' i) {h k : ι} (hh : h ≠ i) (hk : k ≠ i) :
    T'.outerCornerSet i h k = T.outerCornerSet i h k :=
  Set.Subset.antisymm (hf.symm.outerCornerSet_subset hh hk) (hf.outerCornerSet_subset hh hk)

/-- The square of a diagonal exchange with the indices of its sides: there are cusps
`v₁ v₂ v₃ v₄` and indices `a b c d` of the sides `v₁ v₂`, `v₂ v₃`, `v₃ v₄`, `v₄ v₁`, the same in
the two triangulations, such that `v₁ v₂ v₃ v₄` is a square of `T` with diagonal `v₂ v₄` of index
`i`, and `v₂ v₃ v₄ v₁` is a square of `T'` with diagonal `v₃ v₁` of index `i`. -/
theorem IsFlip.exists_square (hf : T.IsFlip T' i) :
    ∃ (v₁ v₂ v₃ v₄ : C) (a b c d : ι), T.IsLiftedSquare v₁ v₂ v₃ v₄ ∧
      T'.IsLiftedSquare v₂ v₃ v₄ v₁ ∧ T.label s(v₂, v₄) = some i ∧
      T'.label s(v₃, v₁) = some i ∧
      (T.label s(v₁, v₂) = some a ∧ T.label s(v₂, v₃) = some b ∧ T.label s(v₃, v₄) = some c ∧
        T.label s(v₄, v₁) = some d) ∧
      (T'.label s(v₁, v₂) = some a ∧ T'.label s(v₂, v₃) = some b ∧ T'.label s(v₃, v₄) = some c ∧
        T'.label s(v₄, v₁) = some d) := by
  obtain ⟨s₀, hs₀⟩ := T.exists_label_eq i
  induction s₀ using Sym2.ind with
  | _ v₂ v₄ =>
    obtain ⟨v₁, v₃, hq, hq', hi'⟩ := hf.exists_isLiftedSquare hs₀
    obtain ⟨a, ha⟩ := T.isEdge_iff_exists.mp hq.2.2.1
    obtain ⟨b, hb⟩ := T.isEdge_iff_exists.mp hq.2.2.2.1
    obtain ⟨c, hc⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.1
    obtain ⟨d, hd⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.2.1
    have ha' := hf.label_eq_of_isEdge hq.2.2.1 hq'.2.2.2.2.2.1
    have hb' := hf.label_eq_of_isEdge hq.2.2.2.1 hq'.2.2.1
    have hc' := hf.label_eq_of_isEdge hq.2.2.2.2.1 hq'.2.2.2.1
    have hd' := hf.label_eq_of_isEdge hq.2.2.2.2.2.1 hq'.2.2.2.2.1
    refine ⟨v₁, v₂, v₃, v₄, a, b, c, d, hq, hq', hs₀, ?_, ⟨ha, hb, hc, hd⟩, ?_⟩
    · rw [Sym2.eq_swap]
      exact hi'
    · rw [ha', hb', hc', hd']
      exact ⟨ha, hb, hc, hd⟩

/-- Under a diagonal exchange in the edge `i`, the corners that end with the new edge `i`
correspond to the corners that start with the old one. -/
theorem IsFlip.cornerCount_right (hf : T.IsFlip T' i) (h : ι) :
    T'.cornerCount h i = T.cornerCount i h := by
  classical
  obtain ⟨v₁, v₂, v₃, v₄, a, b, c, d, hq, hq', hi, hi', ⟨ha, hb, hc, hd⟩, ⟨ha', hb', hc', hd'⟩⟩ :=
    hf.exists_square
  rw [hq'.cornerCount_right hi' hc' ha', hq.cornerCount_left hi ha hc, add_comm]

/-- Under a diagonal exchange in the edge `i`, the corners that start with the new edge `i`
correspond to the corners that end with the old one. -/
theorem IsFlip.cornerCount_left (hf : T.IsFlip T' i) (k : ι) :
    T'.cornerCount i k = T.cornerCount k i :=
  (hf.symm.cornerCount_right k).symm

/-- A diagonal exchange in the edge `i` changes the sign of the entries `σ h i` of the adjacency
matrix. -/
theorem IsFlip.adjacency_right (hf : T.IsFlip T' i) (h : ι) :
    T'.adjacency h i = -T.adjacency h i := by
  unfold adjacency
  rw [hf.cornerCount_right, hf.cornerCount_left]
  ring

/-- The change of the adjacency matrix under a diagonal exchange in the edge `i`, for two edges
`h`, `k` other than `i`: the mutation rule
`σ' h k = σ h k + a i k * σ h i - a i h * σ k i`, valid whether or not sides of the square
coincide. -/
theorem IsFlip.adjacency_of_ne (hf : T.IsFlip T' i) {h k : ι} (hh : h ≠ i) (hk : k ≠ i) :
    T'.adjacency h k = T.adjacency h k + T.cornerCount i k * T.adjacency h i -
      T.cornerCount i h * T.adjacency k i := by
  classical
  obtain ⟨v₁, v₂, v₃, v₄, a, b, c, d, hq, hq', hi, hi', ⟨ha, hb, hc, hd⟩, ⟨ha', hb', hc', hd'⟩⟩ :=
    hf.exists_square
  unfold adjacency
  rw [hq'.cornerCount_eq_add hi' hb' hc' hd' ha' h k,
    hq'.cornerCount_eq_add hi' hb' hc' hd' ha' k h,
    hq.cornerCount_eq_add hi ha hb hc hd h k, hq.cornerCount_eq_add hi ha hb hc hd k h,
    hf.outerCornerSet_eq hh hk, hf.outerCornerSet_eq hk hh,
    hq.cornerCount_left hi ha hc, hq.cornerCount_left hi ha hc,
    hq.cornerCount_right hi hb hd, hq.cornerCount_right hi hb hd]
  push_cast
  ring

/-- If two adjacent sides `v₁ v₂` and `v₂ v₃` of the square of a diagonal exchange are lifts of
the same edge, the element of the group that maps the first to the second fixes their common
end: it folds the square along its diagonal `v₂ v₄`. -/
theorem IsFlip.exists_smul_adjacent_sides (hf : T.IsFlip T' i) {v₁ v₂ v₃ v₄ : C} {j : ι}
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hi : T.label s(v₂, v₄) = some i)
    (h12 : T.label s(v₁, v₂) = some j) (h23 : T.label s(v₂, v₃) = some j) :
    ∃ g : G, g • v₁ = v₃ ∧ g • v₂ = v₂ := by
  obtain ⟨f1, f2⟩ := hq.sbtw_faces
  obtain ⟨-, -, n34, -⟩ := hf.label_side_ne hq hi
  obtain ⟨-, -, e12, e23, e34, e41, e24⟩ := hq
  have e42 : T.IsEdge s(v₄, v₂) := by rwa [Sym2.eq_swap]
  obtain ⟨g, ⟨g1, g2⟩ | ⟨g1, g2⟩⟩ := T.exists_smul_eq_mk h12 h23
  · exfalso
    have hs : sbtw v₂ v₃ (g • v₄) := by
      have := (sbtw_smul_iff g).mpr f2.cyclic_left
      rwa [g1, g2] at this
    have a1 : T.IsEdge s(v₃, g • v₄) := by
      have := (T.isEdge_smul_iff g).mpr e24
      rwa [g2] at this
    have a2 : T.IsEdge s(g • v₄, v₂) := by
      have := (T.isEdge_smul_iff g).mpr e41
      rwa [g1] at this
    have h4 : g • v₄ = v₄ := T.corner_unique hs f1 a1 a2 e34 e42
    have hlab := T.label_smul_mk g v₂ v₄
    rw [g2, h4, hi] at hlab
    exact n34 hlab
  · exact ⟨g, g1, g2⟩

/-- In the square of a diagonal exchange, the sides `v₁ v₂`, `v₂ v₃`, `v₃ v₄` are not lifts of
one edge. -/
theorem IsFlip.not_label_sides_one_two_three (hf : T.IsFlip T' i) {v₁ v₂ v₃ v₄ : C} {j : ι}
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hi : T.label s(v₂, v₄) = some i)
    (h12 : T.label s(v₁, v₂) = some j) (h23 : T.label s(v₂, v₃) = some j)
    (h34 : T.label s(v₃, v₄) = some j) : False := by
  obtain ⟨g₁, a1, a2⟩ := hf.exists_smul_adjacent_sides hq hi h12 h23
  obtain ⟨f1, f2⟩ := hq.sbtw_faces
  have hq' := hq
  obtain ⟨-, -, e12, e23, e34, e41, e24⟩ := hq
  have e42 : T.IsEdge s(v₄, v₂) := by rwa [Sym2.eq_swap]
  obtain ⟨g₂, ⟨b1, b2⟩ | ⟨b1, b2⟩⟩ := T.exists_smul_eq_mk h23 h34
  · exact T.not_smul_rotate_face f1.cyclic_left e34 e42 e23 g₂ b2 b1
  · have c1 : (g₂ * g₁) • v₁ = v₃ := by rw [mul_smul, a1, b2]
    have c2 : (g₂ * g₁) • v₂ = v₄ := by rw [mul_smul, a2, b1]
    have hs : sbtw v₃ v₄ ((g₂ * g₁) • v₄) := by
      have := (sbtw_smul_iff (g₂ * g₁)).mpr f2.cyclic_left
      rwa [c1, c2] at this
    have d1 : T.IsEdge s(v₄, (g₂ * g₁) • v₄) := by
      have := (T.isEdge_smul_iff (g₂ * g₁)).mpr e24
      rwa [c2] at this
    have d2 : T.IsEdge s((g₂ * g₁) • v₄, v₃) := by
      have := (T.isEdge_smul_iff (g₂ * g₁)).mpr e41
      rwa [c1] at this
    have h4 : (g₂ * g₁) • v₄ = v₂ := T.corner_unique hs f1.cyclic_left d1 d2 e42 e23
    exact hq'.not_smul_swap _ c2 h4

/-- In the square of a diagonal exchange, the sides `v₁ v₂`, `v₂ v₃`, `v₄ v₁` are not lifts of
one edge. -/
theorem IsFlip.not_label_sides_one_two_four (hf : T.IsFlip T' i) {v₁ v₂ v₃ v₄ : C} {j : ι}
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hi : T.label s(v₂, v₄) = some i)
    (h12 : T.label s(v₁, v₂) = some j) (h23 : T.label s(v₂, v₃) = some j)
    (h41 : T.label s(v₄, v₁) = some j) : False := by
  obtain ⟨g₁, a1, a2⟩ := hf.exists_smul_adjacent_sides hq hi h12 h23
  obtain ⟨f1, f2⟩ := hq.sbtw_faces
  have hq' := hq
  obtain ⟨-, -, e12, e23, e34, e41, e24⟩ := hq
  have e42 : T.IsEdge s(v₄, v₂) := by rwa [Sym2.eq_swap]
  obtain ⟨g₃, ⟨b1, b2⟩ | ⟨b1, b2⟩⟩ := T.exists_smul_eq_mk h12 h41
  · refine T.not_smul_rotate_face f2.cyclic_left e12 e24 e41 g₃⁻¹ ?_ ?_
    · rw [inv_smul_eq_iff, b2]
    · rw [inv_smul_eq_iff, b1]
  · have c1 : (g₃ * g₁⁻¹) • v₃ = v₁ := by rw [mul_smul, ← a1, inv_smul_smul, b1]
    have c2 : (g₃ * g₁⁻¹) • v₂ = v₄ := by
      rw [mul_smul]
      nth_rewrite 1 [← a2]
      rw [inv_smul_smul, b2]
    have hs : sbtw v₄ v₁ ((g₃ * g₁⁻¹) • v₄) := by
      have := (sbtw_smul_iff (g₃ * g₁⁻¹)).mpr f1
      rwa [c1, c2] at this
    have d1 : T.IsEdge s(v₁, (g₃ * g₁⁻¹) • v₄) := by
      have := (T.isEdge_smul_iff (g₃ * g₁⁻¹)).mpr e34
      rwa [c1] at this
    have d2 : T.IsEdge s((g₃ * g₁⁻¹) • v₄, v₄) := by
      have := (T.isEdge_smul_iff (g₃ * g₁⁻¹)).mpr e42
      rwa [c2] at this
    have h4 : (g₃ * g₁⁻¹) • v₄ = v₂ := T.corner_unique hs f2 d1 d2 e12 e24
    exact hq'.not_smul_swap _ c2 h4

/-- In the square of a diagonal exchange, no index is carried by three of the four sides. -/
theorem IsFlip.not_three_sides (hf : T.IsFlip T' i) {v₁ v₂ v₃ v₄ : C} {a b c d : ι}
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hi : T.label s(v₂, v₄) = some i)
    (ha : T.label s(v₁, v₂) = some a) (hb : T.label s(v₂, v₃) = some b)
    (hc : T.label s(v₃, v₄) = some c) (hd : T.label s(v₄, v₁) = some d) :
    ¬ (a = b ∧ b = c) ∧ ¬ (a = b ∧ b = d) ∧ ¬ (c = d ∧ d = a) ∧ ¬ (c = d ∧ d = b) := by
  have hi' : T.label s(v₄, v₂) = some i := by rw [Sym2.eq_swap]; exact hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    exact hf.not_label_sides_one_two_three hq hi ha hb hc
  · rintro ⟨rfl, rfl⟩
    exact hf.not_label_sides_one_two_four hq hi ha hb hd
  · rintro ⟨rfl, rfl⟩
    exact hf.not_label_sides_one_two_three hq.rotate hi' hc hd ha
  · rintro ⟨rfl, rfl⟩
    exact hf.not_label_sides_one_two_four hq.rotate hi' hc hd hb

end Flip

end IdealTriangulation

end FareySet
