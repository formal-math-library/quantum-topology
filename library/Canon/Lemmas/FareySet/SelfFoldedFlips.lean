import Canon.Lemmas.FareySet.FlipInnerEdge
import Canon.Lemmas.FareySet.FlipCommute
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Self-folded corners under diagonal exchanges

A corner `(v, x, y)` between an edge `i` and itself is the inner vertex of a self-folded
triangle with inner edge `i`; the third side `x y` is its outer edge. The number
`μ T = ∑ i, T.cornerCount i i` vanishes exactly for the triangulations without self-folded
triangle. This file computes its change under a diagonal exchange, and shows that exchanging the
outer edge of a self-folded triangle lowers it.

## Main results

* `FareySet.IdealTriangulation.label_of_mem_cornerSet_self`: every face with a side on the inner
  edge of a self-folded triangle is a copy of that triangle.
* `FareySet.IdealTriangulation.IsFlip.sum_cornerCount_self`: with sides `a`, `b`, `c`, `d` of the
  square, `μ T' + [a = d] + [c = b] = μ T + [a = b] + [c = d]`.
* `FareySet.IdealTriangulation.IsFlip.sum_cornerCount_self_lt_iff`: a diagonal exchange lowers
  `μ` exactly when it is that of an outer edge of a self-folded triangle.
* `FareySet.IdealTriangulation.IsFlip.exists_isFlip_adjacent`: a lowering exchange and any other
  exchange close up to a square or a pentagon.
* `FareySet.IdealTriangulation.IsFlip.sum_cornerCount_self_le_of_eq`: in that square or pentagon
  no exchange raises `μ` when the other exchange keeps it.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} [IsFareyAction G C] {ι : Type*}
variable {T T' : IdealTriangulation G p cusp ι}

/-- There is a corner between an edge and itself only where the number of these corners is
positive. -/
theorem cornerCount_self_pos {i : ι} {v x y : C} (h : (v, x, y) ∈ T.cornerSet i i) :
    0 < T.cornerCount i i :=
  (Set.ncard_pos (T.finite_image_cornerSet i i)).mpr ⟨_, Set.mem_image_of_mem _ h⟩

/-- A corner `(v, x, y)` between the edge `i` and itself generates, up to the group and rotation,
all faces with a side on the edge `i`. -/
theorem exists_smul_of_mem_cornerSet_self {v x y a b c : C} {i : ι}
    (h : (v, x, y) ∈ T.cornerSet i i) (hs : sbtw a b c) (hab : T.label s(a, b) = some i)
    (hbc : T.IsEdge s(b, c)) (hca : T.IsEdge s(c, a)) :
    ∃ g : G, (g • v = a ∧ g • x = b ∧ g • y = c) ∨ (g • y = a ∧ g • v = b ∧ g • x = c) := by
  rw [mem_cornerSet_iff] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have evx : T.IsEdge s(v, x) := T.isEdge_of_label_eq_some h2
  have eyv : T.IsEdge s(y, v) := by
    rw [Sym2.eq_swap]
    exact T.isEdge_of_label_eq_some h3
  obtain ⟨g, ⟨g1, g2⟩ | ⟨g1, g2⟩⟩ := T.exists_smul_eq_mk h2 h3
  swap
  · exfalso
    exact T.not_smul_rotate_face h1 evx h4 eyv g⁻¹
      (by rw [inv_smul_eq_iff, g2]) (by rw [inv_smul_eq_iff, g1])
  obtain ⟨k, ⟨k1, k2⟩ | ⟨k1, k2⟩⟩ := T.exists_smul_eq_mk h2 hab
  · refine ⟨k, Or.inl ⟨k1, k2, ?_⟩⟩
    have hs' : sbtw a b (k • y) := by
      have := (sbtw_smul_iff k).mpr h1
      rwa [k1, k2] at this
    have e1 : T.IsEdge s(b, k • y) := by
      have := (T.isEdge_smul_iff k).mpr h4
      rwa [k2] at this
    have e2 : T.IsEdge s(k • y, a) := by
      have := (T.isEdge_smul_iff k).mpr eyv
      rwa [k1] at this
    exact T.corner_unique hs' hs e1 e2 hbc hca
  · have ky : (k * g⁻¹) • y = a := by rw [mul_smul, ← g2, inv_smul_smul, k2]
    have kv : (k * g⁻¹) • v = b := by
      rw [mul_smul]
      nth_rewrite 1 [← g1]
      rw [inv_smul_smul, k1]
    refine ⟨k * g⁻¹, Or.inr ⟨ky, kv, ?_⟩⟩
    have hs' : sbtw a b ((k * g⁻¹) • x) := by
      have := (sbtw_smul_iff (k * g⁻¹)).mpr h1.cyclic_right
      rwa [ky, kv] at this
    have e1 : T.IsEdge s(b, (k * g⁻¹) • x) := by
      have := (T.isEdge_smul_iff (k * g⁻¹)).mpr evx
      rwa [kv] at this
    have e2 : T.IsEdge s((k * g⁻¹) • x, a) := by
      have := (T.isEdge_smul_iff (k * g⁻¹)).mpr h4
      rwa [ky] at this
    exact T.corner_unique hs' hs e1 e2 hbc hca

/-- Every face with a side on the inner edge `i` of a self-folded triangle with outer edge `l`
has its two other sides on `i` and `l`, and `l` is not `i`. -/
theorem label_of_mem_cornerSet_self {v x y a b c : C} {i l : ι}
    (h : (v, x, y) ∈ T.cornerSet i i) (hl : T.label s(x, y) = some l) (hs : sbtw a b c)
    (hab : T.label s(a, b) = some i) (hbc : T.IsEdge s(b, c)) (hca : T.IsEdge s(c, a)) :
    l ≠ i ∧ ((T.label s(b, c) = some l ∧ T.label s(c, a) = some i) ∨
      (T.label s(b, c) = some i ∧ T.label s(c, a) = some l)) := by
  obtain ⟨h1, h2, h3, h4⟩ := T.mem_cornerSet_iff.mp h
  have eyv : T.IsEdge s(y, v) := by
    rw [Sym2.eq_swap]
    exact T.isEdge_of_label_eq_some h3
  have evx : T.IsEdge s(v, x) := T.isEdge_of_label_eq_some h2
  refine ⟨?_, ?_⟩
  · rintro rfl
    obtain ⟨g, ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩⟩ :=
      exists_smul_of_mem_cornerSet_self h h1.cyclic_left hl eyv evx
    · exact T.not_smul_rotate_face h1 evx h4 eyv g g1 g3
    · exact T.not_smul_rotate_face h1 evx h4 eyv g⁻¹
        (by rw [inv_smul_eq_iff, g3]) (by rw [inv_smul_eq_iff, g2])
  · obtain ⟨g, ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩⟩ :=
      exists_smul_of_mem_cornerSet_self h hs hab hbc hca
    · left
      rw [← g1, ← g2, ← g3, T.label_smul_mk, T.label_smul_mk]
      exact ⟨hl, by rw [Sym2.eq_swap]; exact h3⟩
    · right
      rw [← g1, ← g2, ← g3, T.label_smul_mk, T.label_smul_mk]
      exact ⟨h2, hl⟩

/-- Only the outer edge of a self-folded triangle has a corner with its inner edge. -/
theorem cornerCount_eq_zero_of_mem_cornerSet_self {v x y : C} {i j l : ι}
    (h : (v, x, y) ∈ T.cornerSet i i) (hl : T.label s(x, y) = some l) (hji : j ≠ i)
    (hjl : j ≠ l) : T.cornerCount i j = 0 ∧ T.cornerCount j i = 0 := by
  have h1 : T.cornerSet i j = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro ⟨a, b, c⟩ hp
    obtain ⟨hs, hab, hac, hbc⟩ := T.mem_cornerSet_iff.mp hp
    have hca : T.label s(c, a) = some j := by rw [Sym2.eq_swap]; exact hac
    obtain ⟨-, ⟨-, e⟩ | ⟨-, e⟩⟩ :=
      label_of_mem_cornerSet_self h hl hs hab hbc (T.isEdge_of_label_eq_some hca)
    · exact hji (Option.some.inj (hca.symm.trans e))
    · exact hjl (Option.some.inj (hca.symm.trans e))
  have h2 : T.cornerSet j i = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro ⟨a, b, c⟩ hp
    obtain ⟨hs, hab, hac, hbc⟩ := T.mem_cornerSet_iff.mp hp
    have hca : T.label s(c, a) = some i := by rw [Sym2.eq_swap]; exact hac
    obtain ⟨-, ⟨e, -⟩ | ⟨e, -⟩⟩ :=
      label_of_mem_cornerSet_self h hl hs.cyclic_right hca (T.isEdge_of_label_eq_some hab) hbc
    · exact hjl (Option.some.inj (hab.symm.trans e))
    · exact hji (Option.some.inj (hab.symm.trans e))
  simp [cornerCount, h1, h2]

/-- The outer edge of a self-folded triangle is not the inner edge of one. -/
theorem cornerCount_self_eq_zero_of_mem_cornerSet_self {v x y : C} {i l : ι}
    (h : (v, x, y) ∈ T.cornerSet i i) (hl : T.label s(x, y) = some l) :
    T.cornerCount l l = 0 := by
  obtain ⟨h1, h2, h3, -⟩ := T.mem_cornerSet_iff.mp h
  have hyv : T.label s(y, v) = some i := by rw [Sym2.eq_swap]; exact h3
  have hvx : T.label s(v, x) = some i := h2
  have hli : l ≠ i := (label_of_mem_cornerSet_self h hl h1 hvx (T.isEdge_of_label_eq_some hl)
    (T.isEdge_of_label_eq_some hyv)).1
  have hempty : T.cornerSet l l = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro ⟨a, b, c⟩ hp
    obtain ⟨m, hm⟩ := T.isEdge_iff_exists.mp (T.mem_cornerSet_iff.mp hp).2.2.2
    obtain ⟨-, ⟨-, e⟩ | ⟨e, -⟩⟩ := label_of_mem_cornerSet_self hp hm h1.cyclic_left hl
      (T.isEdge_of_label_eq_some hyv) (T.isEdge_of_label_eq_some hvx)
    · exact hli (Option.some.inj (e.symm.trans hvx))
    · exact hli (Option.some.inj (e.symm.trans hyv))
  simp [cornerCount, hempty]

section Square

variable {v₁ v₂ v₃ v₄ : C} {i a b c d : ι}

/-- Two sides of a face of a square on one edge give a corner between that edge and itself. -/
theorem IsLiftedSquare.cornerCount_self_pos (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (ha : T.label s(v₁, v₂) = some a) (hd : T.label s(v₄, v₁) = some a) :
    0 < T.cornerCount a a :=
  IdealTriangulation.cornerCount_self_pos (v := v₁) (x := v₂) (y := v₄)
    ⟨hq.sbtw_faces.2.cyclic_left, ha, by rw [Sym2.eq_swap]; exact hd, hq.2.2.2.2.2.2⟩

variable [DecidableEq ι]

/-- The numbers of corners between two edges other than the exchanged one, before and after a
diagonal exchange. -/
theorem IsFlip.cornerCount_add (hf : T.IsFlip T' i) (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (hi : T.label s(v₂, v₄) = some i) (ha : T.label s(v₁, v₂) = some a)
    (hb : T.label s(v₂, v₃) = some b) (hc : T.label s(v₃, v₄) = some c)
    (hd : T.label s(v₄, v₁) = some d) {h k : ι} (hh : h ≠ i) (hk : k ≠ i) :
    T'.cornerCount h k + ((if h = a then 1 else 0) * (if k = d then 1 else 0) +
        (if h = c then 1 else 0) * (if k = b then 1 else 0)) =
      T.cornerCount h k + ((if h = b then 1 else 0) * (if k = a then 1 else 0) +
        (if h = d then 1 else 0) * (if k = c then 1 else 0)) := by
  have hq' := hf.isLiftedSquare hq hi
  have hi' : T'.label s(v₃, v₁) = some i := by
    rw [Sym2.eq_swap]
    exact hf.label_diagonal hq hi
  obtain ⟨n1, n2, n3, n4⟩ := hf.label_side_ne hq hi
  have ne : ∀ {s : Sym2 C} {j : ι}, T.label s = some j → T.label s ≠ some i →
      T'.label s = some j := fun {s} {j} hj hn =>
    (hf.2 s j fun e => hn (e ▸ hj)).mp hj
  rw [hq'.cornerCount_eq_add hi' (ne hb n2) (ne hc n3) (ne hd n4) (ne ha n1) h k,
    hq.cornerCount_eq_add hi ha hb hc hd h k, hf.outerCornerSet_eq hh hk]
  ring

omit [DecidableEq ι] in
/-- A diagonal exchange cannot have both an adjacent pair of sides on one edge in a face of its
square and one across its diagonal. -/
theorem IsFlip.sides_ne (hf : T.IsFlip T' i) (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (hi : T.label s(v₂, v₄) = some i) (ha : T.label s(v₁, v₂) = some a)
    (hb : T.label s(v₂, v₃) = some b) (hc : T.label s(v₃, v₄) = some c)
    (hd : T.label s(v₄, v₁) = some d) (h : a = d ∨ c = b) : a ≠ b ∧ c ≠ d := by
  obtain ⟨m1, m2, m3, m4⟩ := hf.not_three_sides hq hi ha hb hc hd
  rcases h with rfl | rfl
  · exact ⟨fun e => m2 ⟨e, e.symm⟩, fun e => m3 ⟨e, rfl⟩⟩
  · exact ⟨fun e => m1 ⟨e, rfl⟩, fun e => m4 ⟨e, e.symm⟩⟩

variable [Fintype ι]

/-- The change of the number of self-folded triangles under a diagonal exchange. -/
theorem IsFlip.sum_cornerCount_self (hf : T.IsFlip T' i) (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (hi : T.label s(v₂, v₄) = some i) (ha : T.label s(v₁, v₂) = some a)
    (hb : T.label s(v₂, v₃) = some b) (hc : T.label s(v₃, v₄) = some c)
    (hd : T.label s(v₄, v₁) = some d) :
    (∑ j, T'.cornerCount j j) + ((if a = d then 1 else 0) + (if c = b then 1 else 0)) =
      (∑ j, T.cornerCount j j) + ((if a = b then 1 else 0) + (if c = d then 1 else 0)) := by
  have key : ∀ j, T'.cornerCount j j + ((if a = j then (if a = d then 1 else 0) else 0) +
        (if c = j then (if c = b then 1 else 0) else 0)) =
      T.cornerCount j j + ((if a = j then (if a = b then 1 else 0) else 0) +
        (if c = j then (if c = d then 1 else 0) else 0)) := by
    intro j
    by_cases hj : j = i
    · subst hj
      obtain ⟨n1, -, n3, -⟩ := hf.label_side_ne hq hi
      have ha' : a ≠ j := fun e => n1 (e ▸ ha)
      have hc' : c ≠ j := fun e => n3 (e ▸ hc)
      rw [cornerCount_self_of_isFlip hf, cornerCount_self_of_isFlip hf.symm]
      simp [ha', hc']
    · have := hf.cornerCount_add hq hi ha hb hc hd hj hj
      grind
  have := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = _) fun j _ => key j
  simpa [Finset.sum_add_distrib] using this

end Square

variable [Fintype ι] {α β : ι}

/-- A diagonal exchange lowers the number of self-folded triangles exactly when the exchanged
edge is the outer edge of one. -/
theorem IsFlip.sum_cornerCount_self_lt_iff (hf : T.IsFlip T' α) :
    (∑ j, T'.cornerCount j j) < ∑ j, T.cornerCount j j ↔
      ∃ (i : ι) (v x y : C), (v, x, y) ∈ T.cornerSet i i ∧ T.label s(x, y) = some α := by
  classical
  obtain ⟨v₁, v₂, v₃, v₄, a, b, c, d, hq, -, hi, -, ⟨ha, hb, hc, hd⟩, -⟩ := hf.exists_square
  have hsum := hf.sum_cornerCount_self hq hi ha hb hc hd
  have hex := hf.sides_ne hq hi ha hb hc hd
  constructor
  · intro hlt
    have hcase : a = d ∨ c = b := by grind
    rcases hcase with rfl | rfl
    · exact ⟨a, v₁, v₂, v₄, ⟨hq.sbtw_faces.2.cyclic_left, ha, by rw [Sym2.eq_swap]; exact hd,
        hq.2.2.2.2.2.2⟩, hi⟩
    · exact ⟨c, v₃, v₄, v₂, ⟨hq.sbtw_faces.1.cyclic_left, hc, by rw [Sym2.eq_swap]; exact hb,
        by rw [Sym2.eq_swap]; exact hq.2.2.2.2.2.2⟩, by rw [Sym2.eq_swap]; exact hi⟩
  · rintro ⟨j, v, x, y, hp, hxy⟩
    have hmem : tripleOrbit G (v, x, y) ∈ tripleOrbit G ''
        {p | p ∈ T.cornerSet j j ∧ T.label s(p.2.1, p.2.2) = some α} := ⟨_, ⟨hp, hxy⟩, rfl⟩
    rw [hq.image_cornerSet_opposite hi ha hb hc hd] at hmem
    simp only [Set.mem_ofPred_eq] at hmem
    have hcase : a = d ∨ c = b := by grind
    have := hex hcase
    grind

/-- For the outer edge of a self-folded triangle the square can be chosen with the sides `v₂ v₃`
and `v₃ v₄` on the inner edge. -/
theorem IsFlip.exists_square_of_lt (hf : T.IsFlip T' α)
    (h : (∑ j, T'.cornerCount j j) < ∑ j, T.cornerCount j j) :
    ∃ (v₁ v₂ v₃ v₄ : C) (a i d : ι), T.IsLiftedSquare v₁ v₂ v₃ v₄ ∧
      T.label s(v₂, v₄) = some α ∧ T.label s(v₁, v₂) = some a ∧ T.label s(v₂, v₃) = some i ∧
      T.label s(v₃, v₄) = some i ∧ T.label s(v₄, v₁) = some d := by
  classical
  obtain ⟨v₁, v₂, v₃, v₄, a, b, c, d, hq, -, hi, -, ⟨ha, hb, hc, hd⟩, -⟩ := hf.exists_square
  have hsum := hf.sum_cornerCount_self hq hi ha hb hc hd
  have hcase : a = d ∨ c = b := by grind
  rcases hcase with rfl | rfl
  · exact ⟨v₃, v₄, v₁, v₂, c, a, b, hq.rotate, by rw [Sym2.eq_swap]; exact hi, hc, hd, ha, hb⟩
  · exact ⟨v₁, v₂, v₃, v₄, a, c, d, hq, hi, ha, hb, hc, hd⟩

/-- A triangulation with a self-folded triangle all whose edges are inner has a diagonal exchange
that lowers the number of self-folded triangles. -/
theorem exists_isFlip_sum_lt (hin : ∀ i, T.IsInnerEdge i)
    (h : 0 < ∑ j, T.cornerCount j j) :
    ∃ (α : ι) (T' : IdealTriangulation G p cusp ι), T.IsFlip T' α ∧
      (∑ j, T'.cornerCount j j) < ∑ j, T.cornerCount j j := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  have hne : T.cornerSet i i ≠ ∅ := fun e => hi (by simp [cornerCount, e])
  obtain ⟨⟨v, x, y⟩, hp⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨l, hl⟩ := T.isEdge_iff_exists.mp (T.mem_cornerSet_iff.mp hp).2.2.2
  obtain ⟨T', hf⟩ := T.exists_isFlip_of_isInnerEdge (hin l)
    (cornerCount_self_eq_zero_of_mem_cornerSet_self hp hl)
  exact ⟨l, T', hf, hf.sum_cornerCount_self_lt_iff.mpr ⟨i, v, x, y, hp, hl⟩⟩

variable {Tα Tβ X Y : IdealTriangulation G p cusp ι}

/-- An outer edge of a self-folded triangle stays one after another diagonal exchange. -/
theorem IsFlip.sum_cornerCount_self_lt_of_lt (hα : T.IsFlip Tα α)
    (hlt : (∑ j, Tα.cornerCount j j) < ∑ j, T.cornerCount j j) (hβ : T.IsFlip Tβ β)
    (hne : β ≠ α) (hX : Tβ.IsFlip X α) :
    (∑ j, X.cornerCount j j) < ∑ j, Tβ.cornerCount j j := by
  obtain ⟨i, v, x, y, hp, hxy⟩ := hα.sum_cornerCount_self_lt_iff.mp hlt
  have hiβ : i ≠ β := by
    rintro rfl
    have := cornerCount_self_of_isFlip hβ
    have := cornerCount_self_pos hp
    omega
  obtain ⟨h1, h2, h3, -⟩ := T.mem_cornerSet_iff.mp hp
  have hxy' := (hβ.2 _ α hne.symm).mp hxy
  exact hX.sum_cornerCount_self_lt_iff.mpr ⟨i, v, x, y,
    ⟨h1, (hβ.2 _ i hiβ).mp h2, (hβ.2 _ i hiβ).mp h3, Tβ.isEdge_of_label_eq_some hxy'⟩, hxy'⟩

/-- At most one corner lies between an outer edge of a self-folded triangle and another edge
that can be exchanged. -/
theorem IsFlip.cornerCount_add_le_one (hα : T.IsFlip Tα α)
    (hlt : (∑ j, Tα.cornerCount j j) < ∑ j, T.cornerCount j j) (hβ : T.IsFlip Tβ β) :
    T.cornerCount α β + T.cornerCount β α ≤ 1 := by
  classical
  obtain ⟨v₁, v₂, v₃, v₄, a, i, d, hq, hd', ha, hb, hc, hd⟩ := hα.exists_square_of_lt hlt
  have hiβ : i ≠ β := by
    rintro rfl
    have := cornerCount_self_of_isFlip hβ
    have := hq.rotate.cornerCount_self_pos hc hb
    omega
  have hnot : ¬ (a = β ∧ d = β) := by
    rintro ⟨rfl, rfl⟩
    have := cornerCount_self_of_isFlip hβ
    have := hq.cornerCount_self_pos ha hd
    omega
  rw [hq.cornerCount_left hd' ha hc, hq.cornerCount_right hd' hb hd]
  grind

/-- A diagonal exchange that lowers the number of self-folded triangles and any other one close
up: after one more exchange on either side the two triangulations are equal or differ by one
exchange, up to re-indexing. -/
theorem IsFlip.exists_isFlip_adjacent (hα : T.IsFlip Tα α)
    (hlt : (∑ j, Tα.cornerCount j j) < ∑ j, T.cornerCount j j) (hβ : T.IsFlip Tβ β)
    (hne : β ≠ α) :
    ∃ (X Y : IdealTriangulation G p cusp ι) (σ : Equiv.Perm ι), Tβ.IsFlip X α ∧
      Tα.IsFlip Y β ∧ (Y = X.reindex σ ∨ ∃ k, Y.IsFlip (X.reindex σ) k) := by
  classical
  have hSE : ∀ (U : IdealTriangulation G p cusp ι) (k : ι) (v₁ v₂ v₃ v₄ : C),
      U.IsLiftedSquare v₁ v₂ v₃ v₄ → U.label s(v₂, v₄) = some k →
      U.label s(v₁, v₂) ≠ some k → U.label s(v₂, v₃) ≠ some k → U.label s(v₃, v₄) ≠ some k →
      U.label s(v₄, v₁) ≠ some k → ∃ U' : IdealTriangulation G p cusp ι, U.IsFlip U' k :=
    fun U k _ _ _ _ hq hk h₁ h₂ h₃ h₄ => (hq.exists_isFlip hk h₁ h₂ h₃ h₄).imp fun _ h => h.1
  have hle := hα.cornerCount_add_le_one hlt hβ
  rcases Nat.lt_or_ge (T.cornerCount α β + T.cornerCount β α) 1 with h0 | h1
  · obtain ⟨X, h1, h2⟩ := IsFlip.exists_isFlip_of_cornerCount_eq_zero hSE hα hβ hne.symm
      (by omega) (by omega)
    exact ⟨X, X, 1, h1, h2, Or.inl (reindex_one X).symm⟩
  · obtain ⟨Y, X, h1, h2, h3⟩ := IsFlip.exists_isFlip_of_cornerCount_add_eq_one hSE hα hβ
      hne.symm (by omega)
    exact ⟨X, Y, Equiv.swap α β, h2, h1, Or.inr ⟨α, h3⟩⟩

/-- Exchanging `β` after an outer edge `α` of a self-folded triangle does not create more
self-folded triangles than there are after `α`, if exchanging `β` first keeps their number. -/
theorem IsFlip.sum_cornerCount_self_le_of_eq (hα : T.IsFlip Tα α)
    (hlt : (∑ j, Tα.cornerCount j j) < ∑ j, T.cornerCount j j) (hβ : T.IsFlip Tβ β)
    (hne : β ≠ α) (heq : (∑ j, Tβ.cornerCount j j) = ∑ j, T.cornerCount j j)
    (hY : Tα.IsFlip Y β) :
    (∑ j, Y.cornerCount j j) ≤ ∑ j, Tα.cornerCount j j := by
  classical
  have hbal : ∀ j, 0 < T.cornerCount j β → 0 < T.cornerCount β j → False := by
    intro j hj hj'
    obtain ⟨v₁, v₂, v₃, v₄, a, b, c, d, hq, -, hi, -, ⟨ha, hb, hc, hd⟩, -⟩ := hβ.exists_square
    have hsum := hβ.sum_cornerCount_self hq hi ha hb hc hd
    have hex := hβ.sides_ne hq hi ha hb hc hd
    rw [hq.cornerCount_right hi hb hd] at hj
    rw [hq.cornerCount_left hi ha hc] at hj'
    grind
  obtain ⟨w₁, w₂, w₃, w₄, a', i, d', hq', hi', ha', hb', hc', hd'⟩ := hα.exists_square_of_lt hlt
  have hp : (w₃, w₄, w₂) ∈ T.cornerSet i i :=
    ⟨hq'.sbtw_faces.1.cyclic_left, hc', by rw [Sym2.eq_swap]; exact hb',
      by rw [Sym2.eq_swap]; exact hq'.2.2.2.2.2.2⟩
  have hxy : T.label s(w₄, w₂) = some α := by rw [Sym2.eq_swap]; exact hi'
  have hββ : T.cornerCount β β = 0 := cornerCount_self_of_isFlip hβ
  have hiβ : i ≠ β := by
    rintro rfl
    have := cornerCount_self_pos hp
    omega
  obtain ⟨hz, hz'⟩ := cornerCount_eq_zero_of_mem_cornerSet_self hp hxy hiβ.symm hne
  have hnot : ¬ (a' = β ∧ d' = β) := by
    rintro ⟨rfl, rfl⟩
    have := hq'.cornerCount_self_pos ha' hd'
    omega
  obtain ⟨v₁, v₂, v₃, v₄, a, b, c, d, hq, -, hi, -, ⟨ha, hb, hc, hd⟩, -⟩ := hY.exists_square
  have hsum := hY.sum_cornerCount_self hq hi ha hb hc hd
  by_contra hlt'
  obtain ⟨j, hjb, hja⟩ : ∃ j, (j = b ∨ j = d) ∧ (j = a ∨ j = c) := by
    by_cases hab : a = b
    · exact ⟨a, Or.inl hab, Or.inl rfl⟩
    by_cases hcd : c = d
    · exact ⟨c, Or.inr hcd, Or.inr rfl⟩
    rw [if_neg hab, if_neg hcd] at hsum
    omega
  have h₁ : 0 < Tα.cornerCount j β := by
    rw [hq.cornerCount_right hi hb hd]
    grind
  have h₂ : 0 < Tα.cornerCount β j := by
    rw [hq.cornerCount_left hi ha hc]
    grind
  by_cases hj : j = α
  · subst hj
    rw [hα.cornerCount_left] at h₁
    rw [hα.cornerCount_right] at h₂
    exact hbal j h₂ h₁
  · have e₁ := hα.cornerCount_add hq' hi' ha' hb' hc' hd' hj hne
    have e₂ := hα.cornerCount_add hq' hi' ha' hb' hc' hd' hne hj
    by_cases hji : j = i
    · subst hji
      grind
    · refine hbal j ?_ ?_ <;> grind

end IdealTriangulation

end FareySet
