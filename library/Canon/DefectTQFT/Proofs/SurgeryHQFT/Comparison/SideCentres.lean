/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.PatternExchange
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.SystemSum
import Canon.Lemmas.StateSum.Pattern

/-!
# The middles in the open part of a side

An exchange of a pattern has two sides of five facets, each with an open part: its points with no
coordinate zero outside the side.  Of the middles of edges and faces and of the vertices of a
system, those in the open part of a side are the inner edges, triangles and vertex of the side,
each named once by vertices of the five.

## Main definitions

* `DefectTQFT.TetraSystem.IsOpenSide`: a side of five facets with its open part.
* `DefectTQFT.TetraSystem.edgePoint`, `DefectTQFT.TetraSystem.facePoint`: the middles named by
  vertices of the five.

## Main results

* `DefectTQFT.TetraSystem.IsPatternExchange.isOpenSide_old`,
  `DefectTQFT.TetraSystem.IsPatternExchange.isOpenSide_new`: the two sides of an exchange.
* `DefectTQFT.TetraSystem.IsOpenSide.filter_edgeCentres`,
  `DefectTQFT.TetraSystem.IsOpenSide.filter_faceCentres`,
  `DefectTQFT.TetraSystem.IsOpenSide.card_filter_vertexPoints`: the middles and vertices in the
  open part.
-/

open Function Set
open scoped Classical

universe w'

noncomputable section

namespace DefectTQFT

namespace TetraSystem

open ModelBall (point)
open StateSum (sideEdges sideTriangles)

/-- A vertex of the five other than two given ones. -/
def third (a b : Fin 5) : Fin 5 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

theorem third_ne (a b : Fin 5) : a ≠ third a b ∧ b ≠ third a b := by
  revert a b
  decide

/-- The system `T` contains a side of five facets: the tetrahedra `cells p`, `p ∈ P`, are read by
the coordinates `c` in the space `Z` and carried by `F`; the part `inner` of `Z` holds their
points with no coordinate zero outside `P`, and there `F` is injective and meets no other
tetrahedron. -/
structure IsOpenSide {W Z : Type} [TopologicalSpace W] {B : Set W}
    (c : Fin 5 → stdSimplex ℝ (Fin 4) → Z) (F : Z → W) (inner : Set Z) (T : TetraSystem W B)
    (P : Finset (Fin 5)) (cells : Fin 5 → Fin T.card) : Prop where
  /-- Its tetrahedra. -/
  cell_eq : ∀ p ∈ P, ∀ y, T.cell (cells p) y = F (c p y)
  /-- Equal coordinates give one point. -/
  coord_eq : ∀ p q y y', point p y = point q y' → c p y = c q y'
  /-- On the side only they do. -/
  point_eq : ∀ p ∈ P, ∀ q ∈ P, ∀ y y', c p y = c q y' → point p y = point q y'
  /-- The open part. -/
  inner_iff : ∀ p ∈ P, ∀ y, c p y ∈ inner ↔ ∀ q ∉ P, point p y q ≠ 0
  /-- The open part is embedded. -/
  injective_inner : ∀ x y : Z, x ∈ inner → F x = F y → x = y
  /-- The other tetrahedra keep off it. -/
  off_inner : ∀ x ∈ inner, ∀ t, t ∉ cells '' ↑P → ∀ y, T.cell t y ≠ F x

namespace IsPatternExchange

variable {W Z : Type} [TopologicalSpace W] {B : Set W} {c : Fin 5 → stdSimplex ℝ (Fin 4) → Z}
  {F : Z → W} {inner : Set Z} {T T' : TetraSystem W B} {P : Finset (Fin 5)}
  {old : Fin 5 → Fin T.card} {new : Fin 5 → Fin T'.card} {outside : Fin T.card → Fin T'.card}
  (h : IsPatternExchange c F inner T T' P old new outside)

include h in
/-- The first side. -/
theorem isOpenSide_old : IsOpenSide c F inner T P old where
  cell_eq := h.cell_old
  coord_eq := h.coord_eq
  point_eq _ hp _ hq _ _ := h.point_eq_old hp hq
  inner_iff p hp y := (h.old_mem_inner_iff p hp y).trans
    (forall₂_congr fun q _ => ((point p y).2.1 q).lt_iff_ne')
  injective_inner := h.injective_inner
  off_inner := h.off_inner_old

include h in
/-- The second side. -/
theorem isOpenSide_new : IsOpenSide c F inner T' Pᶜ new where
  cell_eq q hq := h.cell_new q (Finset.mem_compl.1 hq)
  coord_eq := h.coord_eq
  point_eq q hq q' hq' := h.point_eq q (Finset.mem_compl.1 hq) q' (Finset.mem_compl.1 hq')
  inner_iff q hq y := (h.new_mem_inner_iff q (Finset.mem_compl.1 hq) y).trans
    ⟨fun H p hp => ((point q y).2.1 p).lt_iff_ne'.1 (H p (by simpa using hp)),
      fun H p hp => ((point q y).2.1 p).lt_iff_ne'.2 (H p (by simpa using hp))⟩
  injective_inner := h.injective_inner
  off_inner := h.off_inner_new

end IsPatternExchange

variable {W Z : Type} (c : Fin 5 → stdSimplex ℝ (Fin 4) → Z) (F : Z → W)

/-- The middle of the edge between two of the five vertices. -/
def edgePoint (x : Fin 5 × Fin 5) : W :=
  F (c (third x.1 x.2) (edgeMiddle (place (third x.1 x.2) x.1) (place (third x.1 x.2) x.2)))

/-- The middle of the triangle that misses two of the five vertices. -/
def facePoint (x : Fin 5 × Fin 5) : W :=
  F (c x.1 (faceMiddle (place x.1 x.2)))

theorem edgeMiddle_mem_open_iff {P : Finset (Fin 5)} {p a b : Fin 5} (ha : a ≠ p) (hb : b ≠ p)
    (hab : a ≠ b) :
    (∀ q ∉ P, point p (edgeMiddle (place p a) (place p b)) q ≠ 0) ↔ Pᶜ ⊆ {a, b} := by
  rw [ModelBall.point_edgeMiddle ha hb]
  simp only [edgeMiddle_apply hab, Finset.subset_iff, Finset.mem_compl, Finset.mem_insert,
    Finset.mem_singleton]
  exact forall₂_congr fun q _ => by split_ifs with h <;> simp [h]

theorem point_faceMiddle_eq_zero_iff {p q : Fin 5} (h : q ≠ p) (r : Fin 5) :
    point p (faceMiddle (place p q)) r = 0 ↔ r = p ∨ r = q := by
  rcases eq_or_ne r p with rfl | hr
  · simp [ModelBall.point_apply_self]
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hr
  rw [ModelBall.point_apply, faceMiddle_eq_zero_iff, or_iff_right hr]
  exact ⟨fun e => by rw [e, succAbove_place h], fun e => by rw [← e, place_succAbove]⟩

/-- An edge or triangle is inner for one of two complementary sides only if it has a facet there. -/
theorem exists_mem_ne_of_subset {P : Finset (Fin 5)} {a b : Fin 5} (h : Pᶜ ⊆ {a, b}) :
    ∃ p ∈ P, a ≠ p ∧ b ≠ p := by
  by_contra hn
  have hsub : (Finset.univ : Finset (Fin 5)) ⊆ {a, b} := fun p _ => by
    by_cases hp : p ∈ P
    · by_contra hp'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp'
      exact hn ⟨p, hp, Ne.symm hp'.1, Ne.symm hp'.2⟩
    · exact h (Finset.mem_compl.2 hp)
  simpa using (Finset.card_le_card hsub).trans Finset.card_le_two

variable [TopologicalSpace W] {B : Set W} {inner : Set Z} {T : TetraSystem W B}
  {P : Finset (Fin 5)} {cells : Fin 5 → Fin T.card}

variable {c F}

namespace IsOpenSide

variable (h : IsOpenSide c F inner T P cells)

include h in
theorem edgeCentre_cells {p a b : Fin 5} (hp : p ∈ P) (ha : a ≠ p) (hb : b ≠ p) :
    T.edgeCentre (cells p) (place p a) (place p b) = edgePoint c F (a, b) := by
  obtain ⟨h₁, h₂⟩ := third_ne a b
  rw [edgeCentre, h.cell_eq p hp, edgePoint]
  exact congrArg F (h.coord_eq _ _ _ _
    (by rw [ModelBall.point_edgeMiddle ha hb, ModelBall.point_edgeMiddle h₁ h₂]))

include h in
theorem facePoint_comm {p q : Fin 5} (hpq : q ≠ p) :
    facePoint c F (p, q) = facePoint c F (q, p) :=
  congrArg F (h.coord_eq _ _ _ _ (ModelBall.point_face_comm hpq _))

include h in
theorem faceCentre_cells {p q : Fin 5} (hp : p ∈ P) (hq : q ≠ p) :
    T.faceCentre (cells p) (place p q) = facePoint c F (min p q, max p q) := by
  rw [faceCentre, h.cell_eq p hp]
  rcases le_total p q with e | e
  · rw [min_eq_left e, max_eq_right e]
    rfl
  · rw [min_eq_right e, max_eq_left e, ← h.facePoint_comm hq]
    rfl

include h in
theorem coord_mem_inner_iff {p : Fin 5} (hp : p ∈ P) (y : stdSimplex ℝ (Fin 4)) :
    F (c p y) ∈ F '' inner ↔ ∀ q ∉ P, point p y q ≠ 0 := by
  rw [← h.inner_iff p hp y]
  exact ⟨fun ⟨z, hz, e⟩ => h.injective_inner z _ hz e ▸ hz, fun hy => ⟨_, hy, rfl⟩⟩

include h in
theorem cell_notMem_inner {t : Fin T.card} (ht : t ∉ cells '' ↑P) (y : stdSimplex ℝ (Fin 4)) :
    T.cell t y ∉ F '' inner := fun ⟨z, hz, e⟩ => h.off_inner z hz t ht y e.symm

include h in
theorem edgePoint_mem_inner_iff {p a b : Fin 5} (hp : p ∈ P) (ha : a ≠ p) (hb : b ≠ p)
    (hab : a ≠ b) : edgePoint c F (a, b) ∈ F '' inner ↔ Pᶜ ⊆ {a, b} := by
  rw [← h.edgeCentre_cells hp ha hb, edgeCentre, h.cell_eq p hp, h.coord_mem_inner_iff hp,
    edgeMiddle_mem_open_iff ha hb hab]

include h in
theorem facePoint_mem_inner_iff {p q : Fin 5} (hp : p ∈ P) (hq : q ≠ p) :
    facePoint c F (p, q) ∈ F '' inner ↔ q ∈ P := by
  rw [facePoint, h.coord_mem_inner_iff hp]
  simp only [ne_eq, point_faceMiddle_eq_zero_iff hq]
  refine ⟨fun H => by_contra fun hqP => H q hqP (Or.inr rfl), ?_⟩
  rintro hqP r hr (rfl | rfl)
  exacts [hr hp, hr hqP]

include h in
/-- The inner middles of edges. -/
theorem filter_edgeCentres :
    T.edgeCentres.filter (fun x => x ∈ F '' inner) = (sideEdges P).image (edgePoint c F) := by
  ext z
  simp only [Finset.mem_filter, mem_edgeCentres, Finset.mem_image, sideEdges, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨t, a, b, hab, rfl⟩, hz⟩
    have ht : t ∈ cells '' ↑P := by_contra fun ht => h.cell_notMem_inner ht _ hz
    obtain ⟨p, hp, rfl⟩ := ht
    have hA := Fin.succAbove_ne p a
    have hB := Fin.succAbove_ne p b
    have hlt := Fin.strictMono_succAbove p hab
    have e := h.edgeCentre_cells hp hA hB
    rw [place_succAbove, place_succAbove] at e
    rw [e] at hz ⊢
    exact ⟨_, ⟨hlt, (h.edgePoint_mem_inner_iff hp hA hB hlt.ne).1 hz⟩, rfl⟩
  · rintro ⟨⟨a, b⟩, ⟨hab, hsub⟩, rfl⟩
    obtain ⟨p, hp, ha, hb⟩ := exists_mem_ne_of_subset hsub
    exact ⟨⟨_, _, _, place_lt_place ha hb hab, h.edgeCentre_cells hp ha hb⟩,
      (h.edgePoint_mem_inner_iff hp ha hb hab.ne).2 hsub⟩

include h in
theorem injOn_edgePoint : InjOn (edgePoint c F) ↑(sideEdges P) := by
  rintro ⟨a, b⟩ hx ⟨a', b'⟩ hx' e
  simp only [sideEdges, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx hx'
  obtain ⟨p, hp, ha, hb⟩ := exists_mem_ne_of_subset hx.2
  obtain ⟨p', hp', ha', hb'⟩ := exists_mem_ne_of_subset hx'.2
  rw [← h.edgeCentre_cells hp ha hb, ← h.edgeCentre_cells hp' ha' hb', edgeCentre, edgeCentre,
    h.cell_eq p hp, h.cell_eq p' hp'] at e
  have hpt := h.point_eq p hp p' hp' _ _ (h.injective_inner _ _
    ((h.inner_iff p hp _).2 ((edgeMiddle_mem_open_iff ha hb hx.1.ne).2 hx.2)) e)
  rw [ModelBall.point_edgeMiddle ha hb, ModelBall.point_edgeMiddle ha' hb'] at hpt
  obtain ⟨e₁, e₂⟩ := edgeMiddle_injective hx.1 hx'.1 hpt
  exact Prod.ext e₁ e₂

include h in
/-- The inner middles of faces. -/
theorem filter_faceCentres :
    T.faceCentres.filter (fun x => x ∈ F '' inner) = (sideTriangles P).image (facePoint c F) := by
  ext z
  simp only [Finset.mem_filter, mem_faceCentres, Finset.mem_image, sideTriangles, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨t, j, rfl⟩, hz⟩
    have ht : t ∈ cells '' ↑P := by_contra fun ht => h.cell_notMem_inner ht _ hz
    obtain ⟨p, hp, rfl⟩ := ht
    have hne := Fin.succAbove_ne p j
    have e := h.faceCentre_cells hp hne
    rw [place_succAbove] at e
    have hq : p.succAbove j ∈ P := by
      refine (h.facePoint_mem_inner_iff hp hne).1 ?_
      rwa [faceCentre, h.cell_eq p hp, ← place_succAbove p j] at hz
    refine ⟨(min p (p.succAbove j), max p (p.succAbove j)), ⟨min_lt_max.2 hne.symm, ?_⟩, e.symm⟩
    rcases le_total p (p.succAbove j) with l | l
    · rw [min_eq_left l, max_eq_right l]
      exact ⟨hp, hq⟩
    · rw [min_eq_right l, max_eq_left l]
      exact ⟨hq, hp⟩
  · rintro ⟨⟨p, q⟩, ⟨hpq, hp, hq⟩, rfl⟩
    exact ⟨⟨cells p, place p q, by rw [faceCentre, h.cell_eq p hp]; rfl⟩,
      (h.facePoint_mem_inner_iff hp hpq.ne').2 hq⟩

include h in
theorem injOn_facePoint : InjOn (facePoint c F) ↑(sideTriangles P) := by
  rintro ⟨p, q⟩ hx ⟨p', q'⟩ hx' e
  simp only [sideTriangles, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    at hx hx'
  obtain ⟨hpq, hp, hq⟩ := hx
  obtain ⟨hpq', hp', -⟩ := hx'
  have hpt := h.point_eq p hp p' hp' _ _ (h.injective_inner _ _ ((h.inner_iff p hp _).2
    fun r hr h0 => by
      rcases (point_faceMiddle_eq_zero_iff hpq.ne' r).1 h0 with rfl | rfl
      exacts [hr hp, hr hq]) e)
  have key : ∀ r, (r = p ∨ r = q) ↔ (r = p' ∨ r = q') := fun r => by
    rw [← point_faceMiddle_eq_zero_iff hpq.ne' r, hpt, point_faceMiddle_eq_zero_iff hpq'.ne' r]
  rcases (key p).1 (Or.inl rfl) with rfl | rfl <;> rcases (key q).1 (Or.inr rfl) with rfl | rfl
  · exact absurd hpq (lt_irrefl _)
  · rfl
  · exact absurd (hpq'.trans hpq) (lt_irrefl _)
  · exact absurd hpq (lt_irrefl _)

include h in
/-- A side has one inner vertex if it has four facets, and none otherwise. -/
theorem card_filter_vertexPoints (hPc : Pᶜ.Nonempty) :
    (T.vertexPoints.filter fun x => x ∈ F '' inner).card = if P.card = 4 then 1 else 0 := by
  have key : ∀ p ∈ P, ∀ a, a ≠ p →
      (T.cell (cells p) (stdSimplex.vertex (place p a)) ∈ F '' inner ↔ Pᶜ ⊆ {a}) := by
    intro p hp a ha
    rw [h.cell_eq p hp, h.coord_mem_inner_iff hp, ModelBall.point_vertex ha]
    simp only [Finset.subset_iff, Finset.mem_compl, Finset.mem_singleton, stdSimplex.vertex_coe]
    exact forall₂_congr fun q _ => by by_cases hq : q = a <;> simp [hq]
  have hcard : P.card = 4 ↔ ∃ a, Pᶜ ⊆ {a} := by
    have h5 := Finset.card_add_card_compl P
    simp only [Fintype.card_fin] at h5
    constructor
    · intro e
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show Pᶜ.card = 1 by omega)
      exact ⟨a, ha.subset⟩
    · rintro ⟨a, ha⟩
      have := Finset.card_le_card ha
      have := hPc.card_pos
      simp only [Finset.card_singleton] at *
      omega
  split_ifs with h4
  · obtain ⟨a, ha⟩ := hcard.1 h4
    obtain ⟨p, hp, hap, -⟩ := exists_mem_ne_of_subset (a := a) (b := a) (by simpa using ha)
    refine Finset.card_eq_one.2 ⟨T.cell (cells p) (stdSimplex.vertex (place p a)),
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2
        ⟨T.mem_vertexPoints.2 ⟨_, _, rfl⟩, (key p hp a hap).2 ha⟩, fun z hz => ?_⟩⟩
    obtain ⟨hz, hzi⟩ := Finset.mem_filter.1 hz
    obtain ⟨t, i, rfl⟩ := T.mem_vertexPoints.1 hz
    obtain ⟨p', hp', rfl⟩ : t ∈ cells '' ↑P :=
      by_contra fun ht => h.cell_notMem_inner ht _ hzi
    have hne := Fin.succAbove_ne p' i
    have hsub := (key p' hp' _ hne).1 (by rwa [place_succAbove])
    obtain ⟨r, hr⟩ := hPc
    have hra : r = a := Finset.mem_singleton.1 (ha hr)
    have hri : r = p'.succAbove i := Finset.mem_singleton.1 (hsub hr)
    rw [h.cell_eq p' hp', h.cell_eq p hp]
    refine congrArg F (h.coord_eq _ _ _ _ ?_)
    rw [ModelBall.point_vertex hap, ← place_succAbove p' i, ModelBall.point_vertex hne, ← hri, hra]
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun z hz hzi => h4 (hcard.2 ?_))
    obtain ⟨t, i, rfl⟩ := T.mem_vertexPoints.1 hz
    obtain ⟨p', hp', rfl⟩ : t ∈ cells '' ↑P :=
      by_contra fun ht => h.cell_notMem_inner ht _ hzi
    exact ⟨_, (key p' hp' _ (Fin.succAbove_ne p' i)).1 (by rwa [place_succAbove])⟩

end IsOpenSide

end TetraSystem

end DefectTQFT

end
