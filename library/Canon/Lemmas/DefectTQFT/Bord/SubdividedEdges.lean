/-
Edges of a complex in a linear subdivision.
-/
import Canon.Lemmas.DefectTQFT.Bord.LinearCharts
import Canon.Lemmas.DefectTQFT.Gray.Realise.PictureBordism

/-!
# Edges of a complex in a linear subdivision

A linear subdivision cuts an edge of a complex at its vertices on the edge.

## Main definitions

* `DefectTQFT.StratifiedComplex.AreAligned K R P g' g`: two subdivisions cut the edges of `P` at the
  same vertices, in the same order.

## Main results

* `DefectTQFT.StratifiedComplex.IsLinearChart.injOn`: the vertices have different places.
* `DefectTQFT.StratifiedComplex.IsLinearChart.pair_mem_faces_iff`: two vertices on an edge are
  joined if no other one is between them.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {R P : StratifiedComplex L c}
  {g : ℕ → ℕ → ℝ} {h : R.Space ≃ₜ P.Space} {a b : ℕ} {x y z : ℕ → ℝ}

/-- Two coordinates of a point have the sum one if there are no others. -/
theorem add_eq_one_iff (hx : x ∈ P.points) (hab : a ≠ b) :
    x a + x b = 1 ↔ P.support x ⊆ {a, b} := by
  have hsum : ∑ v ∈ P.vertexFinset ∪ {a, b}, x v = 1 :=
    (sum_subset subset_union_left fun v _ hv => hx.2.1 v hv).symm.trans hx.2.2.2
  rw [← sum_sdiff (subset_union_right : {a, b} ⊆ P.vertexFinset ∪ {a, b}), sum_pair hab] at hsum
  rw [← hsum, right_eq_add, sum_eq_zero_iff_of_nonneg fun v _ => hx.1 v]
  refine ⟨fun h v hv => ?_, fun h v hv => by_contra fun h0 => ?_⟩
  · by_contra hv'
    exact (mem_support.1 hv).2 (h v (mem_sdiff.2 ⟨mem_union_left _ (mem_support.1 hv).1, hv'⟩))
  · exact (mem_sdiff.1 hv).2 (h ((ne_zero_iff_mem_support ⟨x, hx⟩ v).1 h0))

/-- The other coordinates of a point on an edge. -/
theorem eq_zero_of_add_eq_one (hx : x ∈ P.points) (hab : a ≠ b) (h : x a + x b = 1) {l : ℕ}
    (hl : l ∉ ({a, b} : Finset ℕ)) : x l = 0 :=
  eq_zero_of_support_subset ⟨x, hx⟩ ((add_eq_one_iff hx hab).1 h) hl

/-- A point on an edge is determined by one of its coordinates. -/
theorem eq_of_add_eq_one (hx : x ∈ P.points) (hy : y ∈ P.points) (hab : a ≠ b)
    (hx' : x a + x b = 1) (hy' : y a + y b = 1) (h : x b = y b) : x = y := by
  funext l
  by_cases hl : l ∈ ({a, b} : Finset ℕ)
  · rcases mem_insert.1 hl with rfl | hl
    · linarith
    · rwa [mem_singleton.1 hl]
  · rw [eq_zero_of_add_eq_one hx hab hx' hl, eq_zero_of_add_eq_one hy hab hy' hl]

/-- The point at a vertex. -/
theorem eq_single_of_apply_eq_one (hx : x ∈ P.points) (h : x a = 1) : x = Pi.single a 1 := by
  have h0 {l : ℕ} (hl : l ≠ a) : x l = 0 := by
    by_contra h0
    have hP {i : ℕ} (hi : x i ≠ 0) : i ∈ P.vertexFinset := by_contra fun h' => hi (hx.2.1 i h')
    have h' := sum_le_sum_of_subset_of_nonneg (f := x) (insert_subset (hP h0)
      (singleton_subset_iff.2 (hP (h.trans_ne one_ne_zero)))) fun i _ _ => hx.1 i
    rw [hx.2.2.2, sum_pair hl, h] at h'
    exact h0 (le_antisymm (by linarith) (hx.1 l))
  funext l
  rcases eq_or_ne l a with rfl | hl
  · rw [h, Pi.single_eq_same]
  · rw [h0 hl, Pi.single_eq_of_ne hl]

theorem eq_single_of_support_eq (hx : x ∈ P.points) (h : P.support x = {a}) : x = Pi.single a 1 :=
  eq_single_of_apply_eq_one hx (by
    rw [← sum_singleton x a]
    exact sum_eq_one P ⟨x, hx⟩ (h ▸ filter_subset _ _) h.le)

/-- A point on an edge between two others. -/
theorem exists_eq_smul_add (hx : x ∈ P.points) (hy : y ∈ P.points) (hz : z ∈ P.points)
    (hab : a ≠ b) (hx' : x a + x b = 1) (hy' : y a + y b = 1) (hz' : z a + z b = 1)
    (h₁ : x b ≤ z b) (h₂ : z b ≤ y b) (h : x b < y b) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ z = s • x + t • y := by
  have hd : 0 < y b - x b := sub_pos.2 h
  refine ⟨(y b - z b) / (y b - x b), (z b - x b) / (y b - x b), div_nonneg (by linarith) hd.le,
    div_nonneg (by linarith) hd.le, by field_simp; ring, funext fun l => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hl : l ∈ ({a, b} : Finset ℕ)
  · have hb : z b = (y b - z b) / (y b - x b) * x b + (z b - x b) / (y b - x b) * y b := by
      field_simp
      ring
    rcases mem_insert.1 hl with rfl | hl
    · have h1 : (y b - z b) / (y b - x b) + (z b - x b) / (y b - x b) = 1 := by field_simp; ring
      linear_combination hz' - hb - (y b - z b) / (y b - x b) * hx' -
        (z b - x b) / (y b - x b) * hy' - h1
    · rwa [mem_singleton.1 hl]
  · rw [eq_zero_of_add_eq_one hx hab hx' hl, eq_zero_of_add_eq_one hy hab hy' hl,
      eq_zero_of_add_eq_one hz hab hz' hl]
    ring

namespace IsLinearChart

variable (H : IsLinearChart R P g h)
include H

/-- The vertices of a subdivision have different places. -/
theorem injOn : Set.InjOn g R.vertices := fun i hi j hj e => by
  have e' := H.injective_evalAt (a₁ := ⟨_, single_mem_points hi⟩) (a₂ := ⟨_, single_mem_points hj⟩)
    (by rw [evalAt_single_point g _ rfl, evalAt_single_point g _ rfl, e])
  by_contra hij
  simpa [Ne.symm hij] using congrFun (congrArg Subtype.val e') i

/-- Two vertices on an edge have different coordinates. -/
theorem eq_of_apply_eq (hab : a ≠ b) {i j : ℕ} (hi : i ∈ R.vertices) (hj : j ∈ R.vertices)
    (hi' : g i a + g i b = 1) (hj' : g j a + g j b = 1) (e : g i b = g j b) : i = j :=
  H.injOn hi hj (eq_of_add_eq_one (H.mem_points hi) (H.mem_points hj) hab hi' hj' e)

/-- There is no vertex between the ends of an edge. -/
theorem eq_or_eq_of_eq_add {p q l : ℕ} (hne : p ≠ q) (hpq : {p, q} ∈ R.faces)
    (hl : l ∈ R.vertices) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (e : g l = s • g p + t • g q) : l = p ∨ l = q := by
  let x : ℕ → ℝ := s • Pi.single p 1 + t • Pi.single q 1
  have hx {i : ℕ} (hi : i ∉ ({p, q} : Finset ℕ)) : x i = 0 := by
    simp only [mem_insert, mem_singleton, not_or] at hi
    simp [x, hi.1, hi.2]
  have hp : x p = s := by simp [x, hne]
  have hq : x q = t := by simp [x, hne.symm]
  have hxR : x ∈ R.points := mem_points_of_mem_faces hpq (fun i => by
      simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> simp [hs, ht, add_nonneg]) (fun i hi => hx hi)
    (by rw [sum_pair hne, hp, hq, hst])
  have e' : (⟨_, single_mem_points hl⟩ : R.Space) = ⟨x, hxR⟩ := H.injective_evalAt (by
    rw [evalAt_single_point g _ rfl,
      evalAt_eq_sum R g ⟨x, hxR⟩ (subset_vertexFinset hpq) fun j hj => by
        by_contra h'
        exact (mem_support.1 hj).2 (hx h'), sum_pair hne]
    simp [hp, hq, ← e])
  by_contra h'
  have := congrFun (congrArg Subtype.val e') l
  rw [show (⟨x, hxR⟩ : R.Space).1 l = 0 from hx (by simpa using h')] at this
  simp at this

/-- Two vertices on an edge are joined if no other one is between them. -/
theorem pair_mem_faces_iff (hab : a ≠ b) (hf : {a, b} ∈ P.faces) {i j : ℕ} (hi : i ∈ R.vertices)
    (hj : j ∈ R.vertices) (hi' : g i a + g i b = 1) (hj' : g j a + g j b = 1)
    (hij : g i b < g j b) : {i, j} ∈ R.faces ↔
      ∀ l ∈ R.vertices, g l a + g l b = 1 → ¬(g i b < g l b ∧ g l b < g j b) := by
  have hne {i j : ℕ} (h : g i b < g j b) : i ≠ j := fun e => h.ne (by rw [e])
  constructor
  · intro hr l hl hl' ⟨h₁, h₂⟩
    obtain ⟨s, t, hs, ht, hst, e⟩ := exists_eq_smul_add (H.mem_points hi) (H.mem_points hj)
      (H.mem_points hl) hab hi' hj' hl' h₁.le h₂.le hij
    rcases H.eq_or_eq_of_eq_add (hne hij) hr hl hs ht hst e with rfl | rfl
    exacts [h₁.false, h₂.false]
  · intro hl
    have hi₁ := H.mem_points hi
    have hj₁ := H.mem_points hj
    let y : ℕ → ℝ := (1 / 2 : ℝ) • g i + (1 / 2 : ℝ) • g j
    have hy {l : ℕ} : y l = 1 / 2 * g i l + 1 / 2 * g j l := rfl
    have hy₀ {l : ℕ} (hl : l ∉ ({a, b} : Finset ℕ)) : y l = 0 := by
      rw [hy, eq_zero_of_add_eq_one hi₁ hab hi' hl, eq_zero_of_add_eq_one hj₁ hab hj' hl]
      ring
    have hyP : y ∈ P.points := mem_points_of_mem_faces hf
      (fun l => by linarith [hy (l := l), hi₁.1 l, hj₁.1 l]) (fun l hl => hy₀ hl)
      (by rw [sum_pair hab, hy, hy]; linarith)
    obtain ⟨x, hx⟩ := h.surjective ⟨y, hyP⟩
    have hs := H.support_apply x
    have he := H.eval x
    rw [hx] at hs he
    replace he : y = evalAt R g x := he
    have hsub {l : ℕ} (hl : l ∈ R.support x.1) : g l a + g l b = 1 := by
      refine (add_eq_one_iff (H.mem_points (mem_vertices_of_mem x.2.2.2.1 hl)) hab).2 fun m hm => ?_
      have hm : m ∈ P.support y := hs.symm ▸ mem_biUnion.2 ⟨l, hl, hm⟩
      by_contra h'
      exact (mem_support.1 hm).2 (hy₀ h')
    have hb : ∑ l ∈ R.support x.1, x.1 l * (g l b - y b) = 0 := by
      have h1 : ∑ l ∈ R.support x.1, x.1 l = 1 := sum_eq_one R x (filter_subset _ _) subset_rfl
      have h2 : y b = ∑ l ∈ R.support x.1, x.1 l * g l b := by
        rw [he, evalAt_eq_sum R g x (s := R.support x.1) (filter_subset _ _) subset_rfl]
        simp
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul, h2, sub_self]
    have hpos {l : ℕ} (hl : l ∈ R.support x.1) : 0 < x.1 l :=
      (x.2.1 l).lt_of_ne' (mem_support.1 hl).2
    obtain ⟨p, hp, hp'⟩ := exists_le_of_sum_le (nonempty_of_mem_faces x.2.2.2.1)
      (g := fun _ => (0 : ℝ)) (hb.le.trans_eq sum_const_zero.symm)
    obtain ⟨q, hq, hq'⟩ := exists_le_of_sum_le (nonempty_of_mem_faces x.2.2.2.1)
      (f := fun _ => (0 : ℝ)) (sum_const_zero.trans_le hb.ge)
    have hp₁ := mem_vertices_of_mem x.2.2.2.1 hp
    have hq₁ := mem_vertices_of_mem x.2.2.2.1 hq
    replace hp' : g p b ≤ g i b := by
      have := nonpos_of_mul_nonpos_right hp' (hpos hp)
      by_contra h'
      exact hl p hp₁ (hsub hp) ⟨not_le.1 h', by linarith [hy (l := b)]⟩
    replace hq' : g j b ≤ g q b := by
      have := nonneg_of_mul_nonneg_right hq' (hpos hq)
      by_contra h'
      exact hl q hq₁ (hsub hq) ⟨by linarith [hy (l := b)], not_le.1 h'⟩
    have hpq : g p b < g q b := hp'.trans_lt (hij.trans_le hq')
    have hr : {p, q} ∈ R.faces := R.isSome_of_subset x.2.2.2.1
      (insert_subset hp (singleton_subset_iff.2 hq)) (insert_nonempty _ _)
    have key {l : ℕ} (hl : l ∈ R.vertices) (hl' : g l a + g l b = 1) (h₁ : g p b ≤ g l b)
        (h₂ : g l b ≤ g q b) : l = p ∨ l = q := by
      obtain ⟨s, t, hs, ht, hst, e⟩ := exists_eq_smul_add (H.mem_points hp₁) (H.mem_points hq₁)
        (H.mem_points hl) hab (hsub hp) (hsub hq) hl' h₁ h₂ hpq
      exact H.eq_or_eq_of_eq_add (hne hpq) hr hl hs ht hst e
    obtain rfl := (key hi hi' hp' (hij.le.trans hq')).resolve_right (hne (hij.trans_le hq'))
    obtain rfl := (key hj hj' (hp'.trans hij.le) hq').resolve_left (hne hij).symm
    exact hr

/-- There is one next vertex on an edge. -/
theorem eq_of_pair_mem_faces (hab : a ≠ b) (hf : {a, b} ∈ P.faces) {i j l : ℕ}
    (hj : {i, j} ∈ R.faces) (hl : {i, l} ∈ R.faces) (hi' : g i a + g i b = 1)
    (hj' : g j a + g j b = 1) (hl' : g l a + g l b = 1) (hij : g i b < g j b)
    (hil : g i b < g l b) : j = l := by
  have hi := mem_vertices_of_mem hj (mem_insert_self i _)
  have hj₁ := mem_vertices_of_mem hj (mem_insert_of_mem (mem_singleton_self j))
  have hl₁ := mem_vertices_of_mem hl (mem_insert_of_mem (mem_singleton_self l))
  rcases lt_trichotomy (g j b) (g l b) with h | h | h
  · exact absurd ⟨hij, h⟩ ((H.pair_mem_faces_iff hab hf hi hl₁ hi' hl' hil).1 hl j hj₁ hj')
  · exact H.eq_of_apply_eq hab hj₁ hl₁ hj' hl' h
  · exact absurd ⟨hil, h⟩ ((H.pair_mem_faces_iff hab hf hi hj₁ hi' hj' hij).1 hj l hl₁ hl')

end IsLinearChart

/-- Two subdivisions with the same vertices on the edges of `P`, in the same order. -/
structure AreAligned (K R P : StratifiedComplex L c) (g' g : ℕ → ℕ → ℝ) : Prop where
  mem_iff : ∀ i, i ∈ K.vertices ↔ i ∈ R.vertices ∧ (P.support (g i)).card ≤ 2
  support_eq : ∀ i ∈ K.vertices, P.support (g' i) = P.support (g i)
  lt_iff : ∀ i ∈ K.vertices, ∀ j ∈ K.vertices, ∀ a b, a ≠ b → g i a + g i b = 1 →
    g j a + g j b = 1 → (g' i b < g' j b ↔ g i b < g j b)

end DefectTQFT.StratifiedComplex

end
