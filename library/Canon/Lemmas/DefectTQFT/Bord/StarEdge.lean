/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Bord.MapLaws

/-!
# Starring an edge of a stratified complex

The edge `{p, q}` is cut at a new vertex `w`: a simplex with `w` lies in the stratum of the simplex
from which it is cut off, with the induced orientation.  The result is isomorphic to the complex.

## Main definitions

* `DefectTQFT.StratifiedComplex.starEdge`: the starred complex.
* `DefectTQFT.StratifiedComplex.isoStarEdge`: the isomorphism.
-/

open Finset

noncomputable section

namespace DefectTQFT.StratifiedComplex

universe u

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- The simplex from which `s` is cut off when the edge `{p, q}` is cut at `w`. -/
def starParent (p q w : ℕ) (s : Finset ℕ) : Finset ℕ :=
  if w ∈ s then s.erase w ∪ {p, q} else s

/-- The end of the edge `{p, q}` that stands in for `w` in a top simplex. -/
def starRenaming (p q w : ℕ) (s : Finset ℕ) (v : ℕ) : ℕ :=
  if v = w then (if p ∈ s then q else p) else v

/-- The labels after cutting the edge `{p, q}` at `w`. -/
def starLabel (K : StratifiedComplex L c) (p q w : ℕ) (s : Finset ℕ) : Option (Σ i, L i) :=
  if {p, q} ⊆ s then none else K.label (starParent p q w s)

theorem starParent_mono {p q w : ℕ} {s t : Finset ℕ} (h : t ⊆ s) :
    starParent p q w t ⊆ starParent p q w s := by
  intro v hv
  unfold starParent at hv ⊢
  by_cases hw : w ∈ t
  · rw [if_pos hw] at hv
    rw [if_pos (h hw)]
    exact union_subset_union_left (erase_subset_erase w h) hv
  · rw [if_neg hw] at hv
    split_ifs
    · exact mem_union_left _ (mem_erase.2 ⟨fun hvw => hw (hvw ▸ hv), h hv⟩)
    · exact h hv

theorem starParent_nonempty {p q w : ℕ} {s : Finset ℕ} (h : s.Nonempty) :
    (starParent p q w s).Nonempty := by
  unfold starParent
  split_ifs
  · exact ⟨p, by simp⟩
  · exact h

theorem card_le_card_starParent {p q w : ℕ} {s : Finset ℕ}
    (h : ¬ {p, q} ⊆ s) : s.card ≤ (starParent p q w s).card := by
  unfold starParent
  split_ifs with hw
  · obtain ⟨x, hx, hxs⟩ : ∃ x ∈ ({p, q} : Finset ℕ), x ∉ s.erase w := by
      by_contra h'
      exact h fun x hx => mem_of_mem_erase (not_not.1 fun h'' => h' ⟨x, hx, h''⟩)
    calc s.card = (insert x (s.erase w)).card := by
          rw [card_insert_of_notMem hxs, card_erase_add_one hw]
      _ ≤ _ := card_le_card (insert_subset (mem_union_right _ hx) subset_union_left)
  · rfl

/-- The complex with the edge `{p, q}` cut at `w`, a new vertex. -/
def starEdge (K : StratifiedComplex L c) (p q w : ℕ) : StratifiedComplex L c where
  label := starLabel K p q w
  label_empty := by simp [starLabel, starParent, K.label_empty]
  finite_faces := by
    refine (insert w K.vertexFinset).powerset.finite_toSet.subset fun s hs => ?_
    simp only [Set.mem_ofPred_eq, starLabel] at hs
    split_ifs at hs with h
    · simp at hs
    refine mem_powerset.2 fun v hv => ?_
    rcases eq_or_ne v w with rfl | hvw
    · exact mem_insert_self _ _
    refine mem_insert_of_mem (subset_vertexFinset hs ?_)
    unfold starParent
    split_ifs
    exacts [mem_union_left _ (mem_erase.2 ⟨hvw, hv⟩), hv]
  isSome_of_subset s t hs hts ht := by
    unfold starLabel at hs ⊢
    split_ifs at hs with h
    · simp at hs
    rw [if_neg fun h' => h (h'.trans hts)]
    exact K.isSome_of_subset hs (starParent_mono hts) (starParent_nonempty ht)
  card_le s x hx := by
    unfold starLabel at hx
    split_ifs at hx with h
    exact (Nat.add_le_add_right (card_le_card_starParent h) c).trans (K.card_le hx)
  orient := topOrient (starLabel K p q w) c fun s =>
    if w ∈ s then K.orient (starParent p q w s) * relabelSign (starRenaming p q w s) s
    else K.orient s
  orient_eq_one := topOrient_eq_one _ _ _

/-- The sorting sign depends on the values on the set only. -/
theorem relabelSign_congr {f g : ℕ → ℕ} {s : Finset ℕ} (h : Set.EqOn f g s) :
    relabelSign f s = relabelSign g s := by
  unfold relabelSign
  congr 2
  refine filter_congr fun x hx => ?_
  obtain ⟨h1, h2⟩ := mem_product.1 hx
  rw [h (mem_coe.2 h1), h (mem_coe.2 h2)]

variable {K : StratifiedComplex L c} {p q w : ℕ}

theorem label_starEdge (s : Finset ℕ) : (K.starEdge p q w).label s = starLabel K p q w s := rfl

theorem mem_faces_starEdge {s : Finset ℕ} :
    s ∈ (K.starEdge p q w).faces ↔ ¬ {p, q} ⊆ s ∧ starParent p q w s ∈ K.faces := by
  rw [mem_faces, label_starEdge, starLabel]
  split_ifs with h <;> simp [h, mem_faces]

theorem starParent_of_notMem {s : Finset ℕ} (h : w ∉ s) : starParent p q w s = s := if_neg h

/-- A top simplex away from the new vertex keeps its orientation. -/
theorem orient_starEdge_of_notMem {s : Finset ℕ} (hs : (K.starEdge p q w).IsTop s) (hw : w ∉ s) :
    (K.starEdge p q w).orient s = K.orient s := by
  obtain ⟨x, hx, hc⟩ := hs
  exact (if_pos ⟨x, hx, hc⟩).trans (if_neg hw)

/-- A top simplex with the new vertex has the orientation of the simplex from which it is cut
off. -/
theorem orient_starEdge_of_mem {s : Finset ℕ} (hs : (K.starEdge p q w).IsTop s) (hw : w ∈ s) :
    (K.starEdge p q w).orient s =
      K.orient (starParent p q w s) * relabelSign (starRenaming p q w s) s := by
  obtain ⟨x, hx, hc⟩ := hs
  exact (if_pos ⟨x, hx, hc⟩).trans (if_pos hw)

variable (hpq : p ≠ q) (hw : w ∉ K.vertices) (hedge : {p, q} ∈ K.faces)
include hpq hw hedge

theorem vertexFinset_starEdge :
    (K.starEdge p q w).vertexFinset = insert w K.vertexFinset := by
  ext v
  rw [mem_vertexFinset, mem_insert, mem_vertexFinset]
  change {v} ∈ (K.starEdge p q w).faces ↔ _
  rw [mem_faces_starEdge]
  have h : ¬ ({p, q} : Finset ℕ) ⊆ {v} := fun h =>
    hpq ((mem_singleton.1 (h (by simp))).trans (mem_singleton.1 (h (by simp))).symm)
  rcases eq_or_ne v w with rfl | hvw
  · simp [h, starParent, hedge]
  · simp [h, starParent, hvw.symm, hvw, vertices]

omit hpq hedge in
theorem notMem_of_mem_faces {s : Finset ℕ} (hs : s ∈ K.faces) : w ∉ s :=
  fun h => hw (mem_vertices_of_mem hs h)

omit hpq hw hedge in
/-- The vertex positions of the identity embedding reproduce the coordinates. -/
theorem evalAt_unit (R : StratifiedComplex L c) (x : R.Space) :
    evalAt R (fun v => (Pi.single v 1 : ℕ → ℝ)) x = x.1 := by
  funext v
  simp only [evalAt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
    mul_one, mul_zero, sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (x.2.2.1 v h).symm

omit hpq hw hedge in
/-- The position of a vertex of the starred complex in the complex: the new one is the midpoint. -/
def starPosition (p q w v : ℕ) : ℕ → ℝ :=
  if v = w then fun u => ((if u = p then 1 else 0) + if u = q then 1 else 0) / 2
  else Pi.single v 1

/-- The position in the complex of a point of the starred complex. -/
theorem evalAt_starPosition (y : (K.starEdge p q w).Space) (u : ℕ) :
    evalAt (K.starEdge p q w) (starPosition p q w) y u =
      (if u = w then 0 else y.1 u) +
        y.1 w * (((if u = p then 1 else 0) + if u = q then 1 else 0) / 2) := by
  have hwV : w ∉ K.vertexFinset := fun h => hw (mem_vertexFinset.1 h)
  rw [evalAt, vertexFinset_starEdge hpq hw hedge, sum_insert hwV, Pi.add_apply, add_comm,
    Finset.sum_apply]
  congr 1
  · rw [sum_congr rfl fun v hv => show (y.1 v • starPosition p q w v) u =
      if u = v then y.1 v else 0 by
        have : v ≠ w := fun h => hwV (h ▸ hv)
        simp [starPosition, this, Pi.single_apply], sum_ite_eq]
    split_ifs with h h' h'
    · exact absurd (h' ▸ h) hwV
    · rfl
    · rfl
    · exact (y.2.2.1 u (by simp [vertexFinset_starEdge hpq hw hedge, h, h'])).symm
  · simp [starPosition]

/-- Half of the coordinate of the new vertex is the smaller of the coordinates that its point has
at the ends of the edge. -/
theorem min_evalAt_starPosition (y : (K.starEdge p q w).Space) :
    min (evalAt (K.starEdge p q w) (starPosition p q w) y p)
      (evalAt (K.starEdge p q w) (starPosition p q w) y q) = y.1 w / 2 := by
  have hpw : p ≠ w := fun h => hw (h ▸ mem_vertices_of_mem hedge (by simp))
  have hqw : q ≠ w := fun h => hw (h ▸ mem_vertices_of_mem hedge (by simp))
  have h0 : y.1 p = 0 ∨ y.1 q = 0 := by
    have h := (mem_faces_starEdge.1 y.2.2.2.1).1
    by_contra h'
    push Not at h'
    refine h fun v hv => ?_
    rcases mem_insert.1 hv with rfl | hv
    · exact (ne_zero_iff_mem_support y _).1 h'.1
    · rw [mem_singleton.1 hv]
      exact (ne_zero_iff_mem_support y _).1 h'.2
  simp only [evalAt_starPosition hpq hw hedge, if_neg hpw, if_neg hqw, if_neg hpq, if_neg hpq.symm,
    if_true, add_zero, zero_add]
  rcases h0 with h | h
  · rw [h, zero_add, min_eq_left (by linarith [y.2.1 q]), mul_one_div]
  · rw [h, zero_add, min_eq_right (by linarith [y.2.1 p]), mul_one_div]

theorem injective_evalAt_starPosition :
    Function.Injective (evalAt (K.starEdge p q w) (starPosition p q w)) := by
  intro x y h
  have hx := min_evalAt_starPosition hpq hw hedge x
  rw [h, min_evalAt_starPosition hpq hw hedge y] at hx
  refine Subtype.ext (funext fun u => ?_)
  rcases eq_or_ne u w with rfl | hu
  · linarith
  have h' := congrFun h u
  simp only [evalAt_starPosition hpq hw hedge, if_neg hu] at h'
  have : x.1 w = y.1 w := by linarith
  rw [this] at h'
  linarith

/-- The point of a point of the starred complex lies in the simplex from which its simplex is cut
off. -/
theorem ne_zero_evalAt_starPosition_iff (y : (K.starEdge p q w).Space) (u : ℕ) :
    evalAt (K.starEdge p q w) (starPosition p q w) y u ≠ 0 ↔
      u ∈ starParent p q w ((K.starEdge p q w).support y.1) := by
  have hwV : w ∉ K.vertexFinset := fun h => hw (mem_vertexFinset.1 h)
  have hpw : p ≠ w := fun h => hw (h ▸ mem_vertices_of_mem hedge (by simp))
  have hqw : q ≠ w := fun h => hw (h ▸ mem_vertices_of_mem hedge (by simp))
  rw [evalAt_starPosition hpq hw hedge]
  have hs := fun v => ne_zero_iff_mem_support y v
  have hpos : ∀ v, 0 ≤ y.1 v := y.2.1
  rcases eq_or_ne (y.1 w) 0 with h | h
  · rw [starParent_of_notMem fun h' => (hs w).2 h' h, h, zero_mul, add_zero, ← hs]
    split_ifs with hu
    · simp [hu, h]
    · rfl
  · have hwpos := (hpos w).lt_of_ne h.symm
    rw [starParent, if_pos ((hs w).1 h), mem_union, mem_erase, ← hs u, mem_insert, mem_singleton]
    have := hpos u
    rcases eq_or_ne u p with rfl | hup <;> rcases eq_or_ne u q with rfl | huq
    · exact absurd rfl hpq
    · simp [hpw, huq]; linarith
    · simp [hqw, hup]; linarith
    · simp [hup, huq]

theorem range_evalAt_starPosition :
    Set.range (evalAt K fun v => (Pi.single v 1 : ℕ → ℝ)) =
      Set.range (evalAt (K.starEdge p q w) (starPosition p q w)) := by
  have hwV : w ∉ K.vertexFinset := fun h => hw (mem_vertexFinset.1 h)
  have hpw : p ≠ w := fun h => hw (h ▸ mem_vertices_of_mem hedge (by simp))
  have hqw : q ≠ w := fun h => hw (h ▸ mem_vertices_of_mem hedge (by simp))
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun x => ?_)
    (Set.range_subset_iff.2 fun y => ?_)
  · have hm : 0 ≤ min (x.1 p) (x.1 q) := le_min (x.2.1 p) (x.2.1 q)
    have hxw : x.1 w = 0 := x.2.2.1 w hwV
    let m := min (x.1 p) (x.1 q)
    let z : ℕ → ℝ := fun u =>
      if u = w then 2 * m else if u = p ∨ u = q then x.1 u - m else x.1 u
    have hsum : ∑ u ∈ insert w K.vertexFinset, z u = 1 := by
      have hp : p ∈ K.vertexFinset := subset_vertexFinset hedge (by simp)
      have hq : q ∈ K.vertexFinset := subset_vertexFinset hedge (by simp)
      rw [sum_insert hwV, sum_congr rfl fun u hu => show z u =
        x.1 u - ((if u = p then m else 0) + if u = q then m else 0) by
          have : u ≠ w := fun h => hwV (h ▸ hu)
          rcases eq_or_ne u p with rfl | hup
          · simp [z, this, hpq]
          rcases eq_or_ne u q with rfl | huq <;> simp [z, *]]
      rw [sum_sub_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos hp, if_pos hq,
        x.2.2.2.2]
      simp only [z, if_true]
      ring
    have hzne : ∀ u, z u ≠ 0 →
        u ∈ insert w (K.support x.1) ∧ (u = w → x.1 p ≠ 0 ∧ x.1 q ≠ 0) := by
      intro u hu
      rcases eq_or_ne u w with rfl | huw
      · refine ⟨mem_insert_self _ _, fun _ => ?_⟩
        constructor <;> intro h <;>
          simp [z, m, h, min_eq_left (x.2.1 _), min_eq_right (x.2.1 _)] at hu
      refine ⟨mem_insert_of_mem ((ne_zero_iff_mem_support x u).1 fun h => hu ?_),
        fun h => absurd h huw⟩
      simp only [z, if_neg huw, h]
      split_ifs with h'
      · rcases h' with rfl | rfl
        · simp [m, h, min_eq_left (x.2.1 _)]
        · simp [m, h, min_eq_right (x.2.1 _)]
      · rfl
    have hpq0 : z p = 0 ∨ z q = 0 := by
      rcases min_choice (x.1 p) (x.1 q) with h | h
      · exact Or.inl (by simp [z, m, hpw, h])
      · exact Or.inr (by simp [z, m, hqw, h])
    let s := (K.starEdge p q w).support z
    have hzs : ∀ u ∈ s, z u ≠ 0 := fun u hu => (mem_filter.1 hu).2
    have hsub : starParent p q w s ⊆ K.support x.1 := by
      intro u hu
      unfold starParent at hu
      split_ifs at hu with h
      · rcases mem_union.1 hu with hu | hu
        · exact (mem_insert.1 (hzne u (hzs u (mem_of_mem_erase hu))).1).resolve_left
            (ne_of_mem_erase hu)
        · rcases mem_insert.1 hu with rfl | hu
          · exact (ne_zero_iff_mem_support x _).1 ((hzne w (hzs w h)).2 rfl).1
          · rw [mem_singleton.1 hu]
            exact (ne_zero_iff_mem_support x _).1 ((hzne w (hzs w h)).2 rfl).2
      · exact (mem_insert.1 (hzne u (hzs u hu)).1).resolve_left fun h' => h (h' ▸ hu)
    have hz : z ∈ (K.starEdge p q w).points := by
      refine ⟨fun u => ?_, fun u hu => ?_, mem_faces_starEdge.2 ⟨fun h => ?_, ?_⟩,
        (vertexFinset_starEdge hpq hw hedge).symm ▸ hsum⟩
      · simp only [z]
        split_ifs with h1 h2
        · positivity
        · rcases h2 with rfl | rfl
          · exact sub_nonneg.2 (min_le_left _ _)
          · exact sub_nonneg.2 (min_le_right _ _)
        · exact x.2.1 u
      · rw [vertexFinset_starEdge hpq hw hedge] at hu
        by_contra h
        exact hu (insert_subset_insert w (filter_subset _ _) (hzne u h).1)
      · exact hpq0.elim (hzs p (h (by simp))) (hzs q (h (by simp)))
      · obtain ⟨v, hv, hv'⟩ := exists_ne_zero_of_sum_ne_zero
          ((vertexFinset_starEdge hpq hw hedge).symm ▸ hsum.trans_ne one_ne_zero)
        exact mem_faces.2 (K.isSome_of_subset x.2.2.2.1 hsub
          (starParent_nonempty ⟨v, mem_filter.2 ⟨hv, hv'⟩⟩))
    refine ⟨⟨z, hz⟩, funext fun u => ?_⟩
    rw [evalAt_unit, evalAt_starPosition hpq hw hedge]
    rcases eq_or_ne u w with rfl | huw
    · simp [z, hxw, hpw.symm, hqw.symm]
    rcases eq_or_ne u p with rfl | hup
    · simp [z, m, huw, hpq]; ring
    rcases eq_or_ne u q with rfl | huq
    · simp [z, m, huw, hup]; ring
    · simp [z, huw, hup, huq]
  · refine ⟨⟨evalAt (K.starEdge p q w) (starPosition p q w) y, fun u => ?_, fun u hu => ?_, ?_,
      ?_⟩, evalAt_unit _ _⟩
    · rw [evalAt_starPosition hpq hw hedge]
      refine add_nonneg ?_ (mul_nonneg (y.2.1 w) (div_nonneg (add_nonneg ?_ ?_) zero_le_two))
      all_goals split_ifs
      all_goals first | exact le_rfl | exact zero_le_one | exact y.2.1 u
    · by_contra h
      have h' := (ne_zero_evalAt_starPosition_iff hpq hw hedge y u).1 h
      exact hu (subset_vertexFinset (mem_faces_starEdge.1 y.2.2.2.1).2 h')
    · convert (mem_faces_starEdge.1 y.2.2.2.1).2 using 1
      ext u
      rw [support, mem_filter, ne_zero_evalAt_starPosition_iff hpq hw hedge]
      exact ⟨And.right, fun h =>
        ⟨subset_vertexFinset (mem_faces_starEdge.1 y.2.2.2.1).2 h, h⟩⟩
    · have hp : p ∈ K.vertexFinset := subset_vertexFinset hedge (by simp)
      have hq : q ∈ K.vertexFinset := subset_vertexFinset hedge (by simp)
      simp only [evalAt_starPosition hpq hw hedge, add_div, mul_add, sum_add_distrib]
      rw [sum_congr rfl fun u hu => if_neg fun h : u = w => hwV (h ▸ hu)]
      simp only [ite_div, zero_div, mul_ite, mul_zero, sum_ite_eq', hp, hq, if_true]
      have := y.2.2.2.2
      rw [vertexFinset_starEdge hpq hw hedge, sum_insert hwV] at this
      linarith

/-- The change of vertices from a top simplex of the complex to one of the starred complex has the
sign of the two orientations. -/
theorem starEdge_orientation (s t : Finset ℕ) (k : ℕ) (hs : s.card = k) (ht : t.card = k)
    (M : Matrix (Fin k) (Fin k) ℝ) (hsT : K.IsTop s) (htT : (K.starEdge p q w).IsTop t)
    (hM : ∀ i, starPosition p q w (t.orderEmbOfFin ht i) =
      ∑ j, M i j • (Pi.single (s.orderEmbOfFin hs j) 1 : ℕ → ℝ)) :
    0 < ((K.orient s : ℤ) : ℝ) * (((K.starEdge p q w).orient t : ℤ) : ℝ) * M.det := by
  classical
  have hws : w ∉ s := notMem_of_mem_faces hw (mem_faces.2 (by
    obtain ⟨x, hx, -⟩ := hsT
    rw [hx]
    rfl))
  have hentry : ∀ i j, M i j =
      starPosition p q w (t.orderEmbOfFin ht i) (s.orderEmbOfFin hs j) := fun i j => by
    simp [hM i, Finset.sum_apply, Pi.single_apply, (s.orderEmbOfFin hs).injective.eq_iff]
  have hoff : ∀ v ∈ t, ∀ u ∉ s, starPosition p q w v u = 0 := fun v hv u hu => by
    obtain ⟨i, rfl⟩ : ∃ i, t.orderEmbOfFin ht i = v :=
      Set.mem_range.1 (by rw [Finset.range_orderEmbOfFin]; exact hv)
    rw [hM i, Finset.sum_apply]
    refine sum_eq_zero fun j _ => ?_
    have : u ≠ s.orderEmbOfFin hs j := fun h => hu (h ▸ s.orderEmbOfFin_mem hs j)
    simp [Pi.single_eq_of_ne this]
  have hmem : ∀ v ∈ t, v ≠ w → v ∈ s := fun v hv hvw => by
    by_contra h
    simpa [starPosition, hvw] using hoff v hv v h
  have hts : starParent p q w t ⊆ s := by
    intro u hu
    unfold starParent at hu
    split_ifs at hu with hwt
    · rcases mem_union.1 hu with hu | hu
      · exact hmem u (mem_of_mem_erase hu) (ne_of_mem_erase hu)
      · by_contra h
        have h' := hoff w hwt u h
        rcases mem_insert.1 hu with rfl | hu
        · simp [starPosition, hpq] at h'
        · simp [starPosition, mem_singleton.1 hu, hpq.symm] at h'
    · exact hmem u hu fun h => hwt (h ▸ hu)
  have hnot : ¬ {p, q} ⊆ t := by
    intro h
    obtain ⟨x, hx, -⟩ := htT
    rw [label_starEdge, starLabel, if_pos h] at hx
    simp at hx
  have hPs : starParent p q w t = s :=
    eq_of_subset_of_card_le hts (hs.le.trans (ht.ge.trans (card_le_card_starParent hnot)))
  let F : ℕ → Fin k → ℝ := fun u j => (Pi.single u 1 : ℕ → ℝ) (s.orderEmbOfFin hs j)
  have hF : (Matrix.of fun i j => F (s.orderEmbOfFin hs i) j) = 1 := Matrix.ext fun i j => by
    simp [F, Matrix.one_apply, Pi.single_apply, eq_comm]
  by_cases hwt : w ∈ t
  · have hpar : t.erase w ∪ {p, q} = s := (if_pos hwt).symm.trans hPs
    have hpw : p ≠ w := fun h => hws (h ▸ hPs ▸ by simp [starParent, hwt])
    have hqw : q ≠ w := fun h => hws (h ▸ hPs ▸ by simp [starParent, hwt])
    have hone : p ∈ t ∨ q ∈ t := by
      by_contra h
      push Not at h
      have h' := congrArg Finset.card hpar
      rw [card_union_of_disjoint (by simp [disjoint_insert_right, h.1, h.2]),
        card_pair hpq, card_erase_of_mem hwt] at h'
      have := card_pos.2 ⟨w, hwt⟩
      omega
    let x := starRenaming p q w t w
    let y := if p ∈ t then p else q
    have hy : y ∈ t ∧ y ≠ w ∧ y ≠ x := by
      simp only [x, y, starRenaming, if_true]
      split_ifs with hp
      · exact ⟨hp, hpw, hpq⟩
      · exact ⟨hone.resolve_left hp, hqw, hpq.symm⟩
    have hxt : x ∉ t := by
      simp only [x, starRenaming, if_true]
      split_ifs with hp
      · exact fun hq => hnot (insert_subset hp (singleton_subset_iff.2 hq))
      · exact hp
    have hren : ∀ v, v ≠ w → starRenaming p q w t v = v := fun v hv => if_neg hv
    have hinj : Set.InjOn (starRenaming p q w t) t := by
      intro a ha b hb h
      rcases eq_or_ne a w with haw | haw <;> rcases eq_or_ne b w with hbw | hbw
      · rw [haw, hbw]
      · rw [haw, hren b hbw] at h
        exact absurd (mem_coe.1 hb) (h ▸ hxt)
      · rw [hbw, hren a haw] at h
        exact absurd (mem_coe.1 ha) (h.symm ▸ hxt)
      · rwa [hren a haw, hren b hbw] at h
    have himg : t.image (starRenaming p q w t) = s := by
      refine eq_of_subset_of_card_le (fun v hv => ?_) (by rw [card_image_of_injOn hinj, hs, ht])
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
      rw [← hpar]
      rcases eq_or_ne a w with rfl | haw
      · refine mem_union_right _ ?_
        simp only [starRenaming, if_true]
        split_ifs <;> simp
      · rw [hren a haw]
        exact mem_union_left _ (mem_erase.2 ⟨haw, ha⟩)
    obtain ⟨i₀, hi₀⟩ : ∃ i, t.orderEmbOfFin ht i = w :=
      Set.mem_range.1 (by rw [Finset.range_orderEmbOfFin]; exact hwt)
    obtain ⟨j₀, hj₀⟩ : ∃ i, t.orderEmbOfFin ht i = y :=
      Set.mem_range.1 (by rw [Finset.range_orderEmbOfFin]; exact hy.1)
    let R : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.of fun i j => F (starRenaming p q w t (t.orderEmbOfFin ht i)) j
    have hne : ∀ i, i ≠ i₀ → t.orderEmbOfFin ht i ≠ w := fun i hi h =>
      hi ((t.orderEmbOfFin ht).injective (h.trans hi₀.symm))
    have hMR : M = R.updateRow i₀ ((2 : ℝ)⁻¹ • (R i₀ + R j₀)) := by
      ext i j
      rcases eq_or_ne i i₀ with rfl | hi
      · rw [Matrix.updateRow_self, hentry, hi₀]
        have hji : j₀ ≠ i := fun h => hy.2.1 (hj₀.symm.trans (h ▸ hi₀))
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, R, Matrix.of_apply, F, hi₀,
          hj₀, starRenaming, starPosition, if_true, Pi.single_apply, y]
        split_ifs <;> ring
      · rw [Matrix.updateRow_ne hi, hentry]
        simp [R, F, starPosition, hren _ (hne i hi), hne i hi]
    have hR : R.det = ((relabelSign (starRenaming p q w t) t : ℤ) : ℝ) := by
      subst himg
      rw [det_of_relabel hinj ht hs F, hF, Matrix.det_one, mul_one]
    have hdet : M.det = R.det / 2 := by
      have hji : j₀ ≠ i₀ := fun h => hy.2.1 (hj₀.symm.trans (h ▸ hi₀))
      rw [hMR, Matrix.det_updateRow_smul, Matrix.det_updateRow_add, Matrix.updateRow_eq_self,
        show (R.updateRow i₀ (R j₀)).det = 0 from Matrix.det_zero_of_row_eq hji.symm (by
          rw [Matrix.updateRow_self, Matrix.updateRow_ne hji]), add_zero]
      ring
    rw [orient_starEdge_of_mem htT hwt, hPs, hdet, hR]
    rcases Int.units_eq_one_or (K.orient s) with h | h <;>
      rcases Int.units_eq_one_or (relabelSign (starRenaming p q w t) t) with h' | h' <;>
      simp [h, h'] <;> norm_num
  · obtain rfl : t = s := (starParent_of_notMem hwt).symm.trans hPs
    obtain rfl : M = 1 := Matrix.ext fun i j => by
      rw [hentry, Matrix.one_apply]
      have : t.orderEmbOfFin ht i ≠ w := fun h => hwt (h ▸ t.orderEmbOfFin_mem ht i)
      simp [starPosition, this, Pi.single_apply, eq_comm]
    rw [orient_starEdge_of_notMem htT hwt, Matrix.det_one, mul_one]
    rcases Int.units_eq_one_or (K.orient t) with h | h <;> simp [h]

/-- The complex is isomorphic to the starred one, by cutting the edge at its midpoint. -/
def isoStarEdge : Iso K (K.starEdge p q w) :=
  isoOfEmbeddings K (K.starEdge p q w) (fun v => Pi.single v 1) (starPosition p q w)
    (fun x y h => Subtype.ext (by rw [evalAt_unit, evalAt_unit] at h; exact h))
    (injective_evalAt_starPosition hpq hw hedge) (range_evalAt_starPosition hpq hw hedge)
    (fun x y h => by
      rw [evalAt_unit] at h
      have hsupp : K.support x.1 = starParent p q w ((K.starEdge p q w).support y.1) :=
        Finset.ext fun u => by
          rw [← ne_zero_iff_mem_support x, h, ne_zero_evalAt_starPosition_iff hpq hw hedge]
      rw [labelAt, labelAt, label_starEdge, starLabel,
        if_neg (mem_faces_starEdge.1 y.2.2.2.1).1, hsupp])
    fun s t k hs ht M hsT htT _ _ hM => starEdge_orientation hpq hw hedge s t k hs ht M hsT htT hM

/-- The point of the starred complex over a point keeps the position. -/
theorem evalAt_isoStarEdge (x : K.Space) :
    evalAt (K.starEdge p q w) (starPosition p q w)
      ((isoStarEdge hpq hw hedge).toHomeomorph x) = x.1 :=
  (evalAt_isoOfEmbeddings _ _ _ _ _ _ _ _ _ x).trans (evalAt_unit K x)

/-- The simplices that do not contain the edge are fixed. -/
theorem fixes_isoStarEdge {B : Set (Finset ℕ)} {f : ℕ → ℕ} (hB : ∀ s ∈ B, s.image f ∈ K.faces)
    (hne : ∀ s ∈ B, ¬ {p, q} ⊆ s.image f) : (isoStarEdge hpq hw hedge).Fixes B f f := by
  intro s hs a ha hsum
  have hwf : w ∉ s.image f := notMem_of_mem_faces hw (hB s hs)
  have h0 : ∀ v, 0 ≤ markPoint f s a v := fun v => sum_nonneg fun i _ => ha i
  have hoff : ∀ v ∉ s.image f, markPoint f s a v = 0 := fun v hv =>
    sum_eq_zero fun i hi => (hv (mem_image.2 ⟨i, (mem_filter.1 hi).1, (mem_filter.1 hi).2⟩)).elim
  have hone : ∑ v ∈ s.image f, markPoint f s a v = 1 := by
    simp only [markPoint]
    rw [sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi), hsum]
  have hK : markPoint f s a ∈ K.points := mem_points_of_mem_faces (hB s hs) h0 hoff hone
  have hS : markPoint f s a ∈ (K.starEdge p q w).points :=
    mem_points_of_mem_faces (mem_faces_starEdge.2
      ⟨hne s hs, (starParent_of_notMem hwf).symm ▸ hB s hs⟩) h0 hoff hone
  refine ⟨⟨_, hK⟩, rfl, ?_⟩
  have h : (isoStarEdge hpq hw hedge).toHomeomorph ⟨_, hK⟩ = ⟨_, hS⟩ :=
    injective_evalAt_starPosition hpq hw hedge ((evalAt_isoStarEdge hpq hw hedge _).trans (by
      funext u
      rw [evalAt_starPosition hpq hw hedge]
      simp only [hoff w hwf, zero_mul, add_zero]
      split_ifs with hu
      · rw [hu, hoff w hwf]
      · rfl))
  exact congrArg Subtype.val h

omit hpq hw hedge

/-- The simplex from which a top simplex is cut off is top, and has as many vertices. -/
theorem isTop_starParent {s : Finset ℕ} (hs : (K.starEdge p q w).IsTop s) :
    K.IsTop (starParent p q w s) ∧ (starParent p q w s).card = s.card := by
  obtain ⟨x, hx, hc⟩ := hs
  obtain ⟨hnot, -⟩ := mem_faces_starEdge.1 (mem_faces.2 (by rw [hx]; rfl))
  rw [label_starEdge, starLabel, if_neg hnot] at hx
  have h1 := card_le_card_starParent (p := p) (q := q) (w := w) hnot
  have h2 := K.card_le hx
  exact ⟨⟨x, hx, by omega⟩, by omega⟩

/-- The ends of the edge may be exchanged. -/
theorem starEdge_comm (hpq : p ≠ q) : K.starEdge p q w = K.starEdge q p w := by
  have hpair : ({p, q} : Finset ℕ) = {q, p} := pair_comm p q
  have hl : ∀ s, (K.starEdge p q w).label s = (K.starEdge q p w).label s := fun s => by
    simp only [label_starEdge, starLabel, starParent, hpair]
  refine ext_of_isTop hl fun s hs => ?_
  have hs' : (K.starEdge q p w).IsTop s := by
    simpa only [IsTop, hl] using hs
  by_cases hwt : w ∈ s
  · rw [orient_starEdge_of_mem hs hwt, orient_starEdge_of_mem hs' hwt,
      show starParent p q w s = starParent q p w s by rw [starParent, starParent, hpair]]
    congr 2
    funext v
    simp only [starRenaming]
    obtain ⟨x, hx, hc⟩ := hs
    rw [label_starEdge, starLabel] at hx
    have hnot : ¬ {p, q} ⊆ s := fun h => by simp [h] at hx
    rw [if_neg hnot, starParent, if_pos hwt] at hx
    have hone : p ∈ s ∨ q ∈ s := by
      by_contra h
      push Not at h
      have h1 := K.card_le hx
      rw [card_union_of_disjoint (by simp [disjoint_insert_right, h.1, h.2]), card_pair hpq,
        card_erase_of_mem hwt] at h1
      have := card_pos.2 ⟨w, hwt⟩
      omega
    split_ifs with h1 h2 h3 <;> first | rfl | skip
    · exact absurd (insert_subset h2 (singleton_subset_iff.2 h3)) hnot
    · exact absurd hone (by tauto)
  · rw [orient_starEdge_of_notMem hs hwt, orient_starEdge_of_notMem hs' hwt]

/-- Away from the edge the link is starred along. -/
theorem link_starEdge (hpq : p ≠ q) {v : ℕ} (hvp : v ≠ p) (hvq : v ≠ q) (hvw : v ≠ w) :
    (K.starEdge p q w).link v = (K.link v).starEdge p q w := by
  have hsub : ∀ u : Finset ℕ, {p, q} ⊆ insert v u ↔ {p, q} ⊆ u := fun u => by
    simp [insert_subset_iff, hvp.symm, hvq.symm]
  have hpar : ∀ u : Finset ℕ, starParent p q w (insert v u) = insert v (starParent p q w u) :=
    fun u => by
      by_cases h : w ∈ u
      · ext a
        simp [starParent, h, erase_insert_of_ne hvw]
        tauto
      · simp [starParent, h, hvw.symm]
  have hv : ∀ u : Finset ℕ, v ∈ starParent p q w u ↔ v ∈ u := fun u => by
    by_cases h : w ∈ u <;> simp [starParent, h, hvp, hvq, hvw]
  have hne : ∀ u : Finset ℕ, starParent p q w u = ∅ ↔ u = ∅ := fun u => by
    by_cases h : w ∈ u
    · simp [starParent, h, ne_empty_of_mem h]
    · simp [starParent, h]
  have hl : ∀ u, ((K.starEdge p q w).link v).label u = ((K.link v).starEdge p q w).label u :=
    fun u => by
      change (if v ∈ u ∨ u = ∅ then none else starLabel K p q w (insert v u)) =
        if {p, q} ⊆ u then none else
          if v ∈ starParent p q w u ∨ starParent p q w u = ∅ then none
            else K.label (insert v (starParent p q w u))
      simp only [starLabel, hsub, hpar, hv, hne]
      split_ifs <;> rfl
  refine ext_of_isTop hl fun u hu => ?_
  have hu' : ((K.link v).starEdge p q w).IsTop u := by simpa only [IsTop, hl] using hu
  obtain ⟨hvu, hune, -⟩ := mem_faces_link.1 hu.mem_faces
  have huT := (isTop_link hu.mem_faces).1 hu
  have hPar : starParent p q w u ∈ (K.link v).faces := (mem_faces_starEdge.1 hu'.mem_faces).2
  rw [orient_link hu]
  by_cases hwu : w ∈ u
  · have hlink := (isTop_starParent hu').1
    have hinj : Set.InjOn (starRenaming p q w u) (insert v u : Finset ℕ) := by
      intro a ha b hb h
      have hx : ∀ c ∈ (insert v u : Finset ℕ),
          c ≠ (if p ∈ u then q else p) := fun c hc => by
        obtain ⟨hnot, -⟩ := mem_faces_starEdge.1 hu'.mem_faces
        split_ifs with hp <;> intro he <;> subst he <;> rcases mem_insert.1 hc with hc | hc
        · exact hvq hc.symm
        · exact hnot (insert_subset hp (singleton_subset_iff.2 hc))
        · exact hvp hc.symm
        · exact hp hc
      rcases eq_or_ne a w with ha' | ha' <;> rcases eq_or_ne b w with hb' | hb'
      · exact ha'.trans hb'.symm
      · simp only [starRenaming, ha', if_true, if_neg hb'] at h
        exact absurd h.symm (hx b (mem_coe.1 hb))
      · simp only [starRenaming, hb', if_true, if_neg ha'] at h
        exact absurd h (hx a (mem_coe.1 ha))
      · simpa only [starRenaming, if_neg ha', if_neg hb'] using h
    have himg : u.image (starRenaming p q w u) = starParent p q w u := by
      refine eq_of_subset_of_card_le (fun c hc => ?_) ?_
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hc
        simp only [starParent, if_pos hwu, starRenaming]
        by_cases haw : a = w
        · rw [if_pos haw]
          split_ifs <;> simp
        · rw [if_neg haw]
          exact mem_union_left _ (mem_erase.2 ⟨haw, ha⟩)
      · rw [card_image_of_injOn (hinj.mono (coe_subset.2 (subset_insert v u)))]
        exact (isTop_starParent hu').2.le
    have hren : starRenaming p q w (insert v u) = starRenaming p q w u := by
      funext a
      simp [starRenaming, hvp.symm]
    rw [orient_starEdge_of_mem hu' hwu, orient_starEdge_of_mem huT (mem_insert_of_mem hwu), hpar,
      orient_link hlink, hren, mul_assoc, mul_assoc]
    congr 1
    have hins := relabelSign_insert hvu hinj
    rw [himg, show starRenaming p q w u v = v from if_neg hvw] at hins
    have h2 : ∀ e : ℤˣ, e * e = 1 := Int.units_mul_self
    calc relabelSign (starRenaming p q w u) (insert v u) * shuffleSign u {v}
        = relabelSign (starRenaming p q w u) (insert v u) * shuffleSign (starParent p q w u) {v} *
            (shuffleSign (starParent p q w u) {v} * shuffleSign u {v}) := by
          rw [mul_assoc, ← mul_assoc (shuffleSign (starParent p q w u) {v}), h2, one_mul]
      _ = _ := by
          rw [hins]
          calc _ = shuffleSign u {v} * shuffleSign u {v} *
                (shuffleSign (starParent p q w u) {v} *
                  relabelSign (starRenaming p q w u) u) := by ac_rfl
            _ = _ := by rw [h2, one_mul]
  · have hlink := (isTop_starParent hu').1
    rw [starParent_of_notMem hwu] at hlink
    rw [orient_starEdge_of_notMem hu' hwu,
      orient_starEdge_of_notMem huT (by simp [hwu, hvw.symm]), orient_link hlink]

/-- At an end of the edge the link has the new vertex in the place of the other end. -/
theorem link_starEdge_left (hpq : p ≠ q) (hw : w ∉ K.vertices) (hedge : {p, q} ∈ K.faces) :
    (K.starEdge p q w).link p = (K.link p).map (Function.update id q w) := by
  have hpw : p ≠ w := fun h => hw (h ▸ mem_vertices_of_mem hedge (by simp))
  have hqw : q ≠ w := fun h => hw (h ▸ mem_vertices_of_mem hedge (by simp))
  have hfid : ∀ a, a ≠ q → Function.update id q w a = a := fun a ha => Function.update_of_ne ha _ _
  have hf : Set.InjOn (Function.update id q w) (K.link p).vertices := by
    intro a ha b hb h
    have hne : ∀ x ∈ (K.link p).vertices, x ≠ w := fun x hx he =>
      hw (he ▸ vertices_link_subset hx)
    rcases eq_or_ne a q with haq | haq <;> rcases eq_or_ne b q with hbq | hbq
    · exact haq.trans hbq.symm
    · rw [haq, Function.update_self, hfid b hbq] at h
      exact absurd h.symm (hne b hb)
    · rw [hbq, Function.update_self, hfid a haq] at h
      exact absurd h (hne a ha)
    · rwa [hfid a haq, hfid b hbq] at h
  have key : ∀ u ∈ (K.link p).faces, q ∉ insert p (u.image (Function.update id q w)) ∧
      starParent p q w (insert p (u.image (Function.update id q w))) = insert p u ∧
      (w ∈ insert p (u.image (Function.update id q w)) ↔ q ∈ u) := by
    intro u hu
    obtain ⟨hpu, -, hins⟩ := mem_faces_link.1 hu
    have hwu : w ∉ u := fun h => notMem_of_mem_faces hw hins (mem_insert_of_mem h)
    have hmem : ∀ a, a ∈ u.image (Function.update id q w) ↔ (a = w ∧ q ∈ u) ∨ (a ≠ q ∧ a ∈ u) := by
      intro a
      rw [mem_image]
      constructor
      · rintro ⟨b, hb, rfl⟩
        rcases eq_or_ne b q with rfl | hbq
        · exact Or.inl ⟨Function.update_self _ _ _, hb⟩
        · rw [hfid b hbq]
          exact Or.inr ⟨hbq, hb⟩
      · rintro (⟨rfl, hq⟩ | ⟨ha, hau⟩)
        · exact ⟨q, hq, Function.update_self _ _ _⟩
        · exact ⟨a, hau, hfid a ha⟩
    have hw' : w ∈ insert p (u.image (Function.update id q w)) ↔ q ∈ u := by
      rw [mem_insert, hmem]
      constructor
      · rintro (h | ⟨-, h⟩ | ⟨-, h⟩)
        exacts [absurd h.symm hpw, h, absurd h hwu]
      · exact fun h => Or.inr (Or.inl ⟨rfl, h⟩)
    refine ⟨?_, ?_, hw'⟩
    · rw [mem_insert, hmem]
      rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
      exacts [hpq h.symm, hqw h, h rfl]
    · ext a
      unfold starParent
      rw [apply_ite (a ∈ ·)]
      simp only [hw', mem_union, mem_erase, mem_insert, hmem, mem_singleton]
      split_ifs with hq
      · constructor
        · rintro (⟨haw, h | ⟨h, -⟩ | ⟨-, h⟩⟩ | h | h)
          exacts [.inl h, absurd h haw, .inr h, .inl h, .inr (h ▸ hq)]
        · rintro (h | h)
          · exact .inr (.inl h)
          · rcases eq_or_ne a q with haq | haq
            · exact .inr (.inr haq)
            · exact .inl ⟨fun h' => hwu (h' ▸ h), .inr (.inr ⟨haq, h⟩)⟩
      · constructor
        · rintro (h | ⟨-, h⟩ | ⟨-, h⟩)
          exacts [.inl h, absurd h hq, .inr h]
        · rintro (h | h)
          exacts [.inl h, .inr (.inr ⟨fun h' => hq (h' ▸ h), h⟩)]
  refine eq_map hf (fun u hu => ?_) (fun t ht => ?_) fun u hu => ?_
  · obtain ⟨hpu, hne, hins⟩ := mem_faces_link.1 hu
    obtain ⟨hq, hpar, -⟩ := key u hu
    change (if _ ∨ _ then none else starLabel K p q w _) = _
    have hp' : p ∉ u.image (Function.update id q w) := fun h => by
      obtain ⟨b, hb, hbp⟩ := mem_image.1 h
      rcases eq_or_ne b q with rfl | hbq
      · rw [Function.update_self] at hbp
        exact hpw hbp.symm
      · exact hpu ((hfid b hbq).symm.trans hbp ▸ hb)
    rw [if_neg (not_or.2 ⟨hp', (hne.image _).ne_empty⟩), starLabel,
      if_neg fun h => hq (h (by simp)), hpar, label_link_of_mem hu]
  · obtain ⟨hpt, hne, hins⟩ := mem_faces_link.1 ht
    obtain ⟨hnot, hface⟩ := mem_faces_starEdge.1 hins
    have hqt : q ∉ t := fun h => hnot (by simp [insert_subset_iff, h])
    refine ⟨t.image fun a => if a = w then q else a, mem_faces_link.2 ⟨?_, hne.image _, ?_⟩, ?_⟩
    · intro h
      obtain ⟨b, hb, hbp⟩ := mem_image.1 h
      split_ifs at hbp
      · exact hpq hbp.symm
      · exact hpt (hbp ▸ hb)
    · refine mem_faces.2 (K.isSome_of_subset hface (fun a ha => ?_) (insert_nonempty _ _))
      rcases mem_insert.1 ha with rfl | ha
      · unfold starParent
        split_ifs <;> simp
      · obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
        split_ifs with hbw
        · subst hbw
          simp [starParent, hb]
        · unfold starParent
          split_ifs <;> simp [hbw, hb]
    · rw [image_image]
      refine (image_congr fun a ha => ?_).trans image_id
      simp only [Function.comp_apply, id_eq]
      split_ifs with h
      · rw [Function.update_self, h]
      · exact hfid a fun h' => hqt (h' ▸ mem_coe.1 ha)
  · have huf := hu.mem_faces
    obtain ⟨hpu, hne, hins⟩ := mem_faces_link.1 huf
    obtain ⟨hq, hpar, hwq⟩ := key u huf
    have hp' : p ∉ u.image (Function.update id q w) := fun h => by
      obtain ⟨b, hb, hbp⟩ := mem_image.1 h
      rcases eq_or_ne b q with rfl | hbq
      · rw [Function.update_self] at hbp
        exact hpw hbp.symm
      · exact hpu ((hfid b hbq).symm.trans hbp ▸ hb)
    have hKT := (isTop_link huf).1 hu
    have hT : (K.starEdge p q w).IsTop (insert p (u.image (Function.update id q w))) := by
      obtain ⟨x, hx, hc⟩ := hKT
      refine ⟨x, ?_, ?_⟩
      · rw [label_starEdge, starLabel, if_neg fun h => hq (h (by simp)), hpar, hx]
      · rw [← hc, card_insert_of_notMem hp', card_insert_of_notMem hpu,
          card_image_of_injOn (hf.mono (coe_subset_vertices huf))]
    have hface : u.image (Function.update id q w) ∈ ((K.starEdge p q w).link p).faces :=
      mem_faces_link.2 ⟨hp', hne.image _, hT.mem_faces⟩
    rw [orient_link ((isTop_link hface).2 hT), orient_link hu]
    have hins' : Set.InjOn (Function.update id q w) (insert p u : Finset ℕ) := by
      intro a ha b hb h
      have hmemV : ∀ c ∈ (insert p u : Finset ℕ), c ≠ w := fun c hc he =>
        hw (he ▸ mem_vertices_of_mem hins hc)
      rcases eq_or_ne a q with haq | haq <;> rcases eq_or_ne b q with hbq | hbq
      · exact haq.trans hbq.symm
      · rw [haq, Function.update_self, hfid b hbq] at h
        exact absurd h.symm (hmemV b hb)
      · rw [hbq, Function.update_self, hfid a haq] at h
        exact absurd h (hmemV a ha)
      · rwa [hfid a haq, hfid b hbq] at h
    have hsign := relabelSign_insert hpu hins'
    rw [hfid p hpq] at hsign
    by_cases hqu : q ∈ u
    · rw [orient_starEdge_of_mem hT (hwq.2 hqu), hpar, mul_assoc, mul_assoc]
      congr 1
      have himg : (insert p u).image (Function.update id q w) =
          insert p (u.image (Function.update id q w)) := by
        rw [image_insert, hfid p hpq]
      have hcomp := relabelSign_comp hins' (g := starRenaming p q w
        (insert p (u.image (Function.update id q w)))) (by
          rw [himg]
          intro a ha b hb h
          have hx : ∀ c ∈ (insert p (u.image (Function.update id q w)) : Finset ℕ), c ≠ q :=
            fun c hc he => hq (he ▸ hc)
          simp only [starRenaming, mem_insert_self, if_true] at h
          split_ifs at h with ha' hb' hb'
          all_goals first
            | exact ha'.trans hb'.symm
            | exact h
            | exact absurd h.symm (hx b (mem_coe.1 hb))
            | exact absurd h (hx a (mem_coe.1 ha)))
      rw [himg] at hcomp
      have hid : Set.EqOn (starRenaming p q w (insert p (u.image (Function.update id q w))) ∘
          Function.update id q w) id (insert p u : Finset ℕ) := fun a ha => by
        simp only [Function.comp_apply, starRenaming, mem_insert_self, if_true, id_eq]
        rcases eq_or_ne a q with haq | haq
        · rw [haq, Function.update_self, if_pos rfl]
        · rw [hfid a haq, if_neg fun h : a = w =>
            hw (h ▸ mem_vertices_of_mem hins (mem_coe.1 ha))]
      rw [show relabelSign (starRenaming p q w (insert p (u.image (Function.update id q w))) ∘
          Function.update id q w) (insert p u) = 1 from
        (relabelSign_congr hid).trans (relabelSign_id _)] at hcomp
      generalize relabelSign (Function.update id q w) (insert p u) = e₁ at hsign hcomp
      generalize relabelSign (Function.update id q w) u = e₂ at hsign hcomp ⊢
      generalize relabelSign (starRenaming p q w _) _ = e₃ at hcomp ⊢
      rw [← hsign, show e₃ = e₁ by
        rw [← mul_one e₁, hcomp, ← mul_assoc, Int.units_mul_self, one_mul]]
    · have himg : u.image (Function.update id q w) = u :=
        (image_congr fun a ha => hfid a fun h => hqu (h ▸ mem_coe.1 ha)).trans image_id
      have hid : Set.EqOn (Function.update id q w) id (u : Finset ℕ) :=
        fun a ha => hfid a fun h => hqu (h ▸ mem_coe.1 ha)
      rw [orient_starEdge_of_notMem hT (fun h => hqu (hwq.1 h)), himg, relabelSign_congr hid,
        relabelSign_id, mul_one]

end DefectTQFT.StratifiedComplex
