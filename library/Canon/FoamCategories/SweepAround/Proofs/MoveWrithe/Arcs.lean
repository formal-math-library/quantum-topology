/-
The arcs of a diagram in a disc with short pieces beyond their ends.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.ArcIndex
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Chains
import Canon.Lemmas.FloerLinks.MovieDegree.DiagramLift
import Canon.Lemmas.FloerLinks.SameLink.CrossParam

/-!
# Extended arcs

An arc of a diagram in a disc is extended by short pieces of the segments before and after it,
short enough to hold no crossing.  Two such extended arcs meet only in crossings of segments in
the disc.

## Main definitions

* `FloerLinks.OnePigment.MoveWrithe.IsCut`: a length short enough for the pieces.
* `FloerLinks.OnePigment.MoveWrithe.IsExtendedArc`: an extended arc, as a chain of segments.

## Main results

* `FloerLinks.OnePigment.MoveWrithe.IsExtendedArc.runs_cases`: where extended arcs meet.
-/

noncomputable section

open Set GlFoam FoamCat
open FloerLinks.MovePlacement (EdgeChain IsArcIndex IsEntry IsExit)
open FloerLinks.SameLink (point overParam underParam overParam_mem underParam_mem point_eq_cases
  point_injective)

namespace FloerLinks.OnePigment.MoveWrithe

variable {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} {ε : ℝ}

/-- All crossings are farther than `ε` along their segments from the ends. -/
def IsCut (D : DrawnDiagram) (ε : ℝ) : Prop :=
  0 < ε ∧ ε < 1 / 2 ∧
    ∀ c, overParam D c ∈ Ioo ε (1 - ε) ∧ underParam D c ∈ Ioo ε (1 - ε)

/-- Two diagrams have a common cut. -/
theorem exists_isCut (D D' : DrawnDiagram) : ∃ ε, IsCut D ε ∧ IsCut D' ε := by
  let S : Finset ℝ := insert (1 / 4)
    ((Finset.univ.image fun c => min (min (overParam D c) (1 - overParam D c))
      (min (underParam D c) (1 - underParam D c))) ∪
    (Finset.univ.image fun c => min (min (overParam D' c) (1 - overParam D' c))
      (min (underParam D' c) (1 - underParam D' c))))
  have hne : S.Nonempty := Finset.insert_nonempty _ _
  have hpos : ∀ x ∈ S, 0 < x := fun x hx => by
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hx
    rcases hx with rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩
    · norm_num
    all_goals
      have h₁ := overParam_mem c
      have h₂ := underParam_mem c
      simp only [lt_min_iff, sub_pos]
      exact ⟨⟨h₁.1, h₁.2⟩, h₂.1, h₂.2⟩
  set ε := S.min' hne / 2
  have hε : 0 < ε := half_pos (hpos _ (Finset.min'_mem _ _))
  have hlt : ∀ x ∈ S, ε < x := fun x hx =>
    (half_lt_self (hpos _ (Finset.min'_mem _ _))).trans_le (Finset.min'_le _ _ hx)
  have hhalf : ε < 1 / 2 := (hlt (1 / 4) (Finset.mem_insert_self _ _)).trans (by norm_num)
  refine ⟨ε, ⟨hε, hhalf, fun c => ?_⟩, ⟨hε, hhalf, fun c => ?_⟩⟩
  · have := hlt _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ c))))
    simp only [lt_min_iff] at this
    exact ⟨⟨this.1.1, by linarith [this.1.2]⟩, this.2.1, by linarith [this.2.2]⟩
  · have := hlt _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ c))))
    simp only [lt_min_iff] at this
    exact ⟨⟨this.1.1, by linarith [this.1.2]⟩, this.2.1, by linarith [this.2.2]⟩

/-- The chain runs along an arc in the disc and short pieces of the segments beside it. -/
structure IsExtendedArc (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (ε : ℝ) (C : EdgeChain D) : Prop where
  three_le : 3 ≤ C.length
  first_eq : C.first = 1 - ε
  last_eq : C.last = ε
  inner : ∀ k, 0 < k → k + 1 < C.length → InDisc D U (C.edge k)
  start_out : ¬InDisc D U (C.edge 0)
  stop_out : ¬InDisc D U (C.edge (C.length - 1))

/-- In a disc that a diagram fits the crossings of segments in it are those numbered from `m`. -/
theorem le_crossing_iff (hU : StrictConvex ℝ U) (hfit : FitsDisc D U m) (c : Fin D.numCrossings) :
    (InDisc D U (D.overEdge c) ∨ InDisc D U (D.underEdge c)) ↔ m ≤ (c : ℕ) := by
  refine ⟨fun h => ?_, fun h => .inl (hfit.2.2.2 c h).1⟩
  by_contra hlt
  obtain ⟨-, x, hx, hx'⟩ := D.crosses c
  obtain ⟨e, he, hxe, hsub⟩ : ∃ e, InDisc D U e ∧
      x ∈ openSegment ℝ (D.tail e) (D.head e) ∧
      {D.tail e, D.head e} ⊆ corners D c := by
    rcases h with h | h
    · exact ⟨_, h, hx, by simp [corners, insert_subset_iff]⟩
    · exact ⟨_, h, hx', by simp [corners, insert_subset_iff]⟩
  have hint : x ∈ interior U := hU.openSegment_subset he.1 he.2 (D.tail_ne_head e) hxe
  refine (eq_empty_iff_forall_notMem.1 (hfit.2.2.1 c (not_le.1 hlt))) x ⟨?_, hint⟩
  exact segment_subset_convexHull (hsub (Or.inl rfl)) (hsub (Or.inr rfl))
    (openSegment_subset_segment ℝ _ _ hxe)

/-- A segment outside is off the disc away from an end in it. -/
theorem point_notMem (hU : StrictConvex ℝ U) (hfit : FitsDisc D U m) {e : Fin D.numEdges}
    (he : ¬InDisc D U e) {r s : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hne : s ≠ r) (hrU : point D e r ∈ U) : point D e s ∉ U := fun hsU =>
  hne (touch_unique hU ((hfit.2.1 e).resolve_left he) hs hr hsU hrU)

namespace IsExtendedArc

variable {C C' : EdgeChain D}

theorem lo_zero (h : IsExtendedArc D U ε C) : C.lo 0 = 1 - ε := by
  rw [EdgeChain.lo, if_pos rfl, h.first_eq]

theorem hi_zero (h : IsExtendedArc D U ε C) : C.hi 0 = 1 :=
  if_neg (by have := h.three_le; omega)

theorem hi_last (h : IsExtendedArc D U ε C) : C.hi (C.length - 1) = ε := by
  rw [EdgeChain.hi, if_pos (by have := h.three_le; omega), h.last_eq]

theorem lo_last (h : IsExtendedArc D U ε C) : C.lo (C.length - 1) = 0 :=
  if_neg (by have := h.three_le; omega)

theorem tail_one_mem (h : IsExtendedArc D U ε C) : D.tail (C.edge 1) ∈ U :=
  (h.inner 1 one_pos (by have := h.three_le; omega)).1

theorem head_start_mem (h : IsExtendedArc D U ε C) : D.head (C.edge 0) ∈ U := by
  rw [← C.next 0 (by have := h.three_le; omega)]
  exact h.tail_one_mem

theorem tail_stop_mem (h : IsExtendedArc D U ε C) : D.tail (C.edge (C.length - 1)) ∈ U := by
  have h3 := h.three_le
  have e := C.next (C.length - 2) (by omega)
  rw [show C.length - 2 + 1 = C.length - 1 by omega] at e
  rw [e]
  exact (h.inner (C.length - 2) (by omega) (by omega)).2

/-- Extended arcs with a common segment in the disc are one. -/
theorem eq_of_inner (h : IsExtendedArc D U ε C) (h' : IsExtendedArc D U ε C') :
    ∀ {k l : ℕ}, 0 < k → k + 1 < C.length → 0 < l → l + 1 < C'.length →
      C.edge k = C'.edge l → k = l ∧ C.edge 1 = C'.edge 1 := by
  intro k
  induction k with
  | zero => exact fun hk => absurd hk (lt_irrefl 0)
  | succ k ih =>
    intro l _ hk hl hl' e
    obtain ⟨l, rfl⟩ : ∃ d, l = d + 1 := ⟨l - 1, by omega⟩
    have e' : C.edge k = C'.edge l :=
      D.head_injective ((C.next k (by omega)).symm.trans ((congrArg D.tail e).trans
        (C'.next l (by omega))))
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rcases Nat.eq_zero_or_pos l with rfl | hl0
      · exact ⟨rfl, e⟩
      · exact absurd (h'.inner l hl0 (by omega)) (e' ▸ h.start_out)
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · exact absurd (h.inner k hk0 (by omega)) (e' ▸ h'.start_out)
    obtain ⟨rfl, e₁⟩ := ih hk0 (by omega) hl0 (by omega) e'
    exact ⟨rfl, e₁⟩

/-- A point of an extended arc off the disc is on one of the two pieces outside. -/
theorem outer_of_notMem (h : IsExtendedArc D U ε C) (hU : StrictConvex ℝ U) {k : ℕ} {τ : ℝ}
    (hk : k < C.length) (hτ : τ ∈ Icc (C.lo k) (C.hi k)) (hout : point D (C.edge k) τ ∉ U) :
    (k = 0 ∧ τ ∈ Ico (1 - ε) 1) ∨ (k = C.length - 1 ∧ τ ∈ Ioc 0 ε) := by
  obtain ⟨h0, -, h1⟩ := C.lo_lt_hi hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [h.lo_zero, h.hi_zero] at hτ
    refine .inl ⟨rfl, hτ.1, hτ.2.lt_of_ne ?_⟩
    rintro rfl
    exact hout (by rw [point, AffineMap.lineMap_apply_one]; exact h.head_start_mem)
  rcases Nat.lt_or_ge (k + 1) C.length with hk1 | hk1
  · refine absurd ?_ hout
    exact hU.convex.segment_subset (h.inner k hk0 hk1).1 (h.inner k hk0 hk1).2
      (SameLink.mem_segment_iff.2 ⟨τ, ⟨h0.trans hτ.1, hτ.2.trans h1⟩, rfl⟩)
  · obtain rfl : k = C.length - 1 := by omega
    rw [h.lo_last, h.hi_last] at hτ
    refine .inr ⟨rfl, hτ.1.lt_of_ne ?_, hτ.2⟩
    rintro rfl
    exact hout (by rw [point, AffineMap.lineMap_apply_zero]; exact h.tail_stop_mem)

/-- A parameter away from the ends is on a segment in the disc. -/
theorem inner_of_mem (h : IsExtendedArc D U ε C) {k : ℕ} {τ : ℝ}
    (hk : k < C.length) (hτ : τ ∈ Icc (C.lo k) (C.hi k)) (hin : τ ∈ Ioo ε (1 - ε)) :
    0 < k ∧ k + 1 < C.length := by
  constructor
  · by_contra hk0
    obtain rfl : k = 0 := by omega
    rw [h.lo_zero] at hτ
    linarith [hτ.1, hin.2]
  · by_contra hk1
    obtain rfl : k = C.length - 1 := by omega
    rw [h.hi_last] at hτ
    linarith [hτ.2, hin.1]

/-- **Where extended arcs meet**: at one time of one arc or in a crossing of segments in the
disc. -/
theorem runs_cases (h : IsExtendedArc D U ε C) (h' : IsExtendedArc D U ε C') (hε : IsCut D ε)
    (hU : StrictConvex ℝ U) (hfit : FitsDisc D U m) {k l : ℕ} {s t : ℝ} (hk : k < C.length)
    (hs : s ∈ Icc (C.lo k) (C.hi k)) (hl : l < C'.length) (ht : t ∈ Icc (C'.lo l) (C'.hi l))
    (he : point D (C.edge k) s = point D (C'.edge l) t) :
    (C.edge 1 = C'.edge 1 ∧ (C = C' → C.time k s = C'.time l t)) ∨
      ∃ c : Fin D.numCrossings, m ≤ (c : ℕ) ∧ (0 < k ∧ k + 1 < C.length) ∧
        (0 < l ∧ l + 1 < C'.length) ∧
        ((C.edge k = D.overEdge c ∧ C'.edge l = D.underEdge c ∧ s = overParam D c ∧
            t = underParam D c) ∨
          (C.edge k = D.underEdge c ∧ C'.edge l = D.overEdge c ∧ s = underParam D c ∧
            t = overParam D c)) := by
  obtain ⟨hs0, -, hs1⟩ := C.lo_lt_hi hk
  obtain ⟨ht0, -, ht1⟩ := C'.lo_lt_hi hl
  -- a segment common to both
  have same : ∀ {k l : ℕ} {τ : ℝ}, k < C.length → τ ∈ Icc (C.lo k) (C.hi k) → l < C'.length →
      τ ∈ Icc (C'.lo l) (C'.hi l) → C.edge k = C'.edge l →
      C.edge 1 = C'.edge 1 ∧ (C = C' → C.time k τ = C'.time l τ) := by
    intro k l τ hk hτ hl hτ' e
    refine ⟨?_, fun hCC => by subst hCC; rw [C.edge_inj k hk l hl e]⟩
    have h3 := h.three_le
    have h3' := h'.three_le
    rcases Nat.eq_zero_or_pos k with rfl | hk0 <;> rcases Nat.eq_zero_or_pos l with rfl | hl0
    · exact D.tail_injective ((C.next 0 (by omega)).trans
        ((congrArg D.head e).trans (C'.next 0 (by omega)).symm))
    · rcases Nat.lt_or_ge (l + 1) C'.length with hl1 | hl1
      · exact absurd (h'.inner l hl0 hl1) (e ▸ h.start_out)
      · obtain rfl : l = C'.length - 1 := by omega
        rw [h.lo_zero] at hτ
        rw [h'.hi_last] at hτ'
        linarith [hτ.1, hτ'.2, hε.2.1]
    · rcases Nat.lt_or_ge (k + 1) C.length with hk1 | hk1
      · exact absurd (h.inner k hk0 hk1) (e.symm ▸ h'.start_out)
      · obtain rfl : k = C.length - 1 := by omega
        rw [h.hi_last] at hτ
        rw [h'.lo_zero] at hτ'
        linarith [hτ.2, hτ'.1, hε.2.1]
    rcases Nat.lt_or_ge (k + 1) C.length with hk1 | hk1 <;>
      rcases Nat.lt_or_ge (l + 1) C'.length with hl1 | hl1
    · exact (h.eq_of_inner h' hk0 hk1 hl0 hl1 e).2
    · obtain rfl : l = C'.length - 1 := by omega
      exact absurd (h.inner k hk0 hk1) (e.symm ▸ h'.stop_out)
    · obtain rfl : k = C.length - 1 := by omega
      exact absurd (h'.inner l hl0 hl1) (e ▸ h.stop_out)
    · obtain rfl : k = C.length - 1 := by omega
      obtain rfl : l = C'.length - 1 := by omega
      have e₁ : C.edge (C.length - 2) = C'.edge (C'.length - 2) := D.head_injective <| by
        rw [← C.next (C.length - 2) (by omega), ← C'.next (C'.length - 2) (by omega),
          show C.length - 2 + 1 = C.length - 1 by omega,
          show C'.length - 2 + 1 = C'.length - 1 by omega, e]
      exact (h.eq_of_inner h' (by omega) (by omega) (by omega) (by omega) e₁).2
  rcases eq_or_ne (C.edge k) (C'.edge l) with e | e
  · obtain rfl : s = t := point_injective _ (he.trans (by rw [e]))
    exact .inl (same hk hs hl ht e)
  rcases point_eq_cases e ⟨hs0.trans hs.1, hs.2.trans hs1⟩ ⟨ht0.trans ht.1, ht.2.trans ht1⟩ he
    with ⟨hse, hte⟩ | ⟨c, hc⟩
  · -- a common vertex
    refine .inl ?_
    rcases endpoint_cases hse hte he with ⟨e', -⟩ | ⟨hnext, rfl, rfl⟩ | ⟨hnext, rfl, rfl⟩
    · exact absurd e' e
    · have hk1 : k + 1 < C.length := by
        by_contra hk1
        obtain rfl : k = C.length - 1 := by omega
        rw [h.hi_last] at hs
        linarith [hs.2, hε.2.1]
      obtain ⟨htime, hhi, hlo⟩ := C.time_next hk1
      have e₁ : C.edge (k + 1) = C'.edge l :=
        D.tail_injective ((C.next k hk1).trans hnext.symm)
      obtain ⟨h₁, h₂⟩ := same hk1 ⟨hlo.le, (hlo ▸ (C.lo_lt_hi hk1).2.1.le)⟩ hl ht e₁
      exact ⟨h₁, fun hCC => htime.trans (h₂ hCC)⟩
    · have hl1 : l + 1 < C'.length := by
        by_contra hl1
        obtain rfl : l = C'.length - 1 := by omega
        rw [h'.hi_last] at ht
        linarith [ht.2, hε.2.1]
      obtain ⟨htime, hhi, hlo⟩ := C'.time_next hl1
      have e₁ : C.edge k = C'.edge (l + 1) :=
        D.tail_injective (hnext.trans (C'.next l hl1).symm)
      obtain ⟨h₁, h₂⟩ := same hk hs hl1 ⟨hlo.le, (hlo ▸ (C'.lo_lt_hi hl1).2.1.le)⟩ e₁
      exact ⟨h₁, fun hCC => (h₂ hCC).trans htime.symm⟩
  · -- a crossing
    refine .inr ⟨c, ?_⟩
    rcases hc with ⟨e₁, e₂, rfl, rfl⟩ | ⟨e₁, e₂, rfl, rfl⟩
    · have hk' := h.inner_of_mem hk hs (hε.2.2 c).1
      exact ⟨(le_crossing_iff hU hfit c).1 (.inl (e₁ ▸ h.inner k hk'.1 hk'.2)), hk',
        h'.inner_of_mem hl ht (hε.2.2 c).2, .inl ⟨e₁, e₂, rfl, rfl⟩⟩
    · have hk' := h.inner_of_mem hk hs (hε.2.2 c).2
      exact ⟨(le_crossing_iff hU hfit c).1 (.inr (e₁ ▸ h.inner k hk'.1 hk'.2)), hk',
        h'.inner_of_mem hl ht (hε.2.2 c).1, .inr ⟨e₁, e₂, rfl, rfl⟩⟩

end IsExtendedArc

/-- Every numbered arc has its extended arc. -/
theorem exists_extendedArc {a : ℕ} {L : Fin a → ℕ} {g : Fin a → ℕ → Fin D.numEdges}
    (h : IsArcIndex D U L g) (hε : IsCut D ε) (i : Fin a) :
    ∃ C : EdgeChain D, IsExtendedArc D U ε C ∧ C.length = L i + 2 ∧
      ∀ k < L i, C.edge (k + 1) = g i k := by
  obtain ⟨p, hp, -⟩ := D.existsUnique_prev (g i 0)
  obtain ⟨q, hq, -⟩ := D.existsUnique_next (g i (L i - 1))
  have hpout : ¬InDisc D U p := (h.isEntry i).2 p hp
  have hqout : ¬InDisc D U q := (h.isExit i).2 q hq
  have hpq : p ≠ q := fun e => hpout
    ⟨e.symm ▸ hq ▸ (h.isExit i).1.2, hp ▸ (h.isEntry i).1.1⟩
  let edge : ℕ → Fin D.numEdges :=
    fun j => if j = 0 then p else if j ≤ L i then g i (j - 1) else q
  have hL := h.length_pos i
  have hmid : ∀ k, 0 < k → k ≤ L i → edge k = g i (k - 1) := fun k h₀ h₁ => by
    simp [edge, h₀.ne', h₁]
  have hlast : edge (L i + 1) = q := by simp [edge]
  have hnext : ∀ j, j + 1 < L i + 2 → D.tail (edge (j + 1)) = D.head (edge j) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [hmid 1 one_pos (by omega)]
      simpa [edge] using hp.symm
    rcases Nat.lt_or_ge j (L i) with hlt | hge
    · rw [hmid (j + 1) (by omega) (by omega), hmid j hj0 hlt.le]
      have := h.next i (j - 1) (by omega)
      rwa [Nat.sub_add_cancel hj0] at this
    · obtain rfl : j = L i := by omega
      rw [hlast, hmid (L i) hj0 le_rfl, hq]
  have hinj : ∀ j < L i + 2, ∀ k < L i + 2, edge j = edge k → j = k := by
    intro j hj k hk e
    have cases : ∀ j, j < L i + 2 → j = 0 ∨ (0 < j ∧ j ≤ L i) ∨ j = L i + 1 := fun j hj => by omega
    rcases cases j hj with rfl | ⟨hj0, hj1⟩ | rfl <;>
      rcases cases k hk with rfl | ⟨hk0, hk1⟩ | rfl
    all_goals try rfl
    · rw [hmid k hk0 hk1] at e
      exact absurd (h.inDisc i (k - 1) (by omega)) (e ▸ (by simpa [edge] using hpout))
    · rw [hlast] at e
      exact absurd (by simpa [edge] using e) hpq
    · rw [hmid j hj0 hj1] at e
      exact absurd (h.inDisc i (j - 1) (by omega)) (e.symm ▸ (by simpa [edge] using hpout))
    · rw [hmid j hj0 hj1, hmid k hk0 hk1] at e
      have := (h.inj i i (j - 1) (by omega) (k - 1) (by omega) e).2
      omega
    · rw [hmid j hj0 hj1, hlast] at e
      exact absurd (h.inDisc i (j - 1) (by omega)) (e.symm ▸ hqout)
    · rw [hlast] at e
      exact absurd (by simpa [edge] using e.symm) hpq
    · rw [hlast, hmid k hk0 hk1] at e
      exact absurd (h.inDisc i (k - 1) (by omega)) (e ▸ hqout)
  refine ⟨⟨L i + 2, edge, 1 - ε, ε, by omega, ⟨by linarith [hε.2.1], by linarith [hε.1]⟩,
    ⟨hε.1, by linarith [hε.2.1]⟩, fun e => absurd e (by omega), hnext, hinj⟩,
    ⟨by show 3 ≤ L i + 2; omega, rfl, rfl, fun k h₀ h₁ => ?_, ?_, ?_⟩, rfl, fun k hk => ?_⟩
  · have h₁' : k + 1 < L i + 2 := h₁
    show InDisc D U (edge k)
    rw [hmid k h₀ (by omega)]
    exact h.inDisc i _ (by omega)
  · simpa [edge] using hpout
  · show ¬InDisc D U (edge (L i + 2 - 1))
    rw [show L i + 2 - 1 = L i + 1 by omega, hlast]
    exact hqout
  · show edge (k + 1) = g i k
    rw [hmid (k + 1) (by omega) (by omega), Nat.add_sub_cancel]

/-- Diagrams that agree outside have the segments outside in common. -/
theorem exists_outer_eq {D' : DrawnDiagram} (hA : AgreeOutside D D' U m) {e : Fin D.numEdges}
    (he : ¬InDisc D U e) :
    ∃ e', ¬InDisc D' U e' ∧ D'.tail e' = D.tail e ∧ D'.head e' = D.head e := by
  obtain ⟨-, -, -, -, -, -, -, hsame, -⟩ := hA
  obtain ⟨e', he', h⟩ := hsame.subset ⟨e, he, rfl⟩
  exact ⟨e', he', (Prod.ext_iff.1 h).1.symm, (Prod.ext_iff.1 h).2.symm⟩

end FloerLinks.OnePigment.MoveWrithe
