/-
Edges of lines and their sheets seen in the link of an end of the edge.
-/
import Canon.DefectTQFT.TrivialRT.Coordinates
import Canon.Lemmas.DefectTQFT.Bord.MapLaws
import Canon.Lemmas.DefectTQFT.Bord.SphereCone

/-!
# An edge in the link of one of its vertices

An edge of a line at a vertex `v` is a point of a line in the link of `v`, and the triangles of
surfaces at the edge are the sheets at that point.  Signs, turns, the order of the sheets and
being joined within a surface at `v` agree.

## Main results

* `DefectTQFT.LineCell.linkCell`, `DefectTQFT.SurfaceCell.linkCell`: the cells in the link.
* `DefectTQFT.Marking.ofLink`: a marking in the link is one of the edge.
* `DefectTQFT.surfaceJoined_linkCell`: joined near `v` is joined in the link.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k] {P : Type (u + 1)}
  {K : StratifiedComplex (trivialRTLabels k P) 0} {v : ℕ}

theorem label_link_erase {s : Finset ℕ} (hv : v ∈ s) (hs : 1 < s.card) :
    (K.link v).label (s.erase v) = K.label s := by
  change (if _ then none else _) = _
  rw [if_neg, insert_erase hv]
  rintro (h | h)
  · exact notMem_erase v s h
  · have := card_erase_of_mem hv
    rw [h, card_empty] at this
    omega

theorem orient_link_erase {s : Finset ℕ} (hv : v ∈ s) (hs : 1 < s.card) (h : K.IsTop s) :
    (K.link v).orient (s.erase v) = K.orient s * shuffleSign (s.erase v) {v} := by
  obtain ⟨x, hx, hc⟩ := h
  rw [orient_link ⟨x, (label_link_erase hv hs).trans hx,
    by rw [card_erase_of_mem hv]; omega⟩, insert_erase hv]

/-- An edge of a line at the vertex `v` as a point of a line in the link. -/
def LineCell.linkCell (e : LineCell K) (hv : v ∈ e.cell) : LineCell (K.link v) :=
  LineCell.mk (e.cell.erase v) e.label
    (by rw [label_link_erase hv (by have := e.card_eq; omega)]; exact e.label_eq)
    (by rw [card_erase_of_mem hv]; have := e.card_eq; omega)

/-- A triangle of a surface at the vertex `v` as an edge in the link. -/
def SurfaceCell.linkCell (t : SurfaceCell K) (hv : v ∈ t.cell) : SurfaceCell (K.link v) :=
  SurfaceCell.mk (t.cell.erase v) t.label
    (by rw [label_link_erase hv (by have := t.card_eq; omega)]; exact t.label_eq)
    (by rw [card_erase_of_mem hv]; have := t.card_eq; omega)

theorem notMem_of_label_link {s : Finset ℕ} {x} (h : (K.link v).label s = some x) : v ∉ s :=
  (mem_faces_link.1 (mem_faces.2 (by rw [h]; rfl))).1

theorem label_of_label_link {s : Finset ℕ} {x} (h : (K.link v).label s = some x) :
    K.label (insert v s) = some x := by
  change (if _ then none else _) = _ at h
  split_ifs at h
  exact h

/-- Every edge of a surface in the link comes from a triangle at `v`. -/
theorem SurfaceCell.exists_eq_linkCell (s : SurfaceCell (K.link v)) :
    ∃ (t : SurfaceCell K) (hv : v ∈ t.cell), t.linkCell hv = s := by
  have h := notMem_of_label_link s.label_eq
  refine ⟨SurfaceCell.mk (insert v s.cell) s.label (label_of_label_link s.label_eq)
    (by rw [card_insert_of_notMem h]; have := s.card_eq; omega), mem_insert_self _ _, ?_⟩
  exact SurfaceCell.ext_cell (erase_insert h)

/-- The sheets at an edge are those at its point in the link. -/
def LineCell.sheetsEquiv (e : LineCell K) (hv : v ∈ e.cell) :
    {t : SurfaceCell K // e.cell ⊆ t.cell} ≃
      {s : SurfaceCell (K.link v) // (e.linkCell hv).cell ⊆ s.cell} :=
  Equiv.ofBijective (fun t => ⟨t.1.linkCell (t.2 hv), erase_subset_erase v t.2⟩) <| by
    refine ⟨fun t t' h => Subtype.ext (SurfaceCell.ext_cell ?_), fun ⟨s, hs⟩ => ?_⟩
    · have h' : t.1.cell.erase v = t'.1.cell.erase v :=
        congrArg (fun q => q.1.cell) h
      rw [← insert_erase (t.2 hv), h', insert_erase (t'.2 hv)]
    · obtain ⟨t, ht, rfl⟩ := s.exists_eq_linkCell
      refine ⟨⟨t, fun w hw => ?_⟩, rfl⟩
      by_cases hwv : w = v
      · exact hwv ▸ ht
      · exact mem_of_mem_erase (hs (mem_erase.2 ⟨hwv, hw⟩))

/-- The sign of a sheet is the one in the link. -/
theorem sheetSign_linkCell (e : LineCell K) (hv : v ∈ e.cell) (t : SurfaceCell K)
    (ht : e.cell ⊆ t.cell) :
    sheetSign (e.linkCell hv) (t.linkCell (ht hv)) = sheetSign e t := by
  obtain ⟨w, hw⟩ : ∃ w, e.cell.erase v = {w} :=
    card_eq_one.1 (by rw [card_erase_of_mem hv]; have := e.card_eq; omega)
  obtain ⟨q, hq⟩ : ∃ q, t.cell \ e.cell = {q} := card_eq_one.1 (by
    rw [card_sdiff_of_subset ht]; have := e.card_eq; have := t.card_eq; omega)
  have hwv : w ≠ v := ne_of_mem_erase (hw ▸ mem_singleton_self w)
  have he : e.cell = insert v {w} := by rw [← hw, insert_erase hv]
  have hqt : q ∈ t.cell \ e.cell := hq ▸ mem_singleton_self q
  rw [mem_sdiff, he] at hqt
  simp only [mem_insert, mem_singleton, not_or] at hqt
  have ht' : t.cell.erase v = insert w {q} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · simp [insert_subset_iff, hwv, hqt.1, hqt.2.1,
        ht (show w ∈ e.cell by rw [he]; simp)]
    · rw [card_erase_of_mem (ht hv), card_pair (Ne.symm hqt.2.2)]
      have := t.card_eq
      omega
  have hd : t.cell.erase v \ {w} = {q} := by
    rw [ht']; ext x; simp only [mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, h ▸ hqt.2.2⟩⟩
  simp only [sheetSign, LineCell.linkCell, SurfaceCell.linkCell, LineCell.cell_mk,
    SurfaceCell.cell_mk]
  rw [orient_link_erase hv (by have := e.card_eq; omega) ⟨_, e.label_eq, e.card_eq⟩,
    orient_link_erase (ht hv) (by have := t.card_eq; omega) ⟨_, t.label_eq, t.card_eq⟩, hw, hd,
    hq, ht', insert_eq w {q}, shuffleSign_union_left (by simp [Ne.symm hqt.2.2]),
    he, insert_eq v {w}, shuffleSign_union_left (s := ({v} : Finset ℕ)) (by simp [Ne.symm hwv]),
    shuffleSign_singleton_swap hqt.2.1]
  rcases Int.units_eq_one_or (shuffleSign {w} {v}) with h1 | h1 <;> rw [h1] <;>
    simp [mul_comm, mul_left_comm, mul_assoc]

/-- Turns are turns in the link. -/
theorem isTurn_linkCell (e : LineCell K) (hv : v ∈ e.cell) (a b : ℕ) :
    IsTurn (e.linkCell hv) a b ↔ IsTurn e a b := by
  obtain ⟨w, hw⟩ : ∃ w, e.cell.erase v = {w} :=
    card_eq_one.1 (by rw [card_erase_of_mem hv]; have := e.card_eq; omega)
  have hwv : w ≠ v := ne_of_mem_erase (hw ▸ mem_singleton_self w)
  have he : e.cell = insert v {w} := by rw [← hw, insert_erase hv]
  by_cases hab : a = b
  · simp [IsTurn, hab]
  by_cases hva : v = a ∨ v = b
  · refine iff_of_false (fun h => ?_) fun h => ?_
    · have := h.2.2.2.1
      change Option.isSome (if _ then none else _) at this
      rw [if_pos (Or.inl (by rcases hva with rfl | rfl <;> simp))] at this
      simp at this
    · rcases hva with rfl | rfl
      · exact h.2.1 hv
      · exact h.2.2.1 hv
  rw [not_or] at hva
  by_cases hwab : w = a ∨ w = b
  · refine iff_of_false (fun h => ?_) fun h => ?_
    · rcases hwab with rfl | rfl
      · exact h.2.1 (by simp [LineCell.linkCell, hw])
      · exact h.2.2.1 (by simp [LineCell.linkCell, hw])
    · rcases hwab with rfl | rfl
      · exact h.2.1 (by simp [he])
      · exact h.2.2.1 (by simp [he])
  rw [not_or] at hwab
  set S := insert a (insert b e.cell) with hS
  have hS' : insert a (insert b (e.cell.erase v)) = S.erase v := by
    rw [hS, erase_insert_of_ne (Ne.symm hva.1), erase_insert_of_ne (Ne.symm hva.2)]
  have hvS : v ∈ S := by simp [hS, hv]
  have hcard : S.card = 4 := by
    rw [hS, card_insert_of_notMem (by simp [he, hab, Ne.symm hva.1, Ne.symm hwab.1]),
      card_insert_of_notMem (by simp [he, Ne.symm hva.2, Ne.symm hwab.2])]
    have := e.card_eq
    omega
  have htop : (K.label S).isSome → K.IsTop S := fun h => by
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 h
    refine ⟨σ, hσ, ?_⟩
    have h1 := K.card_le hσ
    have h2 := σ.1.is_le
    omega
  simp only [IsTurn, LineCell.linkCell, LineCell.cell_mk]
  rw [hS', label_link_erase hvS (by omega)]
  have ha : a ∉ e.cell := by simp [he, Ne.symm hva.1, Ne.symm hwab.1]
  have hb : b ∉ e.cell := by simp [he, Ne.symm hva.2, Ne.symm hwab.2]
  rw [hw, ← hS]
  simp only [ha, hb, mem_singleton, Ne.symm hwab.1, Ne.symm hwab.2, not_false_eq_true, ne_eq, hab,
    true_and]
  refine and_congr_right fun h => ?_
  rw [orient_link_erase hvS (by omega) (htop h), ← hS', ← hw,
    orient_link_erase hv (by have := e.card_eq; omega) ⟨_, e.label_eq, e.card_eq⟩, hw]
  have hvw : insert v ({w} : Finset ℕ) = {v} ∪ {w} := insert_eq _ _
  have hab3 : insert a (insert b ({w} : Finset ℕ)) = {a} ∪ ({b} ∪ {w}) := by
    rw [insert_eq a, insert_eq b]
  have hab2 : ({a, b} : Finset ℕ) = insert a {b} := rfl
  rw [he, hvw, hab3, shuffleSign_union_left (s := ({v} : Finset ℕ)) (by simp [Ne.symm hwv]),
    shuffleSign_union_left (s := ({a} : Finset ℕ)) (by simp [hab, Ne.symm hwab.1]),
    shuffleSign_union_left (s := ({b} : Finset ℕ)) (by simp [Ne.symm hwab.2]), hab2,
    shuffleSign_insert_right (by simp [hab]), shuffleSign_insert_right (by simp [hab]),
    shuffleSign_singleton_swap (Ne.symm hva.1), shuffleSign_singleton_swap (Ne.symm hva.2)]
  rcases Int.units_eq_one_or (shuffleSign {w} {v}) with h1 | h1 <;>
    simp [h1, mul_comm, mul_left_comm, mul_assoc]

theorem insert_erase_cell {s : Finset ℕ} {a : ℕ} (e : LineCell K) (hv : v ∈ e.cell) (hs : v ∈ s)
    (ha : a ≠ v) : insert a (e.cell.erase v) = s.erase v ↔ insert a e.cell = s := by
  rw [← erase_insert_of_ne ha]
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rw [← insert_erase (mem_insert_of_mem hv : v ∈ insert a e.cell), h, insert_erase hs]

/-- The order of the sheets is the one in the link. -/
theorem isNextSheet_linkCell (e : LineCell K) (hv : v ∈ e.cell) (t t' : SurfaceCell K)
    (ht : e.cell ⊆ t.cell) (ht' : e.cell ⊆ t'.cell) :
    IsNextSheet (e.linkCell hv) (t.linkCell (ht hv)) (t'.linkCell (ht' hv)) ↔
      IsNextSheet e t t' := by
  have hrel : ∀ a b, (IsTurn (e.linkCell hv) a b ∧
        ∀ s : SurfaceCell (K.link v), s.cell ≠ insert b (e.linkCell hv).cell) ↔
      (IsTurn e a b ∧ ∀ s : SurfaceCell K, s.cell ≠ insert b e.cell) := fun a b => by
    rw [isTurn_linkCell]
    refine and_congr_right fun h => ?_
    have hb : b ≠ v := fun hb => h.2.2.1 (hb ▸ hv)
    constructor
    · intro hall s hs
      have hvs : v ∈ s.cell := hs ▸ mem_insert_of_mem hv
      exact hall (s.linkCell hvs) (((insert_erase_cell e hv hvs hb).2 hs.symm).symm)
    · intro hall s hs
      obtain ⟨s', hs', rfl⟩ := s.exists_eq_linkCell
      exact hall s' ((insert_erase_cell e hv hs' hb).1 hs.symm).symm
  constructor
  · rintro ⟨-, -, a, q, r, ha, hq, hr, hrq⟩
    have hne : ∀ {x : ℕ} {s : Finset ℕ}, insert x (e.cell.erase v) = s.erase v → x ≠ v :=
      fun {x s} h hx => notMem_erase v s (h ▸ hx ▸ mem_insert_self x _)
    exact ⟨ht, ht', a, q, r, (insert_erase_cell e hv (ht hv) (hne ha)).1 ha,
      (insert_erase_cell e hv (ht' hv) (hne hq)).1 hq,
      Relation.ReflTransGen.mono (fun a b => (hrel a b).1) _ _ hr,
      (isTurn_linkCell e hv r q).1 hrq⟩
  · rintro ⟨-, -, a, q, r, ha, hq, hr, hrq⟩
    have hne : ∀ {x : ℕ} {s : SurfaceCell K}, insert x e.cell = s.cell → x ≠ v :=
      fun {x s} h hx => by
        have := s.card_eq
        rw [← h, hx, insert_eq_of_mem hv] at this
        have := e.card_eq
        omega
    exact ⟨erase_subset_erase v ht, erase_subset_erase v ht', a, q, r,
      (insert_erase_cell e hv (ht hv) (hne ha)).2 ha,
      (insert_erase_cell e hv (ht' hv) (hne hq)).2 hq,
      Relation.ReflTransGen.mono (fun a b => (hrel a b).2) _ _ hr,
      (isTurn_linkCell e hv r q).2 hrq⟩

/-- A marking in the link is a marking of the edge. -/
def Marking.ofLink {e : LineCell K} {hv : v ∈ e.cell} (m : Marking (e.linkCell hv)) : Marking e :=
  ⟨(e.sheetsEquiv hv).trans m.number, fun t => by
    rw [← sheetSign_linkCell e hv t.1 t.2]
    exact m.sheet_eq (e.sheetsEquiv hv t), fun t t' h =>
    m.next_eq (e.sheetsEquiv hv t) (e.sheetsEquiv hv t')
      ((isNextSheet_linkCell e hv t.1 t'.1 t.2 t'.2).2 h)⟩

@[simp] theorem Marking.number_ofLink {e : LineCell K} {hv : v ∈ e.cell}
    (m : Marking (e.linkCell hv)) (t : {t : SurfaceCell K // e.cell ⊆ t.cell}) :
    (m.ofLink).number t = m.number (e.sheetsEquiv hv t) :=
  rfl

/-- Joined within a surface near `v` is joined in the link. -/
theorem surfaceJoined_linkCell {t t' : SurfaceCell K} (hv : v ∈ t.cell) (hv' : v ∈ t'.cell) :
    SurfaceJoined K {v} t t' ↔ SurfaceJoined (K.link v) ∅ (t.linkCell hv) (t'.linkCell hv') := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail x y hx hxy ih =>
      obtain ⟨f, σ, hvf, hfx, hfy, hc, hl⟩ := hxy
      rw [singleton_subset_iff] at hvf
      refine (ih (hfx hvf)).tail ⟨f.erase v, σ, empty_subset _, erase_subset_erase v hfx,
        erase_subset_erase v hfy, ?_, ?_⟩
      · rw [card_erase_of_mem hvf]; omega
      · rw [label_link_erase hvf (by omega), hl]
  · intro h
    have key : ∀ s', SurfaceJoined (K.link v) ∅ (t.linkCell hv) s' →
        ∀ (r : SurfaceCell K) (hr : v ∈ r.cell), r.linkCell hr = s' →
          SurfaceJoined K {v} t r := by
      intro s' hs'
      induction hs' with
      | refl =>
        intro r hr he
        have := congrArg SurfaceCell.cell he
        obtain rfl : r = t := SurfaceCell.ext_cell (by
          change r.cell.erase v = t.cell.erase v at this
          rw [← insert_erase hr, this, insert_erase hv])
        exact Relation.ReflTransGen.refl
      | @tail x y _ hxy ih =>
        intro r hr he
        subst he
        obtain ⟨x', hx', rfl⟩ := x.exists_eq_linkCell
        obtain ⟨f, σ, -, hfx, hfy, hc, hl⟩ := hxy
        have hvf := notMem_of_label_link hl
        refine (ih x' hx' rfl).tail ⟨insert v f, σ, by simp,
          insert_subset hx' (hfx.trans (erase_subset _ _)),
          insert_subset hr (hfy.trans (erase_subset _ _)), ?_, label_of_label_link hl⟩
        rw [card_insert_of_notMem hvf]; omega
    exact key _ h t' hv' rfl

end DefectTQFT
