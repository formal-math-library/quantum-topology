/-
Markings at a point of a line on a surface.
-/
import Canon.DefectTQFT.TrivialRT.Coordinates
import Canon.DefectTQFT.TrivialRT.Spheres
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.CircleOrder

/-!
# Markings from charts

Where the link of a point of a line is the circle of its label, the sheets at the point are
numbered by the walls of the circle.  This numbering is a marking, every sheet has a next one,
and so two markings differ by a rotation of the list of the line.

## Main results

* `DefectTQFT.StratifiedComplex.lineChart`: the link, oriented as the circle of the line.
* `DefectTQFT.LineCell.exists_sheets`: the numbering by a chart.
* `DefectTQFT.Marking.exists_eq_rotate`: two markings differ by a rotation.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

/-- The link of the vertex `v`, with its orientations reversed if `v` is negative. -/
def StratifiedComplex.lineChart {m c : ℕ} {L : Fin (m + 1) → Type u}
    (J : StratifiedComplex L c) (v : ℕ) : StratifiedComplex L (c + 1) :=
  if J.orient {v} = 1 then J.link v else (J.link v).reverse

namespace StratifiedComplex

variable {m c : ℕ} {L : Fin (m + 1) → Type u} (J : StratifiedComplex L c) {v : ℕ}

theorem label_lineChart (v : ℕ) (s : Finset ℕ) :
    (J.lineChart v).label s = if v ∈ s ∨ s = ∅ then none else J.label (insert v s) := by
  unfold lineChart
  split_ifs <;> simp [reverse, link, *]

theorem orient_lineChart {s : Finset ℕ} (hs : (J.lineChart v).IsTop s) :
    (J.lineChart v).orient s = J.orient {v} * (J.orient (insert v s) * shuffleSign s {v}) := by
  obtain ⟨x, hx, hc⟩ := hs
  have hx' : (J.link v).label s = some x := by
    rw [label_lineChart] at hx
    exact hx
  have hl : (J.link v).orient s = J.orient (insert v s) * shuffleSign s {v} := by
    simp only [link, topOrient]
    exact if_pos ⟨x, hx', hc⟩
  unfold lineChart
  rcases Int.units_eq_one_or (J.orient {v}) with h | h
  · rw [if_pos h, h, hl]
    simp
  · rw [if_neg (by simp [h]), h]
    simp [reverse, topOrient, hl, if_pos (⟨x, hx', hc⟩ : ∃ y, (J.link v).label s = some y ∧
      s.card + (c + 1) = y.1 + 1)]

end StratifiedComplex

open StratifiedComplex

variable {k : Type u} [Field k] {P : Type (u + 1)}

namespace LineCell

variable {J : StratifiedComplex (trivialRTLabels k P) 1}

/-- A turn is a positive step in the chart. -/
theorem isTurn_iff_isPosStep (p : LineCell J) {w : ℕ} (hp : p.cell = {w}) (a b : ℕ) :
    IsTurn p a b ↔ IsPosStep (J.lineChart w) a b := by
  by_cases hab : a = b
  · simp [IsTurn, IsPosStep, hab]
  by_cases hw : w = a ∨ w = b
  · refine iff_of_false (fun h => ?_) fun h => ?_
    · rcases hw with rfl | rfl
      · exact h.2.1 (by simp [hp])
      · exact h.2.2.1 (by simp [hp])
    · have := h.2.1
      rw [mem_faces, label_lineChart, if_pos (Or.inl (by simpa using hw))] at this
      simp at this
  rw [not_or] at hw
  have hins : insert a (insert b p.cell) = insert w {a, b} := by
    rw [hp]; ext x; simp; tauto
  have hface : ({a, b} : Finset ℕ) ∈ (J.lineChart w).faces ↔
      (J.label (insert w {a, b})).isSome := by
    rw [mem_faces, label_lineChart, if_neg]
    simp [hw.1, hw.2]
  have hsh : shuffleSign ({a, b} : Finset ℕ) {w} = shuffleSign {w} ({a, b} : Finset ℕ) := by
    simp only [shuffleSign, product_singleton, singleton_product, filter_map, card_map,
      Function.comp_def]
    simp only [filter_insert, filter_singleton, Function.Embedding.coeFn_mk]
    rcases lt_or_gt_of_ne hw.1 with h1 | h1 <;> rcases lt_or_gt_of_ne hw.2 with h2 | h2 <;>
      simp [h1, h2, h1.not_gt, h2.not_gt, hab]
  have key : (J.label (insert w {a, b})).isSome →
      (J.lineChart w).orient {a, b} =
        J.orient {w} * (J.orient (insert w {a, b}) * shuffleSign {w} ({a, b} : Finset ℕ)) := by
    intro h
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 h
    rw [orient_lineChart J ⟨σ, ?_, ?_⟩, hsh]
    · rw [label_lineChart, if_neg (by simp [hw.1, hw.2]), hσ]
    · have h1 := J.card_le hσ
      have h2 := σ.1.is_le
      rw [card_insert_of_notMem (by simp [hw.1, hw.2]), card_pair hab] at h1
      rw [card_pair hab]
      omega
  unfold IsTurn IsPosStep
  rw [hins, hp, hface]
  simp only [mem_singleton, Ne.symm hw.1, Ne.symm hw.2, not_false_eq_true, true_and, ne_eq,
    hab]
  refine and_congr_right fun h => ?_
  rw [key h]
  rcases Int.units_eq_one_or (J.orient {w}) with h1 | h1 <;>
    rcases Int.units_eq_one_or (J.orient (insert w {a, b})) with h2 | h2 <;>
      rcases Int.units_eq_one_or (shuffleSign {w} ({a, b} : Finset ℕ)) with h3 | h3 <;>
        split_ifs <;> simp [h1, h2, h3]

/-- A vertex of the chart is a wall if it spans a sheet with the point. -/
theorem isWallVertex_iff (p : LineCell J) {w : ℕ} (hp : p.cell = {w}) (b : ℕ) :
    IsWallVertex (J.lineChart w) b ↔ ∃ t : SurfaceCell J, t.cell = insert b p.cell := by
  constructor
  · rintro ⟨⟨i, σ⟩, hσ, hi⟩
    obtain rfl : i = 2 := Fin.ext hi
    rw [label_lineChart] at hσ
    split_ifs at hσ with h
    rw [mem_singleton, not_or] at h
    exact ⟨SurfaceCell.mk _ σ (by rw [hp, pair_comm]; exact hσ)
      (by rw [hp, card_pair (Ne.symm h.1)]), rfl⟩
  · rintro ⟨t, ht⟩
    have hne : w ≠ b := by
      rintro rfl
      have := t.card_eq
      rw [ht, hp] at this
      simp at this
    refine ⟨⟨2, t.label⟩, ?_, rfl⟩
    rw [label_lineChart, if_neg (by simp [hne]), pair_comm, ← hp, ← ht]
    exact t.label_eq

/-- A chart at a point of a line numbers the sheets there. -/
theorem exists_sheets (p : LineCell J) {w : ℕ} (hp : p.cell = {w})
    (e : Iso (J.lineChart w) (LineMultimodule.lineSphere (P := P) p.label)) :
    ∃ (v : Fin p.label.size → ℕ)
      (sheet : Fin p.label.size ≃ {t : SurfaceCell J // p.cell ⊆ t.cell}),
      (∀ i, (sheet i).1.cell = {w, v i}) ∧
      (∀ i, VertexMapsTo e (v i) (Pi.single (3 * (i : ℕ)) 1)) ∧
      (∀ i, p.label.sheet i = ⟨(sheet i).1.label, sheetSign p (sheet i).1⟩) ∧
      ∀ i t', IsNextSheet p (sheet i).1 t' ↔ t' = (sheet (finRotate _ i)).1 := by
  classical
  obtain ⟨v, hinj, hv, hall, hnext, hex⟩ := exists_circleOrder e
  have hwall : ∀ i, IsWallVertex (J.lineChart w) (v i) := fun i => ⟨_, (hv i).1, rfl⟩
  have hcell : ∀ i, ∃ t : SurfaceCell J, t.cell = {w, v i} := fun i => by
    obtain ⟨t, ht⟩ := (p.isWallVertex_iff hp (v i)).1 (hwall i)
    exact ⟨t, by rw [ht, hp, pair_comm]⟩
  choose t ht using hcell
  have hmem : ∀ i, p.cell ⊆ (t i).cell := fun i => by simp [hp, ht]
  have hne : ∀ i, w ≠ v i := fun i h => by
    have := (t i).card_eq
    rw [ht, h] at this
    simp at this
  have hvw : ∀ i j, insert (v i) p.cell = (t j).cell → v i = v j := fun i j h => by
    have hj : v i ∈ (t j).cell := h ▸ mem_insert_self _ _
    rw [ht] at hj
    simpa [Ne.symm (hne i)] using hj
  have hsurj : ∀ s : SurfaceCell J, p.cell ⊆ s.cell →
      ∃ i, insert (v i) p.cell = s.cell := fun s hs => by
    obtain ⟨b, hb⟩ : ∃ b, insert b p.cell = s.cell := by
      obtain ⟨b, hbs, hbp⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hs, fun h => by
        have := s.card_eq
        rw [← h, hp] at this
        simp at this⟩)
      refine ⟨b, eq_of_subset_of_card_le (insert_subset hbs hs) ?_⟩
      rw [card_insert_of_notMem hbp, hp, card_singleton]
      have := s.card_eq
      omega
    obtain ⟨i, rfl⟩ := hall b ((p.isWallVertex_iff hp b).2 ⟨s, hb.symm⟩)
    exact ⟨i, hb⟩
  let f : Fin p.label.size → {t : SurfaceCell J // p.cell ⊆ t.cell} := fun i => ⟨t i, hmem i⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => hinj (hvw i j ?_), fun ⟨s, hs⟩ => ?_⟩
    · rw [show t j = t i from (congrArg Subtype.val h).symm, ht, hp, pair_comm]
    · obtain ⟨i, hi⟩ := hsurj s hs
      exact ⟨i, Subtype.ext (SurfaceCell.ext_cell (show (t i).cell = s.cell by
        rw [← hi, ht, hp, pair_comm]))⟩
  refine ⟨v, Equiv.ofBijective f hf, ht, fun i => (hv i).2.2, fun i => ?_, fun i t' => ?_⟩
  · have hlab : (J.lineChart w).label {v i} = some ⟨2, (t i).label⟩ := by
      rw [label_lineChart, if_neg (by simp [hne i]), ← ht i]
      exact (t i).label_eq
    have hsurf : (p.label.sheet i).surface = (t i).label :=
      eq_of_heq (Sigma.ext_iff.1 (Option.some_inj.1 ((hv i).1.symm.trans hlab))).2
    have hsign : (p.label.sheet i).sign = sheetSign p (t i) := by
      rw [show (p.label.sheet i).sign = (J.lineChart w).orient {v i} from ((hv i).2.1).symm,
        orient_lineChart J ⟨_, hlab, by simp⟩, sheetSign, ht i, hp,
        show ({w, v i} : Finset ℕ) \ {w} = {v i} by
          ext x; simp only [mem_sdiff, mem_insert, mem_singleton]
          exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, h ▸ (hne i).symm⟩⟩]
      simp only [shuffleSign, singleton_product_singleton, filter_singleton]
      rcases lt_or_gt_of_ne (hne i) with h | h <;>
        simp [h, h.not_gt, neg_mul]
    change p.label.sheet i = ⟨(t i).label, sheetSign p (t i)⟩
    rw [← hsurf, ← hsign]
  · change IsNextSheet p (t i) t' ↔ t' = t (finRotate _ i)
    have hrel : ∀ a b, (IsTurn p a b ∧ ∀ s : SurfaceCell J, s.cell ≠ insert b p.cell) ↔
        (IsPosStep (J.lineChart w) a b ∧ ¬ IsWallVertex (J.lineChart w) b) := fun a b => by
      rw [p.isTurn_iff_isPosStep hp, p.isWallVertex_iff hp, not_exists]
    constructor
    · rintro ⟨-, ht', a, q, r, ha, hq, hr, hrq⟩
      obtain rfl : a = v i := by
        have h : a ∈ (t i).cell := ha ▸ mem_insert_self _ _
        rw [ht, mem_insert, mem_singleton] at h
        refine h.resolve_left fun haw => ?_
        have := (t i).card_eq
        rw [← ha, haw, hp] at this
        simp at this
      refine SurfaceCell.ext_cell ?_
      rw [← hq, hnext i r q (Relation.ReflTransGen.mono (fun a b => (hrel a b).1) _ _ hr)
        ((p.isTurn_iff_isPosStep hp r q).1 hrq) ((p.isWallVertex_iff hp q).2 ⟨t', hq.symm⟩),
        ht, hp, pair_comm]
    · rintro rfl
      obtain ⟨r, q, hr, hrq, hqw⟩ := hex i
      obtain rfl := hnext i r q hr hrq hqw
      refine ⟨hmem i, hmem _, v i, v (finRotate _ i), r, by rw [ht, hp, pair_comm],
        by rw [ht, hp, pair_comm], ?_, (p.isTurn_iff_isPosStep hp _ _).2 hrq⟩
      exact Relation.ReflTransGen.mono (fun a b => (hrel a b).2) _ _ hr

/-- Where there is a chart there is a marking. -/
theorem nonempty_marking (p : LineCell J) {w : ℕ} (hp : p.cell = {w})
    (h : Equivalent (J.lineChart w) (LineMultimodule.lineSphere (P := P) p.label)) :
    Nonempty (Marking p) := by
  obtain ⟨e⟩ := h
  obtain ⟨v, sheet, -, -, hsheet, hnext⟩ := p.exists_sheets hp e
  refine ⟨⟨sheet.symm, fun t => ?_, fun t t' h => ?_⟩⟩
  · simpa using hsheet (sheet.symm t)
  · obtain ⟨i, rfl⟩ := sheet.surjective t
    rw [Subtype.ext ((hnext i t'.1).1 h) (a2 := sheet (finRotate _ i))]
    simp

/-- Where there is a chart every sheet has a next one. -/
theorem exists_isNextSheet (p : LineCell J) {w : ℕ} (hp : p.cell = {w})
    (h : Equivalent (J.lineChart w) (LineMultimodule.lineSphere (P := P) p.label))
    (t : SurfaceCell J) (ht : p.cell ⊆ t.cell) : ∃ t', IsNextSheet p t t' := by
  obtain ⟨e⟩ := h
  obtain ⟨v, sheet, -, -, -, hnext⟩ := p.exists_sheets hp e
  obtain ⟨i, hi⟩ := sheet.surjective ⟨t, ht⟩
  exact ⟨_, (congrArg Subtype.val hi : (sheet i).1 = t) ▸ (hnext i _).2 rfl⟩

end LineCell

/-- Where every sheet has a next one, two markings differ by a rotation, a symmetry of the
line. -/
theorem Marking.exists_eq_rotate {c : ℕ} {K : StratifiedComplex (trivialRTLabels k P) c}
    {p : LineCell K} (hnext : ∀ t : SurfaceCell K, p.cell ⊆ t.cell → ∃ t', IsNextSheet p t t')
    (m m' : Marking p) :
    ∃ r : ℕ, p.label.IsSymmetry r ∧
      ∀ t, m'.number t = (finRotate _ ^ r) (m.number t) := by
  rcases Nat.eq_zero_or_pos p.label.size with h0 | hpos
  · refine ⟨0, fun s => rfl, fun t => ?_⟩
    exact absurd (m.number t).isLt (by omega)
  have : NeZero p.label.size := ⟨hpos.ne'⟩
  let σ : Fin p.label.size → Fin p.label.size := fun i => m'.number (m.number.symm i)
  have hσ : ∀ i, σ (finRotate _ i) = finRotate _ (σ i) := fun i => by
    obtain ⟨t', ht'⟩ := hnext _ (m.number.symm i).2
    let t'' : {t : SurfaceCell K // p.cell ⊆ t.cell} := ⟨t', ht'.2.1⟩
    have h1 := m.next_eq (m.number.symm i) t'' ht'
    have h2 := m'.next_eq (m.number.symm i) t'' ht'
    rw [Equiv.apply_symm_apply] at h1
    change m'.number (m.number.symm (finRotate _ i)) = _
    rw [← h1, Equiv.symm_apply_apply]
    exact h2
  have hpow : ∀ (j : ℕ) i, σ ((finRotate _ ^ j) i) = (finRotate _ ^ j) (σ i) := fun j => by
    induction j with
    | zero => simp
    | succ j ih => intro i; rw [pow_succ', Equiv.Perm.mul_apply, hσ, ih]; rfl
  have hshift : ∀ (j : ℕ) (hj : j < p.label.size), (finRotate p.label.size ^ j) 0 = ⟨j, hj⟩ :=
    fun j => by
      induction j with
      | zero => exact fun hj => rfl
      | succ j ih =>
        intro hj
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), finRotate_apply]
        refine Fin.ext ?_
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < p.label.size by omega),
          Nat.mod_eq_of_lt hj]
  have hnum : ∀ t, m'.number t = (finRotate _ ^ (σ 0).val) (m.number t) := fun t => by
    set i := m.number t with hi
    have h := hpow i.val 0
    have h0 := hshift (σ 0).val (σ 0).isLt
    rw [hshift _ i.isLt, Fin.eta] at h
    have hm : m'.number t = σ i := by simp [σ, hi]
    rw [hm, h]
    conv_lhs => rw [← Fin.eta (σ 0) (σ 0).isLt, ← h0, ← Equiv.Perm.mul_apply, ← pow_add, add_comm,
      pow_add, Equiv.Perm.mul_apply, hshift _ i.isLt]
  refine ⟨(σ 0).val, fun s => ?_, hnum⟩
  obtain ⟨t, rfl⟩ := m.number.surjective s
  rw [← hnum t, m'.sheet_eq, m.sheet_eq]

end DefectTQFT
