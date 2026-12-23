/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.PairPits
import Canon.Lemmas.CircleCore.Geometry.Rims
import Canon.Lemmas.CircleCore.States.PairSheets

/-!
# Common sheets over surfaces in two colours

The sheets over a planar surface in two colours depend on many choices: a height, pits, and a rim at
the middle level. If the rims lie between convex boxes, then all these sheets are joined by common
ones.

## Main definitions and results

* `AdditionalLemmas.CircleCore.PairChart.IsFramed`: the rim lies between two boxes.
* `AdditionalLemmas.CircleCore.PairChart.exists_common`: common sheets.
* `AdditionalLemmas.CircleCore.PairChart.exists_isFramed`: rims round given points.
* `AdditionalLemmas.CircleCore.PairChart.IsFramed.reflTransGen`: chains of common sheets.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion Set

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {b : ℕ}

theorem box_mono {k l : Fin 4 → ℝ} (h : k ≤ l) : box k ⊆ box l := fun _ hq n => (hq n).trans (h n)

theorem openBox_mono {k l : Fin 4 → ℝ} (h : k ≤ l) : openBox k ⊆ openBox l :=
  fun _ hq n => (hq n).trans_le (h n)

theorem openBox_subset_box (k : Fin 4 → ℝ) : openBox k ⊆ box k := fun _ hq n => (hq n).le

theorem openBox_inf (k l : Fin 4 → ℝ) : openBox (k ⊓ l) = openBox k ∩ openBox l := by
  ext q
  simp [openBox, forall_and]

theorem box_inf (k l : Fin 4 → ℝ) : box (k ⊓ l) = box k ∩ box l := by
  ext q
  simp [box, forall_and]

/-- Equal surfaces are low at the same points. -/
theorem Colouring.le_of_bordism_eq {m : ℕ} {Z Z' : Stack b} {Y : Colouring Z m}
    {Y' : Colouring Z' m} (h : Y.bordism 0 = Y'.bordism 0) {β : Fin m} {q : ℝ × ℝ}
    (hq : (Y'.stack β).M q ≤ (Y'.stack β).c (Fin.last b) + 1) :
    (Y.stack β).M q ≤ (Y.stack β).c (Fin.last b) + 1 := by
  have hc := c_eq_of_bordism_eq h
  have hc' : (Y'.stack β).c = Z.c := (Y'.c_eq β).trans hc.symm
  obtain ⟨-, h'⟩ := Stack.exists_le_of_graph (m := 1) (Z := Y'.stack β) (H := fun _ => Y.stack β)
    (fun q hq => interior_mono (Y'.subset β) (Y'.isInside β q hq))
    (fun _ => (Y.c_eq β).trans hc'.symm)
    (fun q t ht => by
      rw [hc'] at ht
      exact (eq_iff_of_bordism_eq h ht).symm.trans (exists_const (Fin 1)).symm) hq
  exact h'.trans_eq (by rw [hc', Y.c_eq])

/-- The points of the plate where a surface is low. -/
theorem Stack.IsInside.isCompact_le {Z : Stack b} (hZ : Z.IsInside plate) :
    IsCompact {q | Z.M q ≤ Z.c (Fin.last b) + 1} :=
  isCompact_plate.of_isClosed_subset (isClosed_le Z.contDiff.continuous continuous_const)
    fun q hq => interior_subset (hZ q hq)

/-- **A surface in a rectangle**, in two colours: round a compact set and the first colour there are
two smaller rectangles. -/
theorem Colouring.exists_box {Z : Stack b} (Y : Colouring Z 2) {m : Fin 4 → ℝ} {P : Set (ℝ × ℝ)}
    (hm : box m ⊆ plate) (hP : IsCompact P) (hP' : P ⊆ plate) (hd : Disjoint (box m) P)
    (h₀ : (Y.stack 0).IsInside (box m)) (h₁ : (Y.stack 1).IsInside P) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hK' : K ⊆ openBox m) :
    ∃ (Y' : Colouring Z 2) (k l : Fin 4 → ℝ), Y'.bordism 0 = Y.bordism 0 ∧ Y'.part = ![box m, P] ∧
      (∀ n, k n < l n) ∧ K ⊆ openBox k ∧ box l ⊆ interior (Y'.part 0) ∧
        ∀ q, (Y'.stack 0).M q ≤ (Y'.stack 0).c (Fin.last b) + 1 → q ∈ openBox k := by
  obtain ⟨l, hl, hl'⟩ := exists_lt_of_isCompact
    (hK.union (Stack.IsInside.isCompact_le fun q hq => interior_mono hm (h₀ q hq)))
    (union_subset hK' fun q hq => interior_box m ▸ h₀ q hq)
  obtain ⟨k, hk, hk'⟩ := exists_lt_of_isCompact
    (hK.union (Stack.IsInside.isCompact_le fun q hq => interior_mono hm (h₀ q hq))) hl'
  refine ⟨.ofGraph (fun q hq => interior_mono (iUnion_subset Y.subset) (Y.isInside_iUnion q hq))
    Y.stack ![box m, P] Y.c_eq (Fin.forall_fin_two.2 ⟨h₀, h₁⟩) (fun β β' hβ => ?_)
    (Fin.forall_fin_two.2 ⟨isCompact_plate.of_isClosed_subset (isClosed_box m) hm, hP⟩)
    (Fin.forall_fin_two.2 ⟨hm, hP'⟩) fun q t ht => Y.eq_iff_exists (Ioo_subset_Icc_self ht), k, l,
    rfl, rfl, hk, fun q hq => hk' (.inl hq), ?_, fun q hq => hk' (.inr hq)⟩
  · fin_cases β <;> fin_cases β'
    exacts [absurd rfl hβ, hd, hd.symm, absurd rfl hβ]
  · exact (interior_box m).superset.trans' fun q hq n => (hq n).trans_lt (hl n)

/-- **Rims between two boxes**: at the middle level `S` of sheets over a surface in two colours the
rim of the surface on the left lies between the boxes with the bounds `k` and `l`, and `p` lies
inside it. -/
structure Colouring.IsFramed {a : ℕ} {Z : Stack b} (Y : Colouring Z 2) {X : Site a} (S : Middle X)
    (p : ℝ × ℝ) (k l : Fin 4 → ℝ) : Prop where
  lt : ∀ n, k n < l n
  mem : p ∈ box k
  neg_lt : -1 < S.mid
  lt_one : S.hi < 1
  below : S.below ⊆ box k
  above : S.above ⊆ (openBox l)ᶜ
  rim : S.rim ⊆ openBox l \ box k
  subset : box l ⊆ interior (Y.part 0)
  mem_openBox : ∀ q, (Y.stack 0).M q ≤ (Y.stack 0).c (Fin.last b) + 1 → q ∈ openBox k

namespace PairChart

variable {s : (Discs.Bord 2 b).Obj}

/-- The rim of the sheets lies between two boxes. -/
abbrev IsFramed (i : PairChart s) (p : ℝ × ℝ) (k l : Fin 4 → ℝ) : Prop :=
  i.colouring.IsFramed i.middle p k l

variable {i j : PairChart s} {p : ℝ × ℝ} {k l k' l' : Fin 4 → ℝ}

theorem lt_of_mem {q : ℝ × ℝ} (hq : q ∈ i.colouring.part 0) : q.1 < i.middle.lo :=
  (i.middle.split q (mem_iUnion.2 ⟨0, hq⟩)).resolve_right fun h =>
    ((i.isSplit.left q hq).trans_lt (i.middle.lo_lt.trans i.middle.lt_hi)).not_gt h

theorem gt_of_mem {q : ℝ × ℝ} (hq : q ∈ i.colouring.part 1) : i.middle.hi < q.1 :=
  (i.middle.split q (mem_iUnion.2 ⟨1, hq⟩)).resolve_left fun h =>
    ((i.middle.lo_lt.trans i.middle.lt_hi).trans_le (i.isSplit.right q hq)).not_gt h

/-- **Common sheets** with smaller and larger pits. -/
theorem exists_common (hi : i.IsFramed p k l) (hj : j.IsFramed p k' l')
    (hkl : ∀ n, max (k n) (k' n) < min (l n) (l' n))
    (hP : ∀ β, j.colouring.part β ⊆ i.colouring.part β)
    (hl : box (l ⊔ l') ⊆ interior (j.colouring.part 0)) (hmid : j.middle.mid ≤ i.middle.mid)
    (hhi : i.middle.hi ≤ j.middle.hi) : ∃ (u : i.Sheets) (v : j.Sheets), u.1 = v.1 := by
  have h : j.colouring.bordism 0 = i.colouring.bordism 0 := j.bordism_eq.trans i.bordism_eq.symm
  let X := j.colouring.site (fun _ => 𝟙 ⦋1⦌)
  have hX : j.colouring.part 0 ⊆ X.pit := subset_iUnion _ 0
  have hd := j.colouring.isBetween_site j.colouring.wholePlate
  have hlo : j.middle.lo < i.middle.mid := j.middle.lo_lt.trans_le hmid
  have hsplit : ∀ q ∈ X.pit, q.1 < j.middle.lo ∨ i.middle.hi < q.1 := fun q hq =>
    (j.middle.split q hq).imp_right hhi.trans_lt
  have hl₀ : openBox (l ⊔ l') ⊆ X.pit ∩ {q | q.1 < j.middle.lo} := fun q hq => by
    have h' := interior_subset (hl (openBox_subset_box _ hq))
    exact ⟨hX h', lt_of_mem h'⟩
  have hne : (box (k ⊔ k')).Nonempty := ⟨p, box_mono le_sup_left hi.mem⟩
  obtain ⟨C, u, hu⟩ := Middle.exists_surface (Z := j.stack) hlo i.middle.lt_hi hsplit
    (k₀ := k ⊓ k') (inf_le_left.trans le_sup_left) (l := l ⊓ l') (inf_le_left.trans le_sup_left)
    hl₀ hne hkl (hl.trans (interior_mono hX)) hi.neg_lt hi.lt_one j.colouring.isInside_iUnion
    (fun q hq hq' hM => by
      obtain ⟨β, hβ⟩ := mem_iUnion.1 hq
      have hβ' : β = 0 := by
        fin_cases β
        · rfl
        · exact absurd (gt_of_mem hβ) (hq'.trans (j.middle.lo_lt.trans j.middle.lt_hi)).not_gt
      subst hβ'
      have hM' : (j.colouring.stack 0).M q ≤ (j.colouring.stack 0).c (Fin.last b) + 1 := by
        rw [j.colouring.c_eq]
        exact le_of_not_gt fun h' => ((j.colouring.agree 0).gt q hβ h').not_ge hM
      rw [openBox_inf]
      exact ⟨hi.mem_openBox q (Colouring.le_of_bordism_eq h.symm hM'), hj.mem_openBox q hM'⟩) hd
  have hk {n} : (k ⊔ k') n ≤ (l ⊔ l') n := (hkl n).le.trans (inf_le_left.trans le_sup_left)
  have hpit {q : ℝ × ℝ} (hq : q ∈ box (k ⊔ k')) : q ∈ X.pit :=
    hX (interior_subset (hl (box_mono (fun _ => hk) hq)))
  refine ⟨⟨_, ?_⟩, ⟨_, Stack.isSurface_pair_of_subset hu subset_rfl j.ground.2.2 le_rfl
    (j.colouring.isBetween_site _) rfl (agree_self (j.stack.contDiff.differentiable (by simp)))
    j.colouring.isInside_iUnion hmid hhi (hj.below.trans (box_mono le_sup_right))
    (fun q hq => hpit (box_mono le_sup_right (hj.below hq)))
    (hj.above.trans (compl_subset_compl.2 (openBox_mono inf_le_right)))
    (hj.rim.trans (sdiff_subset_sdiff (openBox_mono le_sup_right) (box_mono inf_le_right)))⟩, rfl⟩
  have hin := Colouring.isInside_of_bordism_eq h
  have e := Colouring.c_eq_of_bordism_eq h
  refine Stack.isSurface_pair_of_subset hu (iUnion_mono hP) i.ground.2.2 le_rfl
    (i.colouring.isBetween_site _) e.symm ?_ hin le_rfl le_rfl
    (hi.below.trans (box_mono le_sup_left)) (fun q hq => hpit (box_mono le_sup_left (hi.below hq)))
    (hi.above.trans (compl_subset_compl.2 (openBox_mono inf_le_left)))
    (hi.rim.trans (sdiff_subset_sdiff (openBox_mono le_sup_left) (box_mono inf_le_left)))
  exact agree_of_graph (isCompact_iUnion j.colouring.isCompact) i.stack.contDiff j.stack.contDiff
    j.stack.c_lt (fun q _ hq => hin q (by rwa [← e])) (fun q _ => j.colouring.isInside_iUnion q)
    (fun q hq => i.stack.exists_fderiv_ne_zero (by rwa [← e]))
    (fun q => j.stack.exists_fderiv_ne_zero)
    fun q _ t ht => (Colouring.total_iff_of_bordism_eq h ht).symm

section OfBox

variable {Z : Stack b} (Y : Colouring Z 2) (hY : Y.bordism 0 = s) {lo mid hi : ℝ} (hlo : lo < mid)
  (hhi : mid < hi) (h₀ : ∀ q ∈ Y.part 0, q.1 < lo) (h₁ : ∀ q ∈ Y.part 1, hi < q.1)
  (hl : box l ⊆ interior (Y.part 0)) (hp : p ∈ box k)

/-- **A rim between two boxes.** -/
def ofBox : PairChart s where
  stack := Z
  colouring := Y
  bordism_eq := hY
  ground := Y.wholePlate
  middle := .ofBox (k₀ := k) (k := k) (l := l) (l₀ := l) hlo hhi
    (fun q hq => by
      obtain ⟨β, hβ⟩ := mem_iUnion.1 hq
      fin_cases β
      · exact .inl (h₀ q hβ)
      · exact .inr (h₁ q hβ)) le_rfl le_rfl
    (fun q hq => by
      have h := interior_subset (hl (openBox_subset_box _ hq))
      exact ⟨mem_iUnion.2 ⟨0, h⟩, h₀ q h⟩) ⟨p, hp⟩
  isSplit := ⟨fun q hq => (h₀ q hq).le, fun q hq => (h₁ q hq).le⟩

theorem isFramed_ofBox (hkl : ∀ n, k n < l n) (hmid : -1 < mid) (hhi' : hi < 1)
    (hM : ∀ q, (Y.stack 0).M q ≤ (Y.stack 0).c (Fin.last b) + 1 → q ∈ openBox k) :
    (ofBox Y hY hlo hhi h₀ h₁ hl hp).IsFramed p k l :=
  ⟨hkl, hp, hmid, hhi', subset_rfl, subset_rfl, subset_rfl, hl, hM⟩

end OfBox

/-- Two charts with a common sheet. -/
def Meets (i j : PairChart s) : Prop := ∃ (u : i.Sheets) (v : j.Sheets), u.1 = v.1

instance : Std.Symm (Meets (s := s)) where
  symm _ _ := fun ⟨u, v, e⟩ => ⟨v, u, e.symm⟩

/-- Smaller boxes and pits, and a wider middle level. -/
theorem IsFramed.reflTransGen_of_le (hi : i.IsFramed p k l) (hj : j.IsFramed p k' l') (hk : k' ≤ k)
    (hl : l' ≤ l) (hP : ∀ β, j.colouring.part β ⊆ i.colouring.part β)
    (hmid : j.middle.mid ≤ i.middle.mid) (hhi : i.middle.hi ≤ j.middle.hi) :
    Relation.ReflTransGen Meets i j := by
  have h : i.colouring.bordism 0 = j.colouring.bordism 0 := i.bordism_eq.trans j.bordism_eq.symm
  have hM (q) (hq : (i.colouring.stack 0).M q ≤ (i.colouring.stack 0).c (Fin.last b) + 1) :
      q ∈ openBox k' := hj.mem_openBox q (Colouring.le_of_bordism_eq h.symm hq)
  have hl' : box l' ⊆ interior (i.colouring.part 0) := (box_mono hl).trans hi.subset
  have h₁ := isFramed_ofBox i.colouring i.bordism_eq i.middle.lo_lt i.middle.lt_hi
    (fun _ => lt_of_mem) (fun _ => gt_of_mem) hi.subset hj.mem (fun n => (hk n).trans_lt (hi.lt n))
    hi.neg_lt hi.lt_one hM
  have h₂ := isFramed_ofBox i.colouring i.bordism_eq i.middle.lo_lt i.middle.lt_hi
    (fun _ => lt_of_mem) (fun _ => gt_of_mem) hl' hj.mem hj.lt hi.neg_lt hi.lt_one hM
  refine .head (exists_common hi h₁ (fun n => ?_) (fun _ => subset_rfl) ?_ le_rfl le_rfl)
    (.head (exists_common h₁ h₂ (fun n => ?_) (fun _ => subset_rfl) ?_ le_rfl le_rfl)
      (.single (exists_common h₂ hj (fun n => ?_) hP ?_ hmid hhi)))
  · simpa [max_eq_left (hk n)] using hi.lt n
  · exact (sup_idem l).symm ▸ hi.subset
  · simpa [min_eq_right (hl n)] using hj.lt n
  · exact (sup_eq_left.2 hl).symm ▸ hi.subset
  · simpa using hj.lt n
  · exact (sup_idem l').symm ▸ hj.subset

/-- All sheets with a rim round a given point are joined by common ones. -/
theorem IsFramed.reflTransGen_of_mem (hi : i.IsFramed p k l) (hj : j.IsFramed p k' l') :
    Relation.ReflTransGen Meets i j := by
  have h : i.colouring.bordism 0 = j.colouring.bordism 0 := i.bordism_eq.trans j.bordism_eq.symm
  have hl : box (l ⊓ l') ⊆ interior ((i.colouring.inter h).part 0) := by
    rw [box_inf]
    exact (inter_subset_inter hi.subset hj.subset).trans interior_inter.superset
  have hm := isFramed_ofBox (i.colouring.inter h) i.bordism_eq
    (lo := min i.middle.lo j.middle.lo) (mid := min i.middle.mid j.middle.mid)
    (hi := max i.middle.hi j.middle.hi)
    (lt_min ((min_le_left _ _).trans_lt i.middle.lo_lt)
      ((min_le_right _ _).trans_lt j.middle.lo_lt))
    ((min_le_left _ _).trans_lt (i.middle.lt_hi.trans_le (le_max_left _ _)))
    (fun q hq => lt_min (lt_of_mem hq.1) (lt_of_mem hq.2))
    (fun q hq => max_lt (gt_of_mem hq.1) (gt_of_mem hq.2)) hl
    (box_inf k k' ▸ ⟨hi.mem, hj.mem⟩ : p ∈ box (k ⊓ k'))
    (fun n => lt_min ((min_le_left _ _).trans_lt (hi.lt n)) ((min_le_right _ _).trans_lt (hj.lt n)))
    (lt_min hi.neg_lt hj.neg_lt) (max_lt hi.lt_one hj.lt_one) fun q hq => by
      rw [openBox_inf]
      exact ⟨hi.mem_openBox q hq, hj.mem_openBox q (Colouring.le_of_bordism_eq h.symm hq)⟩
  refine (hi.reflTransGen_of_le hm inf_le_left inf_le_left (fun _ => inter_subset_left)
    (min_le_left _ _) (le_max_left _ _)).trans ?_
  exact symm (hj.reflTransGen_of_le hm inf_le_right inf_le_right (fun _ => inter_subset_right)
    (min_le_right _ _) (le_max_right _ _))

/-- **Rims round given points.** -/
theorem exists_isFramed {Z : Stack b} (Y : Colouring Z 2) (hY : Y.bordism 0 = s) {lo mid hi : ℝ}
    (hlo : lo < mid) (hhi : mid < hi) (hmid : -1 < mid) (hhi' : hi < 1)
    (h₁ : ∀ q ∈ Y.part 1, hi < q.1) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hne : K.Nonempty)
    (hK' : ∀ q ∈ K, q ∈ interior plate ∧ q.1 < lo)
    (hM : ∀ q, (Y.stack 0).M q ≤ (Y.stack 0).c (Fin.last b) + 1 → q.1 < lo) :
    ∃ (i : PairChart s) (k l : Fin 4 → ℝ), ∀ p ∈ K, i.IsFramed p k l := by
  have hY₀ : (Y.stack 0).IsInside plate := fun q hq =>
    interior_mono (Y.subset 0) (Y.isInside 0 q hq)
  have hw : K ∪ {q | (Y.stack 0).M q ≤ (Y.stack 0).c (Fin.last b) + 1} ⊆
      openBox (![1 / 5, 1 / 5, -3 / 10, 7 / 10] ⊓ ![1, lo, 1, 1]) := by
    intro q hq
    have h : q ∈ interior plate ∧ q.1 < lo := hq.elim (hK' q) fun h => ⟨hY₀ q h, hM q h⟩
    rw [plate_eq, interior_box] at h
    rw [openBox_inf]
    refine ⟨h.1, fun n => ?_⟩
    fin_cases n
    exacts [(h.1 0).trans (show (1 / 5 : ℝ) < 1 by norm_num), h.2,
      (h.1 2).trans (show (-3 / 10 : ℝ) < 1 by norm_num),
      (h.1 3).trans (show (7 / 10 : ℝ) < 1 by norm_num)]
  obtain ⟨m, hm, hm'⟩ := exists_lt_of_isCompact (hK.union hY₀.isCompact_le) hw
  have hm₀ : box m ⊆ plate := plate_eq ▸ fun q hq n => (hq n).trans ((hm n).le.trans inf_le_left)
  have hm₁ (q) (hq : q ∈ box m) : q.1 < lo := (hq 1).trans_lt ((hm 1).trans_le inf_le_right)
  obtain ⟨Y', k, l, hY', hP, hkl, hKk, hl, hk⟩ := Y.exists_box hm₀ (Y.isCompact 1) (Y.subset 1)
    (disjoint_left.2 fun q hq hq' => ((hm₁ q hq).trans (hlo.trans hhi)).not_gt (h₁ q hq'))
    (fun q hq => interior_box m ▸ hm' (.inr hq)) (Y.isInside 1) hK fun q hq => hm' (.inl hq)
  have h₀ (q) (hq : q ∈ Y'.part 0) : q.1 < lo := hm₁ q (by rwa [hP] at hq)
  have h₁' (q) (hq : q ∈ Y'.part 1) : hi < q.1 := h₁ q (by rwa [hP] at hq)
  exact ⟨ofBox Y' (hY'.trans hY) hlo hhi h₀ h₁' hl (openBox_subset_box _ (hKk hne.some_mem)), k, l,
    fun p hp => isFramed_ofBox Y' _ hlo hhi h₀ h₁' hl (openBox_subset_box _ (hKk hp)) hkl hmid hhi'
      hk⟩

/-- **All sheets over a surface in two colours are joined by common ones**, if their rims lie
between boxes. -/
theorem IsFramed.reflTransGen {p' : ℝ × ℝ} (hi : i.IsFramed p k l)
    (hj : j.IsFramed p' k' l') :
    Relation.ReflTransGen Meets i j := by
  wlog h : i.middle.lo ≤ j.middle.lo
  · exact symm (this hj hi (le_of_not_ge h))
  have key {i : PairChart s} {p k l} (hi : i.IsFramed p k l) :
      p ∈ interior plate ∧ p.1 < i.middle.lo := by
    have hp := hi.subset (fun n => (hi.mem n).trans (hi.lt n).le : p ∈ box l)
    exact ⟨interior_mono (i.colouring.subset 0) hp, lt_of_mem (interior_subset hp)⟩
  obtain ⟨m, k₀, l₀, hm⟩ := exists_isFramed j.colouring j.bordism_eq j.middle.lo_lt j.middle.lt_hi
    hj.neg_lt hj.lt_one (fun q => gt_of_mem) (K := {p, p'}) (Set.toFinite _).isCompact ⟨p, .inl rfl⟩
    (by
      rintro q (rfl | rfl)
      exacts [⟨(key hi).1, (key hi).2.trans_le h⟩, key hj])
    fun q hq => lt_of_mem (interior_subset (j.colouring.isInside 0 q hq))
  exact (hi.reflTransGen_of_mem (hm p (.inl rfl))).trans
    ((hm p' (.inr rfl)).reflTransGen_of_mem hj)

end PairChart

end AdditionalLemmas.CircleCore

end
