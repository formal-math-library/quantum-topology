/-
Words at the legs of the outer of two leftmost minima.
-/
import Canon.Lemmas.BorderedKnot.Duality.Realisable
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.LowerPaths
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.States
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.Weights

/-!
# Words at the legs of the outer minimum

An element of the algebra of the complementary states of degree minus one with weight one or two
at the points `3` and `4` and none elsewhere has a word whose labels are those of the path of a
leftmost minimum from the vertex of its first state, and each letter of that word is read by a
leftmost minimum at the first two points as a loop.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.MinimaFirst.data_of_degree_one`: such an element.
* `BorderedKnot.MinimaFirst.first_point`: the intervals at the point of the first letter.
* `BorderedKnot.MinimaFirst.exists_pathWord`: the word.
-/

namespace BorderedKnot.MinimaFirst

open SliceState SliceAlgebra DAOperations MinimumQuotient MinimumVertex Duality

attribute [local instance] Classical.propDecidable

variable {m k : ℕ} {S : Finset ℕ} {r : Bool}

/-- The point of the first letter of the path from a vertex. -/
def firstPoint (r : Bool) (v : MinimumVertex) : ℕ :=
  if v = .boundaryLC then dn r + 2 else up r + 2

/-- An element of degree minus one with equal weights at the points `3` and `4` and none
elsewhere. -/
theorem data_of_degree_one (hm : 4 ≤ m) (hdn : dn r + 2 ∉ S) (hup : up r + 2 ∈ S)
    {p : DualElement m k S} (hdeg : p.maslov = -1) {n : ℕ}
    (h3 : p.totalWeight 3 = n) (h4 : p.totalWeight 4 = n)
    (h0 : ∀ t, t ≠ 3 → t ≠ 4 → p.totalWeight t = 0) :
    p.weight (up r + 2) = n ∧ (∀ t, t ≠ dn r + 2 → t ≠ up r + 2 → p.weight t = 0) ∧
      (n = 1 → p.weight (dn r + 2) = 1 ∧ p.gens = ∅) ∧
      (n = 2 → p.weight (dn r + 2) = 0 ∧ p.gens = {dn r + 2}) := by
  have hd : dn r + 2 = 3 ∧ up r + 2 = 4 ∨ dn r + 2 = 4 ∧ up r + 2 = 3 := by
    rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp [e, e']
  have hdt : p.totalWeight (dn r + 2) = n := by rcases hd with ⟨e, -⟩ | ⟨e, -⟩ <;> rwa [e]
  have hut : p.totalWeight (up r + 2) = n := by rcases hd with ⟨-, e⟩ | ⟨-, e⟩ <;> rwa [e]
  have hoff : ∀ t, t ≠ dn r + 2 → t ≠ up r + 2 → p.weight t = 0 ∧ t ∉ p.gens := fun t h h' => by
    have := h0 t (by omega) (by omega)
    simp only [PureElement.totalWeight] at this
    split_ifs at this with hg
    exact ⟨by omega, hg⟩
  have hug : up r + 2 ∉ p.gens := fun e =>
    (Finset.mem_sdiff.1 (Finset.mem_inter.1 (p.gens_subset e)).1).2 hup
  have hsum := p.neg_maslov_eq
  rw [hdeg, Finset.sum_eq_single (dn r + 2) (fun t ht hne => ?_) (fun h => absurd ?_ h)] at hsum
  rotate_left
  · rcases eq_or_ne t (up r + 2) with rfl | hne'
    · exact absurd hup (Finset.mem_sdiff.1 (Finset.mem_inter.1 ht).1).2
    · simp [PureElement.totalWeight, (hoff t hne hne').1, (hoff t hne hne').2]
  · simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, hdn⟩, by omega, by omega⟩
  rw [hdt] at hsum
  simp only [PureElement.totalWeight, hug, if_false, add_zero] at hut hdt
  refine ⟨hut, fun t h h' => (hoff t h h').1, ?_⟩
  have hsub : ∀ t ∈ p.gens, t = dn r + 2 := fun t ht => by
    by_contra h
    exact (hoff t h fun e => hug (e ▸ ht)).2 ht
  by_cases hg : dn r + 2 ∈ p.gens
  · rw [if_pos hg] at hsum hdt
    exact ⟨fun e => by omega, fun _ => ⟨by omega, Finset.eq_singleton_iff_unique_mem.2 ⟨hg, hsub⟩⟩⟩
  · rw [if_neg hg] at hsum hdt
    exact ⟨fun _ => ⟨by omega, Finset.eq_empty_of_forall_notMem fun t ht => hg (hsub t ht ▸ ht)⟩,
      fun e => by omega⟩

/-- Beside the point of the first letter from the vertex of a state above both minima one
interval is occupied; if it is the point `3`, the first two cups are left by `0` and `2`. -/
theorem first_point (r : Bool) (b : MinGen m k) (hb : IsTwiceCupped b.1.1) :
    (firstPoint r (ofState r (belowMinimum b.1 b.2).1) = 3 → 0 ∈ b.1.1 ∧ 2 ∈ b.1.1) ∧
      (firstPoint r (ofState r (belowMinimum b.1 b.2).1) = 4 → 4 ∈ b.1.1) := by
  obtain ⟨-, -, h⟩ := hb
  have h0 := zero_mem_belowMinimum b
  unfold firstPoint ofState
  cases r <;> simp [up, dn, h0] <;> grind

/-- No letters are a word of an element without weight. -/
theorem coeff_wordMap_nil_of_weight {q : DualElement m k S} (hW : ∀ t, q.weight t = 0)
    (hJ : q.gens = ∅) :
    q = PureElement.idem q.left ∧ coeff (wordMap ([] : List (PureElement m k S))) q ≠ 0 := by
  have e : q = PureElement.idem q.left := eq_idem_of_weight fun t _ => by
    simp [PureElement.totalWeight, hW t, hJ]
  refine ⟨e, ?_⟩
  rw [e, wordMap, List.map_nil, List.prod_nil, one_def, coeff_eq, map_sum,
    Finsupp.finsetSum_apply, Finset.sum_eq_single q.left (fun s _ hs => ?_) (by simp)]
  · simp [toFinsupp_basisElem]
  · rw [toFinsupp_basisElem, Finsupp.single_eq_of_ne]
    exact fun h => hs (congrArg PureElement.left h).symm

/-- A letter with half a turn at a point with one interval beside it occupied. -/
theorem exists_half_step {p : DualElement m k S} {x z : IdemState m k} {t : ℕ}
    (hl : p.left = x.compl) (hr : p.right = z.compl) (ht : 1 ≤ t) (htm : t ≤ m)
    (hone : ind x.1 (t - 1) + ind x.1 t = 1) (hW : 1 ≤ p.weight t)
    (hmin : |countFrom x.1 t + 1 - 2 * ind x.1 t - countFrom z.1 t| + 1 ≤ p.weight t) :
    ∃ (b : PureElement m k S) (u q : DualElement m k S),
      b.partner = some u ∧ PureElement.mul u q = some p ∧ b.left = x ∧
      b.weight = Pi.single t 1 ∧ b.gens = (∅ : Finset ℕ) ∧ q.left = b.right.compl ∧
      q.right = z.compl ∧ q.weight = Function.update p.weight t (p.weight t - 1) ∧
      q.gens = p.gens ∧ (∀ s, s ≠ t → countFrom b.right.1 s = countFrom x.1 s) ∧
      countFrom b.right.1 t = countFrom x.1 t + 1 - 2 * ind x.1 t := by
  have e1 := x.ind_compl htm
  have e2 := x.ind_compl (a := t - 1) (by omega)
  obtain ⟨b, u, q, -, hu, hmul, hqW, hqJ, hqr, hoff, hon⟩ :=
    exists_shift_step hl ht htm (by rw [hl]; omega) hW fun g hg => by
      rw [hg, hl, hr, IdemState.countFrom_compl, IdemState.countFrom_compl, e1]
      rw [show ((m + 1 - t : ℕ) : ℤ) - countFrom x.1 t - (((m + 1 - t : ℕ) : ℤ) -
        countFrom z.1 t) + 1 - 2 * (1 - ind x.1 t) =
          -(countFrom x.1 t + 1 - 2 * ind x.1 t - countFrom z.1 t) by ring, abs_neg]
      exact hmin
  obtain ⟨hL, hul, hur, -, -⟩ := PureElement.data_of_partner hu
  obtain ⟨huq, -, hpl, -, hpW, -⟩ := PureElement.of_mul_eq_some hmul
  have hx : b.left = x := IdemState.compl_injective (hul.symm.trans (hpl.symm.trans hl))
  have hql : q.left = b.right.compl := huq.symm.trans hur
  have htot : ∀ s, b.totalWeight s = (Pi.single t 1 : ℕ → ℕ) s := fun s => by
    have h1 := PureElement.totalWeight_mul hmul s
    rw [PureElement.totalWeight_partner hu] at h1
    simp only [PureElement.totalWeight, hqW, hqJ] at h1
    rcases eq_or_ne s t with rfl | hs
    · rw [Function.update_self] at h1
      simp only [Pi.single_eq_same, PureElement.totalWeight]
      omega
    · rw [Function.update_of_ne hs] at h1
      simp only [Pi.single_eq_of_ne hs, PureElement.totalWeight]
      omega
  have hdata : b.weight = Pi.single t 1 ∧ b.gens = ∅ := by
    obtain ⟨i, -, -, hs⟩ := hL.shape
    have hit := htot t
    have hii := htot i
    rcases hs with ⟨e, g⟩ | ⟨e, g⟩ | ⟨e, g⟩
    · rcases eq_or_ne i t with rfl | hne
      · exact ⟨e, g⟩
      · simp [PureElement.totalWeight, e, g, Ne.symm hne] at hit
    all_goals
      rcases eq_or_ne i t with rfl | hne <;>
        simp [PureElement.totalWeight, *] at hii
  refine ⟨b, u, q, hu, hmul, hx, hdata.1, hdata.2, hql, hqr.trans hr, hqW, hqJ, fun s hs => ?_, ?_⟩
  · have := hoff s hs
    rw [hql, hl, IdemState.countFrom_compl, IdemState.countFrom_compl] at this
    omega
  · rw [hql, hl, IdemState.countFrom_compl, IdemState.countFrom_compl, e1] at hon
    omega

/-- The last half turn of a word. -/
theorem exists_last_half {q : DualElement m k S} {x z : IdemState m k} {t : ℕ}
    (hl : q.left = x.compl) (hr : q.right = z.compl) (ht : 1 ≤ t) (htm : t ≤ m)
    (hW : q.weight t = 1) (hoff : ∀ s, s ≠ t → q.weight s = 0) (hJ : q.gens = ∅) :
    ∃ b : PureElement m k S, coeff (wordMap [b]) q ≠ 0 ∧ b.left = x ∧ b.right = z ∧
      b.weight = Pi.single t 1 ∧ b.gens = (∅ : Finset ℕ) := by
  have hcount : ∀ s, s ≠ t → countFrom x.1 s = countFrom z.1 s := fun s hs => by
    have := q.min_le s
    rw [hl, hr, hoff s hs, IdemState.countFrom_compl, IdemState.countFrom_compl, Nat.cast_zero,
      abs_nonpos_iff] at this
    omega
  have hpar := q.parity t
  have hle := q.min_le t
  rw [hl, hr, IdemState.countFrom_compl, IdemState.countFrom_compl, hW] at hpar hle
  rw [Int.even_iff] at hpar
  rw [abs_le] at hle
  have := hcount (t + 1) (by omega)
  have := hcount (t - 1) (by omega)
  have := countFrom_pred x.1 ht
  have := countFrom_pred z.1 ht
  have := countFrom_eq_succ_add_ind x.1 t
  have := countFrom_eq_succ_add_ind z.1 t
  have := ind_le_one x.1 t
  have := ind_le_one z.1 t
  have := ind_le_one x.1 (t - 1)
  have := ind_le_one z.1 (t - 1)
  obtain ⟨b, u, q', hu, hmul, hx, hbW, hbJ, hql, hqr, hqW, hqJ, -, -⟩ :=
    exists_half_step hl hr ht htm (by omega) hW.ge (by
      rw [hW, show countFrom x.1 t + 1 - 2 * ind x.1 t - countFrom z.1 t = 0 by omega]
      simp)
  obtain ⟨e, hnil⟩ := coeff_wordMap_nil_of_weight (q := q') (fun s => by
    rcases eq_or_ne s t with rfl | hs <;> simp [*]) (hqJ.trans hJ)
  refine ⟨b, coeff_wordMap_cons hu hmul hnil, hx, IdemState.compl_injective ?_, hbW, hbJ⟩
  rw [← hql, ← hqr]
  exact (congrArg PureElement.right e).symm

/-- The exterior generator at an upward point whose partner is a variable. -/
theorem exists_last_gen {q : DualElement m k S} {x : IdemState m k} {t : ℕ}
    (hl : q.left = x.compl) (hr : q.right = x.compl) (ht : 1 ≤ t) (htm : t ≤ m) (htS : t ∈ S)
    (hW : q.weight = Pi.single t 2) (hJ : q.gens = ∅) :
    ∃ b : PureElement m k S, coeff (wordMap [b]) q ≠ 0 ∧ b.left = x ∧ b.right = x ∧
      (∀ s, b.weight s = 0) ∧ b.gens = {t} := by
  let b : PureElement m k S :=
    { PureElement.idem (S := S) x with
      gens := {t}
      gens_subset := Finset.singleton_subset_iff.2
        (Finset.mem_inter.2 ⟨htS, Finset.mem_Icc.2 ⟨ht, htm⟩⟩) }
  have hb : b.IsLetter := ⟨t, Or.inr (by simp [b, PureElement.totalWeight, PureElement.idem]),
    fun s hs => by simp [b, PureElement.totalWeight, PureElement.idem, hs]⟩
  have hu : b.partner = some q := PureElement.partner_eq hb hl hr
    (funext fun s => by
      rcases eq_or_ne s t with rfl | hs <;>
        simp [b, PureElement.totalWeight, PureElement.idem, *])
    (by rw [hJ]; ext s; simp [b, PureElement.idem])
  have hmul : PureElement.mul q (PureElement.idem q.right) = some q := by
    rw [SliceAlgebra.mul_idem, if_pos rfl]
  obtain ⟨-, hnil⟩ := coeff_wordMap_nil_of_weight
    (q := (PureElement.idem q.right : DualElement m k S)) (fun _ => rfl) rfl
  exact ⟨b, coeff_wordMap_cons hu hmul hnil, rfl, rfl, fun _ => rfl, rfl⟩

/-- The state between two letters after the first one. -/
theorem exists_middle {b : MinGen m k} {y : IdemState m k} {f : ℕ} (hf : f = 3 ∨ f = 4)
    (hb3 : 3 ∉ b.1.1) (h3 : f = 3 → 0 ∈ b.1.1 ∧ 2 ∈ b.1.1) (h4 : f = 4 → 4 ∈ b.1.1)
    (hoff : ∀ s, s ≠ f → countFrom y.1 s = countFrom b.1.1 s)
    (hon : countFrom y.1 f = countFrom b.1.1 f + 1 - 2 * ind b.1.1 f) :
    ∃ z : MinGen m k, z.1 = y ∧ 3 ∈ y.1 := by
  obtain ⟨hmb, hb1, hb02⟩ := b.2
  have i3 : ind b.1.1 3 = 0 := if_neg hb3
  have e : ∀ a, countFrom y.1 a = countFrom y.1 (a + 1) + ind y.1 a ∧
      countFrom b.1.1 a = countFrom b.1.1 (a + 1) + ind b.1.1 a :=
    fun a => ⟨countFrom_eq_succ_add_ind _ _, countFrom_eq_succ_add_ind _ _⟩
  have hsame : ∀ a, a + 1 < f → (a ∈ y.1 ↔ a ∈ b.1.1) := fun a ha => by
    have := e a
    rw [hoff a (by omega), hoff (a + 1) (by omega)] at this
    rw [← ind_eq_one, ← ind_eq_one]
    omega
  have hpref : IsPreferred m 1 y.1 := by
    refine ⟨hmb, fun h => hb1 ((hsame 1 (by omega)).1 h), ?_⟩
    rcases hb02 with h | h
    · exact Or.inl ((hsame 0 (by omega)).2 h)
    · rcases hf with rfl | rfl
      · exact Or.inl ((hsame 0 (by omega)).2 (h3 rfl).1)
      · exact Or.inr ((hsame 2 (by omega)).2 h)
  refine ⟨⟨y, hpref⟩, rfl, ind_eq_one.1 ?_⟩
  obtain ⟨ey, eb⟩ := e 3
  rcases hf with rfl | rfl
  · have := hoff 4 (by omega)
    simp only [show 3 + 1 = 4 from rfl] at ey eb
    omega
  · have := hoff 3 (by omega)
    have i4 : ind b.1.1 4 = 1 := if_pos (h4 rfl)
    simp only [show 3 + 1 = 4 from rfl] at ey eb
    omega

/-- An element with weight at one point from `3` on has nothing at the first two legs. -/
theorem clearLegs_of_point {a : PureElement m k S} {i : ℕ} (hi : 3 ≤ i)
    (hw : ∀ s, s ≠ i → a.weight s = 0) (hg : ∀ s ∈ a.gens, s = i) : ClearLegs a :=
  ⟨hw 1 (by omega), hw 2 (by omega), fun h => absurd (hg 1 h) (by omega),
    fun h => absurd (hg 2 h) (by omega)⟩

/-- A letter with half a turn at one of the points `3` and `4` is read as a loop. -/
theorem exists_loopStep_half {a : PureElement m k S} {x z : MinGen m k} {i : ℕ} (hi : 3 ≤ i)
    (hx : a.left = x.1) (hz : a.right = z.1) (hw : a.weight = Pi.single i 1) (hg : a.gens = ∅) :
    ∃ c, coeff ((firstMinimum m k (minimumPoints 1 S) S).op x [a] z) c ≠ 0 := by
  refine exists_loopStep (t := i - 2) (by omega) a x z hx hz
    (clearLegs_of_point hi (fun s hs => by simp [hw, hs]) (by simp [hg]))
    (fun s hs => by simp [hw, show s ≠ i by omega]) (Or.inl ?_)
  simp [hw, show i - 2 + 2 = i by omega]

/-- The word of an element of degree minus one at the legs of the outer minimum, and the steps
that read it. -/
theorem exists_pathWord (hm : 4 ≤ m) (hdn : dn r + 2 ∉ S) (hup : up r + 2 ∈ S)
    {ξ : DualBasis m k S} {b e : MinGen m k} (hs : ξ.start = b.1) (he : ξ.stop = e.1)
    (hb : IsTwiceCupped b.1.1) (hcup : IsTwiceCupped e.1.1) (hdeg : ξ.elem.maslov = -1) {n : ℕ}
    (hn : n = 1 ∨ n = 2) (h3 : ξ.elem.totalWeight 3 = n) (h4 : ξ.elem.totalWeight 4 = n)
    (h0 : ∀ t, t ≠ 3 → t ≠ 4 → ξ.elem.totalWeight t = 0) :
    ∃ w, coeff (wordMap w) ξ.elem ≠ 0 ∧
      w.map (outerLabel r) = pathLabels (ofState r (belowMinimum b.1 b.2).1) n ∧
      ∃ l, (l.map fun s => s.1).flatten = w ∧
        (firstMinimum m k (minimumPoints 1 S) S).pathCoeff b l e ≠ 0 := by
  obtain ⟨hwu, hwoff, hone, htwo⟩ := data_of_degree_one hm hdn hup hdeg h3 h4 h0
  have hpts : dn r + 2 = 3 ∧ up r + 2 = 4 ∨ dn r + 2 = 4 ∧ up r + 2 = 3 := by
    rcases legs r with ⟨u, u'⟩ | ⟨u, u'⟩ <;> simp [u, u']
  obtain ⟨hf3, hf4⟩ := first_point r b hb
  obtain ⟨-, hb3, -⟩ := hb
  obtain ⟨-, he3, -⟩ := hcup
  have hl := hs ▸ ξ.left_eq
  have hr := he ▸ ξ.right_eq
  have hnil : ∃ l, (l.map fun s => s.1).flatten = ([] : List (PureElement m k S)) ∧
      (firstMinimum m k (minimumPoints 1 S) S).pathCoeff e l e ≠ 0 :=
    ⟨[], rfl, by simp [pathCoeff]⟩
  have ib3 : ind b.1.1 3 = 0 := if_neg hb3
  have ie3 : ind e.1.1 3 = 0 := if_neg he3
  -- the first point and the one after it
  set v := ofState r (belowMinimum b.1 b.2).1 with hv
  have hf : firstPoint r v = 3 ∨ firstPoint r v = 4 := by
    unfold firstPoint; split_ifs <;> omega
  have hind : ind b.1.1 (firstPoint r v - 1) + ind b.1.1 (firstPoint r v) = 1 := by
    rcases hf with hf | hf
    · rw [hf, show ind b.1.1 (3 - 1) = 1 from if_pos (hf3 hf).2, ib3, add_zero]
    · rw [hf, show 4 - 1 = 3 from rfl, ib3, show ind b.1.1 4 = 1 from if_pos (hf4 hf), zero_add]
  rcases hn with rfl | rfl
  · -- two half turns
    obtain ⟨hwd, hJ⟩ := hone rfl
    have hW : ∀ t, ξ.elem.weight t = if t = 3 ∨ t = 4 then 1 else 0 := fun t => by
      split_ifs with ht
      · rcases hpts with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases ht with rfl | rfl <;>
          first | (rw [← p]; exact hwd) | (rw [← q]; exact hwu)
      · exact hwoff t (by omega) (by omega)
    have hdiff : ∀ t, |countFrom b.1.1 t - countFrom e.1.1 t| ≤ ξ.elem.weight t ∧
        Even ((ξ.elem.weight t : ℤ) - (countFrom b.1.1 t - countFrom e.1.1 t)) := fun t => by
      have h1 := ξ.elem.min_le t
      have h2 := ξ.elem.parity t
      rw [hl, hr, IdemState.countFrom_compl, IdemState.countFrom_compl] at h1 h2
      rw [Int.even_iff] at h2 ⊢
      rw [abs_le] at h1 ⊢
      omega
    have hmin : |countFrom b.1.1 (firstPoint r v) + 1 - 2 * ind b.1.1 (firstPoint r v) -
        countFrom e.1.1 (firstPoint r v)| + 1 ≤ ξ.elem.weight (firstPoint r v) := by
      obtain ⟨a2, -⟩ := hdiff 2
      obtain ⟨a5, -⟩ := hdiff 5
      obtain ⟨-, p3⟩ := hdiff 3
      obtain ⟨-, p4⟩ := hdiff 4
      rw [hW] at a2 a5 p3 p4 ⊢
      simp [Int.even_iff] at a2 a5 p3 p4
      have := countFrom_eq_succ_add_ind b.1.1 2
      have := countFrom_eq_succ_add_ind e.1.1 2
      have := countFrom_eq_succ_add_ind b.1.1 3
      have := countFrom_eq_succ_add_ind e.1.1 3
      have := countFrom_eq_succ_add_ind b.1.1 4
      have := countFrom_eq_succ_add_ind e.1.1 4
      have := ind_le_one e.1.1 2
      have := ind_le_one e.1.1 4
      rcases hf with hf | hf <;> rw [hf] at hind ⊢ <;> simp_all <;> omega
    obtain ⟨a, u, q, hu, hmul, hal, haW, haJ, hql, hqr, hqW, hqJ, hoff, hon⟩ :=
      exists_half_step hl hr (by omega) (by omega) hind
        (by rw [hW, if_pos hf]) hmin
    obtain ⟨y, hy, -⟩ := exists_middle hf hb3 hf3 hf4 hoff hon
    obtain ⟨g, hg, hfg⟩ : ∃ g, (g = 3 ∨ g = 4) ∧ g ≠ firstPoint r v :=
      ⟨if firstPoint r v = 3 then 4 else 3, by split_ifs <;> simp, by split_ifs <;> omega⟩
    obtain ⟨c, hc, hcl, hcr, hcW, hcJ⟩ :=
      exists_last_half (t := g) hql hqr (by omega) (by omega)
        (by rw [hqW, Function.update_of_ne hfg, hW, if_pos hg])
        (fun s hs' => by
          rw [hqW, Function.update_apply]
          split_ifs with e'
          · rw [hW, if_pos hf]
          · rw [hW, if_neg (by omega)]) (hqJ.trans hJ)
    refine ⟨[a, c], coeff_wordMap_cons hu hmul hc, ?_,
      exists_loopSteps_cons (exists_loopStep_half (by omega) hal hy.symm haW haJ)
        (exists_loopSteps_cons (exists_loopStep_half (by omega) (hcl.trans hy.symm) hcr hcW hcJ)
          hnil)⟩
    simp only [List.map_cons, List.map_nil, outerLabel, haW, haJ, hcW, hcJ, pathLabels, if_true]
    unfold firstPoint at hfg hf ⊢
    split_ifs at hfg hf ⊢ with hLC
    · obtain rfl : g = up r + 2 := by omega
      simp [up_ne_dn r, dn_ne_up r]
    · obtain rfl : g = dn r + 2 := by omega
      simp [up_ne_dn r, dn_ne_up r]
  obtain ⟨hwd, hJ⟩ := htwo rfl
  have hW : ξ.elem.weight = Pi.single (up r + 2) 2 := funext fun t => by
    rcases eq_or_ne t (up r + 2) with rfl | hu
    · simp [hwu]
    rcases eq_or_ne t (dn r + 2) with rfl | hd
    · rw [hwd, Pi.single_eq_of_ne hu]
    · simp [hwoff t hd hu, hu]
  have hbe : e = b := Subtype.ext (Subtype.ext (eq_of_countFrom_eq fun t => by
    have key : ∀ s, s ≠ up r + 2 → countFrom e.1.1 s = countFrom b.1.1 s := fun s hs' => by
      have := ξ.elem.min_le s
      rw [hl, hr, hW, Pi.single_eq_of_ne hs', IdemState.countFrom_compl,
        IdemState.countFrom_compl, Nat.cast_zero, abs_nonpos_iff] at this
      omega
    rcases eq_or_ne t (up r + 2) with rfl | ht
    · have h2 := ξ.elem.parity (up r + 2)
      rw [hl, hr, hW, Pi.single_eq_same, IdemState.countFrom_compl, IdemState.countFrom_compl,
        Int.even_iff] at h2
      have := key (up r + 2 + 1) (by omega)
      have := countFrom_eq_succ_add_ind b.1.1 (up r + 2)
      have := countFrom_eq_succ_add_ind e.1.1 (up r + 2)
      have := ind_le_one b.1.1 (up r + 2)
      have := ind_le_one e.1.1 (up r + 2)
      omega
    · exact key t ht))
  subst hbe
  by_cases hLC : v = .boundaryLC
  · -- the variable, then the exterior generator
    simp only [firstPoint, if_pos hLC] at hind hf hf3 hf4
    obtain ⟨a, u, q, -, hu, hmul, hal, har, haW, haJ, hql, hqr, hqW, hqJ⟩ :=
      exists_variable_step hl (t := dn r + 2) (by simp [hJ]) (by
        rw [hl, IdemState.ind_compl _ (by omega), IdemState.ind_compl _ (by omega)]
        omega)
    obtain ⟨c, hc, hcl, hcr, hcW, hcJ⟩ := exists_last_gen (t := up r + 2) (hql.trans hl)
      (hqr.trans hr) (by omega) (by omega) hup (hqW.trans hW) (by simp [hqJ, hJ])
    refine ⟨[a, c], coeff_wordMap_cons hu hmul hc, ?_, exists_loopSteps_cons ?_
      (exists_loopSteps_cons (exists_loopStep (t := up r) (by omega) c e e hcl hcr
        (clearLegs_of_point (i := up r + 2) (by omega) (fun s _ => hcW s) (by simp [hcJ]))
        (fun s _ => hcW s) (Or.inl (by simp [hcW]))) hnil)⟩
    · simp [outerLabel, pathLabels, hLC, haW, haJ, hcW, hcJ, up_ne_dn r]
    refine exists_loopStep (t := dn r) (by omega) a e e hal har
      (clearLegs_of_point (i := dn r + 2) (by omega) (fun s hs' => by simp [haW, hs'])
        (by simp [haJ])) (fun s hs' => by simp [haW, hs']) (Or.inr ?_)
    rcases hf with hd | hd
    · left
      rw [show dn r - 1 = 0 by omega, Finset.inter_self, zero_mem_belowMinimum]
      exact hf3 hd
    · right
      rw [Finset.inter_self, mem_belowMinimum_succ e (by omega), hd]
      exact hf4 hd
  · -- half a turn, the variable and half a turn
    simp only [firstPoint, if_neg hLC] at hind hf hf3 hf4
    obtain ⟨a, u, q, hu, hmul, hal, haW, haJ, hql, hqr, hqW, hqJ, hoff, hon⟩ :=
      exists_half_step hl hr (t := up r + 2) (by omega) (by omega) hind (by omega) (by
        rw [hwu]
        have := ind_le_one e.1.1 (up r + 2)
        push_cast
        rcases abs_cases (countFrom e.1.1 (up r + 2) + 1 - 2 * ind e.1.1 (up r + 2) -
          countFrom e.1.1 (up r + 2)) with ⟨h, -⟩ | ⟨h, -⟩ <;> omega)
    obtain ⟨y, hy, hy3⟩ := exists_middle hf he3 hf3 hf4 hoff hon
    have iy3 : ind a.right.1 3 = 1 := if_pos hy3
    obtain ⟨c, u', q', -, hu', hmul', hcl, hcr, hcW, hcJ, hql', hqr', hqW', hqJ'⟩ :=
      exists_variable_step hql (t := dn r + 2) (by simp [hqJ, hJ]) (by
        rw [hql, IdemState.ind_compl _ (by omega), IdemState.ind_compl _ (by omega)]
        have := ind_le_one a.right.1 (dn r + 2)
        have := ind_le_one a.right.1 (dn r + 2 - 1)
        rcases hpts with ⟨hd, -⟩ | ⟨hd, -⟩ <;> rw [hd] at * <;>
          simp only [show 4 - 1 = 3 from rfl] at * <;> omega)
    obtain ⟨d, hd, hdl, hdr, hdW, hdJ⟩ :=
      exists_last_half (t := up r + 2) (hql'.trans hql) (hqr'.trans hqr) (by omega) (by omega)
        (by simp [hqW', hqW, hwu]) (fun s hs' => by simp [hqW', hqW, hW, hs'])
        (by simp [hqJ', hqJ, hJ])
    refine ⟨[a, c, d], coeff_wordMap_cons hu hmul (coeff_wordMap_cons hu' hmul' hd), ?_,
      exists_loopSteps_cons (exists_loopStep_half (by omega) hal hy.symm haW haJ)
        (exists_loopSteps_cons ?_
          (exists_loopSteps_cons (exists_loopStep_half (by omega) (hdl.trans hy.symm) hdr hdW hdJ)
            hnil))⟩
    · simp [outerLabel, pathLabels, hLC, haW, haJ, hcW, hcJ, hdW, hdJ, up_ne_dn r, dn_ne_up r]
    refine exists_loopStep (t := dn r) (by omega) c y y (hcl.trans hy.symm) (hcr.trans hy.symm)
      (clearLegs_of_point (i := dn r + 2) (by omega) (fun s hs' => by simp [hcW, hs'])
        (by simp [hcJ])) (fun s hs' => by simp [hcW, hs']) (Or.inr ?_)
    have h1 : 1 ∈ (belowMinimum y.1 y.2).1 :=
      (mem_belowMinimum_succ y le_rfl).2 (hy ▸ hy3)
    rcases legs r with ⟨-, hd⟩ | ⟨-, hd⟩ <;> rw [hd] <;> simp [h1]

end BorderedKnot.MinimaFirst
