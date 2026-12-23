/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.PairBeside
import Canon.Lemmas.CircleCore.States.PairParts
import Canon.Lemmas.CircleCore.States.RowParts

/-!
# Sheets with lines and a middle level

Let the surfaces of a first colour lie at smaller `x` than those of a second one. Then there are
sheets with a middle level between the two colours. If a line `t₀ = const` runs between the colours
as well, then these sheets may have it as one of their lines. One of the two colours may be empty.

## Main results

* `AdditionalLemmas.CircleCore.Colouring.exists_isFramed`: sheets with given lines and a middle level.
* `AdditionalLemmas.CircleCore.IsSideBySide.exists_isFramed`: sheets with a middle level.
* `AdditionalLemmas.CircleCore.IsSideBySide.exists_isFramed_of_isSeparated`,
  `AdditionalLemmas.CircleCore.IsSideBySide.exists_isFramed_of_isSeparated_fold`: sheets with a middle
  level and a line.
* `AdditionalLemmas.CircleCore.Colouring.IsSplit.isFramed_column`: their columns.
-/

open CategoryTheory Simplicial HigherBord HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Set
open SimplexCategory (δ σ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

open Discs

/-- Between two compact sets, one after the other, there is a gap. -/
theorem exists_gap {K K' : Set (ℝ × ℝ)} (hK : IsCompact K) (hK' : IsCompact K') {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) {A B c : ℝ} (hAB : A < B) (h : ∀ q ∈ K, f q < c ∧ f q < B)
    (h' : ∀ q ∈ K', c < f q ∧ A < f q) : ∃ a a' : ℝ, A < a ∧ a < a' ∧ a' < B ∧ (∀ q ∈ K, f q < a) ∧
      ∀ q ∈ K', a' < f q := by
  obtain ⟨u, hu, hu'⟩ := hK.exists_forall_le' hf.neg.continuousOn (a := -min c B) fun q hq =>
    neg_lt_neg (lt_min (h q hq).1 (h q hq).2)
  obtain ⟨v, hv, hv'⟩ := hK'.exists_forall_le' hf.continuousOn (a := max c A) fun q hq =>
    max_lt (h' q hq).1 (h' q hq).2
  rw [neg_lt, lt_min_iff] at hu
  rw [max_lt_iff] at hv
  obtain ⟨a, ha, ha'⟩ := exists_between
    (max_lt (lt_min hAB hv.2) (lt_min hu.2 (hu.1.trans hv.1)))
  obtain ⟨a', h₁, h₂⟩ := exists_between ha'
  exact ⟨a, a', (le_max_left _ _).trans_lt ha, h₁, h₂.trans_le (min_le_left _ _), fun q hq =>
    (le_neg.1 (hu' q hq)).trans_lt ((le_max_right _ _).trans_lt ha), fun q hq =>
    h₂.trans_le ((min_le_right _ _).trans (hv' q hq))⟩

variable {a b : ℕ} {Z : Stack b}

/-- **Sheets with lines and a middle level**: the surfaces of the colour `β` lie at `t₀` in the
interval `I β`, and the lines are given by `d`. -/
theorem Colouring.exists_isFramed (Y : Colouring Z 2) {c : ℝ}
    (h₀ : ∀ q, (Y.stack 0).M q ≤ (Y.stack 0).c (Fin.last b) + 1 → q.1 < c)
    (h₁ : ∀ q, (Y.stack 1).M q ≤ (Y.stack 1).c (Fin.last b) + 1 → c < q.1) {I : Fin 2 → ℝ × ℝ}
    (hI : ∀ β, 3 / 10 ≤ (I β).1 ∧ (I β).1 < (I β).2 ∧ (I β).2 ≤ 7 / 10)
    (hY : ∀ β q, (Y.stack β).M q ≤ (Y.stack β).c (Fin.last b) + 1 → q.2 ∈ Ioo (I β).1 (I β).2)
    {s : Fin 2 → (⦋a⦌ ⟶ ⦋1⦌)} {d : Fin (a + 1) → ℝ × ℝ} (hd : ∀ j, (d j).1 < (d j).2)
    (hd' : Monotone d) (hs : ∀ β j, ((s β).toOrderHom j = 0 → (d j).2 < (I β).1) ∧
      ((s β).toOrderHom j = 1 → (I β).2 < (d j).1)) :
    ∃ (Y' : Colouring Z 2) (S : Middle (Y'.site s)) (p : ℝ × ℝ) (k l : Fin 4 → ℝ),
      Y'.bordism 0 = Y.bordism 0 ∧ Y'.IsSplit S ∧ Y'.IsFramed S p k l ∧
        Nonempty (Z.pair S).space.carrier := by
  have hin (β) : (Y.stack β).IsInside plate := fun q hq =>
    interior_mono (Y.subset β) (Y.isInside β q hq)
  have hx {β q} (hq : (Y.stack β).M q ≤ (Y.stack β).c (Fin.last b) + 1) :
      -1 / 5 < q.1 ∧ q.1 < 1 / 5 := by
    have h := hin β q hq
    rw [plate, interior_prod_eq, interior_Icc] at h
    exact h.1
  obtain ⟨u, v, hu, huv, hv, hu', hv'⟩ := exists_gap (hin 0).isCompact_le (hin 1).isCompact_le
    continuous_fst (show -1 / 5 < (1 / 5 : ℝ) by norm_num) (fun q hq => ⟨h₀ q hq, (hx hq).2⟩)
    fun q hq => ⟨h₁ q hq, (hx hq).1⟩
  let m : Fin 4 → ℝ := ![1 / 5, u, -(I 0).1, (I 0).2]
  let n : Fin 4 → ℝ := ![-v, 1 / 5, -(I 1).1, (I 1).2]
  have hm : box m ⊆ plate := fun q hq => by
    rw [box_eq] at hq
    exact ⟨⟨hq.1.1.trans' (by norm_num [m]), hq.1.2.trans (huv.trans hv).le⟩,
      (hI 0).1.trans ((neg_neg _).ge.trans hq.2.1), hq.2.2.trans (hI 0).2.2⟩
  have hn : box n ⊆ plate := fun q hq => by
    rw [box_eq] at hq
    exact ⟨⟨(hu.trans huv).le.trans ((neg_neg v).ge.trans hq.1.1), hq.1.2⟩,
      (hI 1).1.trans ((neg_neg _).ge.trans hq.2.1), hq.2.2.trans (hI 1).2.2⟩
  have hm₁ {q} (hq : q ∈ box m) : q.1 ≤ u := hq 1
  have hn₁ {q} (hq : q ∈ box n) : v ≤ q.1 := neg_le_neg_iff.1 (hq 0)
  have hYm : (Y.stack 0).IsInside (box m) := fun q hq => interior_box m ▸ fun i => by
    fin_cases i
    exacts [show -q.1 < 1 / 5 by linarith [(hx hq).1], hu' q hq, neg_lt_neg (hY 0 q hq).1,
      (hY 0 q hq).2]
  have hYn : (Y.stack 1).IsInside (box n) := fun q hq => interior_box n ▸ fun i => by
    fin_cases i
    exacts [neg_lt_neg (hv' q hq), (hx hq).2, neg_lt_neg (hY 1 q hq).1, (hY 1 q hq).2]
  let p : ℝ × ℝ := ((-1 / 5 + u) / 2, ((I 0).1 + (I 0).2) / 2)
  have hp : p ∈ openBox m := fun i => by
    have := (hI 0).2.1
    fin_cases i
    · change -((-1 / 5 + u) / 2) < 1 / 5
      linarith
    · change (-1 / 5 + u) / 2 < u
      linarith
    · change -(((I 0).1 + (I 0).2) / 2) < -(I 0).1
      linarith
    · change ((I 0).1 + (I 0).2) / 2 < (I 0).2
      linarith
  obtain ⟨Y', k, l, hY', hP, hkl, hKk, hl, hk⟩ := Y.exists_box hm
    (isCompact_plate.of_isClosed_subset (isClosed_box n) hn) hn
    (disjoint_left.2 fun q hq hq' => ((hm₁ hq).trans_lt huv).not_ge (hn₁ hq')) hYm hYn
    isCompact_singleton (singleton_subset_iff.2 hp)
  have hpk : p ∈ box k := openBox_subset_box k (hKk rfl)
  have hP₀ : Y'.part 0 = box m := congrFun hP 0
  have hP₁ : Y'.part 1 = box n := congrFun hP 1
  obtain ⟨mid, hmid, hmid'⟩ := exists_between huv
  obtain ⟨lo, hlo, hlo'⟩ := exists_between hmid
  obtain ⟨hi, hhi, hhi'⟩ := exists_between hmid'
  have h₀' {q} (hq : q ∈ Y'.part 0) : q.1 < lo := (hm₁ (hP₀ ▸ hq)).trans_lt hlo
  have h₁' {q} (hq : q ∈ Y'.part 1) : hi < q.1 := hhi'.trans_le (hn₁ (hP₁ ▸ hq))
  have hX (q) (hq : q ∈ (Y'.site s).pit) : q.1 < lo ∨ hi < q.1 := by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hq
    fin_cases β
    exacts [.inl (h₀' hβ), .inr (h₁' hβ)]
  have hl₀ : openBox l ⊆ (Y'.site s).pit ∩ {q | q.1 < lo} := fun q hq => by
    have h := interior_subset (hl (openBox_subset_box _ hq))
    exact ⟨mem_iUnion.2 ⟨0, h⟩, h₀' h⟩
  have hI' {β q} (hq : q ∈ Y'.part β) : q.2 ∈ Icc (I β).1 (I β).2 := by
    fin_cases β
    · have h := box_eq m ▸ hP₀ ▸ hq
      exact ⟨(neg_neg _).ge.trans h.2.1, h.2.2⟩
    · have h := box_eq n ▸ hP₁ ▸ hq
      exact ⟨(neg_neg _).ge.trans h.2.1, h.2.2⟩
  obtain ⟨C, w, hw⟩ := Middle.exists_surface (Z := Z) hlo' hhi hX (k₀ := k) le_rfl (l := l) le_rfl
    hl₀ ⟨p, hpk⟩ hkl (hl.trans (interior_mono (subset_iUnion _ 0)))
    (show -1 < mid by linarith) (show hi < 1 by linarith) Y'.isInside_iUnion (fun q _ hq hM => by
      obtain ⟨β, hβ⟩ := Y'.exists_le hM
      rw [← Y'.c_eq β] at hβ
      fin_cases β
      · exact hk q hβ
      · exact absurd (h₁' (interior_subset (Y'.isInside 1 q hβ)))
          (hq.trans (hlo'.trans hhi)).not_gt)
    ⟨hd, hd', fun j q hq => by
      obtain ⟨β, hβ, hq⟩ := mem_iUnion₂.1 hq
      exact (hI' hq).2.trans_lt ((hs β j).2 hβ), fun j q hq => by
      obtain ⟨β, hβ, hq⟩ := mem_iUnion₂.1 hq
      exact ((hs β j).1 hβ).trans_le (hI' hq).1⟩
  exact ⟨Y', _, p, k, l, hY', ⟨fun q hq => (h₀' hq).le, fun q hq => (h₁' hq).le⟩,
    ⟨hkl, hpk, show -1 < mid by linarith, show hi < 1 by linarith, subset_rfl, subset_rfl,
      subset_rfl, hl, hk⟩, ⟨⟨_, hw⟩⟩⟩

/-- For every height the low points of the two colours lie beside each other. -/
theorem IsSideBySide.exists_lt {N : (Bord 2 b).Obj} (h : IsSideBySide N) (Y : Colouring Z 2)
    (hY : Y.bordism 0 = N) : ∃ c : ℝ,
      (∀ q, (Y.stack 0).M q ≤ (Y.stack 0).c (Fin.last b) + 1 → q.1 < c) ∧
        ∀ q, (Y.stack 1).M q ≤ (Y.stack 1).c (Fin.last b) + 1 → c < q.1 := by
  obtain ⟨S, Y', c, hY', h₀, h₁⟩ := h
  have e := hY'.trans hY.symm
  exact ⟨c, fun q hq => h₀ q (interior_subset (Y'.isInside 0 q (Colouring.le_of_bordism_eq e hq))),
    fun q hq => h₁ q (interior_subset (Y'.isInside 1 q (Colouring.le_of_bordism_eq e hq)))⟩

/-- **There are sheets with a middle level** between two colours that lie beside each other. -/
theorem IsSideBySide.exists_isFramed {N : (Bord 2 b).Obj} (h : IsSideBySide N) :
    ∃ (i : PairChart N) (p : ℝ × ℝ) (k l : Fin 4 → ℝ), i.IsFramed p k l := by
  obtain ⟨Z, Y, -, hY, -⟩ := id h
  obtain ⟨c, h₀, h₁⟩ := h.exists_lt Y hY
  obtain ⟨Y', S, p, k, l, hY', hS, hk, -⟩ := Y.exists_isFramed h₀ h₁
    (I := fun _ => (3 / 10, 7 / 10)) (fun _ => by norm_num) (fun β q hq => by
      have h := interior_mono (Y.subset β) (Y.isInside β q hq)
      rw [plate, interior_prod_eq, interior_Icc, interior_Icc] at h
      exact h.2) (s := fun _ => 𝟙 ⦋1⦌) (d := ![(0, 1 / 4), (3 / 4, 1)]) (fun j => by
        fin_cases j
        exacts [(by norm_num : (0 : ℝ) < 1 / 4), (by norm_num : (3 / 4 : ℝ) < 1)])
      (Fin.monotone_iff_le_succ.2 fun j => by
        fin_cases j
        exact ⟨(by norm_num : (0 : ℝ) ≤ 3 / 4), (by norm_num : (1 / 4 : ℝ) ≤ 1)⟩) fun _ j => by
        fin_cases j
        exacts [⟨fun _ => (by norm_num : (1 / 4 : ℝ) < 3 / 10), fun h => absurd h zero_ne_one⟩,
          ⟨fun h => absurd h one_ne_zero, fun _ => (by norm_num : (7 / 10 : ℝ) < 3 / 4)⟩]
  exact ⟨⟨⟨Z, Y', hY'.trans hY, Y'.wholePlate⟩, S, hS⟩, p, k, l, hk⟩

/-- **There are sheets with a middle level and a line** between two colours that lie beside each
other: the line `t₀ = e` runs before the colour `β` for `ε β = 0`, and after it for `ε β = 1`. -/
theorem IsSideBySide.exists_isFramed_of_line {N : (Bord 2 b).Obj} (h : IsSideBySide N)
    (Y : Colouring Z 2) (hY : Y.bordism 0 = N) {e : ℝ} {ε : Fin 2 → Fin 2}
    (he : ∀ β, ∀ q ∈ Y.part β, (ε β = 0 → e < q.2) ∧ (ε β = 1 → q.2 < e)) :
    ∃ (Y' : Colouring Z 2) (S : Middle (Y'.site (pairSides ∘ ε))) (p : ℝ × ℝ) (k l : Fin 4 → ℝ),
      Y'.bordism 0 = N ∧ Y'.IsSplit S ∧ Y'.IsFramed S p k l ∧
        Nonempty (Z.pair S).space.carrier := by
  obtain ⟨c, h₀, h₁⟩ := h.exists_lt Y hY
  have hin (β) : (Y.stack β).IsInside plate := fun q hq =>
    interior_mono (Y.subset β) (Y.isInside β q hq)
  let K (n : Fin 2) : Set (ℝ × ℝ) := ⋃ β ∈ {β | ε β = n},
    {q | (Y.stack β).M q ≤ (Y.stack β).c (Fin.last b) + 1}
  have hK (n) : IsCompact (K n) :=
    (Set.toFinite _).isCompact_biUnion fun β _ => (hin β).isCompact_le
  have ht {n q} (hq : q ∈ K n) : (3 / 10 < q.2 ∧ q.2 < 7 / 10) ∧ (n = 0 → e < q.2) ∧
      (n = 1 → q.2 < e) := by
    obtain ⟨β, rfl, hq'⟩ := mem_iUnion₂.1 hq
    have h := hin β q hq'
    rw [plate, interior_prod_eq, interior_Icc, interior_Icc] at h
    exact ⟨h.2, he β q (interior_subset (Y.isInside β q hq'))⟩
  obtain ⟨u, v, hu, huv, hv, hu', hv'⟩ := exists_gap (hK 1) (hK 0) continuous_snd
    (show 3 / 10 < (7 / 10 : ℝ) by norm_num) (fun q hq => ⟨(ht hq).2.2 rfl, (ht hq).1.2⟩)
    fun q hq => ⟨(ht hq).2.1 rfl, (ht hq).1.1⟩
  obtain ⟨w, hw, hw'⟩ := exists_between huv
  obtain ⟨w', hw₁, hw₂⟩ := exists_between hw'
  obtain ⟨Y', S, p, k, l, hY', hS, hk, hu⟩ := Y.exists_isFramed h₀ h₁
    (I := fun β => ![(v, 7 / 10), (3 / 10, u)] (ε β)) (fun β => by
      generalize ε β = n
      fin_cases n
      exacts [⟨(hu.trans huv).le, hv, le_rfl⟩, ⟨le_rfl, hu, (huv.trans hv).le⟩]) (fun β q hq => by
      have hq : q ∈ K (ε β) := mem_biUnion (show β ∈ {i | ε i = ε β} from rfl) hq
      generalize ε β = n at hq
      fin_cases n
      exacts [⟨hv' q hq, (ht hq).1.2⟩, ⟨(ht hq).1.1, hu' q hq⟩]) (s := pairSides ∘ ε)
    (d := ![(0, 1 / 4), (w, w'), (3 / 4, 1)]) (fun j => by
      fin_cases j
      exacts [(by norm_num : (0 : ℝ) < 1 / 4), hw₁, (by norm_num : (3 / 4 : ℝ) < 1)])
    (Fin.monotone_iff_le_succ.2 fun j => by
      fin_cases j
      exacts [⟨show 0 ≤ w by linarith, show 1 / 4 ≤ w' by linarith⟩,
        ⟨show w ≤ 3 / 4 by linarith, show w' ≤ 1 by linarith⟩]) fun β j => by
      change ((pairSides (ε β)).toOrderHom j = 0 → _) ∧ ((pairSides (ε β)).toOrderHom j = 1 → _)
      generalize ε β = n
      fin_cases n <;> fin_cases j
      · exact ⟨fun _ => show 1 / 4 < v by linarith, fun h => absurd h (by decide)⟩
      · exact ⟨fun _ => hw₂, fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd h (by decide), fun _ => show (7 / 10 : ℝ) < 3 / 4 by norm_num⟩
      · exact ⟨fun _ => show (1 / 4 : ℝ) < 3 / 10 by norm_num, fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd h (by decide), fun _ => hw⟩
      · exact ⟨fun h => absurd h (by decide), fun _ => show u < 3 / 4 by linarith⟩
  exact ⟨Y', S, p, k, l, hY'.trans hY, hS, hk, hu⟩

/-- The line between two colours. -/
theorem exists_line {Y : Colouring Z 2} {d : Fin 3 → ℝ × ℝ}
    (hd : (Y.site pairSides).IsBetween d) : ∃ e : ℝ, (∀ q ∈ Y.part 0, e < q.2) ∧
      ∀ q ∈ Y.part 1, q.2 < e :=
  ⟨(d 1).1, fun q hq => (hd.lt 1).trans (hd.right 1 q (mem_biUnion (by decide) hq)),
    fun q hq => hd.left 1 q (mem_biUnion (by decide) hq)⟩

/-- **Sheets with a middle level and a line**, where the first colour lies after the line. -/
theorem IsSideBySide.exists_isFramed_of_isSeparated {N : (Bord 2 b).Obj} (h : IsSideBySide N)
    (h' : IsSeparated N) : ∃ (Z : Stack b) (Y : Colouring Z 2) (S : Middle (Y.site pairSides))
      (p : ℝ × ℝ) (k l : Fin 4 → ℝ), Y.bordism 0 = N ∧ Y.IsSplit S ∧ Y.IsFramed S p k l ∧
        Nonempty (Z.pair S).space.carrier := by
  obtain ⟨Z, Y, d, hY, hd⟩ := h'
  obtain ⟨e, h₀, h₁⟩ := exists_line (hd _)
  exact ⟨Z, h.exists_isFramed_of_line Y hY (ε := id) (Fin.forall_fin_two.2
    ⟨fun q hq => ⟨fun _ => h₀ q hq, fun h => absurd h zero_ne_one⟩,
      fun q hq => ⟨fun h => absurd h one_ne_zero, fun _ => h₁ q hq⟩⟩)⟩

/-- **Sheets with a middle level and a line**, where the first colour lies before the line. -/
theorem IsSideBySide.exists_isFramed_of_isSeparated_fold {N N' : (Bord 2 b).Obj}
    (h : IsSideBySide N') (h' : IsSeparated N)
    (hN : objMap (gridsMap (SegalGamma.ofFun ![2, 1]) (𝟙 _) (𝟙 _)) N = N') :
    ∃ (Z : Stack b) (Y : Colouring Z 2) (S : Middle (Y.site (pairSides ∘ ![1, 0])))
      (p : ℝ × ℝ) (k l : Fin 4 → ℝ), Y.bordism 0 = N' ∧ Y.IsSplit S ∧ Y.IsFramed S p k l ∧
        Nonempty (Z.pair S).space.carrier := by
  obtain ⟨Z, Y, d, hY, hd⟩ := h'
  obtain ⟨e, h₀, h₁⟩ := exists_line (hd _)
  obtain ⟨Z', Y', hY'⟩ := Y.exists_colouring_isFold ![2, 1]
  have h₂ {j q} (hq : q ∈ Y'.part j) : q ∈ Y.part (![1, 0] j) := by
    obtain ⟨β, hβ, hq⟩ := mem_iUnion₂.1 (hY'.part j ▸ hq)
    fin_cases j <;> fin_cases β
    exacts [absurd hβ (by decide), hq, hq, absurd hβ (by decide)]
  exact ⟨Z', h.exists_isFramed_of_line Y' ((hY'.bordism_eq hY).symm.trans hN) (Fin.forall_fin_two.2
    ⟨fun q hq => ⟨fun h => absurd h one_ne_zero, fun _ => h₁ q (h₂ hq)⟩,
      fun q hq => ⟨fun _ => h₀ q (h₂ hq), fun h => absurd h zero_ne_one⟩⟩)⟩

section Column

variable {Z' : Stack b} {Y : Colouring Z 2} {Y' : Colouring Z' 2} {s : Fin 2 → (⦋a⦌ ⟶ ⦋1⦌)}
  {G : Y.Ground} {S : Middle (Y.site s G)} {γ : Fin 2 → Fin 3} {φ : ⦋1⦌ ⟶ ⦋a⦌}

/-- **The column of both colours** has the same rim at the middle level. -/
theorem Colouring.IsSplit.isFramed_column (hS : Y.IsSplit S) (hY : Y.IsFold Y' γ)
    (hφ : ∀ β, γ β = if φ ≫ s β = 𝟙 _ then β.succ else 0) (P : Y'.Ground) {N : (Bord 2 b).Obj}
    (hN : Y.bordism 0 = N) (hN' : Y'.bordism 0 = N) (hγ : γ 0 = 1) {p : ℝ × ℝ} {k l : Fin 4 → ℝ}
    (h : Y.IsFramed S p k l) : (hS.column hY hφ P hN').IsFramed p k l where
  lt := h.lt
  mem := h.mem
  neg_lt := h.neg_lt
  lt_one := h.lt_one
  below := h.below
  above := h.above
  rim := inter_subset_left.trans h.rim
  subset := h.subset.trans (interior_mono fun _ hq => hY.part 0 ▸ mem_iUnion₂.2 ⟨0, hγ, hq⟩)
  mem_openBox q hq := h.mem_openBox q (Colouring.le_of_bordism_eq (hN.trans hN'.symm) hq)

end Column

end AdditionalLemmas.CircleCore

end
