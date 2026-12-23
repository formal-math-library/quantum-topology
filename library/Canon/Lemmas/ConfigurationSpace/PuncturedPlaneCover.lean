import Canon.Lemmas.Covering.LocalCocycle
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# The universal covering of the plane without finitely many integers

The plane without the points `0, …, n - 1` is covered by a space glued from copies of the two
closed half planes: the copies are indexed by the free group on `n` letters, and along the `j`-th
interval of the real axis the upper copy `g` meets the lower copy `g * letter n j`, where
`letter n 0 = 1` and `letter n (i + 1)` is the `i`-th generator. The adjacency of the copies is a
tree, which is recorded here by a height for which, on every edge, one copy is the parent of the
other.

## Main definitions

* `PuncturedPlane.Points n`: the plane without `0, …, n - 1`.
* `PuncturedPlane.Cover n`: the covering space.
* `PuncturedPlane.piece n P`: the copy of a closed half plane with the label `P`.

## Main results

* `PuncturedPlane.isCoveringMap`: it is a covering.
* `PuncturedPlane.parent_of_adjacent`: on every edge one copy is the parent of the other.
* `PuncturedPlane.exists_finset_pieces`: a compact space meets finitely many copies.
-/

open Filter Topology Set

namespace PuncturedPlane

/-- The plane without the points `0, …, n - 1`. -/
abbrev Points (n : ℕ) : Type := {z : ℂ // ∀ k < n, z ≠ (k : ℂ)}

variable {n : ℕ}

/-- The number of the points `0, …, n - 1` to the left of a real number. -/
noncomputable def strip (n : ℕ) (x : ℝ) : ℕ :=
  ((Finset.range n).filter fun k : ℕ => (k : ℝ) < x).card

/-- There are at most `n` punctures to the left. -/
theorem strip_le (n : ℕ) (x : ℝ) : strip n x ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)

/-- The puncture `k` is to the left of `x` exactly when `k < strip n x`. -/
theorem lt_strip_iff {x : ℝ} {k : ℕ} (hk : k < n) : k < strip n x ↔ (k : ℝ) < x := by
  constructor
  · intro h
    by_contra hx
    refine absurd h (not_lt.2 ?_)
    calc strip n x ≤ (Finset.range k).card := Finset.card_le_card fun l hl => by
          rw [Finset.mem_filter] at hl
          rw [Finset.mem_range]
          have : (l : ℝ) < k := hl.2.trans_le (not_lt.1 hx)
          exact_mod_cast this
      _ = k := Finset.card_range k
  · intro hx
    calc k + 1 = (Finset.range (k + 1)).card := (Finset.card_range _).symm
      _ ≤ strip n x := Finset.card_le_card fun l hl => by
          rw [Finset.mem_range, Nat.lt_succ_iff] at hl
          have : (l : ℝ) ≤ k := by exact_mod_cast hl
          exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), this.trans_lt hx⟩

/-- The interval of a real number is determined by its comparisons with the punctures. -/
theorem strip_eq_of_forall {x : ℝ} {j : ℕ} (hj : j ≤ n)
    (h : ∀ k < n, ((k : ℝ) < x ↔ k < j)) : strip n x = j := by
  refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
  · have hk : j < n := hlt.trans_le (strip_le n x)
    exact lt_irrefl _ ((h j hk).1 ((lt_strip_iff hk).1 hlt))
  · have hk : strip n x < n := hlt.trans_le hj
    exact lt_irrefl _ ((lt_strip_iff hk).2 ((h _ hk).2 hlt))

/-- Away from the punctures the number of punctures to the left is locally constant. -/
theorem eventually_strip_eq {x : ℝ} (h : ∀ k < n, x ≠ k) :
    ∀ᶠ y in 𝓝 x, strip n y = strip n x := by
  have hk : ∀ k ∈ Finset.range n, ∀ᶠ y in 𝓝 x, ((k : ℝ) < y ↔ k < strip n x) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rcases lt_or_gt_of_ne (h k hk) with hlt | hgt
    · filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
      exact iff_of_false (not_lt.2 (le_of_lt hy))
        (fun h' => absurd ((lt_strip_iff hk).1 h') (not_lt.2 hlt.le))
    · filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
      exact iff_of_true hy ((lt_strip_iff hk).2 hgt)
  filter_upwards [(Finset.eventually_all (Finset.range n)).2 hk] with y hy
  exact strip_eq_of_forall (strip_le n x) fun k hkn => hy k (Finset.mem_range.2 hkn)

/-- A point of the real axis that is not a puncture differs from all punctures. -/
theorem re_ne (z : Points n) (h : z.1.im = 0) : ∀ k < n, z.1.re ≠ k := fun k hk hre =>
  z.2 k hk (Complex.ext (by simpa using hre) (by simpa using h))

/-- Near a point of the real axis the interval of the real part is constant. -/
theorem eventually_strip_re_eq (z : Points n) (h : ∀ k < n, z.1.re ≠ k) :
    ∀ᶠ y : Points n in 𝓝 z, strip n y.1.re = strip n z.1.re :=
  (Complex.continuous_re.comp continuous_subtype_val).continuousAt.eventually
    (eventually_strip_eq h)

/-- The gluing letter of the `j`-th interval. -/
def letter (n : ℕ) : ℕ → FreeGroup (Fin n)
  | 0 => 1
  | i + 1 => if h : i < n then FreeGroup.of ⟨i, h⟩ else 1

/-- The correction of the upper sheet: trivial on the closed upper half plane and the letter of
the interval below it. -/
noncomputable def upperShift (z : Points n) : FreeGroup (Fin n) :=
  if 0 ≤ z.1.im then 1 else letter n (strip n z.1.re)

/-- The correction of the lower sheet: the letter of the interval on the closed upper half plane
and trivial below it. -/
noncomputable def lowerShift (z : Points n) : FreeGroup (Fin n) :=
  if 0 ≤ z.1.im then letter n (strip n z.1.re) else 1

/-- The two corrections multiply to the letter of the interval. -/
theorem upperShift_mul_lowerShift (z : Points n) :
    upperShift z * lowerShift z = letter n (strip n z.1.re) := by
  rw [upperShift, lowerShift]
  split_ifs <;> simp

/-- The cocycle of the covering: change of sheet when crossing the real axis. -/
noncomputable def cocycle (x y : Points n) : FreeGroup (Fin n) :=
  if 0 ≤ x.1.im then (if 0 ≤ y.1.im then 1 else letter n (strip n x.1.re))
  else (if 0 ≤ y.1.im then (letter n (strip n y.1.re))⁻¹ else 1)

/-- In one vertical strip the cocycle is the quotient of the upper corrections. -/
theorem cocycle_eq_of_strip {x y : Points n} (h : strip n x.1.re = strip n y.1.re) :
    cocycle x y = (upperShift x)⁻¹ * upperShift y := by
  rw [cocycle, upperShift, upperShift]
  split_ifs <;> simp [h]

/-- On one side of the real axis the cocycle is trivial. -/
theorem cocycle_eq_one {x y : Points n} (h : 0 ≤ x.1.im ↔ 0 ≤ y.1.im) : cocycle x y = 1 := by
  rw [cocycle]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (h.1 h1) h2
  · exact absurd (h.2 h3) h1
  · rfl

/-- Off the real axis the side is locally constant. -/
theorem eventually_side {x : Points n} (h : x.1.im ≠ 0) :
    ∀ᶠ y : Points n in 𝓝 x, (0 < y.1.im ↔ 0 < x.1.im) ∧ y.1.im ≠ 0 := by
  have hc : Continuous fun y : Points n => y.1.im :=
    Complex.continuous_im.comp continuous_subtype_val
  rcases lt_or_gt_of_ne h with hlt | hgt
  · filter_upwards [(isOpen_Iio.preimage hc).mem_nhds hlt] with y hy
    exact ⟨iff_of_false (not_lt.2 (le_of_lt hy)) (not_lt.2 hlt.le), ne_of_lt hy⟩
  · filter_upwards [(isOpen_Ioi.preimage hc).mem_nhds hgt] with y hy
    exact ⟨iff_of_true hy hgt, ne_of_gt hy⟩

/-- The cocycle is a local cocycle. -/
theorem isLocalCocycle : IsLocalCocycle (cocycle (n := n)) where
  self x := cocycle_eq_one Iff.rfl
  trans x := by
    by_cases h : x.1.im = 0
    · filter_upwards [(eventually_strip_re_eq x (re_ne x h)).eventually_nhds] with y hy
      have hxy := hy.self_of_nhds
      filter_upwards [hy] with z hz
      rw [cocycle_eq_of_strip hz.symm, cocycle_eq_of_strip hxy.symm,
        cocycle_eq_of_strip (hxy.trans hz.symm), mul_assoc, mul_inv_cancel_left]
    · filter_upwards [(eventually_side h).eventually_nhds] with y hy
      have hxy := hy.self_of_nhds
      filter_upwards [hy] with z hz
      have key : ∀ w : Points n, ((0 < w.1.im ↔ 0 < x.1.im) ∧ w.1.im ≠ 0) →
          (0 ≤ w.1.im ↔ 0 ≤ x.1.im) := fun w hw => by
        rw [le_iff_lt_or_eq, le_iff_lt_or_eq, or_iff_left (Ne.symm hw.2),
          or_iff_left (Ne.symm h)]
        exact hw.1
      rw [cocycle_eq_one (key z hz).symm, cocycle_eq_one (key y hxy).symm,
        cocycle_eq_one ((key y hxy).trans (key z hz).symm), mul_one]

/-- The covering space. -/
abbrev Cover (n : ℕ) : Type := IsLocalCocycle.Total (cocycle (n := n))

/-- The covering map. -/
theorem isCoveringMap : IsCoveringMap (IsLocalCocycle.Total.point : Cover n → Points n) :=
  isLocalCocycle.isCoveringMap

/-- The copy of a closed half plane with a label: `(true, g)` is the upper copy `g`, `(false, g)`
the lower copy `g`. -/
def piece (n : ℕ) (P : Bool × FreeGroup (Fin n)) : Set (Cover n) :=
  if P.1 then {e | 0 ≤ e.point.1.im ∧ e.value = P.2}
  else {e | e.point.1.im ≤ 0 ∧ e.value * lowerShift e.point = P.2}

/-- Membership of an upper copy. -/
theorem mem_piece_true {g : FreeGroup (Fin n)} {e : Cover n} :
    e ∈ piece n (true, g) ↔ 0 ≤ e.point.1.im ∧ e.value = g :=
  Iff.rfl

/-- Membership of a lower copy. -/
theorem mem_piece_false {g : FreeGroup (Fin n)} {e : Cover n} :
    e ∈ piece n (false, g) ↔ e.point.1.im ≤ 0 ∧ e.value * lowerShift e.point = g :=
  Iff.rfl

/-- The copies are closed. -/
theorem isClosed_piece (P : Bool × FreeGroup (Fin n)) : IsClosed (piece n P) := by
  refine isOpen_compl_iff.1 fun e he => ?_
  obtain ⟨b, g⟩ := P
  by_cases h : e.point.1.im = 0
  · filter_upwards [eventually_strip_re_eq e.point (re_ne e.point h)] with y hy
    cases b
    · rw [mem_compl_iff, mem_piece_false] at he ⊢
      rintro ⟨-, h2⟩
      refine he ⟨h.le, ?_⟩
      rw [← h2, cocycle_eq_of_strip hy.symm, upperShift, if_pos h.ge, inv_one, one_mul,
        mul_assoc, upperShift_mul_lowerShift, lowerShift, if_pos h.ge, hy]
    · rw [mem_compl_iff, mem_piece_true] at he ⊢
      rintro ⟨h1, h2⟩
      refine he ⟨h.ge, ?_⟩
      rw [← h2, cocycle_eq_one (iff_of_true h.ge h1), mul_one]
  · filter_upwards [eventually_side h] with y hy
    have hside : 0 ≤ e.point.1.im ↔ 0 ≤ y.1.im := by
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq, or_iff_left (Ne.symm hy.2), or_iff_left (Ne.symm h)]
      exact hy.1.symm
    cases b
    · rw [mem_compl_iff, mem_piece_false] at he ⊢
      rintro ⟨h1, h2⟩
      have hey : ¬ 0 ≤ y.1.im := not_le.2 (lt_of_le_of_ne h1 hy.2)
      refine he ⟨le_of_not_ge fun hh => hey (hside.1 hh), ?_⟩
      rw [← h2, cocycle_eq_one hside, mul_one, lowerShift, lowerShift, if_neg hey,
        if_neg fun hh => hey (hside.1 hh)]
    · rw [mem_compl_iff, mem_piece_true] at he ⊢
      rintro ⟨h1, h2⟩
      exact he ⟨hside.2 h1, by rw [← h2, cocycle_eq_one hside, mul_one]⟩

/-- An open set of the covering space lying in two adjacent copies around a point. -/
theorem exists_nhds_two_pieces (e : Cover n) : ∃ P Q : Bool × FreeGroup (Fin n),
    piece n P ∪ piece n Q ∈ 𝓝 e := by
  by_cases h : e.point.1.im = 0
  · set j := strip n e.point.1.re
    refine ⟨(true, e.value), (false, e.value * letter n j), mem_nhds_iff.2
      ⟨{e' | (∀ k < n, e'.point.1.re ≠ k) ∧ strip n e'.point.1.re = j ∧
        e'.value * (upperShift e'.point)⁻¹ = e.value}, ?_, ?_, ?_⟩⟩
    · rintro e' ⟨-, hj, hv⟩
      by_cases h0 : 0 ≤ e'.point.1.im
      · rw [upperShift, if_pos h0, inv_one, mul_one] at hv
        exact Or.inl ⟨h0, hv⟩
      · rw [upperShift, if_neg h0, hj] at hv
        refine Or.inr ⟨(not_le.1 h0).le, ?_⟩
        rw [lowerShift, if_neg h0, mul_one, ← hv, inv_mul_cancel_right]
    · rintro e' ⟨hne, hj, hv⟩
      have hopen : ∀ᶠ y : Points n in 𝓝 e'.point, ∀ k < n, y.1.re ≠ k := by
        have hk : ∀ k ∈ Finset.range n, ∀ᶠ y : Points n in 𝓝 e'.point, y.1.re ≠ k :=
          fun k hk => (Complex.continuous_re.comp continuous_subtype_val).continuousAt.eventually_ne
            (hne k (Finset.mem_range.1 hk))
        exact ((Finset.eventually_all _).2 hk).mono fun y hy k hkn => hy k (Finset.mem_range.2 hkn)
      filter_upwards [eventually_strip_re_eq e'.point hne, hopen] with y hy hyne
      refine ⟨hyne, hy.trans hj, ?_⟩
      rw [cocycle_eq_of_strip hy.symm]
      simpa [mul_assoc] using hv
    · exact ⟨re_ne _ h, rfl, by rw [upperShift, if_pos h.ge, inv_one, mul_one]⟩
  · refine ⟨(decide (0 < e.point.1.im), e.value), (decide (0 < e.point.1.im), e.value),
      mem_nhds_iff.2 ⟨{e' | (0 < e'.point.1.im ↔ 0 < e.point.1.im) ∧ e'.point.1.im ≠ 0 ∧
        e'.value = e.value}, ?_, ?_, Iff.rfl, h, rfl⟩⟩
    · rintro e' ⟨hs, hne, hv⟩
      left
      by_cases hp : 0 < e.point.1.im
      · rw [decide_eq_true hp]
        exact ⟨(hs.2 hp).le, hv⟩
      · rw [decide_eq_false hp]
        have hneg : e'.point.1.im < 0 := lt_of_le_of_ne (not_lt.1 fun hh => hp (hs.1 hh)) hne
        exact ⟨hneg.le, by rw [lowerShift, if_neg (not_le.2 hneg), mul_one, hv]⟩
    · rintro e' ⟨hs, hne, hv⟩
      filter_upwards [eventually_side hne] with y hy
      refine ⟨hy.1.trans hs, hy.2, ?_⟩
      rw [cocycle_eq_one, mul_one, hv]
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq, or_iff_left (Ne.symm hy.2),
        or_iff_left (Ne.symm hne)]
      exact hy.1.symm

/-- A compact space meets only finitely many copies, in the sense that finitely many of them
cover its image. -/
theorem exists_finset_pieces {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : C(K, Cover n)) :
    ∃ S : Finset (Bool × FreeGroup (Fin n)), ∀ a, ∃ P ∈ S, f a ∈ piece n P := by
  classical
  choose P Q hPQ using fun a => exists_nhds_two_pieces (f a)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover'
    (fun a (_ : a ∈ (univ : Set K)) => f ⁻¹' (piece n (P a) ∪ piece n (Q a)))
    fun a _ => f.continuous.continuousAt.preimage_mem_nhds (hPQ a)
  refine ⟨t.image (fun a => P a.1) ∪ t.image (fun a => Q a.1), fun a => ?_⟩
  obtain ⟨b, hb, hab⟩ := mem_iUnion₂.1 (ht (mem_univ a))
  rcases hab with hab | hab
  · exact ⟨P b.1, Finset.mem_union_left _ (Finset.mem_image_of_mem (fun a => P a.1) hb), hab⟩
  · exact ⟨Q b.1, Finset.mem_union_right _ (Finset.mem_image_of_mem (fun a => Q a.1) hb), hab⟩

/-- A point in two different copies lies on the real axis, and the copies are adjacent along its
interval. -/
theorem eq_or_adjacent {e : Cover n} {P Q : Bool × FreeGroup (Fin n)} (hP : e ∈ piece n P)
    (hQ : e ∈ piece n Q) : P = Q ∨ (e.point.1.im = 0 ∧ ∃ g,
      ((P = (true, g) ∧ Q = (false, g * letter n (strip n e.point.1.re))) ∨
        (Q = (true, g) ∧ P = (false, g * letter n (strip n e.point.1.re))))) := by
  obtain ⟨b, g⟩ := P
  obtain ⟨c, h⟩ := Q
  cases b <;> cases c
  · left
    rw [(mem_piece_false.1 hP).2.symm, (mem_piece_false.1 hQ).2]
  · obtain ⟨h1, h2⟩ := mem_piece_false.1 hP
    obtain ⟨h3, h4⟩ := mem_piece_true.1 hQ
    rw [lowerShift, if_pos h3, h4] at h2
    exact Or.inr ⟨le_antisymm h1 h3, h, Or.inr ⟨rfl, by rw [h2]⟩⟩
  · obtain ⟨h1, h2⟩ := mem_piece_true.1 hP
    obtain ⟨h3, h4⟩ := mem_piece_false.1 hQ
    rw [lowerShift, if_pos h1, h2] at h4
    exact Or.inr ⟨le_antisymm h3 h1, g, Or.inl ⟨rfl, by rw [h4]⟩⟩
  · left
    rw [(mem_piece_true.1 hP).2.symm, (mem_piece_true.1 hQ).2]

/-! ### The tree of the copies -/

/-- The height of a copy: twice the length of its label, one more when the copy is the outer one
of the two with the same label. -/
def height : Bool × FreeGroup (Fin n) → ℕ
  | (true, g) =>
    2 * g.toWord.length + if g.toWord.getLast?.map Prod.snd = some true then 1 else 0
  | (false, g) =>
    2 * g.toWord.length + if g.toWord.getLast?.map Prod.snd = some true then 0 else 1

/-- The parent of a copy with the index of the interval along which they meet; the root, the upper
copy `1`, is given itself. -/
def parent : Bool × FreeGroup (Fin n) → (Bool × FreeGroup (Fin n)) × ℕ
  | (true, g) =>
    match g.toWord.getLast? with
    | some (i, false) => ((false, g * FreeGroup.of i), i.val + 1)
    | some (_, true) => ((false, g), 0)
    | none => ((true, g), 0)
  | (false, g) =>
    match g.toWord.getLast? with
    | some (i, true) => ((true, g * (FreeGroup.of i)⁻¹), i.val + 1)
    | _ => ((true, g), 0)

/-- Cancelling the last letter of a reduced word shortens it. -/
theorem length_mul_cancel {g : FreeGroup (Fin n)} {i : Fin n} {b : Bool}
    (h : g.toWord.getLast? = some (i, b)) :
    (g * FreeGroup.mk [(i, !b)]).toWord.length + 1 ≤ g.toWord.length := by
  obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.1 h
  have hg : g = FreeGroup.mk (l ++ [(i, b)]) := by rw [← hl, FreeGroup.mk_toWord]
  have : g * FreeGroup.mk [(i, !b)] = FreeGroup.mk l := by
    rw [hg, FreeGroup.mul_mk, List.append_assoc]
    exact Quot.sound (by simpa using @FreeGroup.Red.Step.not _ l [] i b)
  rw [this, hl, FreeGroup.toWord_mk, List.length_append]
  exact Nat.succ_le_succ FreeGroup.reduce.red.length_le

/-- Multiplying by a letter that does not cancel appends it. -/
theorem toWord_mul_append {g : FreeGroup (Fin n)} {i : Fin n}
    (h : g.toWord.getLast? ≠ some (i, false)) :
    (g * FreeGroup.of i).toWord = g.toWord ++ [(i, true)] := by
  rw [FreeGroup.toWord_mul, FreeGroup.toWord_of]
  refine FreeGroup.IsReduced.reduce_eq ?_
  refine List.isChain_append.2 ⟨FreeGroup.isReduced_toWord, List.isChain_singleton _, ?_⟩
  rintro ⟨j, b⟩ hx y hy hxy
  obtain rfl : y = (i, true) := by simpa [eq_comm] using hy
  cases b
  · exact absurd (by simpa [show j = i from hxy] using hx) h
  · rfl

/-- Every copy other than the root is higher than its parent. -/
theorem height_parent_lt {P : Bool × FreeGroup (Fin n)} (hP : P ≠ (true, 1)) :
    height (parent P).1 < height P := by
  obtain ⟨b, g⟩ := P
  rcases hlast : g.toWord.getLast? with - | ⟨i, c⟩
  · cases b
    · simp [parent, height, hlast]
    · rw [List.getLast?_eq_none_iff, FreeGroup.toWord_eq_nil_iff] at hlast
      exact absurd (by rw [hlast]) hP
  · have hlen := length_mul_cancel hlast
    cases b <;> cases c <;> simp only [parent, height, hlast, Option.map_some, reduceIte,
      Option.some.injEq, Bool.false_eq_true]
    · omega
    · rw [show (FreeGroup.of i)⁻¹ = FreeGroup.mk [(i, false)] from rfl]
      simp only [Bool.not_true] at hlen
      split_ifs <;> omega
    · rw [show FreeGroup.of i = FreeGroup.mk [(i, true)] from rfl]
      simp only [Bool.not_false] at hlen
      split_ifs <;> omega
    · omega

/-- On every edge one copy is the parent of the other, with the interval of the edge. -/
theorem parent_of_adjacent (g : FreeGroup (Fin n)) {j : ℕ} (hj : j ≤ n) :
    parent (true, g) = ((false, g * letter n j), j) ∧ (true, g) ≠ (true, (1 : FreeGroup (Fin n))) ∨
      parent (false, g * letter n j) = ((true, g), j) := by
  cases j with
  | zero =>
    simp only [letter, mul_one]
    rcases hlast : g.toWord.getLast? with - | ⟨i, c⟩
    · exact Or.inr (by simp [parent, hlast])
    · cases c
      · exact Or.inr (by simp [parent, hlast])
      · refine Or.inl ⟨by simp [parent, hlast], fun h => ?_⟩
        rw [Prod.mk.injEq] at h
        simp [h.2] at hlast
  | succ i =>
    simp only [letter, dif_pos (show i < n by omega)]
    by_cases hlast : g.toWord.getLast? = some (⟨i, by omega⟩, false)
    · refine Or.inl ⟨by simp [parent, hlast], fun h => ?_⟩
      rw [Prod.mk.injEq] at h
      simp [h.2] at hlast
    · refine Or.inr ?_
      simp only [parent, toWord_mul_append hlast, List.getLast?_append, List.getLast?_singleton,
        Option.some_or, mul_inv_cancel_right]

end PuncturedPlane
