/-
Matching the points of two plane curves that are read as the same word from top to bottom.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Turns
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Matching two plane curves row by row

Two plane curves whose turning points correspond, in the order of their heights, with the same
numbers of points on their left, have equally many points on corresponding heights. The points of
one are matched with those of the other so that the numbers of points on their left agree. This
matching is smooth in the coordinates of the curves.
-/

open Set Filter TangleB
open scoped Topology

namespace ComparisonTheorems.AnnularIsotopy

/-- The number of points of the curve `X` on the left of `z` at its height. -/
noncomputable def rank (X : Set ℂ) (z : ℂ) : ℕ :=
  (row X z.im ∩ Iio z.re).ncard

/-- In a finite set of numbers every rank below the number of elements occurs. -/
theorem exists_mem_ncard_inter_Iio {S : Set ℝ} (hS : S.Finite) {k : ℕ} (hk : k < S.ncard) :
    ∃ x ∈ S, (S ∩ Iio x).ncard = k := by
  have hlt : ∀ x ∈ S, (S ∩ Iio x).ncard < S.ncard := fun x hx =>
    ncard_lt_ncard (inter_subset_left.ssubset_of_mem_notMem hx fun h => lt_irrefl x h.2) hS
  have hmono : ∀ x ∈ S, ∀ x' ∈ S, x < x' → (S ∩ Iio x).ncard < (S ∩ Iio x').ncard :=
    fun x hx x' _ hxx' => ncard_lt_ncard
      ((inter_subset_inter_right S (Iio_subset_Iio hxx'.le)).ssubset_of_mem_notMem ⟨hx, hxx'⟩
        fun h => lt_irrefl x h.2) (hS.inter_of_left _)
  have hinj : ∀ x ∈ hS.toFinset, ∀ x' ∈ hS.toFinset,
      (S ∩ Iio x).ncard = (S ∩ Iio x').ncard → x = x' := fun x hx x' hx' h => by
    rw [Finite.mem_toFinset] at hx hx'
    rcases lt_trichotomy x x' with h1 | h1 | h1
    · exact absurd h (hmono x hx x' hx' h1).ne
    · exact h1
    · exact absurd h (hmono x' hx' x hx h1).ne'
  have hcard : hS.toFinset.card = S.ncard := (ncard_eq_toFinset_card S hS).symm
  obtain ⟨x, hx, h⟩ := Finset.surjOn_of_injOn_of_card_le (s := hS.toFinset)
    (t := Finset.range S.ncard) (fun x => (S ∩ Iio x).ncard)
    (fun x hx => by simpa using hlt x (by simpa using hx)) (fun x hx x' hx' h => hinj x hx x' hx' h)
    (by simp [hcard]) (by simpa using hk)
  exact ⟨x, by simpa using hx, h⟩

/-- The curve `X` has the turning points `q i`, at different heights, where it is a parabola in the
coordinate `a i` on the horizontal axis; elsewhere it is a graph over the vertical axis. -/
structure IsDrawn {ι : Type*} (X : Set ℂ) (q : ι → ℂ) (s : ι → ℝ) (a : ι → ℝ → ℝ) : Prop where
  isClosed : IsClosed X
  exists_bounds : ∃ l r, ∀ z ∈ X, l < z.re ∧ z.re < r
  ne_zero : ∀ i, s i ≠ 0
  isParabolaAt : ∀ i, IsParabolaAt X (q i) (s i) (a i)
  injective : Function.Injective fun i => (q i).im
  exists_isUprightAt : ∀ z ∈ X, (∀ i, z ≠ q i) → ∃ g, IsUprightAt X z g

namespace IsDrawn

variable {ι : Type*} {X : Set ℂ} {q : ι → ℂ} {s : ι → ℝ} {a : ι → ℝ → ℝ}

/-- The turning points are on the curve. -/
theorem mem (h : IsDrawn X q s a) (i : ι) : q i ∈ X :=
  (h.isParabolaAt i).2.2.self_of_nhds.2 (by simp [(h.isParabolaAt i).2.1])

/-- Near a height without turning point on the left of a moving point that no point of the curve
passes, the number of points of the curve on its left is constant. -/
theorem eventually_ncard (h : IsDrawn X q s a) {y₀ : ℝ} {m : ℝ → ℝ} (hm : ContinuousAt m y₀)
    (hq : ∀ i, (q i).im = y₀ → m y₀ ≤ (q i).re)
    (hleft : ∀ᶠ p : ℝ × ℝ in 𝓝 (y₀, m y₀), p.2 < m p.1 → p.2 ∉ row X p.1) :
    ∀ᶠ y in 𝓝 y₀, (row X y ∩ Iio (m y)).Finite ∧
      (row X y ∩ Iio (m y)).ncard = (row X y₀ ∩ Iio (m y₀)).ncard := by
  obtain ⟨l, r, hlr⟩ := h.exists_bounds
  refine eventually_ncard_row_Iio h.isClosed (fun z hz => (hlr z hz).1) hm (fun x hx hxm => ?_)
    hleft
  refine h.exists_isUprightAt _ hx fun i hi => ?_
  have := hq i (by rw [← hi])
  rw [← hi] at this
  exact absurd hxm (not_lt.2 this)

/-- Near the height of a turning point on the left of a moving point that no point of the curve
passes, the number of points of the curve on its left changes as for a parabola. -/
theorem eventually_ncard_add_one (h : IsDrawn X q s a) (i : ι) {m : ℝ → ℝ}
    (hm : ContinuousAt m (q i).im) (hqm : (q i).re < m (q i).im)
    (hleft : ∀ᶠ p : ℝ × ℝ in 𝓝 ((q i).im, m (q i).im), p.2 < m p.1 → p.2 ∉ row X p.1) :
    ∀ᶠ y in 𝓝 (q i).im, (row X y ∩ Iio (m y)).Finite ∧ (row X y ∩ Iio (m y)).ncard + 1 =
      (row X (q i).im ∩ Iio (m (q i).im)).ncard + turnCount ((y - (q i).im) / s i) := by
  obtain ⟨l, r, hlr⟩ := h.exists_bounds
  refine (h.isParabolaAt i).eventually_ncard_row_Iio h.isClosed (h.ne_zero i)
    (fun z hz => (hlr z hz).1) hm hqm (fun x hx _ hne => ?_) hleft
  refine h.exists_isUprightAt _ hx fun j hj => hne ?_
  have hij : j = i := h.injective (by simp only [← hj])
  rw [← hij, ← hj]

/-- Far to the right of the curve no point of it is passed, and its rows are on the left. -/
theorem exists_right (h : IsDrawn X q s a) : ∃ r, (∀ i, (q i).re < r) ∧
    (∀ y, row X y ∩ Iio r = row X y) ∧
    ∀ y, ∀ᶠ p : ℝ × ℝ in 𝓝 (y, r), p.2 < r → p.2 ∉ row X p.1 := by
  obtain ⟨l, r, hlr⟩ := h.exists_bounds
  refine ⟨r, fun i => (hlr _ (h.mem i)).2, fun y => inter_eq_left.2 fun x hx => (hlr _ hx).2,
    fun y => ?_⟩
  have h1 : (⟨r, y⟩ : ℂ) ∉ X := fun h => lt_irrefl r (hlr _ h).2
  filter_upwards [eventually_mk_swap (h.isClosed.isOpen_compl.mem_nhds h1)] with p hp _
  exact hp

/-- Near a height without turning point all rows have equally many points. -/
theorem eventually_ncard_row (h : IsDrawn X q s a) {y₀ : ℝ} (hq : ∀ i, (q i).im ≠ y₀) :
    ∀ᶠ y in 𝓝 y₀, (row X y).ncard = (row X y₀).ncard := by
  obtain ⟨r, -, hrow, hr⟩ := h.exists_right
  have h1 := h.eventually_ncard (y₀ := y₀) (m := fun _ => r) continuousAt_const
    (fun i hi => absurd hi (hq i)) (hr _)
  simp only [hrow] at h1
  exact h1.mono fun y hy => hy.2

/-- Near the height of a turning point the number of points in a row changes as for a parabola. -/
theorem eventually_ncard_row_add_one (h : IsDrawn X q s a) (i : ι) :
    ∀ᶠ y in 𝓝 (q i).im, (row X y).ncard + 1 =
      (row X (q i).im).ncard + turnCount ((y - (q i).im) / s i) := by
  obtain ⟨r, hqr, hrow, hr⟩ := h.exists_right
  have h1 := h.eventually_ncard_add_one i (m := fun _ => r) continuousAt_const (hqr i) (hr _)
  simp only [hrow] at h1
  exact h1.mono fun y hy => hy.2

/-- Near a turning point the number of points on the left is constant on the left branch and one
more on the right branch. -/
theorem eventually_rank (h : IsDrawn X q s a) (i : ι) :
    ∀ᶠ z in 𝓝 (q i), z ∈ X → rank X z = rank X (q i) + if (q i).re < z.re then 1 else 0 := by
  obtain ⟨l, r, hlr⟩ := h.exists_bounds
  have h1 := (h.isParabolaAt i).eventually_ncard_row_Iio_re h.isClosed (h.ne_zero i)
    (fun z hz => (hlr z hz).1) fun x hx hxq => h.exists_isUprightAt _ hx fun j hj => by
      have hij : j = i := h.injective (by simp only [← hj])
      rw [← hij, ← hj] at hxq
      exact lt_irrefl _ hxq
  filter_upwards [h1] with z hz hzX
  exact (hz hzX).2

/-- The rows of the curve are finite. -/
theorem finite_row (h : IsDrawn X q s a) (y : ℝ) : (row X y).Finite := by
  obtain ⟨l, r, hlr⟩ := h.exists_bounds
  refine (finite_row_inter h.isClosed (isCompact_Icc (a := l) (b := r)) fun x _ hx => ?_).subset
    fun x hx => ⟨hx, (hlr _ hx).1.le, (hlr _ hx).2.le⟩
  by_cases hq : ∃ i, (⟨x, y⟩ : ℂ) = q i
  · obtain ⟨i, hi⟩ := hq
    have h1 := (h.isParabolaAt i).eventually_eq (h.ne_zero i)
    rwa [← hi] at h1
  · obtain ⟨g, -, hgx, hg⟩ := h.exists_isUprightAt _ hx fun i hi => hq ⟨i, hi⟩
    have h1 := (Continuous.prodMk_right y).continuousAt.eventually (eventually_mk_swap hg)
    filter_upwards [h1] with x' h1 hx'
    exact (h1.1 hx').trans hgx

/-- Points further to the right have more points on their left. -/
theorem rank_lt_rank (h : IsDrawn X q s a) {z w : ℂ} (hz : z ∈ X) (him : z.im = w.im)
    (hre : z.re < w.re) : rank X z < rank X w := by
  rw [rank, rank, ← him]
  exact ncard_lt_ncard ((inter_subset_inter_right _ (Iio_subset_Iio hre.le)).ssubset_of_mem_notMem
    ⟨hz, hre⟩ fun h => lt_irrefl z.re h.2) ((h.finite_row _).inter_of_left _)

/-- A point of the curve is determined by its height and the number of points on its left. -/
theorem eq_of_rank_eq (h : IsDrawn X q s a) {z w : ℂ} (hz : z ∈ X) (hw : w ∈ X) (him : z.im = w.im)
    (hr : rank X z = rank X w) : z = w := by
  rcases lt_trichotomy z.re w.re with h1 | h1 | h1
  · exact absurd hr (h.rank_lt_rank hz him h1).ne
  · exact Complex.ext h1 him
  · exact absurd hr (h.rank_lt_rank hw him.symm h1).ne'

end IsDrawn

/-- The turning points of the drawn curves `X` and `X'` correspond: `φ` carries the heights of one
curve to those of the other, as a translation near the heights of turning points, corresponding
turning points open in the same direction and have the same number of points on their left, and
some two corresponding rows have equally many points. -/
structure IsMatched {ι : Type*} (X X' : Set ℂ) (φ : ℝ → ℝ) (q q' : ι → ℂ) (s : ι → ℝ)
    (a a' : ι → ℝ → ℝ) : Prop where
  fst : IsDrawn X q s a
  snd : IsDrawn X' q' s a'
  isIncrDiffeo : IsIncrDiffeo φ
  eventually_eq : ∀ i, ∀ᶠ y in 𝓝 (q i).im, φ y = (q' i).im + (y - (q i).im)
  rank_eq : ∀ i, rank X (q i) = rank X' (q' i)
  exists_ncard_eq : ∃ y, (row X y).ncard = (row X' (φ y)).ncard

namespace IsMatched

variable {ι : Type*} {X X' : Set ℂ} {φ : ℝ → ℝ} {q q' : ι → ℂ} {s : ι → ℝ} {a a' : ι → ℝ → ℝ}

/-- Turning points have corresponding heights. -/
theorem apply_im (h : IsMatched X X' φ q q' s a a') (i : ι) : φ (q i).im = (q' i).im := by
  simpa using (h.eventually_eq i).self_of_nhds

/-- Corresponding rows have equally many points. -/
theorem ncard_row_eq (h : IsMatched X X' φ q q' s a a') (y : ℝ) :
    (row X y).ncard = (row X' (φ y)).ncard := by
  have hφ : Continuous φ := h.isIncrDiffeo.contDiff.continuous
  let D : ℝ → ℤ := fun y => (row X y).ncard - (row X' (φ y)).ncard
  have hD : IsLocallyConstant D := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y₀
    by_cases hq : ∃ i, (q i).im = y₀
    · obtain ⟨i, rfl⟩ := hq
      have h2 := h.snd.eventually_ncard_row_add_one i
      rw [← h.apply_im i] at h2
      filter_upwards [h.fst.eventually_ncard_row_add_one i, hφ.continuousAt.eventually h2,
        h.eventually_eq i] with y h1 h2 h3
      have h4 : φ y - φ (q i).im = y - (q i).im := by
        rw [h3, h.apply_im]
        ring
      rw [h4] at h2
      simp only [D]
      omega
    · have h2 := h.snd.eventually_ncard_row (y₀ := φ y₀) fun i hi =>
        hq ⟨i, h.isIncrDiffeo.strictMono.injective ((h.apply_im i).trans hi)⟩
      filter_upwards [h.fst.eventually_ncard_row fun i hi => hq ⟨i, hi⟩,
        hφ.continuousAt.eventually h2] with y h1 h2
      simp only [D, h1, h2]
  obtain ⟨y₀, hy₀⟩ := h.exists_ncard_eq
  have h1 : D y = D y₀ := hD.apply_eq_of_preconnectedSpace y y₀
  simp only [D, hy₀, sub_self] at h1
  exact_mod_cast sub_eq_zero.1 h1

/-- Every point of the first curve has a partner on the second one, at the corresponding height and
with the same number of points on its left. -/
theorem exists_partner (h : IsMatched X X' φ q q' s a a') {z : ℂ} (hz : z ∈ X) :
    ∃ w ∈ X', w.im = φ z.im ∧ rank X' w = rank X z := by
  have h1 : rank X z < (row X' (φ z.im)).ncard := by
    rw [← h.ncard_row_eq]
    exact ncard_lt_ncard (inter_subset_left.ssubset_of_mem_notMem (a := z.re) hz
      fun h => lt_irrefl z.re h.2) (h.fst.finite_row _)
  obtain ⟨x, hx, hk⟩ := exists_mem_ncard_inter_Iio (h.snd.finite_row _) h1
  exact ⟨⟨x, φ z.im⟩, hx, rfl, hk⟩

/-- Every point of the second curve is the partner of a point of the first one. -/
theorem exists_partner' (h : IsMatched X X' φ q q' s a a') {w : ℂ} (hw : w ∈ X') :
    ∃ z ∈ X, w.im = φ z.im ∧ rank X' w = rank X z := by
  obtain ⟨y, hy⟩ := h.isIncrDiffeo.surjective w.im
  have h1 : rank X' w < (row X y).ncard := by
    rw [h.ncard_row_eq, hy]
    exact ncard_lt_ncard (inter_subset_left.ssubset_of_mem_notMem (a := w.re) hw
      fun h => lt_irrefl w.re h.2) (h.snd.finite_row _)
  obtain ⟨x, hx, hk⟩ := exists_mem_ncard_inter_Iio (h.fst.finite_row _) h1
  exact ⟨⟨x, y⟩, hx, hy.symm, hk.symm⟩

/-- Partners are on the same side of corresponding turning points. -/
theorem re_lt_iff (h : IsMatched X X' φ q q' s a a') {z w z' w' : ℂ} (hz : z ∈ X) (hw : w ∈ X)
    (hz' : z' ∈ X') (hw' : w' ∈ X') (him : z.im = w.im) (hiz : z'.im = φ z.im)
    (hiw : w'.im = φ w.im) (hrz : rank X' z' = rank X z) (hrw : rank X' w' = rank X w) :
    z.re < w.re ↔ z'.re < w'.re := by
  have him' : z'.im = w'.im := by rw [hiz, hiw, him]
  constructor <;> intro hlt <;> by_contra hcon <;> rw [not_lt] at hcon
  · have h1 := h.fst.rank_lt_rank hz him hlt
    rcases hcon.lt_or_eq with h2 | h2
    · have := h.snd.rank_lt_rank hw' him'.symm h2
      omega
    · have : w' = z' := Complex.ext h2 him'.symm
      rw [this] at hrw
      omega
  · have h1 := h.snd.rank_lt_rank hz' him' hlt
    rcases hcon.lt_or_eq with h2 | h2
    · have := h.fst.rank_lt_rank hw him.symm h2
      omega
    · have : w = z := Complex.ext h2 him.symm
      rw [this] at hrw
      omega

/-- No point of a graph over the vertical axis passes the point of the graph on its left. -/
theorem _root_.ComparisonTheorems.AnnularIsotopy.IsUprightAt.eventually_notMem_row {X : Set ℂ} {z : ℂ}
    {g : ℝ → ℝ} (hg : IsUprightAt X z g) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (z.im, g z.im), p.2 < g p.1 → p.2 ∉ row X p.1 := by
  rw [hg.2.1]
  filter_upwards [eventually_mk_swap (x := z.re) (y := z.im) hg.2.2] with p hp hlt hmem
  exact hlt.ne (hp.1 hmem)

/-- **Partners near a graph.** Near a point `z₀` where the first curve is the graph of `g`, and the
second one is the graph of `g'` near the partner `w₀` of `z₀`, the point of the second graph at the
height that corresponds to that of a point of the first graph is its partner. -/
theorem eventually_rank_eq_of_isUprightAt (h : IsMatched X X' φ q q' s a a') {z₀ w₀ : ℂ}
    (hz : z₀ ∈ X) (hw : w₀ ∈ X') (him : w₀.im = φ z₀.im)
    (hrank : rank X' w₀ = rank X z₀) {g g' : ℝ → ℝ} (hg : IsUprightAt X z₀ g)
    (hg' : IsUprightAt X' w₀ g') :
    ∀ᶠ z in 𝓝 z₀, z ∈ X → (⟨g' (φ z.im), φ z.im⟩ : ℂ) ∈ X' ∧
      rank X' ⟨g' (φ z.im), φ z.im⟩ = rank X z := by
  have hφ : Continuous φ := h.isIncrDiffeo.contDiff.continuous
  -- the point of the second graph lies on the second curve
  have hmem : ∀ᶠ z in 𝓝 z₀, (⟨g' (φ z.im), φ z.im⟩ : ℂ) ∈ X' := by
    have h1 : ContinuousAt (fun z : ℂ => g' (φ z.im)) z₀ := by
      have h2 : ContinuousAt (fun z : ℂ => φ z.im) z₀ :=
        (hφ.comp Complex.continuous_im).continuousAt
      exact ContinuousAt.comp (g := g') (by rw [← him]; exact hg'.1) h2
    have h2 : ContinuousAt (fun z : ℂ => (⟨g' (φ z.im), φ z.im⟩ : ℂ)) z₀ :=
      continuous_mk_swap.continuousAt.comp
        (((hφ.comp Complex.continuous_im).continuousAt (x := z₀)).prodMk h1)
    have h3 : (⟨g' (φ z₀.im), φ z₀.im⟩ : ℂ) = w₀ := by
      rw [← him, hg'.2.1]
    have h4 := hg'.2.2
    rw [← h3] at h4
    filter_upwards [h2.eventually h4] with z hz
    exact hz.2 rfl
  -- the numbers of points on the left agree
  have key : ∀ᶠ y in 𝓝 z₀.im, (row X' (φ y) ∩ Iio (g' (φ y))).ncard =
      (row X y ∩ Iio (g y)).ncard := by
    have hm' : ContinuousAt g' (φ z₀.im) := him ▸ hg'.1
    have hleft' := hg'.eventually_notMem_row
    rw [him] at hleft'
    have hgw : g' (φ z₀.im) = w₀.re := him ▸ hg'.2.1
    have h0 : (row X' (φ z₀.im) ∩ Iio (g' (φ z₀.im))).ncard =
        (row X z₀.im ∩ Iio (g z₀.im)).ncard := by
      rw [hgw, hg.2.1, ← him]
      exact hrank
    by_cases hq : ∃ i, (q i).im = z₀.im ∧ (q i).re < z₀.re
    · obtain ⟨i, hi, hlt⟩ := hq
      have hlt' : (q' i).re < w₀.re :=
        (h.re_lt_iff (h.fst.mem i) hz (h.snd.mem i) hw hi (h.apply_im i).symm him
          (h.rank_eq i).symm hrank).1 hlt
      have h1 := h.fst.eventually_ncard_add_one i (m := g) (hi ▸ hg.1)
        (by rw [hi, hg.2.1]; exact hlt) (by rw [hi]; exact hg.eventually_notMem_row)
      have hi' : (q' i).im = φ z₀.im := by rw [← h.apply_im, hi]
      have h2 := h.snd.eventually_ncard_add_one i (m := g') (hi' ▸ hm')
        (by rw [hi', hgw]; exact hlt') (by rw [hi']; exact hleft')
      rw [hi] at h1
      rw [hi'] at h2
      have h3 := h.eventually_eq i
      rw [hi, hi'] at h3
      filter_upwards [h1, hφ.continuousAt.eventually h2, h3] with y h1 h2 h3
      have h4 : φ y - φ z₀.im = y - z₀.im := by
        rw [h3]
        ring
      rw [h4, h0] at h2
      omega
    · have h1 := h.fst.eventually_ncard (m := g) hg.1 (fun i hi => by
        rw [hg.2.1]
        exact not_lt.1 fun hlt => hq ⟨i, hi, hlt⟩) hg.eventually_notMem_row
      have h2 := h.snd.eventually_ncard (m := g') hm' (fun i hi => by
        have hi' : (q i).im = z₀.im :=
          h.isIncrDiffeo.strictMono.injective ((h.apply_im i).trans hi)
        rw [hgw]
        refine not_lt.1 fun hlt => hq ⟨i, hi', ?_⟩
        exact (h.re_lt_iff (h.fst.mem i) hz (h.snd.mem i) hw hi' (h.apply_im i).symm him
          (h.rank_eq i).symm hrank).2 hlt) hleft'
      filter_upwards [h1, hφ.continuousAt.eventually h2] with y h1 h2
      rw [h1.2, h2.2, h0]
  filter_upwards [hmem, hg.2.2, Complex.continuous_im.continuousAt.eventually key] with z h1 h2 h3
    hz
  refine ⟨h1, ?_⟩
  rw [rank, rank, h2.1 hz]
  exact h3

/-- **Partners near a turning point.** Near corresponding turning points the partner of a point of
the first parabola is the point of the second one with the same coordinate. -/
theorem eventually_rank_eq_of_isParabolaAt (h : IsMatched X X' φ q q' s a a') (i : ι) :
    ∀ᶠ z in 𝓝 (q i), z ∈ X → (⟨Function.invFun (a' i) (a i z.re), φ z.im⟩ : ℂ) ∈ X' ∧
      rank X' ⟨Function.invFun (a' i) (a i z.re), φ z.im⟩ = rank X z := by
  have hφ : Continuous φ := h.isIncrDiffeo.contDiff.continuous
  have ha := (h.fst.isParabolaAt i).1
  have ha' := (h.snd.isParabolaAt i).1
  have hcont : ContinuousAt
      (fun z : ℂ => (⟨Function.invFun (a' i) (a i z.re), φ z.im⟩ : ℂ)) (q i) :=
    continuous_mk_swap.continuousAt.comp
      ((hφ.comp Complex.continuous_im).continuousAt.prodMk
        ((ha'.invFun.contDiff.continuous.comp
          (ha.contDiff.continuous.comp Complex.continuous_re)).continuousAt))
  have hval : (⟨Function.invFun (a' i) (a i (q i).re), φ (q i).im⟩ : ℂ) = q' i := by
    refine Complex.ext ?_ (h.apply_im i)
    have h1 := ha'.invFun_apply (q' i).re
    rw [(h.snd.isParabolaAt i).2.1] at h1
    rwa [(h.fst.isParabolaAt i).2.1]
  have ht : Tendsto (fun z : ℂ => (⟨Function.invFun (a' i) (a i z.re), φ z.im⟩ : ℂ)) (𝓝 (q i))
      (𝓝 (q' i)) := hval ▸ hcont.tendsto
  filter_upwards [ht.eventually (h.snd.isParabolaAt i).2.2, ht.eventually (h.snd.eventually_rank i),
    (h.fst.isParabolaAt i).2.2, h.fst.eventually_rank i,
    Complex.continuous_im.continuousAt.eventually (h.eventually_eq i)] with z h1 h2 h3 h4 h5 hz
  have h6 : (⟨Function.invFun (a' i) (a i z.re), φ z.im⟩ : ℂ) ∈ X' := by
    refine h1.2 ?_
    rw [ha'.apply_invFun, h5, h3.1 hz]
    ring
  refine ⟨h6, ?_⟩
  have h7 : (q' i).re < Function.invFun (a' i) (a i z.re) ↔ (q i).re < z.re := by
    rw [← ha'.strictMono.lt_iff_lt, ha'.apply_invFun, (h.snd.isParabolaAt i).2.1,
      ← (h.fst.isParabolaAt i).2.1, ha.strictMono.lt_iff_lt]
  rw [h2 h6, h4 hz, h.rank_eq]
  simp only [h7]

end IsMatched

end ComparisonTheorems.AnnularIsotopy
