/-
Columns in the coordinates of a frame, and their deformations to one of them.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.CubeModel
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.ColumnCoords
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Columns in the coordinates of a frame

A column is a curve `(η, slot · g, g)` which comes down the vertical line over the origin and goes
on, rising over the segment, to its slot, with a framing which leans to its side.  Such columns
make a convex family once their framings are turned to a standard one: so every column may be
deformed into every other one with the same beginning whose profile rises strictly after it.

## Main definitions

* `DefectTQFT.FRS.columnPath`: the curve of a column.
* `DefectTQFT.FRS.viewerVec κ η`: the direction of the cube towards the viewer on the verticals.
* `DefectTQFT.FRS.IsModelColumn`: columns; `DefectTQFT.FRS.IsTargetColumn`: those with a rising
  profile and a standard framing.

## Main results

* `DefectTQFT.FRS.IsModelColumn.deform`: the deformation.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-- The curve of a column with height `η` and profile `g`. -/
def columnPath (above : Bool) (η g : ℝ → ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  (η s, columnSlot above * g s, g s)

/-- The image of the direction towards the viewer on the vertical lines of the cube. -/
def viewerVec (κ η : ℝ) : ℝ × ℝ × ℝ :=
  fderiv ℝ (cubeMap κ) (cubeCoord κ (η, 0, 0)) (1, 0, 0)

/-- How far a vector leans to the side of a column from the direction of its segment. -/
def sideLean (above : Bool) (n : ℝ × ℝ × ℝ) : ℝ :=
  columnSide above * (n.2.1 - columnSlot above * n.2.2)

theorem columnSlot_ne_two (above : Bool) : columnSlot above ≠ 2 := by
  cases above <;> norm_num [columnSlot]

theorem contDiff_columnPath {above : Bool} {η g : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (columnPath above η g) :=
  hη.prodMk ((contDiff_const.mul hg).prodMk hg)

theorem hasDerivAt_columnPath {above : Bool} {η g : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hg : ContDiff ℝ ∞ g) (s : ℝ) :
    HasDerivAt (columnPath above η g) (deriv η s, columnSlot above * deriv g s, deriv g s) s :=
  ((hη.differentiable (by simp) s).hasDerivAt).prodMk
    (((hg.differentiable (by simp) s).hasDerivAt.const_mul _).prodMk
      ((hg.differentiable (by simp) s).hasDerivAt))

/-- A regular curve of a column and a vector off the plane over its segment are independent. -/
theorem linearIndependent_of_sideLean {above : Bool} {a b : ℝ} {n : ℝ × ℝ × ℝ}
    (hv : a ≠ 0 ∨ b ≠ 0) (hn : sideLean above n ≠ 0) :
    LinearIndependent ℝ ![((a, columnSlot above * b, b) : ℝ × ℝ × ℝ), n] := by
  rw [LinearIndependent.pair_iff]
  intro x y e
  have e0 := congrArg Prod.fst e
  have e1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
  have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at e0 e1 e2
  have hy : y = 0 := by
    have : y * sideLean above n = 0 := by
      rw [sideLean]
      linear_combination columnSide above * e1 - columnSide above * columnSlot above * e2
    exact (mul_eq_zero.1 this).resolve_right hn
  subst hy
  refine ⟨?_, rfl⟩
  rcases hv with h | h
  · exact (mul_eq_zero.1 (show x * a = 0 by linarith)).resolve_right h
  · exact (mul_eq_zero.1 (show x * b = 0 by linarith)).resolve_right h

/-- A vertical vector and one which is not are independent. -/
theorem linearIndependent_vertical {a : ℝ} {n : ℝ × ℝ × ℝ} (ha : a ≠ 0)
    (hn : n.2.1 ≠ 0) : LinearIndependent ℝ ![((a, 0, 0) : ℝ × ℝ × ℝ), n] := by
  rw [LinearIndependent.pair_iff]
  intro x y e
  have e0 := congrArg Prod.fst e
  have e1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add] at e0 e1
  have hy : y = 0 := (mul_eq_zero.1 e1).resolve_right hn
  subst hy
  exact ⟨(mul_eq_zero.1 (show x * a = 0 by linarith)).resolve_right ha, rfl⟩

/-- The height `η`, the profile `g` and the framing `n` make a column on the side `above`, vertical
up to the parameter `s₁`. -/
structure IsModelColumn (κ : ℝ) (above : Bool) (s₁ : ℝ) (η g : ℝ → ℝ) (n : ℝ → ℝ × ℝ × ℝ) :
    Prop where
  contDiff_height : ContDiff ℝ ∞ η
  contDiff_profile : ContDiff ℝ ∞ g
  contDiff_framing : ContDiff ℝ ∞ n
  height_zero : η 0 = columnSide above / 4
  lead : ∀ s ∈ Icc 0 s₁, g s = 0 ∧ columnSide above * deriv η s < 0
  inner : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < columnSide above * η s ∧ columnSide above * η s < 1 / 4
  low : ∀ s ∈ Icc s₁ 1, |η s| ≤ 1 / 16
  monotone : MonotoneOn g (Icc 0 1)
  profile_one : g 1 = 1
  height_one : η 1 = 0
  deriv_height_one : deriv η 1 = 0
  deriv_profile_one : 0 < deriv g 1
  regular : ∀ s ∈ Icc (0 : ℝ) 1, deriv η s ≠ 0 ∨ deriv g s ≠ 0
  injOn : InjOn (columnPath above η g) (Icc 0 1)
  framing_start : ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), n s = viewerVec κ (η s)
  framing_one : (n 1).2 = 0 ∧ 0 < (n 1).1
  independent : ∀ s ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![deriv (columnPath above η g) s, n s]
  lean : ∀ s ∈ Ioo (0 : ℝ) 1, (g s = 0 → 0 < columnSide above * (n s).2.1) ∧
    (g s ≠ 0 → 0 ≤ sideLean above (n s))

/-- A column whose profile rises strictly after the parameter `s₁` and whose framing then leans
properly to its side. -/
structure IsTargetColumn (κ : ℝ) (above : Bool) (s₁ : ℝ) (η g : ℝ → ℝ) (n : ℝ → ℝ × ℝ × ℝ) :
    Prop extends IsModelColumn κ above s₁ η g n where
  rising : ∀ s ∈ Ioc s₁ 1, 0 < deriv g s
  leaning : ∀ s ∈ Ioo s₁ 1, 0 < sideLean above (n s)
  side_pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < columnSide above * (n s).2.1

namespace IsModelColumn

variable {κ : ℝ} {above : Bool} {s₁ : ℝ} {η g ηt gt : ℝ → ℝ} {n nt : ℝ → ℝ × ℝ × ℝ}

theorem nonneg (h : IsModelColumn κ above s₁ η g n) (h₁ : 0 ≤ s₁) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ g s :=
  (h.lead 0 ⟨le_rfl, h₁⟩).1 ▸ h.monotone (left_mem_Icc.2 zero_le_one) hs hs.1

theorem le_one (h : IsModelColumn κ above s₁ η g n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : g s ≤ 1 :=
  h.profile_one ▸ h.monotone hs (right_mem_Icc.2 zero_le_one) hs.2

/-- Where the profile vanishes it is still. -/
theorem deriv_eq_zero (h : IsModelColumn κ above s₁ η g n) (h₁ : 0 ≤ s₁) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (h0 : g s = 0) : deriv g s = 0 :=
  IsLocalMin.deriv_eq_zero (by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
    rw [h0]
    exact h.nonneg h₁ ht)

theorem profile_pos (h : IsTargetColumn κ above s₁ η g n) (h₁ : 0 ≤ s₁) {s : ℝ}
    (hs : s ∈ Ioc s₁ 1) : 0 < g s := by
  have hm : StrictMonoOn g (Icc s₁ 1) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    h.contDiff_profile.continuous.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      exact h.rising t ⟨ht.1, ht.2.le⟩
  have h0 : g s₁ = 0 := (h.lead s₁ (right_mem_Icc.2 h₁)).1
  exact h0 ▸ hm (left_mem_Icc.2 (hs.1.le.trans hs.2)) ⟨hs.1.le, hs.2⟩ hs.1

/-- **The deformation**: first the framing is turned, then the curve is moved.  At all times it is
a column. -/
theorem deform (h : IsModelColumn κ above s₁ η g n) (ht : IsTargetColumn κ above s₁ ηt gt nt)
    (h₁ : 0 < s₁) (h₁' : s₁ < 1) (he : ∀ s ∈ Icc 0 s₁, η s = ηt s) {A B : ℝ}
    (hA : A ∈ Icc (0 : ℝ) 1) (hB : B ∈ Icc (0 : ℝ) 1) (hAB : 0 < A → B = 1) :
    IsModelColumn κ above s₁ (fun s => (1 - A) * η s + A * ηt s)
      (fun s => (1 - A) * g s + A * gt s) (fun s => (1 - B) • n s + B • nt s) := by
  obtain ⟨hA0, hA1⟩ := hA
  obtain ⟨hB0, hB1⟩ := hB
  have dη : ∀ s, deriv (fun s => (1 - A) * η s + A * ηt s) s =
      (1 - A) * deriv η s + A * deriv ηt s := fun s =>
    (((h.contDiff_height.differentiable (by simp) s).hasDerivAt.const_mul _).add
      ((ht.contDiff_height.differentiable (by simp) s).hasDerivAt.const_mul _)).deriv
  have dg : ∀ s, deriv (fun s => (1 - A) * g s + A * gt s) s =
      (1 - A) * deriv g s + A * deriv gt s := fun s =>
    (((h.contDiff_profile.differentiable (by simp) s).hasDerivAt.const_mul _).add
      ((ht.contDiff_profile.differentiable (by simp) s).hasDerivAt.const_mul _)).deriv
  have hgn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g s ∧ 0 ≤ gt s := fun s hs =>
    ⟨h.nonneg h₁.le hs, ht.nonneg h₁.le hs⟩
  -- after the vertical piece the profile is positive unless the curve is the old one
  have hpos : 0 < A → ∀ s ∈ Ioc s₁ 1, 0 < (1 - A) * g s + A * gt s ∧
      0 < (1 - A) * deriv g s + A * deriv gt s := fun hA' s hs => by
    refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg (by linarith)
        (hgn s ⟨h₁.le.trans hs.1.le, hs.2⟩).1) (mul_pos hA' (profile_pos ht h₁.le hs)),
      add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) ?_) (mul_pos hA' (ht.rising s hs))⟩
    rcases hs.2.lt_or_eq with h' | h'
    · rw [← derivWithin_of_mem_nhds (Icc_mem_nhds (h₁.trans hs.1) h')]
      exact h.monotone.derivWithin_nonneg
    · exact h' ▸ h.deriv_profile_one.le
  have hAzero : ∀ {P : Prop}, (A = 0 → P) → (0 < A → P) → P := fun h0 hp =>
    hA0.lt_or_eq.elim hp fun e => h0 e.symm
  have hlead : ∀ s ∈ Icc 0 s₁, (1 - A) * η s + A * ηt s = η s := fun s hs => by
    rw [← he s hs]; ring
  have hreg : ∀ s ∈ Icc (0 : ℝ) 1, (1 - A) * deriv η s + A * deriv ηt s ≠ 0 ∨
      (1 - A) * deriv g s + A * deriv gt s ≠ 0 := fun s hs => by
    refine hAzero (fun e => by simpa [e] using h.regular s hs) fun hA' => ?_
    rcases le_or_gt s s₁ with hs' | hs'
    · refine Or.inl fun e => ?_
      have a := (h.lead s ⟨hs.1, hs'⟩).2
      have b := (ht.lead s ⟨hs.1, hs'⟩).2
      have h2 : columnSide above * ((1 - A) * deriv η s + A * deriv ηt s) = 0 := by rw [e, mul_zero]
      rcases hA1.lt_or_eq with hlt | rfl
      · nlinarith [mul_pos (sub_pos.2 hlt) (neg_pos.2 a), mul_pos hA' (neg_pos.2 b)]
      · nlinarith
    · exact Or.inr (hpos hA' s ⟨hs', hs.2⟩).2.ne'
  -- the framing leans to the side of the column
  have hside : ∀ s ∈ Ioo (0 : ℝ) 1, (1 - A) * g s + A * gt s = 0 →
      0 < columnSide above * ((1 - B) * (n s).2.1 + B * (nt s).2.1) := fun s hs hz => by
    have hl := ht.side_pos s hs
    refine hAzero (fun e => ?_) fun hA' => ?_
    · have hl' := (h.lean s hs).1 (by simpa [e] using hz)
      rcases hB1.lt_or_eq with hlt | rfl <;> nlinarith
    · rw [hAB hA']
      simpa using hl
  have hlean : ∀ s ∈ Ioo (0 : ℝ) 1, (1 - A) * g s + A * gt s ≠ 0 →
      0 ≤ sideLean above ((1 - B) • n s + B • nt s) ∧
        (0 < B → 0 < sideLean above ((1 - B) • n s + B • nt s)) := fun s hs hz => by
    have hs' : s₁ < s := not_le.1 fun hle => hz (by
      rw [(h.lead s ⟨hs.1.le, hle⟩).1, (ht.lead s ⟨hs.1.le, hle⟩).1]; ring)
    have hl := ht.leaning s ⟨hs', hs.2⟩
    have e : sideLean above ((1 - B) • n s + B • nt s) =
        (1 - B) * sideLean above (n s) + B * sideLean above (nt s) := by
      simp [sideLean]; ring
    rw [e]
    refine hAzero (fun hA' => ?_) fun hA' => by simp [hAB hA', hl, hl.le]
    have hl0 := (h.lean s hs).2 fun h0 => hz (by simp [hA', h0])
    exact ⟨by nlinarith, fun hB' => by nlinarith⟩
  refine ⟨(contDiff_const.mul h.contDiff_height).add (contDiff_const.mul ht.contDiff_height),
    (contDiff_const.mul h.contDiff_profile).add (contDiff_const.mul ht.contDiff_profile),
    (h.contDiff_framing.const_smul _).add (ht.contDiff_framing.const_smul _),
    ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, ?_, ?_, ?_, ?_, ?_, fun s hs => ?_, ?_,
    ?_, ⟨?_, ?_⟩, fun s hs => ?_, fun s hs => ?_⟩
  · show (1 - A) * η 0 + A * ηt 0 = _
    rw [h.height_zero, ht.height_zero]; ring
  · refine ⟨show (1 - A) * g s + A * gt s = 0 by rw [(h.lead s hs).1, (ht.lead s hs).1]; ring, ?_⟩
    rw [dη]
    have := (h.lead s hs).2; have := (ht.lead s hs).2
    rcases hA1.lt_or_eq with hlt | rfl <;> nlinarith
  · obtain ⟨a, a'⟩ := h.inner s hs
    obtain ⟨b, b'⟩ := ht.inner s hs
    exact ⟨by rcases hA1.lt_or_eq with hlt | rfl <;> nlinarith,
      by rcases hA1.lt_or_eq with hlt | rfl <;> nlinarith⟩
  · obtain ⟨a, a'⟩ := abs_le.1 (h.low s hs)
    obtain ⟨b, b'⟩ := abs_le.1 (ht.low s hs)
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · intro x hx y hy hxy
    show (1 - A) * g x + A * gt x ≤ (1 - A) * g y + A * gt y
    nlinarith [mul_le_mul_of_nonneg_left (h.monotone hx hy hxy) (sub_nonneg.2 hA1),
      mul_le_mul_of_nonneg_left (ht.monotone hx hy hxy) hA0]
  · show (1 - A) * g 1 + A * gt 1 = 1
    rw [h.profile_one, ht.profile_one]; ring
  · show (1 - A) * η 1 + A * ηt 1 = 0
    rw [h.height_one, ht.height_one]; ring
  · rw [dη, h.deriv_height_one, ht.deriv_height_one]; ring
  · rw [dg]
    exact hAzero (fun e => by simpa [e] using h.deriv_profile_one) fun hA' =>
      (hpos hA' 1 ⟨h₁', le_rfl⟩).2
  · rw [dη, dg]
    exact hreg s hs
  · refine hAzero (fun e => by simpa [e] using h.injOn) fun hA' => ?_
    intro x hx y hy e
    have eg : (1 - A) * g x + A * gt x = (1 - A) * g y + A * gt y :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
    have key : ∀ z ∈ Icc (0 : ℝ) 1, (1 - A) * g z + A * gt z = 0 ↔ z ≤ s₁ := fun z hz => by
      refine ⟨fun h0 => not_lt.1 fun hlt => (hpos hA' z ⟨hlt, hz.2⟩).1.ne' h0, fun hle => ?_⟩
      rw [(h.lead z ⟨hz.1, hle⟩).1, (ht.lead z ⟨hz.1, hle⟩).1]; ring
    by_cases hx' : x ≤ s₁
    · have hy' : y ≤ s₁ := (key y hy).1 (eg ▸ (key x hx).2 hx')
      refine h.injOn hx hy (Prod.ext ?_ (Prod.ext ?_ ?_))
      · show η x = η y
        rw [← hlead x ⟨hx.1, hx'⟩, ← hlead y ⟨hy.1, hy'⟩]
        exact congrArg Prod.fst e
      all_goals simp [columnPath, (h.lead x ⟨hx.1, hx'⟩).1, (h.lead y ⟨hy.1, hy'⟩).1]
    · have hy' : ¬y ≤ s₁ := fun hy' => hx' ((key x hx).1 (eg.trans ((key y hy).2 hy')))
      refine (strictMonoOn_of_deriv_pos (f := fun s => (1 - A) * g s + A * gt s) (convex_Icc s₁ 1)
        ((contDiff_const.mul h.contDiff_profile).add
          (contDiff_const.mul ht.contDiff_profile)).continuous.continuousOn
        fun t ht' => ?_).injOn ⟨(not_le.1 hx').le, hx.2⟩ ⟨(not_le.1 hy').le, hy.2⟩ eg
      rw [interior_Icc] at ht'
      rw [dg]
      exact (hpos hA' t ⟨ht'.1, ht'.2.le⟩).2
  · filter_upwards [h.framing_start, ht.framing_start,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h₁), self_mem_nhdsWithin] with s e e' hs hs'
    show (1 - B) • n s + B • nt s = viewerVec κ ((1 - A) * η s + A * ηt s)
    rw [e, e', hlead s ⟨hs'.1, le_of_lt hs⟩, ← he s ⟨hs'.1, le_of_lt hs⟩, ← add_smul,
      sub_add_cancel, one_smul]
  · simp [h.framing_one.1, ht.framing_one.1]
  · show 0 < (1 - B) * (n 1).1 + B * (nt 1).1
    rcases hB1.lt_or_eq with hlt | rfl <;> nlinarith [h.framing_one.2, ht.framing_one.2]
  · -- independence
    rw [(hasDerivAt_columnPath ((contDiff_const.mul h.contDiff_height).add
      (contDiff_const.mul ht.contDiff_height)) ((contDiff_const.mul h.contDiff_profile).add
      (contDiff_const.mul ht.contDiff_profile)) s).deriv, dη, dg]
    by_cases hB' : B = 0
    · have hA' : A = 0 := hA0.antisymm' (not_lt.1 fun hlt => by simp [hAB hlt] at hB')
      have := h.independent s hs
      rw [(hasDerivAt_columnPath h.contDiff_height h.contDiff_profile s).deriv] at this
      simpa [hA', hB'] using this
    have hBp : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB')
    rcases hs.2.eq_or_lt with rfl | hs1
    · have hg1 : 0 < (1 - A) * deriv g 1 + A * deriv gt 1 :=
        hAzero (fun e => by simpa [e] using h.deriv_profile_one) fun hA' =>
          (hpos hA' 1 ⟨h₁', le_rfl⟩).2
      have hn1 : 0 < (1 - B) * (n 1).1 + B * (nt 1).1 := by
        rcases hB1.lt_or_eq with hlt | rfl <;> nlinarith [h.framing_one.2, ht.framing_one.2]
      rw [LinearIndependent.pair_iff]
      intro x y e
      have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
      have e0 := congrArg Prod.fst e
      simp [h.framing_one.1, ht.framing_one.1] at e2 e0
      have hx : x = 0 := e2.resolve_right hg1.ne'
      subst hx
      simp at e0
      exact ⟨rfl, (mul_eq_zero.1 (show y * ((1 - B) * (n 1).1 + B * (nt 1).1) = 0 by
        linarith)).resolve_right hn1.ne'⟩
    rcases hs.1.eq_or_lt with rfl | hs0
    · -- the start, vertical with the framing towards the viewer
      obtain ⟨hg0, hd0⟩ := h.lead 0 ⟨le_rfl, h₁.le⟩
      have hz : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → (∀ t ∈ Icc 0 s₁, f t = 0) → deriv f 0 = 0 := by
        intro f hf hzero
        have h' : HasDerivWithinAt f 0 (Icc 0 s₁) 0 :=
          (hasDerivWithinAt_const (0 : ℝ) _ (0 : ℝ)).congr (fun t ht => hzero t ht)
            (hzero 0 ⟨le_rfl, h₁.le⟩)
        exact (uniqueDiffOn_Icc h₁ 0 ⟨le_rfl, h₁.le⟩).eq_deriv _
          (hf.differentiable (by simp) 0).hasDerivAt.hasDerivWithinAt h'
      have hv := h.independent 0 ⟨le_rfl, zero_le_one⟩
      rw [(hasDerivAt_columnPath h.contDiff_height h.contDiff_profile 0).deriv,
        hz h.contDiff_profile fun t ht => (h.lead t ht).1] at hv
      have hn : nt 0 = n 0 := by
        rw [ht.framing_start.self_of_nhdsWithin (left_mem_Icc.2 zero_le_one),
          h.framing_start.self_of_nhdsWithin (left_mem_Icc.2 zero_le_one),
          he 0 ⟨le_rfl, h₁.le⟩]
      rw [hz h.contDiff_profile fun t ht => (h.lead t ht).1,
        hz ht.contDiff_profile fun t ht' => (ht.lead t ht').1]
      have hd : (1 - A) * deriv η 0 + A * deriv ηt 0 ≠ 0 := by
        rcases hreg 0 ⟨le_rfl, zero_le_one⟩ with h' | h'
        · exact h'
        · simp [hz h.contDiff_profile fun t ht => (h.lead t ht).1,
            hz ht.contDiff_profile fun t ht' => (ht.lead t ht').1] at h'
      simp only [hn, ← add_smul, sub_add_cancel, one_smul, mul_zero, add_zero] at hv ⊢
      have hd0' : deriv η 0 ≠ 0 := fun e => by simp [e] at hd0
      rw [LinearIndependent.pair_iff] at hv ⊢
      intro x y e
      obtain ⟨hx, hy⟩ := hv (x * ((1 - A) * deriv η 0 + A * deriv ηt 0) / deriv η 0) y (by
        rw [← e]
        simp [div_mul_cancel₀ _ hd0'])
      exact ⟨(mul_eq_zero.1 ((div_eq_zero_iff.1 hx).resolve_right hd0')).resolve_right hd, hy⟩
    by_cases hz : (1 - A) * g s + A * gt s = 0
    · have hdz : (1 - A) * deriv g s + A * deriv gt s = 0 := by
        rw [← dg]
        refine IsLocalMin.deriv_eq_zero ?_
        filter_upwards [Icc_mem_nhds hs0 hs1] with t ht'
        rw [hz]
        exact add_nonneg (mul_nonneg (by linarith) (hgn t ht').1) (mul_nonneg hA0 (hgn t ht').2)
      have hd := (hreg s hs).resolve_right fun h' => h' hdz
      rw [hdz, mul_zero]
      refine linearIndependent_vertical hd fun e => ?_
      have := hside s ⟨hs0, hs1⟩ hz
      simp at e
      rw [e, mul_zero] at this
      exact lt_irrefl _ this
    · exact linearIndependent_of_sideLean (hreg s hs) ((hlean s ⟨hs0, hs1⟩ hz).2 hBp).ne'
  · refine ⟨fun hz => ?_, fun hz => (hlean s hs hz).1⟩
    simpa using hside s hs hz

end IsModelColumn

end DefectTQFT.FRS

end
