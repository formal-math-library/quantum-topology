/-
The turn about a gap near the loops and the coupon.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.GapSlices
import Canon.DefectTQFT.Proofs.RT.Handlebody.Turned

/-!
# The turn about a gap near the graph

Near the coupon and the loops the turn of the slices about a gap is the full turn of the two feet
at the sides of the gap.

## Main results

* `DefectTQFT.HandlebodyModel.exists_nhd_gapTurn`: the turn near the graph.
-/

open scoped ContDiff Topology
open Set Filter DGGPR
open DGGPR.StateSpace (Handlebody.loopStrand Handlebody.loopPlace Handlebody.loopProfile
  Handlebody.loopHeight Handlebody.handleSquare Handlebody.xinv)
open RibbonGraphB (smoothStep)

noncomputable section

namespace DefectTQFT.HandlebodyModel

variable {g : ℕ}

theorem cubeToSpace_xinv (g : ℕ) (a h : ℝ) :
    cubeToSpace g (Handlebody.xinv g a, 1 / 2, h) = (a, 6 * h - 3, 0) := by
  have : (3 * (g : ℝ) + 6) ≠ 0 := by positivity
  simp [cubeToSpace, Handlebody.xinv, mul_div_cancel₀ _ this]

/-- The right foot of a loop, low down, is close to its place. -/
theorem loopProfile_right {s : ℝ} (h0 : 1 / 2 ≤ s) (h1 : s ≤ 1)
    (hy : Real.sin (Real.pi * s) ≤ 4932 / 10000) :
    Handlebody.loopProfile s ≤ -(93 / 100) ∧
      (Real.sin (Real.pi * s) ≤ 1 / 5 → Handlebody.loopProfile s = -1) := by
  have hπ := Real.pi_pos
  have hs : 5 / 6 < s := by
    by_contra hn
    rw [not_lt] at hn
    have : Real.sin (Real.pi / 6) ≤ Real.sin (Real.pi * (1 - s)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by nlinarith) (by nlinarith)
    rw [Real.sin_pi_div_six, show Real.pi * (1 - s) = Real.pi - Real.pi * s by ring,
      Real.sin_pi_sub] at this
    linarith
  have hc : Real.cos (Real.pi * s) ≤ -(866 / 1000) := by
    have hneg : Real.cos (Real.pi * s) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
    have hsin : 0 ≤ Real.sin (Real.pi * s) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * s), mul_self_le_mul_self hsin hy]
  have hst : 1 / 2 ≤ smoothStep (3 / 4) (7 / 8) s := half_le_smoothStep (by norm_num) (by linarith)
  refine ⟨?_, fun h => ?_⟩
  · rw [Handlebody.loopProfile,
      RibbonGraphB.smoothStep_of_ge (a := 1 / 8) (by norm_num) (by linarith)]
    nlinarith [RibbonGraphB.smoothStep_le_one (3 / 4) (7 / 8) s, Real.neg_one_le_cos (Real.pi * s)]
  · refine StateSpace.Handlebody.loopProfile_of_ge ?_
    by_contra hn
    rw [not_le] at hn
    have h2 : 2 / Real.pi * (Real.pi * (1 - s)) ≤ Real.sin (Real.pi * (1 - s)) :=
      Real.mul_le_sin (by nlinarith) (by nlinarith)
    rw [show 2 / Real.pi * (Real.pi * (1 - s)) = 2 * (1 - s) by field_simp,
      show Real.pi * (1 - s) = Real.pi - Real.pi * s by ring, Real.sin_pi_sub] at h2
    linarith

/-- The left foot of a loop, low down, is close to its place. -/
theorem loopProfile_left {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2)
    (hy : Real.sin (Real.pi * s) ≤ 4932 / 10000) :
    93 / 100 ≤ Handlebody.loopProfile s ∧
      (Real.sin (Real.pi * s) ≤ 1 / 5 → Handlebody.loopProfile s = 1) := by
  have hπ := Real.pi_pos
  have hs : s < 1 / 6 := by
    by_contra hn
    rw [not_lt] at hn
    have : Real.sin (Real.pi / 6) ≤ Real.sin (Real.pi * s) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by nlinarith) (by nlinarith)
    rw [Real.sin_pi_div_six] at this
    linarith
  have hc : 866 / 1000 ≤ Real.cos (Real.pi * s) := by
    have hpos : 0 ≤ Real.cos (Real.pi * s) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
    have hsin : 0 ≤ Real.sin (Real.pi * s) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * s), mul_self_le_mul_self hsin hy]
  have hst : smoothStep (1 / 8) (1 / 4) s ≤ 1 / 2 := smoothStep_le_half (by norm_num) (by linarith)
  refine ⟨?_, fun h => ?_⟩
  · rw [Handlebody.loopProfile,
      RibbonGraphB.smoothStep_of_le (a := 3 / 4) (by norm_num) (by linarith)]
    nlinarith [RibbonGraphB.smoothStep_nonneg (1 / 8) (1 / 4) s, Real.cos_le_one (Real.pi * s)]
  · refine StateSpace.Handlebody.loopProfile_of_le ?_
    by_contra hn
    rw [not_le] at hn
    have h2 : 2 / Real.pi * (Real.pi * s) ≤ Real.sin (Real.pi * s) :=
      Real.mul_le_sin (by positivity) (by nlinarith)
    rw [show 2 / Real.pi * (Real.pi * s) = 2 * s by field_simp] at h2
    linarith

/-- Where the points of the graph are, seen from the gap after the hole `j`. -/
theorem graphPoints_gap (j : Fin g) {q : ℝ × ℝ × ℝ} (hq : q ∈ graphPoints g) :
    q.2.2 = 0 ∧ (q.2.1 < -(171 / 100) ∨ 1 / 24 < q.2.1 ∨ 3 / 2 < |q.1 - gapMiddle j| ∨
      (|q.1 - gapMiddle j| < 17 / 100 ∧
        (q.2.1 ≤ -(13 / 10) → |q.1 - gapMiddle j| < 1 / 10))) := by
  obtain ⟨p, hp, rfl⟩ := hq
  rcases hp with hp | hp
  · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hp
    rw [Handlebody.loopStrand, cubeToSpace_xinv]
    refine ⟨rfl, ?_⟩
    by_cases hlow : 6 * Handlebody.loopHeight s - 3 ≤ 1 / 24
    swap
    · exact Or.inr (Or.inl (not_le.1 hlow))
    right
    right
    have hsin : Real.sin (Real.pi * s) ≤ 4932 / 10000 := by
      rw [Handlebody.loopHeight] at hlow
      linarith
    have hlow' : 6 * Handlebody.loopHeight s - 3 ≤ -(13 / 10) →
        Real.sin (Real.pi * s) ≤ 1 / 5 := fun h => by
      rw [Handlebody.loopHeight] at h
      linarith
    obtain ⟨hp1, hp2⟩ := abs_le.1 (StateSpace.Handlebody.abs_loopProfile_le s)
    dsimp only
    simp only [Handlebody.loopPlace, gapMiddle]
    rcases le_total s (1 / 2) with h | h
    · obtain ⟨hb, hb'⟩ := loopProfile_left hs.1 h hsin
      by_cases hi : (i : ℕ) = (j : ℕ) + 1
      · rw [hi]
        push_cast
        refine Or.inr ⟨abs_lt.2 ⟨by linarith, by linarith⟩, fun hy => ?_⟩
        rw [hb' (hlow' hy), abs_lt]
        constructor <;> linarith
      · refine Or.inl ?_
        rcases Nat.lt_or_gt_of_ne hi with hlt | hgt
        · have : ((i : ℕ) : ℝ) ≤ (j : ℕ) := by exact_mod_cast Nat.lt_succ_iff.1 hlt
          rw [lt_abs]; right; linarith
        · have : ((j : ℕ) : ℝ) + 2 ≤ (i : ℕ) := by exact_mod_cast hgt
          rw [lt_abs]; left; linarith
    · obtain ⟨hb, hb'⟩ := loopProfile_right h hs.2 hsin
      by_cases hi : (i : ℕ) = (j : ℕ)
      · rw [hi]
        refine Or.inr ⟨abs_lt.2 ⟨by linarith, by linarith⟩, fun hy => ?_⟩
        rw [hb' (hlow' hy), abs_lt]
        constructor <;> linarith
      · refine Or.inl ?_
        rcases Nat.lt_or_gt_of_ne hi with hlt | hgt
        · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hlt
          rw [lt_abs]; right; linarith
        · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hgt
          rw [lt_abs]; left; linarith
  · obtain ⟨u, hu, rfl⟩ := hp
    rw [Handlebody.handleSquare, cubeToSpace_xinv]
    refine ⟨rfl, Or.inl ?_⟩
    have h2 : u.2 ≤ 1 := hu.2.2
    dsimp only
    linarith

/-- The slice turn fixes a point whose round coordinates are turned by whole turns. -/
theorem SliceTurn.turn_of_int (S : SliceTurn g) {A : ℝ × ℝ → ℝ} {q : ℝ × ℝ × ℝ}
    (h : ∀ p ∈ S.domain, S.place p = q → S.roundCoord p ∈ S.discs →
      ∃ n : ℤ, A (p.1, Complex.normSq (S.roundCoord p).2) = n * (2 * Real.pi)) :
    S.turn A q = q := by
  by_cases hq : q ∈ S.turned
  · obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hq
    obtain ⟨e1, e2⟩ := S.unround_mem hx
    obtain ⟨n, hn⟩ := h _ e2 rfl (by rwa [e1])
    have e3 : (S.unround x).1 = x.1 :=
      (congrArg Prod.fst e1 : (S.roundCoord (S.unround x)).1 = x.1)
    rw [e1, e3] at hn
    rw [S.turn_place_of_mem_discs hx, rotateSlices_of_int hn]
  · rw [SliceTurn.turn, if_neg hq]

theorem gapTurn_of_turns {j : ℕ} {q : ℝ × ℝ × ℝ} {n : ℤ}
    (h : turnAngle (-(17 / 10)) (-(13 / 10)) q.2.1 = n * (2 * Real.pi)) : gapTurn j q = q := by
  rw [gapTurn]
  split_ifs
  · have hs : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi _
    simp [h, Real.cos_int_mul_two_pi, hs]
  · rfl

/-- **The turn about the gap near the graph.** -/
theorem exists_nhd_gapTurn (j : Fin g) :
    ∃ V : Set (ℝ × ℝ × ℝ), IsOpen V ∧ graphPoints g ⊆ V ∧
      ∀ q ∈ V, (gapSlices g j).turn gapAngle q = gapTurn j q := by
  set S := gapSlices g j
  have hN : Continuous fun q => Complex.normSq (gapCoord j q).2 :=
    Complex.continuous_normSq.comp (continuous_snd.comp (contDiff_gapCoord j).continuous)
  have hy : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 := by fun_prop
  refine ⟨{q | q.2.1 < -(171 / 100)} ∪ {q | 1 / 24 < q.2.1} ∪ {q | 3 / 2 < |q.1 - gapMiddle j|} ∪
    {q | q.2.1 ∈ Ioo (-(7 / 4) : ℝ) (1 / 8) ∧ Complex.normSq (gapCoord j q).2 < (1 / 10) ^ 2} ∪
    {q | q.2.1 ∈ Ioo (-(13 / 10) : ℝ) (1 / 8) ∧ Complex.normSq (gapCoord j q).2 < (17 / 100) ^ 2},
    ?_, ?_, ?_⟩
  · refine ((((isOpen_lt hy continuous_const).union (isOpen_lt continuous_const hy)).union
      (isOpen_lt continuous_const (by fun_prop))).union ?_).union ?_ <;>
    exact (isOpen_Ioo.preimage hy).inter (isOpen_lt hN continuous_const)
  · intro q hq
    obtain ⟨hz, h⟩ := graphPoints_gap j hq
    have hn : Complex.normSq (gapCoord j q).2 = (q.1 - gapMiddle j) ^ 2 := by
      simp [gapCoord, Complex.normSq_mk, hz]; ring
    rcases h with h | h | h | ⟨h1, h2⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · by_cases ha : q.2.1 < -(171 / 100)
      · exact Or.inl (Or.inl (Or.inl (Or.inl ha)))
      by_cases hb : 1 / 24 < q.2.1
      · exact Or.inl (Or.inl (Or.inl (Or.inr hb)))
      rcases le_or_gt q.2.1 (-(13 / 10)) with hlow | hlow
      · refine Or.inl (Or.inr ⟨⟨by linarith, by linarith⟩, ?_⟩)
        rw [hn, ← sq_abs]
        exact pow_lt_pow_left₀ (h2 hlow) (abs_nonneg _) two_ne_zero
      · refine Or.inr ⟨⟨hlow, by linarith⟩, ?_⟩
        rw [hn, ← sq_abs]
        exact pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
  · -- near the line the round coordinates are the slice coordinates
    have hflat : ∀ q : ℝ × ℝ × ℝ, q.2.1 ∈ Ioo (-(19 / 10) : ℝ) (1 / 4) →
        Complex.normSq (gapCoord j q).2 < (49 / 200) ^ 2 →
        S.roundCoord (gapCoord j q) = gapCoord j q := fun q h1 h2 =>
      SliceField.roundCoord_of_ge (top_le_gapField j (p := gapCoord j q) h1 h2).2
    rintro q ((((hq | hq) | hq) | ⟨hq, hr⟩) | ⟨hq, hr⟩)
    · have hq' : q.2.1 ≤ -(17 / 10) := by linarith [show q.2.1 < -(171 / 100) from hq]
      rw [gapTurn_of_turns (n := 0) (by
        simp [turnAngle, RibbonGraphB.smoothStep_of_le (a := (-(17 / 10) : ℝ)) (b := -(13 / 10))
          (t := q.2.1) (by norm_num) hq'])]
      refine S.turn_of_int fun p _ hp _ => ⟨0, ?_⟩
      have ht : p.1 = q.2.1 := by rw [← hp]; rfl
      rw [gapAngle]
      dsimp only
      rw [ht, RibbonGraphB.smoothStep_of_le (a := -(17 / 10)) (b := -(13 / 10)) (by norm_num) hq',
        Surface.AnnulusTwist.profile_of_le (by norm_num; linarith)]
      simp
    · have hq' : (1 : ℝ) / 24 < q.2.1 := hq
      rw [gapTurn_of_turns (n := 1) (by
        simp [turnAngle, RibbonGraphB.smoothStep_of_ge (a := (-(17 / 10) : ℝ)) (b := -(13 / 10))
          (t := q.2.1) (by norm_num) (by linarith)])]
      refine S.turn_of_int fun p _ hp _ => ⟨1, ?_⟩
      have ht : p.1 = q.2.1 := by rw [← hp]; rfl
      rw [gapAngle]
      dsimp only
      rw [ht, RibbonGraphB.smoothStep_of_ge (a := -(17 / 10)) (by norm_num) (by linarith),
        Surface.AnnulusTwist.profile_of_ge (by norm_num; linarith)]
      push_cast
      ring
    · have hq' : 3 / 2 < |q.1 - gapMiddle j| := hq
      rw [gapTurn, if_neg (by linarith)]
      refine S.turn_of_notMem fun p hp _ e => ?_
      have hb := (re_bound hp).1
      rw [← e] at hq'
      simp [S, gapSlices, gapPlace] at hq'
      linarith
    · set p := gapCoord j q with hp
      have hq' : p.1 ∈ Ioo (-(19 / 10) : ℝ) (1 / 4) :=
        ⟨by linarith [show p.1 = q.2.1 from rfl, hq.1],
          by linarith [show p.1 = q.2.1 from rfl, hq.2]⟩
      have hr' : Complex.normSq p.2 < (49 / 200) ^ 2 := hr.trans (by norm_num)
      obtain ⟨hd, hf⟩ := top_le_gapField j hq' hr'
      obtain ⟨hd', hf'⟩ := top_le_gapField j (p := rotateSlices gapAngle p) hq'
        (by rw [normSq_rotateSlices]; exact hr')
      have hmem : p ∈ S.discs := Or.inr ⟨⟨hq.1.le, hq.2.le⟩,
        show Complex.normSq p.2 ≤ _ from hr.le.trans (by norm_num)⟩
      have e := S.turn_of_top_le (A := gapAngle) hd hmem hf hd' hf'
      rw [show S.place p = q from gapPlace_gapCoord j q] at e
      rw [e]
      have habs : |q.1 - gapMiddle j| < 1 / 10 := by
        have : (q.1 - gapMiddle j) ^ 2 < (1 / 10) ^ 2 := by
          refine lt_of_le_of_lt ?_ hr
          simp only [hp, gapCoord, Complex.normSq_mk]
          nlinarith [mul_self_nonneg (turnRatio * q.2.2)]
        exact abs_lt_of_sq_lt_sq this (by norm_num)
      have hA : gapAngle (p.1, Complex.normSq p.2) =
          turnAngle (-(17 / 10)) (-(13 / 10)) q.2.1 := by
        rw [gapAngle, turnAngle]
        dsimp only
        rw [RibbonGraphB.smoothStep_of_le (a := (17 / 100) ^ 2) (b := (6 / 25) ^ 2) (by norm_num)
          (hr.le.trans (by norm_num))]
        rw [show p.1 = q.2.1 from rfl]
        ring
      rw [gapTurn, if_pos habs]
      show gapPlace j (p.1, (Circle.exp (gapAngle (p.1, Complex.normSq p.2)) : ℂ) * p.2) = _
      rw [hA]
      have htr := turnRatio_pos.ne'
      simp [gapPlace, hp, gapCoord, Circle.coe_exp, Complex.mul_re, Complex.mul_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      constructor
      · ring
      · field_simp
        ring
    · rw [gapTurn_of_turns (n := 1) (by
        simp [turnAngle, RibbonGraphB.smoothStep_of_ge (a := (-(17 / 10) : ℝ)) (b := -(13 / 10))
          (t := q.2.1) (by norm_num) hq.1.le])]
      refine S.turn_of_int fun p _ hp _ => ⟨1, ?_⟩
      have hpc : p = gapCoord j q := by rw [← hp]; exact (gapCoord_gapPlace j p).symm
      rw [hpc, hflat q ⟨by linarith [hq.1], by linarith [hq.2]⟩ (hr.trans (by norm_num)), gapAngle]
      dsimp only
      rw [RibbonGraphB.smoothStep_of_le (a := (17 / 100) ^ 2) (by norm_num) hr.le,
        show (gapCoord (j : ℕ) q).1 = q.2.1 from rfl,
        RibbonGraphB.smoothStep_of_ge (a := -(17 / 10)) (b := -(13 / 10)) (by norm_num) hq.1.le]
      push_cast
      ring

end DefectTQFT.HandlebodyModel

end
