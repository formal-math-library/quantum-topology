/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.SpiderFraming
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.WindowSlabs
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.StagedEventually

/-!
# The ratio of the shears of a window

Every window of the open book of a word has the plan of its flip at rest or of its place in a
letter.  Shears that give the frame of the window the rows of the plan give the lines of its legs
its signs and its order at the start, and no two of them with one sign of a kept row have one
slope at a stage.  So every large ratio of the ranges serves these lines, at every outer range,
and staged legs along them follow the plan.

## Main definitions

* `Cell.IsBookPlan`: the plan of a window of the open book of a word.
* `Cell.HasPlannedLines`: lines with the rows of a plan under given shears.

## Main results

* `Cell.exists_isBookPlan`: every window has a plan.
* `Cell.IsBookPlan.isTabled`, `Cell.IsBookPlan.hasFramingRules`: what a plan gives.
* `Cell.IsBookPlan.hasPlannedLines`, `Cell.exists_ne_height`: shears with the rows of the plan.
* `Cell.HasPlannedLines.exists_ratio`, `Cell.HasPlannedLines.isPlanned`: the ratio, and the plan
  of staged legs along the lines.
-/

open Set Filter RibbonGraphB CategoryTheory
open RibbonGraphB.ScreenShear (state kept moved slopes IsStagedRatio)
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip Schedule staticFlips letterFlips
  bookFlips bookWord bookSchedule)
open scoped Topology

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (vertex leg)

/-- **Lines with the rows of a plan** under the shears `g`: what a ratio of the ranges and staged
legs that follow the plan need of them. -/
structure HasPlannedLines (g : ℕ → ℝ × ℝ) (v : Fin 4 → ℝ × ℝ × ℝ) (P : WindowPlan) : Prop where
  depth_ne : ∀ j, (v j).1 ≠ 0
  moved_ne : ∀ j, ∀ i < 4, moved i (state g (v j) i) ≠ 0
  kept_ne : ∀ j, ∀ i < 4, kept i (state g (v j) i) ≠ 0
  height_ne : ∀ j, ∀ i ≤ 4, (state g (v j) i).2.2 ≠ 0
  slopes_ne : ∀ p q, p ≠ q → ∀ i < 4,
    0 < kept i (state g (v p) i) * kept i (state g (v q) i) →
      (slopes g (v p) i).1 ≠ (slopes g (v q) i).1 ∧ (slopes g (v p) i).2 ≠ (slopes g (v q) i).2
  up_spec : ∀ j m, 0 < outward (P.up j m) * (state g (v j) (Diagram.segState m)).2.2
  right_spec : ∀ j, 0 < outward (P.right j 0) * (state g (v j) 3).2.1 ∧
    0 < outward (P.right j 1) * (state g (v j) 1).2.1
  rows : ∃ ν : ℕ → ℝ, (∀ t ≤ 4, 0 < ν t) ∧ ∀ t < 4, ∀ j,
    kept t (state g (v j) t) = ν t * P.value t j ∧
      moved t (state g (v j) (t + 1)) = ν (t + 1) * P.value (t + 1) j ∧
      moved (t + 1) (state g (v j) (t + 1)) = ν t * P.value t j
  start : ∀ p q, p ≠ q → 0 < P.value 0 p * P.value 0 q →
    (P.startPlace p * |P.value 0 q| < P.startPlace q * |P.value 0 p| ↔
      (v p).2.1 / |(v p).2.2| < (v q).2.1 / |(v q).2.2|)
  front : ∀ c ∈ P.crossings,
    (v c.2.1).1 * |(P.value c.1 c.2.2 : ℝ)| < (v c.2.2).1 * |(P.value c.1 c.2.1 : ℝ)|

/-- A row at the middle of the face of a leg is a third of the row along the leg. -/
theorem dot3_leg_one (X : ℝ × ℝ × ℝ) (j : Fin 4) :
    dot3 X (leg j 1) = dot3 X (-vertex j) / 3 := by
  rw [MoveBall.leg_one_eq]
  simp only [dot3, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul]
  ring

/-- A value has the sign of a tabled one that it is a positive multiple of. -/
theorem outward_decide_mul_pos {a : ℝ} (ha : 0 < a) {x : ℤ} (hx : x ≠ 0) :
    0 < outward (decide (0 < x)) * (a * x) := by
  rcases hx.lt_or_gt with h | h
  · have : (x : ℝ) < 0 := Int.cast_lt_zero.2 h
    simp only [decide_eq_false h.not_gt, outward, Bool.false_eq_true, if_false, neg_one_mul]
    nlinarith
  · have : (0 : ℝ) < x := Int.cast_pos.2 h
    simp only [decide_eq_true h, outward, if_true, one_mul]
    positivity

/-- Two tabled slopes differ if the tabled gap does not vanish. -/
theorem tabled_slope_ne {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) {a b x y : ℤ} (hx : x ≠ 0)
    (hy : y ≠ 0) (h : a * |y| - b * |x| ≠ 0) : μ * a / |ν * x| ≠ μ * b / |ν * y| := by
  have hx' : (0 : ℝ) < |(x : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hx)
  have hy' : (0 : ℝ) < |(y : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hy)
  rw [abs_mul, abs_mul, abs_of_pos hν, ne_eq, div_eq_div_iff (by positivity) (by positivity)]
  refine fun e => h (Int.cast_injective (α := ℝ) ?_)
  have e' : (a : ℝ) * |(y : ℝ)| = b * |(x : ℝ)| :=
    mul_left_cancel₀ (mul_pos hμ hν).ne' (by linear_combination e)
  push_cast
  linarith

variable {n N : ℕ} {W : List (Fin (n - 1) × Bool)} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)} (hr : Schedule W T l)

variable {k : Fin l.length} {g : ℕ → ℝ × ℝ} {ν₀ : ℕ → ℝ} {kk : Fin 9} {back : Bool}
  (hν₀ : ∀ t ≤ 4, 0 < ν₀ t)
  (hrows : ∀ v, ∀ t < 4, kept t (state g (windowFrame hr k (slot l[k.1].order v)) t) =
      ν₀ t * dot3 (realRow kk back t) v ∧
    moved t (state g (windowFrame hr k (slot l[k.1].order v)) (t + 1)) =
      ν₀ (t + 1) * dot3 (realRow kk back (t + 1)) v ∧
    moved (t + 1) (state g (windowFrame hr k (slot l[k.1].order v)) (t + 1)) =
      ν₀ t * dot3 (realRow kk back t) v)

include hν₀ hrows

/-- After all shears the height is that of the model, up to a factor. -/
theorem exists_ne_height :
    ∃ ν : ℝ, ν ≠ 0 ∧ ∀ u,
      (state g (windowFrame hr k (slot l[k.1].order u)) 4).2.2 = ν * u.2.2 := by
  refine ⟨ν₀ 4 * flipSign kk back, mul_ne_zero (hν₀ 4 le_rfl).ne' ?_, fun u => ?_⟩
  · simp only [ne_eq, Int.cast_eq_zero, flipSign]
    cases (planFlip kk back).positive <;> simp
  · refine Eq.trans (hrows u 3 (by norm_num)).2.1 ?_
    simp [dot3, realRow, planRow]
    ring

/-- **The lines of the legs of a window with the rows of a plan**, its places across being in the
order of the corners at the start and the tabled legs in front at its crossings. -/
theorem hasPlannedLines_of_rows {place : Fin 4 → ℤ} {cr : List (ℕ × Fin 4 × Fin 4)}
    {q : Fin 4 → ℂ} (hq : position (centres W (hr.depth (k.1 + 1))) ∘ l[k.1].vertex = q)
    (h : IsTabled hr k kk back) (hY : ∀ j, dot3 (acrossForm q) (-vertex j) ≠ 0)
    (hstart : ∀ p p', (p, p') ∈ sidePairs kk → (0 : ℝ) < (place p - place p') *
      (dot3 (acrossForm q) (-vertex p) - dot3 (acrossForm q) (-vertex p')))
    (hfront : ∀ c ∈ cr,
      dot3 (depthForm q) (-vertex c.2.1) * |(planValue kk back c.1 c.2.2 : ℝ)| <
        dot3 (depthForm q) (-vertex c.2.2) * |(planValue kk back c.1 c.2.1 : ℝ)|) :
    HasPlannedLines g (fun j => windowFrame hr k (slot l[k.1].order (leg j 1)))
      ⟨kk, back, place, cr⟩ := by
  set ν : ℕ → ℝ := fun t => ν₀ t / 3
  have hν : ∀ t ≤ 4, 0 < ν t := fun t ht => div_pos (hν₀ t ht) three_pos
  set v := fun j => windowFrame hr k (slot l[k.1].order (leg j 1))
  have hpv : ∀ t, t ≤ 4 → ∀ j, planValue kk back t j ≠ 0 := fun t ht j =>
    planValue_ne_zero kk back ⟨t, by omega⟩ j
  have hval : ∀ j, ∀ t < 4, kept t (state g (v j) t) = ν t * planValue kk back t j ∧
      moved t (state g (v j) (t + 1)) = ν (t + 1) * planValue kk back (t + 1) j ∧
      moved (t + 1) (state g (v j) (t + 1)) = ν t * planValue kk back t j := by
    intro j t ht
    obtain ⟨e₁, e₂, e₃⟩ := hrows (leg j 1) t ht
    rw [dot3_realRow_leg] at e₁ e₂ e₃
    exact ⟨e₁.trans (by ring), e₂.trans (by ring), e₃.trans (by ring)⟩
  have hv : ∀ j, (v j).1 = dot3 (depthForm q) (-vertex j) / 3 ∧
      (v j).2.1 = dot3 (acrossForm q) (-vertex j) / 3 := fun j => by
    simp only [v, windowFrame_slot, hq, ScreenShear.read, dot3_leg_one, and_self]
  have h₀ : ∀ j, |(v j).2.2| = ν 0 := fun j => by
    rw [show (v j).2.2 = kept 0 (state g (v j) 0) from rfl, (hval j 0 (by norm_num)).1, abs_mul,
      ← Int.cast_abs, abs_planValue_zero, abs_of_pos (hν 0 (by norm_num)), Int.cast_one, mul_one]
  have hkept : ∀ j, ∀ i < 4, kept i (state g (v j) i) ≠ 0 := fun j i hi => by
    rw [(hval j i hi).1]
    exact mul_ne_zero (hν i hi.le).ne' (Int.cast_ne_zero.2 (hpv i hi.le j))
  have hmoved : ∀ j t, t < 4 → ∀ i, i = t ∨ i = t + 1 → moved i (state g (v j) (t + 1)) ≠ 0 := by
    intro j t ht i hi
    rcases hi with rfl | rfl
    · rw [(hval j i ht).2.1]
      exact mul_ne_zero (hν _ ht).ne' (Int.cast_ne_zero.2 (hpv _ ht j))
    · rw [(hval j t ht).2.2]
      exact mul_ne_zero (hν t ht.le).ne' (Int.cast_ne_zero.2 (hpv t ht.le j))
  -- the places across at the start are in the order of the corners
  have hside : ∀ p p', p ≠ p' → 0 < planValue kk back 0 p * planValue kk back 0 p' →
      (0 : ℝ) < (place p - place p') * ((v p).2.1 - (v p').2.1) := by
    intro p p' hne hpos
    rw [(hv p).2, (hv p').2]
    rcases mem_sidePairs kk back p p' hne hpos with hm | hm <;>
      linarith [hstart _ _ hm]
  refine ⟨?_, ?_, hkept, ?_, ?_, ?_, ?_, ⟨ν, hν, fun t ht j => hval j t ht⟩, ?_, ?_⟩
  · intro j
    rw [(hv j).1, ← hq]
    exact div_ne_zero (h.depth_ne j) three_ne_zero
  · intro j i hi
    rcases i with _ | t
    · show (v j).2.1 ≠ 0
      rw [(hv j).2]
      exact div_ne_zero (hY j) three_ne_zero
    · exact hmoved j t (by omega) _ (Or.inr rfl)
  · intro j i hi
    rcases i with _ | t
    · exact hkept j 0 (by norm_num)
    · rcases Nat.mod_two_eq_zero_or_one t with ht | ht
      · simpa [moved, Nat.add_mod, ht] using hmoved j t (by omega) _ (Or.inr rfl)
      · simpa [moved, ht] using hmoved j t (by omega) _ (Or.inl rfl)
  · intro p p' hne i hi hpos
    have hP : 0 < planValue kk back i p * planValue kk back i p' := by
      rw [(hval p i hi).1, (hval p' i hi).1, mul_mul_mul_comm] at hpos
      exact_mod_cast pos_of_mul_pos_right hpos (mul_self_nonneg _)
    have hgap : (0 < i → slopeGap kk back i (i - 1) p p' ≠ 0) ∧
        slopeGap kk back i (i + 1) p p' ≠ 0 := by
      rcases i with _ | t
      · refine ⟨fun h => absurd h (lt_irrefl 0), ?_⟩
        rcases mem_sidePairs kk back p p' hne hP with hm | hm
        · exact right_ne_zero_of_mul (crossings_first kk back p p' hm).ne'
        · refine fun e => right_ne_zero_of_mul (crossings_first kk back p' p hm).ne' ?_
          simp only [slopeGap] at e ⊢
          linarith
      · have hx := crossings_iff kk back ⟨t, by omega⟩ p p' hne hP
        simp only at hx
        exact ⟨fun _ => right_ne_zero_of_mul (right_ne_zero_of_mul hx.ne'),
          left_ne_zero_of_mul (right_ne_zero_of_mul hx.ne')⟩
    refine ⟨?_, ?_⟩
    · rcases i with _ | t
      · show (v p).2.1 / |(v p).2.2| ≠ (v p').2.1 / |(v p').2.2|
        rw [h₀, h₀, ne_eq, div_left_inj' (hν 0 (by norm_num)).ne', ← sub_eq_zero]
        exact right_ne_zero_of_mul (hside p p' hne hP).ne'
      · simp only [slopes, (hval p (t + 1) hi).1, (hval p t (by omega)).2.2,
          (hval p' (t + 1) hi).1, (hval p' t (by omega)).2.2]
        exact tabled_slope_ne (hν _ hi.le) (hν t (by omega)) (hpv _ hi.le p) (hpv _ hi.le p')
          (hgap.1 (Nat.succ_pos t))
    · simp only [slopes, ← (ScreenShear.moved_state_succ i).1, (hval p i hi).1, (hval p i hi).2.1,
        (hval p' i hi).1, (hval p' i hi).2.1]
      exact tabled_slope_ne (hν i hi.le) (hν _ hi) (hpv i hi.le p) (hpv i hi.le p') hgap.2
  · intro j m
    fin_cases m
    · rw [show Diagram.segState _ = 3 + 1 from rfl,
        show (state g (v j) (3 + 1)).2.2 = moved 3 (state g (v j) (3 + 1)) from rfl,
        (hval j 3 (by norm_num)).2.1]
      exact outward_decide_mul_pos (hν 4 le_rfl) (hpv 4 le_rfl j)
    · rw [show Diagram.segState _ = 1 + 1 from rfl,
        show (state g (v j) (1 + 1)).2.2 = moved 1 (state g (v j) (1 + 1)) from rfl,
        (hval j 1 (by norm_num)).2.1]
      exact outward_decide_mul_pos (hν 2 (by norm_num)) (hpv 2 (by norm_num) j)
    · rw [show Diagram.segState _ = 0 from rfl,
        show (state g (v j) 0).2.2 = kept 0 (state g (v j) 0) from rfl,
        (hval j 0 (by norm_num)).1]
      exact outward_decide_mul_pos (hν 0 (by norm_num)) (hpv 0 (by norm_num) j)
  · intro j
    rw [show (state g (v j) 3).2.1 = moved 2 (state g (v j) (2 + 1)) from rfl,
      show (state g (v j) 1).2.1 = moved 0 (state g (v j) (0 + 1)) from rfl,
      (hval j 2 (by norm_num)).2.1, (hval j 0 (by norm_num)).2.1]
    exact ⟨outward_decide_mul_pos (hν 3 (by norm_num)) (hpv 3 (by norm_num) j),
      outward_decide_mul_pos (hν 1 (by norm_num)) (hpv 1 (by norm_num) j)⟩
  · intro p p' hne hpos
    rw [h₀, h₀, div_lt_div_iff_of_pos_right (hν 0 (by norm_num)), ← sub_neg (a := (v p).2.1)]
    simp only [WindowPlan.value, abs_planValue_zero, mul_one]
    rw [← Int.cast_lt (R := ℝ), ← sub_neg]
    have := hside p p' hne hpos
    exact ⟨fun h => neg_of_mul_pos_right this h.le, fun h => neg_of_mul_pos_left this h.le⟩
  · intro c hc
    rw [(hv _).1, (hv _).1]
    have := hfront c hc
    simp only [WindowPlan.value]
    linarith

omit hν₀ hrows

variable {w : List (Fin (n - 1) × Bool)}

/-- **The plan of a window**: that of its kind at rest or of its place in a letter. -/
inductive IsBookPlan (w : List (Fin (n - 1) × Bool)) (k : Fin (bookFlips w).length) :
    WindowPlan → Prop
  | rest {s : RestKind n} {back : Bool} (hk : k.1 < (staticFlips n).length)
      (hf : (bookFlips w)[k.1] = restFlip s back) :
      IsBookPlan w k (restPlan s back)
  | letter {u v : List (Fin (n - 1) × Bool)} {a : Fin (n - 1) × Bool} {j : Fin 9}
      (hW : bookWord w = u ++ a :: v)
      (hk : k.1 = (staticFlips n).length + (9 * u.length + j.1)) :
      IsBookPlan w k (windowPlan (letterPlace a.2 j) a.2)

/-- The plan of a window of a letter is that of its place in the letter. -/
theorem IsBookPlan.eq_letter {k : Fin (bookFlips w).length} {P : WindowPlan}
    (h : IsBookPlan w k P) {u v : List (Fin (n - 1) × Bool)} {a : Fin (n - 1) × Bool} {j : Fin 9}
    (hW : bookWord w = u ++ a :: v) (hk : k.1 = (staticFlips n).length + (9 * u.length + j.1)) :
    P = windowPlan (letterPlace a.2 j) a.2 := by
  cases h with
  | rest h' _ => omega
  | @letter u' v' a' j' hW' hk' =>
    obtain rfl : j' = j := Fin.ext (by omega)
    obtain ⟨-, h'⟩ := List.append_inj (hW'.symm.trans hW) (by omega)
    obtain ⟨rfl, -⟩ := List.cons_eq_cons.1 h'
    rfl

/-- **Every window has a plan.** -/
theorem exists_isBookPlan (k : Fin (bookFlips w).length) : ∃ P, IsBookPlan w k P := by
  rcases lt_or_ge k.1 (staticFlips n).length with hk | hk
  · obtain ⟨s, back, hf⟩ := exists_restWindow k hk
    exact ⟨_, .rest hk hf⟩
  · obtain ⟨u, a, v, j, hW, hj⟩ := exists_letterWindow k hk
    exact ⟨_, .letter hW hj⟩

/-- The corners of a window at rest. -/
theorem corners_restWindow {k : Fin (bookFlips w).length} (hk : k.1 < (staticFlips n).length)
    {s : RestKind n} {back : Bool} (hf : (bookFlips w)[k.1] = restFlip s back) :
    position (centres (bookWord w) ((bookSchedule w).depth (k.1 + 1))) ∘
      (bookFlips w)[k.1].vertex = restCorner s := by
  rw [depth_restWindow hk, hf]
  exact position_restFlip s back

/-- The corners of a window of a letter. -/
theorem corners_letterWindow {k : Fin (bookFlips w).length}
    {u v : List (Fin (n - 1) × Bool)} {a : Fin (n - 1) × Bool} {j : Fin 9}
    (hW : bookWord w = u ++ a :: v)
    (hk : k.1 = (staticFlips n).length + (9 * u.length + j.1)) :
    position (centres (bookWord w) ((bookSchedule w).depth (k.1 + 1))) ∘
      (bookFlips w)[k.1].vertex = windowCorner a.1 (letterPlace a.2 j) := by
  have hp : letterPlace a.2 (letterPlace a.2 j) = j := by
    cases a.2 <;> simp [letterPlace, Fin.rev_rev]
  have h₁ := (letterFlips_plan a.1 a.2 (letterPlace a.2 j) (by
    rw [hp, Stages.length_letterFlips]; exact j.isLt)).1
  simp only [hp] at h₁
  exact (position_letterWindow hW hk).trans h₁

/-- The places of a crossing at the start are in the tabled order. -/
theorem startPlace_sidePairs : ∀ (kk : Fin 9) (p p' : Fin 4), (p, p') ∈ sidePairs kk →
    startPlace kk p' < startPlace kk p := by
  decide +kernel

/-- The places at rest reverse the tabled order exactly at a crossing. -/
theorem RestKind.startPlace_sidePairs (s : RestKind n) {p p' : Fin 4}
    (h : (p, p') ∈ sidePairs s.planIndex) :
    (0 : ℝ) < restCrossSign s p p' * (s.startPlace p - s.startPlace p') := by
  cases s <;> simp [RestKind.planIndex, sidePairs] at h <;>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [restCrossSign, RestKind.crossing, RestKind.startPlace] <;> norm_num

variable {k : Fin (bookFlips w).length} {P : WindowPlan}

theorem IsBookPlan.isTabled (h : IsBookPlan w k P) :
    IsTabled (bookSchedule w) k P.index P.back := by
  cases h with
  | rest hk hf => exact isTabled_restWindow hk hf
  | letter hW hk => exact isTabled_letterWindow hW hk

theorem IsBookPlan.hasFramingRules (h : IsBookPlan w k P) (j : Fin 4) :
    HasFramingRules (windowDepthForm (bookSchedule w) k) (windowAcrossForm (bookSchedule w) k)
      P.index P.back j := by
  cases h with
  | @rest s b hk hf =>
    simp only [windowDepthForm, windowAcrossForm, corners_restWindow hk hf]
    exact hasFramingRules_rest s b j
  | @letter u v a i hW hk =>
    simp only [windowDepthForm, windowAcrossForm, corners_letterWindow hW hk]
    exact hasFramingRules_window a.1 _ a.2 j

/-- **Shears with the rows of the plan give the lines the plan.** -/
theorem IsBookPlan.hasPlannedLines (h : IsBookPlan w k P) {g : ℕ → ℝ × ℝ}
    {ν : ℕ → ℝ} (hν : ∀ t ≤ 4, 0 < ν t)
    (hrows : ∀ v, ∀ t < 4, kept t (state g (windowFrame (bookSchedule w) k
          (slot (bookFlips w)[k.1].order v)) t) = ν t * dot3 (realRow P.index P.back t) v ∧
      moved t (state g (windowFrame (bookSchedule w) k
          (slot (bookFlips w)[k.1].order v)) (t + 1)) =
        ν (t + 1) * dot3 (realRow P.index P.back (t + 1)) v ∧
      moved (t + 1) (state g (windowFrame (bookSchedule w) k
          (slot (bookFlips w)[k.1].order v)) (t + 1)) =
        ν t * dot3 (realRow P.index P.back t) v) :
    HasPlannedLines g
      (fun j => windowFrame (bookSchedule w) k (slot (bookFlips w)[k.1].order (leg j 1))) P := by
  have hT := h.isTabled
  cases h with
  | @rest s b hk hf =>
    refine hasPlannedLines_of_rows _ hν hrows (corners_restWindow hk hf) hT
      (fun j => right_ne_zero_of_mul (across_rest_pos s j).ne') (fun p p' hm => ?_) fun c hc => ?_
    · refine pos_of_mul_pos_left (lt_of_lt_of_eq (mul_pos (across_rest_sidePair s hm)
        (s.startPlace_sidePairs hm)) (by ring : _ = (s.startPlace p - s.startPlace p' : ℝ) *
          (dot3 (acrossForm (restCorner s)) (-vertex p) -
            dot3 (acrossForm (restCorner s)) (-vertex p')) *
          (restCrossSign s p p' * restCrossSign s p p'))) (mul_self_nonneg _)
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      simp only [← Int.cast_abs, abs_planValue_zero, Int.cast_one, mul_one]
      exact depth_rest_crossing_lt s hd
  | @letter u v a j hW hk =>
    refine hasPlannedLines_of_rows _ hν hrows (corners_letterWindow hW hk) hT
      (fun i => right_ne_zero_of_mul (across_leg_pos a.1 _ i).ne') (fun p p' hm => ?_)
      fun c hc => depth_crossing_lt a.1 _ a.2 hc
    exact mul_pos (sub_pos.2 (Int.cast_lt.2 (startPlace_sidePairs _ _ _ hm)))
      (sub_pos.2 (across_sidePair a.1 _ hm))

/-- **The ratio**: every large one serves planned lines at every outer range. -/
theorem HasPlannedLines.exists_ratio {g : ℕ → ℝ × ℝ} {v : Fin 4 → ℝ × ℝ × ℝ}
    (h : HasPlannedLines g v P) :
    ∃ low high : Fin 4 → ℝ, ∃ small K : ℝ, (∀ j, 0 < low j) ∧ (∀ j, 0 < high j) ∧ 0 < small ∧
      0 < K ∧ ∀ margin : ℝ, 1 ≤ margin → ∀ᶠ R in atTop, ∀ ξ : ℝ, 0 < ξ →
        ∃ turnTime : Fin 4 → ℕ → ℝ,
          IsStagedRatio g R ξ v margin low high small K turnTime :=
  ScreenShear.exists_isStagedRatio g v h.depth_ne h.moved_ne h.kept_ne h.height_ne h.slopes_ne

/-- **Staged legs along planned lines follow a proper plan.** -/
theorem HasPlannedLines.isPlanned {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {A B : Boundary C} {D : Diagram A B}
    {G : Diagram.StagedGerm D} (h : HasPlannedLines G.forms G.line P) (hP : P.IsProper) :
    IsPlanned G P := by
  obtain ⟨ν, hν, hrow⟩ := h.rows
  exact IsPlanned.of_rows hP hν hrow h.start h.front

/-- The plan of a window is proper. -/
theorem IsBookPlan.isProper (h : IsBookPlan w k P) : P.IsProper := by
  cases h with
  | rest _ _ => exact isProper_restPlan _ _
  | letter _ _ => exact isProper_windowPlan _ _

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
