/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.ShownPieces
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.WindowLegs
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.StagedEventually
import Canon.Lemmas.Analysis.PeriodicReparam

/-!
# The band of a window

With parameters that suit the lines of the legs, a moved leg is in the band of heights of its
window only on its core and on its straight stretch up to a last parameter, and there it is seen
near the middle across.  Pieces that pass the band once, each at a place further out, are
spectators on either side.

## Main definitions

* `Cell.IsShownWindow`: four curves are the moved legs.
* `Cell.IsWindowStaged`: the parameters of the move suit the lines of the legs.
* `Cell.IsBesideWindow`: the other pieces pass the band beside the legs.

## Main results

* `Cell.IsShownWindow.le_of_band`, `Cell.IsShownWindow.across_le`: the legs in the band.
* `Cell.exists_spectators`: the branches of the other pieces.
-/

open Set Filter Function Topology RibbonGraphB CategoryTheory MonoidalCategory
open scoped ContDiff Topology
open RibbonGraphB.ScreenShear (staged stage state legHeight IsStagedRatio)
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip Schedule)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (bary leg height isUpper square)
open Coordinates (screen straightScale)
open MoveBall (solid squeezeTo)

/-- The lines of the legs of a window: their rays in the frame. -/
def windowLine (σ : Equiv.Perm (Fin 4)) (B : Coordinates.SpiderMove) (j : Fin 4) : ℝ × ℝ × ℝ :=
  B.frame (leg (σ.symm j) 1)

theorem windowLine_eq (σ : Equiv.Perm (Fin 4)) (B : Coordinates.SpiderMove) (j : Fin 4) :
    windowLine σ B j = B.frame (slot σ (leg j 1)) := by
  rw [slot_leg_one]
  rfl

/-- A last parameter of the legs, with twice the height of the edge. -/
def windowStop (B : Coordinates.SpiderMove) (K : ℝ) : ℝ :=
  2 * K * B.range / B.height

/-- **The parameters of a move suit the lines of the legs of its window**: the ratio serves
them, with the directions `up` and the sides `right`, the squeezed middle is before all windows
of turns, and the edge is below the corner of the bend. -/
structure IsWindowStaged (σ : Equiv.Perm (Fin 4)) (B : Coordinates.SpiderMove)
    (up : Fin 4 → Fin 3 → Bool) (right : Fin 4 → Fin 2 → Bool) (margin : ℝ)
    (low high : Fin 4 → ℝ) (small K : ℝ) (turnTime : Fin 4 → ℕ → ℝ) (b : ℝ) : Prop where
  one_le_margin : 1 ≤ margin
  low_pos : ∀ j, 0 < low j
  ratio : IsStagedRatio B.forms B.ratio B.range (windowLine σ B) margin low high small K turnTime
  up_spec : ∀ j m, 0 < outward (up j m) *
    (state B.forms (windowLine σ B j) (Diagram.segState m)).2.2
  right_spec : ∀ j, 0 < outward (right j 0) * (state B.forms (windowLine σ B j) 3).2.1 ∧
    0 < outward (right j 1) * (state B.forms (windowLine σ B j) 1).2.1
  last : ∃ ν, ν ≠ 0 ∧ ∀ v, (state B.forms (B.frame (slot σ v)) 4).2.2 = ν * v.2.2
  start_le : B.factor * (3 / 4) ≤ small * (stage B.forms B.ratio B.range 3).width / B.ratio
  inner : IsInner B b
  inner_le : b ≤ (stage B.forms B.ratio B.range 3).width / B.ratio
  inner_lt : ∀ j, ∀ i < 4, i % 2 = 1 →
    b < low j * (stage B.forms B.ratio B.range i).width * |(state B.forms (windowLine σ B j) i).2.1|
  flat : (2 * K + 8) * B.range < B.corner * B.height

/-- The share after the squeeze is smooth. -/
theorem contDiff_squeezedShare (l : ℝ) : ContDiff ℝ ∞ (squeezedShare l) := by
  unfold squeezedShare MoveBall.rateTo legShare
  exact (contDiff_const.sub (contDiff_const.mul (contDiff_const.mul (contDiff_const.sub
    (MoveBall.contDiff_squeezeRate.comp (by fun_prop)))))).mul (by fun_prop)

/-- **A smooth inverse of the share after the squeeze** beyond the middle. -/
theorem exists_shareTime {l : ℝ} (hl : l ∈ Ioc (0 : ℝ) 1) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ s, 0 < deriv τ s) ∧
      ∀ t ∈ Icc (12 / 17 : ℝ) 1, τ (squeezedShare l t) = t := by
  obtain ⟨σ, hσ, hσ', heq, c, d, -, -, hc, hd⟩ := SmoothReparam.exists_contDiff_eq_on_Icc
    (contDiff_squeezedShare l) (a := 12 / 17) (b := 1) (c := -1) (d := 2)
    (fun x hx => deriv_squeezedShare_pos hl (by simp only [legShare]; linarith [hx.1]))
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [squeezedShare_middle]; nlinarith [hl.1])
    (by rw [squeezedShare_eq_legShare l (by norm_num [legShare])]; norm_num [legShare])
  have hs : Surjective σ := hσ.continuous.surjective
    (tendsto_id.congr' ((eventually_ge_atTop d).mono fun x hx => (hd x hx).symm))
    (tendsto_id.congr' ((eventually_le_atBot c).mono fun x hx => (hc x hx).symm))
  refine ⟨invFun σ, contDiff_iff_contDiffAt.2 fun s =>
    MonotoneInterpolation.contDiffAt_invFun hσ hσ' (hs s), fun s =>
    MonotoneInterpolation.deriv_invFun_pos hσ hσ' (hs s), fun t ht => ?_⟩
  rw [← heq t ht, MonotoneInterpolation.invFun_apply hσ']

/-- The parameters of the straight stretch up to the last one. -/
theorem exists_share {l : ℝ} {s : ℝ} (hs : s ∈ Icc (l * (3 / 4)) (19 / 20)) :
    ∃ t ∈ Icc (12 / 17 : ℝ) (16 / 17), squeezedShare l t = s := by
  refine intermediate_value_Icc (by norm_num) (contDiff_squeezedShare l).continuous.continuousOn ?_
  rwa [squeezedShare_middle, squeezedShare_eq_legShare l (by norm_num [legShare]),
    show legShare (16 / 17) = 19 / 20 by norm_num [legShare]]

variable {n N : ℕ} {W : List (Fin (n - 1) × Bool)} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)} {hr : Schedule W T l} {k : Fin l.length} {μ : Fin 4 → ℝ}
  {B : Coordinates.SpiderMove} {up : Fin 4 → Fin 3 → Bool} {right : Fin 4 → Fin 2 → Bool}
  {margin : ℝ} {low high : Fin 4 → ℝ} {small K : ℝ} {turnTime : Fin 4 → ℕ → ℝ} {b : ℝ}
  {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {η δ ε : ℝ} {φ : ℝ × ℝ → ℝ} {L : Fin 4 → ℝ}
  {γ : Fin 4 → ℝ → ℝ × ℝ × ℝ} {j : Fin 4}

/-- **Four curves are the legs of the moved spider of a window on the screen**, up to a change of
depth that depends only on the point seen, and then run to their levels. -/
structure IsShownWindow (hr : Schedule W T l) (k : Fin l.length) (B : Coordinates.SpiderMove)
    (S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (η δ ε : ℝ) (φ : ℝ × ℝ → ℝ) (L : Fin 4 → ℝ)
    (γ : Fin 4 → ℝ → ℝ × ℝ × ℝ) : Prop where
  straightening : ∃ r, IsStraightening (slope r) δ S
  id_inner : ∀ w, (∀ i, η ≤ bary w i) → S w = w
  near : ∀ w ∈ solid, ‖S w - w‖ ≤ η
  height_ne : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun x => (S (leg i x)).2.2) t ≠ 0
  eta_le : η ≤ 1 / 400
  eps_lt : ε < 1 / 2
  far : ∀ j v, ‖v - leg (l[k.1].order.symm j) 1‖ ≤ 3 * η → 2 * B.range < |(B.frame v).1|
  contDiff : ∀ j, ContDiff ℝ ∞ (γ j)
  spider_eq : ∀ j, ∀ u ∈ Icc (0 : ℝ) (legCut δ), γ j u =
    ((windowLeg hr k B S ε j u).1 + φ (windowLeg hr k B S ε j u).2,
      (windowLeg hr k B S ε j u).2)
  lane_height : ∀ j, ∀ u ∈ Icc (legCut δ) 1, (γ j u).2.2 =
    (1 - ε - branchTime l[k.1] S l.length k.1 j δ (L j) u) / (1 - 2 * ε)
  gap : ∀ j, 1 / (8 * (l.length : ℝ)) ≤
    sense l[k.1] j * (windowEdge l[k.1] l.length k.1 j - L j)

/-- The heights of the band of a window. -/
def windowBand (n : ℕ) (ε : ℝ) (B : Coordinates.SpiderMove) (K : ℝ) : Set ℝ :=
  Icc ((windowCentre n ε B).2 - (windowScale n ε).2 * (K * B.range))
    ((windowCentre n ε B).2 + (windowScale n ε).2 * (K * B.range))

/-- How far across the legs are seen in the band of a window. -/
def windowReach (σ : Equiv.Perm (Fin 4)) (B : Coordinates.SpiderMove) (K b : ℝ) : ℝ :=
  b + (windowStop B K * ∑ j, |(windowLine σ B j).2.1| + 8 * B.range)

theorem abs_windowLine (hB : IsWindowMove hr k μ B) (j : Fin 4) :
    |(windowLine l[k.1].order B j).2.2| = B.height := by
  rw [windowLine, line_snd_snd hB, hB.height_eq, abs_mul, abs_neg, abs_div, abs_div,
    DualModel.abs_outward, abs_of_pos (by norm_num [MoveBall.rate] : (0 : ℝ) < MoveBall.rate),
    abs_of_pos (mul_pos four_pos (Nat.cast_pos.2 k.pos) : (0 : ℝ) < 4 * l.length),
    abs_of_pos (three_pos : (0 : ℝ) < 3)]
  ring

theorem windowStop_mul (hB : IsWindowMove hr k μ B) (K : ℝ) (j : Fin 4) :
    windowStop B K * |(windowLine l[k.1].order B j).2.2| = 2 * K * B.range := by
  rw [abs_windowLine hB, windowStop, div_mul_cancel₀ _ hB.height_pos.ne']

/-- The line of a leg after all shears. -/
theorem state_windowLine (σ : Equiv.Perm (Fin 4)) {ν : ℝ}
    (hν : ∀ v, (state B.forms (B.frame (slot σ v)) 4).2.2 = ν * v.2.2) (j : Fin 4) :
    (state B.forms (windowLine σ B j) 4).2.2 = ν * (outward (isUpper j) / 3) := by
  rw [windowLine_eq, hν, DualModel.leg_snd_snd, height]
  ring

/-! ### The parameters -/

namespace IsWindowStaged

variable (hB : IsWindowMove hr k μ B)
  (hT : IsWindowStaged l[k.1].order B up right margin low high small K turnTime b)

include hT

theorem one_le_edge (hξ : 0 < B.range) : 1 ≤ K :=
  le_of_mul_le_mul_right (by rw [one_mul]; exact hT.ratio.range_le_edge) hξ

include hB

theorem stop_mem : windowStop B K ∈ Ioo (0 : ℝ) (1 / 6) := by
  have hξ := hB.range_pos
  have hK := hT.one_le_edge hξ
  refine ⟨div_pos (by positivity) hB.height_pos, (div_lt_iff₀ hB.height_pos).2 ?_⟩
  have := mul_le_mul_of_nonneg_right hB.corner_le hB.height_pos.le
  linarith [hT.flat]

theorem edge_lt (j : Fin 4) :
    K * B.range < windowStop B K * |(windowLine l[k.1].order B j).2.2| := by
  rw [windowStop_mul hB K]
  linarith [mul_pos (zero_lt_one.trans_le (hT.one_le_edge hB.range_pos)) hB.range_pos]

theorem start_lt_stop (j : Fin 4) : B.factor * (3 / 4) < windowStop B K := by
  have h₁ := (hT.ratio.pass j).time_mem 3 (by norm_num) rfl
  have h₂ := (hT.ratio.pass j).time_mem 1 (by norm_num) rfl
  linarith [hT.ratio.start_lt j _ hT.start_le, (hT.ratio.pass j).window_lt,
    hT.ratio.lt_stop j _ (hT.edge_lt hB j), h₁.1, h₁.2, h₂.2]

theorem inner_le_edge : b < B.corner * B.height ∧ b ≤ K * B.range := by
  have hP := hB.one_le_ratio
  have hξ := hB.range_pos
  have h : b ≤ B.range := hT.inner_le.trans ((div_le_self
    (ScreenShear.width_pos (zero_lt_one.trans_le hP) hξ 3).le hP).trans
      (div_le_self hξ.le (one_le_pow₀ hP)))
  have hK := hT.one_le_edge hξ
  exact ⟨by nlinarith [hT.flat], h.trans (le_mul_of_one_le_left hξ.le hK)⟩

theorem flat_of_le {s : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ windowStop B K) (j : Fin 4) :
    |s * (windowLine l[k.1].order B j).2.2| + 8 * B.range ≤ B.corner * B.height := by
  rw [abs_mul, abs_of_nonneg hs₀]
  linarith [mul_le_mul_of_nonneg_right hs (abs_nonneg (windowLine l[k.1].order B j).2.2),
    windowStop_mul hB K j, hT.flat]

/-- The parameter of the straight stretch with a given share. -/
theorem exists_ray {s : ℝ} (hs : s ∈ Icc (B.factor * (3 / 4)) (windowStop B K)) :
    ∃ t ∈ Icc (12 / 17 : ℝ) (16 / 17), squeezedShare B.factor t = s :=
  exists_share ⟨hs.1, hs.2.trans ((hT.stop_mem hB).2.le.trans (by norm_num))⟩

omit hB in
/-- The direction of the middle is that of the state after all shears. -/
theorem up_core (j : Fin 4) {ν : ℝ}
    (hν : ∀ v, (state B.forms (B.frame (slot l[k.1].order v)) 4).2.2 = ν * v.2.2) :
    0 < outward (up j 0) * (ν * outward (isUpper j)) := by
  have h := hT.up_spec j 0
  rw [show Diagram.segState 0 = 4 from rfl, state_windowLine _ hν j] at h
  linarith

end IsWindowStaged

/-! ### The legs in the band -/

namespace IsShownWindow

variable (hB : IsWindowMove hr k μ B) (hW : IsShownWindow hr k B S η δ ε φ L γ)
  (hT : IsWindowStaged l[k.1].order B up right margin low high small K turnTime b)

include hW

theorem cut_mem : legCut δ ∈ Ico (19 / 20 : ℝ) 1 :=
  hW.straightening.elim fun _ h => legCut_mem h.pos

theorem contDiff_straighten : ContDiff ℝ ∞ S :=
  hW.straightening.elim fun _ h => h.contDiff

theorem snd_eq {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (legCut δ)) :
    (γ j u).2 = (windowLeg hr k B S ε j u).2 := by
  rw [hW.spider_eq j u hu]

theorem deriv_height_spider {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (legCut δ)) :
    deriv (fun x => (γ j x).2.2) u = deriv (fun x => (windowLeg hr k B S ε j x).2.2) u := by
  have h₁ : Differentiable ℝ fun x => (γ j x).2.2 :=
    (contDiff_snd.comp (contDiff_snd.comp (hW.contDiff j))).differentiable (by simp)
  have h₂ : Differentiable ℝ fun x => (windowLeg hr k B S ε j x).2.2 :=
    (contDiff_snd.comp (contDiff_snd.comp (contDiff_windowLeg hW.contDiff_straighten))
      ).differentiable (by simp)
  exact (uniqueDiffOn_Icc (by linarith [hW.cut_mem.1]) u hu).eq_deriv _
    (h₁ u).hasDerivAt.hasDerivWithinAt ((h₂ u).hasDerivAt.hasDerivWithinAt.congr
      (fun y hy => congrArg Prod.snd (hW.snd_eq hy)) (congrArg Prod.snd (hW.snd_eq hu)))

include hB hT

/-- **The core of a leg is near the middle.** -/
theorem core_near {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (12 / 17)) :
    |(γ j u).2.1 - (windowCentre n ε B).1| < (windowScale n ε).1 * b ∧
      |(γ j u).2.2 - (windowCentre n ε B).2| < (windowScale n ε).2 * b := by
  have hu' : u ∈ Icc (0 : ℝ) (15 / 17) := ⟨hu.1, hu.2.trans (by norm_num)⟩
  rw [hW.snd_eq ⟨hu.1, by linarith [hu.2, hW.cut_mem.1]⟩,
    windowLeg_inner hB hW.id_inner hW.eta_le hT.inner (hT.inner_le_edge hB).1.le hu']
  obtain ⟨-, -, h⟩ := hT.inner _ (slot_mem_solid l[k.1].order
    (MoveBall.leg_mem_solid j ⟨hu.1, hu.2.trans (by norm_num)⟩))
  have hs := windowScale_pos (n := n) hW.eps_lt
  obtain ⟨h₁, h₂⟩ := norm_prod_le_iff.1 ((norm_snd_le _).trans h.le)
  simp only [add_sub_cancel_left, abs_mul, abs_of_pos hs.1, abs_of_pos hs.2]
  constructor <;> refine mul_lt_mul_of_pos_left ?_ (by first | exact hs.1 | exact hs.2) <;>
    rw [← abs_mul]
  · exact lt_of_le_of_lt ((norm_fst_le (B.factor • state B.forms
      (B.frame (slot l[k.1].order (leg j u))) 4).2).trans (norm_snd_le _)) h
  · exact lt_of_le_of_lt ((norm_snd_le (B.factor • state B.forms
      (B.frame (slot l[k.1].order (leg j u))) 4).2).trans (norm_snd_le _)) h

/-- **In the middle the height runs as the direction of the leg says.** -/
theorem deriv_core {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (12 / 17)) :
    0 < outward (up j 0) * deriv (fun x => (γ j x).2.2) u := by
  obtain ⟨ν, -, hν⟩ := hT.last
  rw [hW.deriv_height_spider ⟨hu.1, by linarith [hu.2, hW.cut_mem.1]⟩,
    deriv_windowLeg_inner_height hB hW.id_inner hW.eta_le hT.inner (hT.inner_le_edge hB).1.le hν
      hW.contDiff_straighten ⟨hu.1, hu.2.trans (by norm_num)⟩]
  have := mul_pos (mul_pos (windowScale_pos (n := n) hW.eps_lt).2 hB.factor_mem.1)
    (hT.up_core j hν)
  linarith

/-- **The straight stretch is a staged line on the screen.** -/
theorem ray_eq {t : ℝ} (ht : t ∈ Icc (12 / 17 : ℝ) (16 / 17))
    (hs : squeezedShare B.factor t ≤ windowStop B K) :
    γ j t =
      ((screen n ε B.origin).1 + straightScale n *
          (squeezedShare B.factor t * (windowLine l[k.1].order B j).1 + B.shift.1) +
        φ ((windowCentre n ε B).1 + (windowScale n ε).1 * (staged B.forms B.ratio B.range 1
            (squeezedShare B.factor t • windowLine l[k.1].order B j)).2.1,
          (windowCentre n ε B).2 + (windowScale n ε).2 * (staged B.forms B.ratio B.range 1
            (squeezedShare B.factor t • windowLine l[k.1].order B j)).2.2),
      (windowCentre n ε B).1 + (windowScale n ε).1 * (staged B.forms B.ratio B.range 1
        (squeezedShare B.factor t • windowLine l[k.1].order B j)).2.1,
      (windowCentre n ε B).2 + (windowScale n ε).2 * (staged B.forms B.ratio B.range 1
        (squeezedShare B.factor t • windowLine l[k.1].order B j)).2.2) := by
  have hc : legShare t ≤ 1 - 4 * η := by
    simp only [legShare]
    linarith [ht.2, hW.eta_le]
  have h0 : 0 ≤ squeezedShare B.factor t := by
    refine le_trans ?_ ((strictMonoOn_squeezedShare hB.factor_mem).monotoneOn self_mem_Ici
      ht.1 ht.1)
    rw [squeezedShare_middle]
    exact mul_nonneg hB.factor_mem.1.le (by norm_num)
  rw [hW.spider_eq j t ⟨le_trans (by norm_num) ht.1, by linarith [ht.2, hW.cut_mem.1]⟩,
    windowLeg_ray hB hW.id_inner ht.1 hc (hT.flat_of_le hB h0 hs j)]
  rfl

/-- **Beyond the last parameter a leg is outside the band.** -/
theorem le_of_band {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hband : (γ j u).2.2 ∈ windowBand n ε B K) :
    u ≤ 12 / 17 ∨ u ∈ Icc (12 / 17) (16 / 17) ∧ squeezedShare B.factor u ≤ windowStop B K := by
  by_contra hcon
  rw [not_or, not_le, not_and, not_le] at hcon
  obtain ⟨t, ht, hst⟩ := hT.exists_ray hB ⟨(hT.start_lt_stop hB j).le, le_rfl⟩
  have hmono := strictMonoOn_squeezedShare hB.factor_mem
  have htu : t < u := by
    by_contra h
    rw [not_lt] at h
    have := hcon.2 ⟨hcon.1.le, h.trans ht.2⟩
    rw [← hst] at this
    exact this.not_ge (hmono.monotoneOn hcon.1.le ht.1 h)
  obtain ⟨r, hS⟩ := hW.straightening
  set σ := sense l[k.1] j with hσdef
  have hσ : σ * σ = 1 := by rw [← abs_mul_abs_self, abs_sense, one_mul]
  have ho : σ = -outward (isUpper (l[k.1].order.symm j)) := by
    rw [hσdef, sense]
    cases isUpper (l[k.1].order.symm j) <;> simp [outward]
  set f := fun x => σ * ((γ j x).2.2 - (windowCentre n ε B).2)
  have hf : Differentiable ℝ f := by
    have := (contDiff_snd.comp (contDiff_snd.comp (hW.contDiff j))).differentiable
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    exact (this.sub_const _).const_mul σ
  have hderiv : ∀ x, deriv f x = σ * deriv (fun y => (γ j y).2.2) x := fun x => by
    simp [f, deriv_sub_const]
  have hcut := hW.cut_mem
  have hp := hT.ratio.pass j
  have hafter : StrictMonoOn f (Icc t 1) := by
    have h₁ : StrictMonoOn f (Icc t (legCut δ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hf.continuous.continuousOn fun x hx => ?_
      rw [interior_Icc] at hx
      rw [hderiv, hW.deriv_height_spider ⟨by linarith [hx.1, ht.1], hx.2.le⟩, ho, neg_mul,
        neg_pos]
      refine outward_mul_deriv_windowLeg_height_neg hB hS.contDiff hW.id_inner hW.near
        hW.height_ne hW.eta_le hW.eps_lt (hW.far j) ⟨ht.1.trans_lt hx.1, by linarith [hx.2, hcut.2]⟩
          fun _ => hp.deriv_after _ ?_
      calc turnTime j 1 < high j * (stage B.forms B.ratio B.range 1).width :=
            (hp.time_mem 1 (by norm_num) rfl).2
        _ ≤ windowStop B K := hT.ratio.lt_stop j _ (hT.edge_lt hB j)
        _ < squeezedShare B.factor x := hst ▸ hmono ht.1 (ht.1.trans hx.1.le) hx.1
    have h₂ : StrictMonoOn f (Icc (legCut δ) 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hf.continuous.continuousOn fun x hx => ?_
      rw [interior_Icc] at hx
      have e : (fun y => (γ j y).2.2) =ᶠ[𝓝 x] fun y =>
          (1 - ε - branchTime l[k.1] S l.length k.1 j δ (L j) y) / (1 - 2 * ε) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact hW.lane_height j y (Ioo_subset_Icc_self hy)
      rw [hderiv, e.deriv_eq, deriv_div_const, deriv_const_sub, ← mul_div_assoc, mul_neg]
      exact div_pos (neg_pos.2 (deriv_branchTime_neg hS k.pos (hW.gap j) (Ioo_subset_Icc_self hx)))
        (by linarith [hW.eps_lt])
    have := h₁.union h₂ ⟨right_mem_Icc.2 (by linarith [ht.2, hcut.1]), fun y hy => hy.2⟩
      ⟨left_mem_Icc.2 hcut.2.le, fun y hy => hy.1⟩
    rwa [Icc_union_Icc_eq_Icc (by linarith [ht.2, hcut.1]) hcut.2.le] at this
  have hstop := (hT.stop_mem hB).1
  have ht' : f t = (windowScale n ε).2 * (2 * K * B.range) := by
    have e := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) (hW.ray_eq hB hT (j := j) ht hst.le)
    simp only [f] at e ⊢
    rw [e, add_sub_cancel_left, hst, hp.line_top _ hstop]
    · rw [Prod.smul_snd, Prod.smul_snd, smul_eq_mul, ← windowStop_mul hB K j, windowLine,
        line_snd_snd hB, abs_mul, abs_neg, abs_div]
      rw [abs_div, DualModel.abs_outward, ho,
        abs_of_pos (by norm_num [MoveBall.rate] : (0 : ℝ) < MoveBall.rate),
        abs_of_pos (mul_pos four_pos (Nat.cast_pos.2 k.pos) : (0 : ℝ) < 4 * l.length),
        abs_of_pos (three_pos : (0 : ℝ) < 3)]
      have : outward (isUpper (l[k.1].order.symm j)) * outward (isUpper (l[k.1].order.symm j)) =
          1 :=
        Diagram.FollowsCurve.outward_mul_self _
      linear_combination (windowScale n ε).2 * windowStop B K * (MoveBall.rate / (4 * l.length)) *
        (1 / 3) * this
    · refine (hT.ratio.high_le_edge j).trans ?_
      rw [abs_mul, abs_of_pos hstop]
      exact (hT.edge_lt hB j).le
  have hlt := hafter (left_mem_Icc.2 (by linarith [ht.2])) ⟨htu.le, hu.2⟩ htu
  rw [ht'] at hlt
  have hle : f u ≤ (windowScale n ε).2 * (K * B.range) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hσdef, abs_sense, one_mul, abs_le]
    constructor <;> linarith [hband.1, hband.2]
  have := mul_pos (windowScale_pos (n := n) hW.eps_lt).2
    (mul_pos (zero_lt_one.trans_le (hT.one_le_edge hB.range_pos)) hB.range_pos)
  linarith

/-- **In the band a leg is seen near the middle across.** -/
theorem across_le {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hband : (γ j u).2.2 ∈ windowBand n ε B K) :
    |(γ j u).2.1 - (windowCentre n ε B).1| ≤
      (windowScale n ε).1 * windowReach l[k.1].order B K b := by
  have hs := windowScale_pos (n := n) hW.eps_lt
  have h0 : 0 ≤ windowStop B K * ∑ i, |(windowLine l[k.1].order B i).2.1| :=
    mul_nonneg (hT.stop_mem hB).1.le (Finset.sum_nonneg fun i _ => abs_nonneg _)
  rcases hW.le_of_band hB hT hu hband with h | ⟨h, hle⟩
  · refine (hW.core_near hB hT ⟨hu.1, h⟩).1.le.trans (mul_le_mul_of_nonneg_left ?_ hs.1.le)
    simp only [windowReach]
    linarith [hB.range_pos]
  · rw [hW.ray_eq hB hT h hle]
    simp only [add_sub_cancel_left, abs_mul, abs_of_pos hs.1]
    refine mul_le_mul_of_nonneg_left ?_ hs.1.le
    set s := squeezedShare B.factor u
    have hn := (norm_fst_le _).trans ((norm_snd_le _).trans
      (Coordinates.SpiderMove.norm_staged_sub_le hB.toIsFit ⟨zero_le_one, le_rfl⟩
        (s • windowLine l[k.1].order B j)))
    simp only [Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
      Real.norm_eq_abs] at hn
    have hb0 : 0 ≤ b := (norm_nonneg _).trans (hT.inner _ (slot_mem_solid l[k.1].order
      (MoveBall.leg_mem_solid j hu))).2.2.le
    have h1 : |s * (windowLine l[k.1].order B j).2.1| ≤
        windowStop B K * ∑ i, |(windowLine l[k.1].order B i).2.1| := by
      have hs0 : 0 ≤ s := by
        refine le_trans ?_ ((strictMonoOn_squeezedShare hB.factor_mem).monotoneOn self_mem_Ici
          h.1 h.1)
        rw [squeezedShare_middle]
        exact mul_nonneg hB.factor_mem.1.le (by norm_num)
      rw [abs_mul, abs_of_nonneg hs0]
      exact mul_le_mul hle (Finset.single_le_sum (f := fun i =>
        |(windowLine l[k.1].order B i).2.1|) (fun i _ => abs_nonneg _) (Finset.mem_univ j))
          (abs_nonneg _) (hT.stop_mem hB).1.le
    simp only [windowReach]
    linarith [abs_sub_abs_le_abs_sub (staged B.forms B.ratio B.range 1
      (s • windowLine l[k.1].order B j)).2.1 (s * (windowLine l[k.1].order B j).2.1)]

end IsShownWindow

/-! ### The pieces beside the window -/

/-- A curve passes a band of heights once, monotonously, at the place `y` across. -/
def PassesBand (γ : ℝ → ℝ × ℝ × ℝ) (Z : Set ℝ) (y : ℝ) : Prop :=
  ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ ∃ up : Bool,
    (∀ t ∈ Ioo a b, 0 < outward up * deriv (fun x => (γ x).2.2) t) ∧
      (∀ z ∈ Z, (γ (if up then a else b)).2.2 < z ∧ z < (γ (if up then b else a)).2.2) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, (γ t).2.2 ∈ Z → t ∈ Icc a b ∧ (γ t).2.1 = y

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A A' : Boundary C} {D : Diagram A A'} {P : Type*} {curve : P → ℝ → ℝ × ℝ × ℝ}
  (Q : D.ShowsPieces curve) {leg : Fin 4 → P}

/-- **The pieces that pass a band beside four legs are spectators**: branches through the band,
from left to right, that keep their distance from the middle. -/
theorem exists_spectators [Finite P] (hγ : ∀ p, ContDiff ℝ ∞ (curve p)) {c d z z' : ℝ}
    (hzz : z ≤ z') (place : P → ℝ)
    (hpass : ∀ p ∉ range leg, ∀ t ∈ Icc (0 : ℝ) 1, (curve p t).2.2 ∈ Icc z z' →
      PassesBand (curve p) (Icc z z') (place p) ∧ d < |place p - c|)
    (hplace : ∀ p ∉ range leg, ∀ p' ∉ range leg, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (curve p t).2.2 ∈ Icc z z' → (curve p' t').2.2 ∈ Icc z z' → place p = place p' → p = p') :
    ∃ Ls Rs : List D.Branch, (∀ β ∈ Ls ++ Rs, β.bottom < z ∧ z' < β.top) ∧
      (Ls ++ Rs).Pairwise (Diagram.Branch.LeftOn (Icc z z')) ∧
      (∀ β ∈ Ls, ∀ t ∈ Icc β.start β.stop, β.height t ∈ Icc z z' →
        (D.strand β.ribbon t).2.1 < c - d) ∧
      (∀ β ∈ Rs, ∀ t ∈ Icc β.start β.stop, β.height t ∈ Icc z z' →
        c + d < (D.strand β.ribbon t).2.1) ∧
      ∀ p ∉ range leg, ∀ t ∈ Icc (0 : ℝ) 1, (curve p t).2.2 ∈ Icc z z' →
        ∃ β ∈ Ls ++ Rs, β.ribbon = Q.ribbon p ∧ Q.time p t ∈ Icc β.start β.stop := by
  classical
  set M := {p : P | p ∉ range leg ∧ ∃ t ∈ Icc (0 : ℝ) 1, (curve p t).2.2 ∈ Icc z z'}
  have hbr : ∀ p : M, ∃ β : D.Branch, β.bottom < z ∧ z' < β.top ∧ β.ribbon = Q.ribbon p.1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (curve p.1 t).2.2 ∈ Icc z z' →
        Q.time p.1 t ∈ Icc β.start β.stop) ∧
      ∀ t ∈ Icc β.start β.stop, β.height t ∈ Icc z z' →
        (D.strand β.ribbon t).2.1 = place p.1 := by
    rintro ⟨p, hp, t, ht, hm⟩
    obtain ⟨⟨a, b, ha, hab, hb, up, hup, hends, honce⟩, -⟩ := hpass p hp t ht hm
    set F := Q.follows (hγ p)
    have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
    refine ⟨F.branch hab hsub up hup, ?_, ?_, rfl, fun u hu hm => ?_, fun u hu hm => ?_⟩
    · rw [Diagram.FollowsCurve.branch_bottom]
      simpa [F, Diagram.ShowsPieces.follows] using (hends z (left_mem_Icc.2 hzz)).1
    · rw [Diagram.FollowsCurve.branch_top]
      simpa [F, Diagram.ShowsPieces.follows] using (hends z' (right_mem_Icc.2 hzz)).2
    · exact F.mem_branch_iff.2 ⟨u, (honce u hu hm).1, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := F.mem_branch_iff.1 hu
      rw [Diagram.Branch.height] at hm
      change (D.strand (Q.ribbon p) (Q.time p x)).2.1 = _
      have e : D.strand (Q.ribbon p) (Q.time p x) = curve p x := Q.strand_eq p x (hsub hx)
      rw [e]
      refine (honce x (hsub hx) ?_).2
      rw [← e]
      exact hm
  choose f hbot htop hrib hmem hacross using hbr
  have : Fintype M := Fintype.ofFinite _
  have hinj : Function.Injective fun p : M => place p.1 := by
    rintro ⟨p, hp, t, ht, hm⟩ ⟨p', hp', t', ht', hm'⟩ e
    exact Subtype.ext (hplace p hp p' hp' t ht t' ht' hm hm' e)
  set Ps := (Finset.univ : Finset M).toList.mergeSort fun a b => decide (place a.1 ≤ place b.1)
    with hPs
  have hsort : Ps.Pairwise fun a b => place a.1 < place b.1 := by
    have h₁ : Ps.Pairwise fun a b => decide (place a.1 ≤ place b.1) = true :=
      List.pairwise_mergeSort (fun a b c h h' => decide_eq_true
        ((of_decide_eq_true h).trans (of_decide_eq_true h')))
        (fun a b => by simpa using le_total (place a.1) (place b.1)) _
    have h₂ : Ps.Nodup := (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)
    exact (h₁.and h₂).imp fun h => (of_decide_eq_true h.1).lt_of_ne fun e => h.2 (hinj e)
  have hall : ∀ p : M, p ∈ Ps := fun p => (List.mergeSort_perm _ _).mem_iff.2 (by simp)
  have hfar : ∀ p : M, d < |place p.1 - c| := fun p => by
    obtain ⟨p, hp, t, ht, hm⟩ := p
    exact (hpass p hp t ht hm).2
  set Ls := (Ps.filter fun p => decide (place p.1 < c)).map f
  set Rs := (Ps.filter fun p => !decide (place p.1 < c)).map f
  have hfrom : ∀ β ∈ Ls ++ Rs, ∃ p, f p = β := fun β hβ => by
    rcases List.mem_append.1 hβ with h | h <;>
      obtain ⟨p, -, hp⟩ := List.mem_map.1 h <;> exact ⟨p, hp⟩
  have hleft : ∀ p q : M, place p.1 < place q.1 →
      Diagram.Branch.LeftOn (Icc z z') (f p) (f q) := fun p q hpq t ht t' ht' hm e => by
    rw [hacross p t ht hm, hacross q t' ht' (e.symm ▸ hm)]
    exact hpq
  refine ⟨Ls, Rs, fun β hβ => ?_, ?_, fun β hβ t ht hm => ?_, fun β hβ t ht hm => ?_,
    fun p hp t ht hm => ?_⟩
  · obtain ⟨p, rfl⟩ := hfrom β hβ
    exact ⟨hbot p, htop p⟩
  · refine List.pairwise_append.2 ⟨?_, ?_, fun β hβ β' hβ' => ?_⟩
    · exact List.pairwise_map.2 ((hsort.filter _).imp fun h => hleft _ _ h)
    · exact List.pairwise_map.2 ((hsort.filter _).imp fun h => hleft _ _ h)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hβ
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hβ'
      simp only [List.mem_filter, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
        at hp hq
      exact hleft p q (hp.2.trans_le (not_lt.1 hq.2))
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hβ
    simp only [List.mem_filter, decide_eq_true_eq] at hp
    have := hfar p
    rw [abs_of_neg (sub_neg.2 hp.2)] at this
    rw [hacross p t ht hm]
    linarith
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hβ
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hp
    have := hfar p
    rw [abs_of_nonneg (sub_nonneg.2 hp.2)] at this
    rw [hacross p t ht hm]
    linarith
  · refine ⟨f ⟨p, hp, t, ht, hm⟩, ?_, hrib _, hmem _ t ht hm⟩
    rw [List.mem_append, List.mem_map, List.mem_map]
    by_cases h : place p < c
    · exact Or.inl ⟨_, List.mem_filter.2 ⟨hall _, decide_eq_true h⟩, rfl⟩
    · exact Or.inr ⟨_, List.mem_filter.2 ⟨hall _, by simpa using not_lt.1 h⟩, rfl⟩

/-- **The other pieces of a picture are beside a window**: in its band they pass once, each at
its own place across, further from the middle than the legs. -/
structure IsBesideWindow (n : ℕ) (ε : ℝ) (B : Coordinates.SpiderMove) (K reach : ℝ)
    (curve : P → ℝ → ℝ × ℝ × ℝ) (leg : Fin 4 → P) (place : P → ℝ) : Prop where
  contDiff : ∀ p, ContDiff ℝ ∞ (curve p)
  passes : ∀ p ∉ range leg, ∀ t ∈ Icc (0 : ℝ) 1, (curve p t).2.2 ∈ windowBand n ε B K →
    PassesBand (curve p) (windowBand n ε B K) (place p) ∧
      (windowScale n ε).1 * reach < |place p - (windowCentre n ε B).1|
  apart : ∀ p ∉ range leg, ∀ p' ∉ range leg, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    (curve p t).2.2 ∈ windowBand n ε B K → (curve p' t').2.2 ∈ windowBand n ε B K →
      place p = place p' → p = p'

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
