import Canon.Lemmas.HigherFusion.Ribbon.LineEnds
import Canon.Lemmas.Tangle.Ribbon.CableTurns
import Canon.Lemmas.Tangle.Ribbon.FTTwist
import Canon.Tangle.FramedRibbon
import Mathlib.Data.Fin.Tuple.Sort

/-!
# A block of points turned once

Points of the middle line are turned once, counterclockwise seen against the third axis, through
strictly increasing coordinates in both directions, and their framings turn with them, possibly
stretched along the axes.  The class of their graphs is the twist of their word: the coordinates
deform straight to affine ones, in which the block is a cable turned rigidly.

## Main results

* `HigherFusion.Ribbon.IsTurn.heq_twist`: the class of the graphs is the twist.
-/

open Set Filter Topology Function
open scoped ContDiff Real

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

variable {n : ℕ}

/-- Coordinates, a phase of one turn and places in the plane for turning a block of points. -/
structure IsTurn (g₁ g₂ φ : ℝ → ℝ) (s : Fin n → ℝ) : Prop where
  smooth₁ : ContDiff ℝ ∞ g₁
  smooth₂ : ContDiff ℝ ∞ g₂
  mono₁ : StrictMono g₁
  mono₂ : StrictMono g₂
  centre₂ : g₂ 0 = 0
  smooth : ContDiff ℝ ∞ φ
  phase₀ : φ 0 = 0
  phase₁ : φ 1 = 2 * π
  injective : Injective s
  mem : ∀ i r, |r| ≤ |s i| → g₁ r ∈ Ioo (0 : ℝ) 1 ∧ g₂ r ∈ Ioo (-1 : ℝ) 1

/-- The turned place of a point. -/
def turnPoint (g₁ g₂ φ : ℝ → ℝ) (s : Fin n → ℝ) (i : Fin n) (h : ℝ) : ℝ × ℝ :=
  (g₁ (Real.cos (φ h) * s i), g₂ (Real.sin (φ h) * s i))

namespace IsTurn

variable {g₁ g₂ φ : ℝ → ℝ} {s : Fin n → ℝ}

/-- At every height the turned places are distinct. -/
theorem injective_turnPoint (ht : IsTurn g₁ g₂ φ s) (h : ℝ) :
    Injective fun i => turnPoint g₁ g₂ φ s i h := fun i j e => by
  simp only [turnPoint, Prod.mk.injEq] at e
  have e1 := ht.mono₁.injective e.1
  have e2 := ht.mono₂.injective e.2
  refine ht.injective ?_
  linear_combination Real.cos (φ h) * e1 + Real.sin (φ h) * e2 -
    (s i - s j) * Real.sin_sq_add_cos_sq (φ h)

/-- The turned places are in the square. -/
theorem turnPoint_mem (ht : IsTurn g₁ g₂ φ s) (i : Fin n) (h : ℝ) :
    (turnPoint g₁ g₂ φ s i h).1 ∈ Ioo (0 : ℝ) 1 ∧
      (turnPoint g₁ g₂ φ s i h).2 ∈ Ioo (-1 : ℝ) 1 :=
  ⟨(ht.mem i _ (by rw [abs_mul]
                   exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))).1,
    (ht.mem i _ (by rw [abs_mul]
                    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))).2⟩

/-- Coordinates between two pairs of coordinates. -/
theorem segment (ht : IsTurn g₁ g₂ φ s) {g₁' g₂' : ℝ → ℝ} (ht' : IsTurn g₁' g₂' φ s) {t : ℝ}
    (h : t ∈ Icc (0 : ℝ) 1) :
    IsTurn (fun r => (1 - t) * g₁ r + t * g₁' r) (fun r => (1 - t) * g₂ r + t * g₂' r) φ s where
  smooth₁ := (contDiff_const.mul ht.smooth₁).add (contDiff_const.mul ht'.smooth₁)
  smooth₂ := (contDiff_const.mul ht.smooth₂).add (contDiff_const.mul ht'.smooth₂)
  mono₁ _ _ hr := convex_lt h (ht.mono₁ hr) (ht'.mono₁ hr)
  mono₂ _ _ hr := convex_lt h (ht.mono₂ hr) (ht'.mono₂ hr)
  centre₂ := by simp [ht.centre₂, ht'.centre₂]
  smooth := ht.smooth
  phase₀ := ht.phase₀
  phase₁ := ht.phase₁
  injective := ht.injective
  mem i r hr :=
    ⟨convex_Ioo (0 : ℝ) 1 (ht.mem i r hr).1 (ht'.mem i r hr).1 (by linarith [h.2]) h.1 (by ring),
      convex_Ioo (-1 : ℝ) 1 (ht.mem i r hr).2 (ht'.mem i r hr).2 (by linarith [h.2]) h.1
        (by ring)⟩

/-- **The twist.**  The class of the graphs of a turned block, with framings that turn with it up
to stretching along the axes, is the twist of its word. -/
theorem heq_twist (ht : IsTurn g₁ g₂ φ s) {Γ : EndMoves n} (hΓ : Γ.IsStandard) {u : ℝ}
    (hp : ∀ i h, Γ.point i (h, u) = turnPoint g₁ g₂ φ s i h)
    (hq : ∀ i h, ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      Γ.frame i (h, u) = (A * Real.sin (φ h), -(B * Real.cos (φ h))))
    {a b : List Bool} {f : FramedHom a b} (hf : Γ.HasClass u f) :
    HEq f (FT.twist.hom.app (lineWord s fun i => Γ.speed i u : FT)) := by
  set M := ∑ i, |s i| with hM
  set ε := 1 / (4 * (M + 1)) with hε
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hε0 : 0 < ε := by positivity
  have hsmall : ∀ i r, |r| ≤ |s i| → |ε * r| < 1 / 4 := fun i r hr => by
    have hi : |s i| ≤ M := Finset.single_le_sum (fun j _ => abs_nonneg (s j)) (Finset.mem_univ i)
    rw [abs_mul, abs_of_pos hε0, hε, div_mul_eq_mul_div, one_mul,
      div_lt_iff₀ (by positivity)]
    linarith
  have hmodel : IsTurn (fun r => 1 / 2 + ε * r) (fun r => ε * r) φ s :=
    ⟨contDiff_const.add (contDiff_const.mul contDiff_id), contDiff_const.mul contDiff_id,
      (strictMono_id.const_mul hε0).const_add _, strictMono_id.const_mul hε0, mul_zero ε,
      ht.smooth, ht.phase₀, ht.phase₁, ht.injective, fun i r hr => by
        have := abs_lt.1 (hsmall i r hr)
        exact ⟨⟨by linarith [this.1], by linarith [this.2]⟩, by linarith [this.1],
          by linarith [this.2]⟩⟩
  -- straightening the coordinates and the framings
  set st := Real.smoothTransition
  have hst : ∀ r, st r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩
  have hne : ∀ i h t, t ∈ Icc (0 : ℝ) 1 →
      (1 - t) • Γ.frame i (h, u) + t • (Real.sin (φ h), -Real.cos (φ h)) ≠ 0 := by
    intro i h t htI e
    obtain ⟨A, B, hA, hB, e'⟩ := hq i h
    rw [e'] at e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero] at e1 e2
    have hpos : ∀ A : ℝ, 0 < A → 0 < (1 - t) * A + t := fun A hA => by
      rcases htI.1.lt_or_eq with h' | h'
      · nlinarith [htI.2]
      · simp [← h', hA]
    have hs : Real.sin (φ h) = 0 :=
      (mul_eq_zero.1 (show ((1 - t) * A + t) * Real.sin (φ h) = 0 by linarith)).resolve_left
        (hpos A hA).ne'
    have hc : Real.cos (φ h) = 0 :=
      (mul_eq_zero.1 (show ((1 - t) * B + t) * Real.cos (φ h) = 0 by linarith)).resolve_left
        (hpos B hB).ne'
    simpa [hs, hc] using Real.sin_sq_add_cos_sq (φ h)
  let Δ : EndMoves n :=
    { point := fun i q => turnPoint (fun r => (1 - st q.2) * g₁ r + st q.2 * (1 / 2 + ε * r))
        (fun r => (1 - st q.2) * g₂ r + st q.2 * (ε * r)) φ s i q.1
      frame := fun i q => (1 - st q.2) • Γ.frame i (q.1, u) +
        st q.2 • (Real.sin (φ q.1), -Real.cos (φ q.1))
      speed := fun i _ => Γ.speed i u
      point_contDiff := fun i => by
        have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => st q.2 :=
          Real.smoothTransition.contDiff.comp contDiff_snd
        have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.cos (φ q.1) * s i :=
          (Real.contDiff_cos.comp ht.smooth.fst').mul contDiff_const
        have hsn : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.sin (φ q.1) * s i :=
          (Real.contDiff_sin.comp ht.smooth.fst').mul contDiff_const
        exact ((((contDiff_const.sub h1).mul (ht.smooth₁.comp hc)).add
          (h1.mul (contDiff_const.add (contDiff_const.mul hc))))).prodMk
            (((contDiff_const.sub h1).mul (ht.smooth₂.comp hsn)).add
              (h1.mul (contDiff_const.mul hsn)))
      frame_continuous := fun i => by
        have h1 : Continuous fun q : ℝ × ℝ => st q.2 :=
          Real.smoothTransition.continuous.comp continuous_snd
        have h2 := ht.smooth.continuous.comp (continuous_fst (X := ℝ) (Y := ℝ))
        exact ((continuous_const.sub h1).smul ((Γ.frame_continuous i).comp
          (continuous_fst.prodMk continuous_const))).add (h1.smul
            ((Real.continuous_sin.comp h2).prodMk (Real.continuous_cos.comp h2).neg))
      speed_continuous := fun _ => continuous_const
      frame_ne := fun i q => hne i q.1 _ (hst q.2)
      speed_ne := fun i _ => Γ.speed_ne i u
      point_injective := fun q => (ht.segment hmodel (hst q.2)).injective_turnPoint q.1
      point_mem := fun i q => (ht.segment hmodel (hst q.2)).turnPoint_mem i q.1 }
  have hΔ : Δ.IsStandard := fun i w => by
    have h0 := (hΓ i u).1.2
    have h1 := (hΓ i u).2.2
    simp [Δ, turnPoint, ht.phase₀, ht.phase₁, ht.centre₂, h0, h1]
    ring
  have hg : Δ.HasClass 1 f :=
    (hf.congr (Γ' := Δ) (u' := 0) (fun i z => by simp [Δ, st, hp, turnPoint])
      (fun i z => by simp [Δ, st]) fun _ => rfl).of_family hΔ
  -- the rigid cable
  set σ := Tuple.sort s
  set x : Fin n → ℝ := fun k => 1 / 2 + ε * s (σ k) with hx
  have hσ : StrictMono fun k => s (σ k) :=
    (Tuple.monotone_sort s).strictMono_of_injective (ht.injective.comp σ.injective)
  have hc : IsCableConfig 1 (1 / 2) x :=
    ⟨one_pos, fun k l h => by simp only [hx]; nlinarith [hσ h],
      fun k => by simp only [hx, add_sub_cancel_left]; linarith [hsmall _ _ (le_refl |s (σ k)|)],
      fun k => by simp only [hx, add_sub_cancel_left]; linarith [hsmall _ _ (le_refl |s (σ k)|)],
      fun k => by simp only [hx, add_sub_cancel_left]; linarith [hsmall _ _ (le_refl |s (σ k)|)]⟩
  set d := fun k => decide (Γ.speed (σ k) u < 0)
  have hφ1 : φ 1 = ((1 : ℤ) : ℝ) * (2 * π) := by simp [ht.phase₁]
  have hb := hc.isGraphBraid_of_phase one_pos ht.smooth ht.phase₀ hφ1
  have hθ : IsGraphFraming 1 fun _ : Fin n => φ := isGraphFraming_of_phase ht.smooth ht.phase₀ hφ1
  have hX := hg.isClassOf_graphBraid hΔ hb hθ d σ σ.surjective
    (fun k z => by
      simp only [Δ, turnPoint, spinStrands, hx, add_sub_cancel_left, st,
        Real.smoothTransition.one]
      exact Prod.ext (by ring) (by ring))
    (fun k z _ => ⟨1, one_pos, by simp [Δ, st]⟩) fun k => rfl
  have hY := FramedHom.stacking.isClassOf_twistWordAut_zpow_spin 1 hc ht.smooth ht.phase₀ hφ1 hb
    hθ d
  -- the word
  have hword : lineWord s (fun i => Γ.speed i u) = List.ofFn d := by
    have : Std.Irrefl fun p q : ℝ × Bool => p.1 < q.1 := ⟨fun p => lt_irrefl p.1⟩
    rw [lineWord, (pairwise_linePairs ht.injective).eq_of_mem_iff
      (l₂ := List.ofFn fun k => (s (σ k), d k))
      (List.pairwise_ofFn.2 fun k l h => hσ h) fun p => by
        rw [mem_linePairs, List.mem_ofFn]
        exact ⟨fun ⟨i, hi⟩ => ⟨σ.symm i, by simp [hi, d]⟩,
          fun ⟨k, hk⟩ => ⟨σ k, by simp [← hk, d]⟩⟩, List.map_ofFn]
    rfl
  obtain ⟨hd, -⟩ := id hX
  obtain ⟨hd', -⟩ := id hY
  obtain rfl : a = List.ofFn d := hd.1.symm.trans hd'.1
  obtain rfl : b = List.ofFn d := hd.2.symm.trans hd'.2
  rw [hX.eq hY, hword, zpow_one]
  exact heq_of_eq (FT.classFunctor_map_twistApp (List.ofFn d))

end IsTurn

end HigherFusion.Ribbon
