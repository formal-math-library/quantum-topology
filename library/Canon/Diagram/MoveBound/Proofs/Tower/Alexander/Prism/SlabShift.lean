/-
Maps of the levels of a slab that carry columns and lines onto those at its foot.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Prism.MaxShift
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Shifts in a slab

In a slab there are columns, which move linearly with the height, and lines between two columns
each.  At a height a pinned shift of the line moves the columns to their places at the foot, and on
each vertical a pinned shift moves the heights of the lines over it to those at the foot, the
targets of the other lines being pushed down.  Both are squeezed to nothing far out, so that they
make a bijection of the plane with boundedly many pieces.

## Main definitions

* `LowDimensionalTopology.Tower.SlabShift`, `SlabShift.Fits`, `SlabShift.levelShift`.

## Main results

* `LowDimensionalTopology.Tower.SlabShift.Fits.levelShift_line`: the lines go onto those at the foot.
* `LowDimensionalTopology.Tower.SlabShift.Fits.exists_homeomorph`.
-/

open Set Function Filter

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A point kept within `B` of zero. -/
def clampTo (B x : ℝ) : ℝ :=
  max (-B) (min x B)

/-- A width that is full within `B` of zero and nought far out. -/
def fade (W B x : ℝ) : ℝ :=
  max 0 (min W (W + B - max x (-x)))

/-- A width is never negative. -/
theorem fade_nonneg (W B x : ℝ) : 0 ≤ fade W B x :=
  le_max_left _ _

/-- A width is at most the full one. -/
theorem fade_le {W : ℝ} (hW : 0 ≤ W) (B x : ℝ) : fade W B x ≤ W :=
  max_le hW (min_le_left _ _)

/-- Within `B` the width is full. -/
theorem fade_eq {W B x : ℝ} (hW : 0 ≤ W) (hx : |x| ≤ B) : fade W B x = W := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hx
  have : max x (-x) ≤ B := max_le h₂ (by linarith)
  rw [fade, min_eq_left (by linarith), max_eq_right hW]

/-- Far out the width is nought. -/
theorem fade_eq_zero {W B x : ℝ} (hx : W + B ≤ |x|) : fade W B x = 0 :=
  max_eq_left ((min_le_right _ _).trans (by
    rw [show max x (-x) = |x| from rfl]
    linarith))

/-- A clamped point is within the bound. -/
theorem abs_clampTo_le {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : |clampTo B x| ≤ B :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- A point within the bound stays. -/
theorem clampTo_eq {B x : ℝ} (hx : |x| ≤ B) : clampTo B x = x := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hx
  rw [clampTo, min_eq_left h₂, max_eq_right h₁]

/-- A continuous bijection that moves no point far is a homeomorphism. -/
theorem exists_homeomorph_of_norm_sub_le {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {f : E → E} (hf : Continuous f) (hb : Bijective f) {C : ℝ} (hC : ∀ x, ‖f x - x‖ ≤ C) :
    ∃ h : E ≃ₜ E, ⇑h = f := by
  have ht : Tendsto f (cocompact E) (cocompact E) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun x => ?_)
      (tendsto_atTop_add_const_right _ (-C) tendsto_norm_cobounded_atTop)
    linarith [hC x, norm_sub_norm_le x (f x), norm_sub_rev x (f x)]
  exact ⟨(isHomeomorph_iff_continuous_isClosedMap_bijective.2
    ⟨hf, (isProperMap_iff_tendsto_cocompact.2 ⟨hf, ht⟩).isClosedMap, hb⟩).homeomorph, rfl⟩

/-- Columns, lines between two of them, the foot of the slab and the constants of the shifts. -/
structure SlabShift (m : ℕ) where
  /-- The columns. -/
  col : Fin m → ℝ →ᵃ[ℝ] ℝ
  /-- The heights of the lines over a point at a height. -/
  line : Fin m → ℝ × ℝ →ᵃ[ℝ] ℝ
  /-- The left end of a line. -/
  lt : Fin m → Fin m
  /-- The right end of a line. -/
  rt : Fin m → Fin m
  /-- The foot of the slab. -/
  base : ℝ
  /-- The slope of the shift of the columns. -/
  colSlope : ℝ
  /-- The bound of the columns. -/
  colBound : ℝ
  /-- The slope of the shift of the lines. -/
  lineSlope : ℝ
  /-- The bound of the lines. -/
  lineBound : ℝ
  /-- The push of the lines that are not over a point. -/
  push : ℝ

namespace SlabShift

variable {m : ℕ} (D : SlabShift m)

/-- The shift of the columns at a height. -/
def colShift (t x : ℝ) : ℝ :=
  pinShift D.colSlope (3 * D.colBound) (fun j => D.col j t) (fun j => D.col j D.base) x

/-- How far a point is from being under a line. -/
def spanGap (e : Fin m) (t x : ℝ) : ℝ :=
  max 0 (max (D.col (D.lt e) t - x) (x - D.col (D.rt e) t))

/-- The target of a line over a point. -/
def lineTarget (e : Fin m) (t x : ℝ) : ℝ :=
  D.line e (D.base, D.colShift t x) + -D.push * D.spanGap e t x

/-- The shift of the heights over a point. -/
def heightShift (t x y : ℝ) : ℝ :=
  squeezeShift (fade (6 * D.lineBound) D.colBound x)
    (pinShift D.lineSlope (3 * D.lineBound) (fun e => D.line e (t, clampTo D.colBound x))
      (fun e => D.lineTarget e t (clampTo D.colBound x)) y) y

/-- The map of the plane at a height. -/
def levelShift (t : ℝ) (z : ℂ) : ℂ :=
  ⟨squeezeShift (fade (6 * D.colBound) D.lineBound (D.heightShift t z.re z.im))
      (D.colShift t z.re) z.re, D.heightShift t z.re z.im⟩

/-- The constants fit the data up to the height `top`. -/
structure Fits (top : ℝ) : Prop where
  base_le : D.base ≤ top
  two_le_colSlope : 2 ≤ D.colSlope
  two_le_lineSlope : 2 ≤ D.lineSlope
  push_nonneg : 0 ≤ D.push
  colBound_nonneg : 0 ≤ D.colBound
  lineBound_nonneg : 0 ≤ D.lineBound
  abs_col_le : ∀ j, ∀ t ∈ Icc D.base top, |D.col j t| ≤ D.colBound
  abs_line_le : ∀ e, ∀ t ∈ Icc D.base top, ∀ x : ℝ, |x| ≤ D.colBound →
    |D.line e (t, x)| ≤ D.lineBound ∧ |D.line e (D.base, D.colShift t x)| ≤ D.lineBound
  col_le : ∀ j k, ∀ t ∈ Icc D.base top,
    D.col k D.base + bendShift D.colSlope (D.col j t - D.col k t) ≤ D.col j D.base
  line_le : ∀ e f, ∀ t ∈ Icc D.base top, ∀ x ∈ Icc (D.col (D.lt e) t) (D.col (D.rt e) t),
    D.lineTarget f t x + bendShift D.lineSlope (D.line e (t, x) - D.line f (t, x)) ≤
      D.line e (D.base, D.colShift t x)

variable {D} {top : ℝ} (hD : D.Fits top) {t : ℝ}

include hD

/-- The foot lies in the slab. -/
theorem Fits.base_mem : D.base ∈ Icc D.base top :=
  ⟨le_rfl, hD.base_le⟩

/-- The target of a line is not too high. -/
theorem Fits.lineTarget_le (ht : t ∈ Icc D.base top) (e : Fin m) (x : ℝ) :
    D.lineTarget e t (clampTo D.colBound x) ≤ D.lineBound := by
  have h := abs_le.1 (hD.abs_line_le e t ht _ (abs_clampTo_le hD.colBound_nonneg x)).2
  have : 0 ≤ D.push * D.spanGap e t (clampTo D.colBound x) :=
    mul_nonneg hD.push_nonneg (le_max_left _ _)
  rw [lineTarget]
  linarith [h.2]

/-- The shift of the columns fixes points far out. -/
theorem Fits.colShift_eq_self (ht : t ∈ Icc D.base top) {x : ℝ} (hx : 3 * D.colBound ≤ |x|) :
    D.colShift t x = x :=
  pinShift_eq_self hD.two_le_colSlope le_rfl (by linarith [hD.colBound_nonneg])
    (fun j => ⟨hD.abs_col_le j t ht, (abs_le.1 (hD.abs_col_le j _ hD.base_mem)).2⟩) hx

/-- The shift of the columns moves no point far. -/
theorem Fits.abs_colShift_sub_le (ht : t ∈ Icc D.base top) (x : ℝ) :
    |D.colShift t x - x| ≤ 6 * D.colBound :=
  (abs_pinShift_sub_le hD.two_le_colSlope le_rfl (by linarith [hD.colBound_nonneg])
    (fun j => ⟨hD.abs_col_le j t ht, (abs_le.1 (hD.abs_col_le j _ hD.base_mem)).2⟩) x).trans_eq
    (by ring)

/-- The shift of the columns carries each to its place at the foot. -/
theorem Fits.colShift_col (ht : t ∈ Icc D.base top) (j : Fin m) :
    D.colShift t (D.col j t) = D.col j D.base :=
  pinShift_apply (b := fun j => D.col j t) (c := fun j => D.col j D.base) (f := j)
    hD.two_le_colSlope le_rfl (hD.abs_col_le j t ht)
    (abs_le.1 (hD.abs_col_le j _ hD.base_mem)).1 fun k => hD.col_le j k t ht

/-- The shift of the columns is increasing. -/
theorem Fits.strictMono_colShift (t : ℝ) : StrictMono (D.colShift t) :=
  strictMono_pinShift (one_le_two.trans hD.two_le_colSlope) _ _

/-- The shift of the heights is increasing. -/
theorem Fits.strictMono_heightShift (t x : ℝ) : StrictMono (D.heightShift t x) :=
  strictMono_squeezeShift _ (strictMono_pinShift (one_le_two.trans hD.two_le_lineSlope) _ _)

/-- The shift of the heights fixes points far up and down and over points far out. -/
theorem Fits.heightShift_eq_self (ht : t ∈ Icc D.base top) {x y : ℝ}
    (h : 3 * D.lineBound ≤ |y| ∨ 6 * D.lineBound + D.colBound ≤ |x|) :
    D.heightShift t x y = y := by
  rcases h with h | h
  · rw [heightShift, pinShift_eq_self hD.two_le_lineSlope le_rfl
      (by linarith [hD.lineBound_nonneg]) (fun e => ?_) h, squeezeShift_self (fade_nonneg _ _ _)]
    exact ⟨(hD.abs_line_le e t ht _ (abs_clampTo_le hD.colBound_nonneg x)).1,
      hD.lineTarget_le ht e x⟩
  · rw [heightShift, fade_eq_zero h, squeezeShift_zero]

/-- The map at a height fixes points far out. -/
theorem Fits.levelShift_eq_self (ht : t ∈ Icc D.base top) {z : ℂ}
    (h : 6 * D.lineBound + 6 * D.colBound ≤ |z.re| ∨ 6 * D.lineBound + 6 * D.colBound ≤ |z.im|) :
    D.levelShift t z = z := by
  have := hD.colBound_nonneg
  have := hD.lineBound_nonneg
  have hy : D.heightShift t z.re z.im = z.im :=
    hD.heightShift_eq_self ht (h.symm.imp (le_trans (by linarith)) (le_trans (by linarith)))
  refine Complex.ext ?_ hy
  show squeezeShift _ (D.colShift t z.re) z.re = z.re
  rcases h with h | h
  · rw [hD.colShift_eq_self ht ((le_trans (by linarith)) h),
      squeezeShift_self (fade_nonneg _ _ _)]
  · rw [hy, fade_eq_zero ((le_trans (by linarith)) h), squeezeShift_zero]

/-- The map at a height moves no point far. -/
theorem Fits.norm_levelShift_sub_le (t : ℝ) (z : ℂ) :
    ‖D.levelShift t z - z‖ ≤ 6 * D.colBound + 6 * D.lineBound := by
  have key : ∀ {W ρ v x : ℝ}, 0 ≤ ρ → ρ ≤ W → |squeezeShift ρ v x - x| ≤ W := fun {W ρ v x} h0 hW =>
    abs_le.2 ⟨by
      have : x - ρ ≤ squeezeShift ρ v x := le_max_left _ _
      linarith, by
      have : squeezeShift ρ v x ≤ x + ρ := max_le (by linarith) (min_le_left _ _)
      linarith⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_) <;>
    simp only [levelShift, Complex.sub_re, Complex.sub_im]
  · exact key (fade_nonneg _ _ _) (fade_le (by linarith [hD.colBound_nonneg]) _ _)
  · exact key (fade_nonneg _ _ _) (fade_le (by linarith [hD.lineBound_nonneg]) _ _)

/-- The map at a height is bijective. -/
theorem Fits.bijective_levelShift (ht : t ∈ Icc D.base top) : Bijective (D.levelShift t) := by
  have hy : ∀ x, Bijective (D.heightShift t x) := fun x =>
    bijective_of_eq_self (hD.strictMono_heightShift t x)
      (continuous_squeezeShift continuous_const
        (continuous_pinShift continuous_const continuous_const continuous_id) continuous_id)
      fun y hy => hD.heightShift_eq_self ht (Or.inl hy)
  have hx : ∀ ρ, 0 ≤ ρ → Bijective fun x => squeezeShift ρ (D.colShift t x) x := fun ρ hρ =>
    bijective_of_eq_self (strictMono_squeezeShift ρ (hD.strictMono_colShift t))
      (continuous_squeezeShift continuous_const
        (continuous_pinShift continuous_const continuous_const continuous_id) continuous_id)
      fun x hx => by rw [hD.colShift_eq_self ht hx, squeezeShift_self hρ]
  constructor
  · intro z w h
    simp only [levelShift, Complex.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    rw [h₂] at h₁
    have hre : z.re = w.re := (hx _ (fade_nonneg _ _ _)).1 h₁
    rw [hre] at h₂
    exact Complex.ext hre ((hy _).1 h₂)
  · intro w
    obtain ⟨x, hx'⟩ := (hx _ (fade_nonneg (6 * D.colBound) D.lineBound w.im)).2 w.re
    obtain ⟨y, hy'⟩ := (hy x).2 w.im
    exact ⟨⟨x, y⟩, Complex.ext (by simpa [levelShift, hy'] using hx') hy'⟩

/-- **A line goes onto its place at the foot.** -/
theorem Fits.levelShift_line (ht : t ∈ Icc D.base top) (e : Fin m) {x : ℝ}
    (hx : x ∈ Icc (D.col (D.lt e) t) (D.col (D.rt e) t)) :
    D.levelShift t ⟨x, D.line e (t, x)⟩ = ⟨D.colShift t x, D.line e (D.base, D.colShift t x)⟩ := by
  have := hD.colBound_nonneg
  have := hD.lineBound_nonneg
  have hxB : |x| ≤ D.colBound := abs_le.2
    ⟨(abs_le.1 (hD.abs_col_le (D.lt e) t ht)).1.trans hx.1,
      hx.2.trans (abs_le.1 (hD.abs_col_le (D.rt e) t ht)).2⟩
  have hown : D.lineTarget e t x = D.line e (D.base, D.colShift t x) := by
    rw [lineTarget, show D.spanGap e t x = 0 from
      max_eq_left (max_le (by linarith [hx.1]) (by linarith [hx.2]))]
    ring
  have hclamp : clampTo D.colBound x = x := clampTo_eq hxB
  have hpin : pinShift D.lineSlope (3 * D.lineBound) (fun f => D.line f (t, x))
      (fun f => D.lineTarget f t x) (D.line e (t, x)) = D.lineTarget e t x :=
    pinShift_apply (b := fun f => D.line f (t, x)) (c := fun f => D.lineTarget f t x) (f := e)
      hD.two_le_lineSlope le_rfl (hD.abs_line_le e t ht x hxB).1
      (by rw [hown]; exact (abs_le.1 (hD.abs_line_le e t ht x hxB).2).1)
      fun f => (hD.line_le e f t ht x hx).trans_eq hown.symm
  have hy : D.heightShift t x (D.line e (t, x)) = D.line e (D.base, D.colShift t x) := by
    rw [heightShift, fade_eq (by linarith) hxB, hclamp, hpin, hown, squeezeShift_eq]
    have hle := abs_pinShift_sub_le (M := D.lineSlope) (R := 3 * D.lineBound)
      (b := fun f => D.line f (t, x)) (c := fun f => D.lineTarget f t x) hD.two_le_lineSlope le_rfl
      (by linarith) (fun f => ⟨(hD.abs_line_le f t ht x hxB).1, by
        have := hD.lineTarget_le ht f x
        rwa [hclamp] at this⟩) (D.line e (t, x))
    rw [hpin, hown] at hle
    linarith
  refine Complex.ext ?_ hy
  show squeezeShift (fade _ _ (D.heightShift t x (D.line e (t, x)))) (D.colShift t x) x = _
  rw [hy, fade_eq (by linarith) (hD.abs_line_le e t ht x hxB).2,
    squeezeShift_eq (hD.abs_colShift_sub_le ht x)]

/-- **The maps at the heights given by a piecewise linear choice make a homeomorphism** of space
that keeps the heights, with boundedly many pieces. -/
theorem Fits.exists_homeomorph {σ : ℝ → ℝ} (hσ : Continuous σ) (hσI : ∀ t, σ t ∈ Icc D.base top)
    (hσp : HasPiecesOn 4 (fun q : ℝ × ℂ => σ q.1) univ) :
    ∃ h : ℝ × ℂ ≃ₜ ℝ × ℂ, HasPieces (10 ^ 15 * (m + 2) ^ 4) h ∧
      ∀ q, h q = (q.1, D.levelShift (σ q.1) q.2) := by
  let f : ℝ × ℂ → ℝ × ℂ := fun q => (q.1, D.levelShift (σ q.1) q.2)
  have hσ' : Continuous fun q : ℝ × ℂ => σ q.1 := hσ.comp continuous_fst
  have hre : Continuous fun q : ℝ × ℂ => q.2.re := Complex.continuous_re.comp continuous_snd
  have him : Continuous fun q : ℝ × ℂ => q.2.im := Complex.continuous_im.comp continuous_snd
  have hcl : Continuous fun q : ℝ × ℂ => clampTo D.colBound q.2.re := by
    unfold clampTo; fun_prop
  have hcol : ∀ j, Continuous (D.col j) := fun j => (D.col j).continuous_of_finiteDimensional
  have hline : ∀ e, Continuous (D.line e) := fun e => (D.line e).continuous_of_finiteDimensional
  have hξ : ∀ {x : ℝ × ℂ → ℝ}, Continuous x → Continuous fun q => D.colShift (σ q.1) (x q) :=
    fun hx => continuous_pinShift (continuous_pi fun j => (hcol j).comp hσ')
      (continuous_pi fun j => continuous_const) hx
  have hH : Continuous fun q : ℝ × ℂ => D.heightShift (σ q.1) q.2.re q.2.im := by
    refine continuous_squeezeShift (by unfold fade; fun_prop) (continuous_pinShift
      (continuous_pi fun e => (hline e).comp (hσ'.prodMk hcl)) (continuous_pi fun e => ?_) him) him
    simp only [lineTarget, spanGap]
    exact ((hline e).comp (continuous_const.prodMk (hξ hcl))).add (continuous_const.mul
      (continuous_const.max (((hcol _).comp hσ').sub hcl |>.max (hcl.sub ((hcol _).comp hσ')))))
  have hf : Continuous f := by
    refine continuous_fst.prodMk ?_
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_squeezeShift (by unfold fade; fun_prop) (hξ hre) hre).prodMk hH)
  have hbij : Bijective f := by
    constructor
    · rintro ⟨t, z⟩ ⟨t', z'⟩ h
      simp only [f, Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [(hD.bijective_levelShift (hσI t)).1 h]
    · rintro ⟨t, w⟩
      obtain ⟨z, hz⟩ := (hD.bijective_levelShift (hσI t)).2 w
      exact ⟨(t, z), by simp [f, hz]⟩
  obtain ⟨h, hh⟩ := exists_homeomorph_of_norm_sub_le hf hbij
    (C := 6 * D.colBound + 6 * D.lineBound) fun q => by
    have := hD.norm_levelShift_sub_le (σ q.1) q.2
    have := hD.colBound_nonneg
    have := hD.lineBound_nonneg
    simp only [f, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
    exact max_le (by linarith) ‹_›
  refine ⟨h, ?_, fun q => by rw [hh]⟩
  rw [hh]
  -- the pieces
  have pre : HasPiecesOn 1 (fun q : ℝ × ℂ => q.2.re) univ :=
    hasPiecesOn_affine (Complex.reCLM.toLinearMap ∘ₗ LinearMap.snd ℝ ℝ ℂ).toAffineMap univ
  have pim : HasPiecesOn 1 (fun q : ℝ × ℂ => q.2.im) univ :=
    hasPiecesOn_affine (Complex.imCLM.toLinearMap ∘ₗ LinearMap.snd ℝ ℝ ℂ).toAffineMap univ
  have pfade : ∀ {L : ℕ} {g : ℝ × ℂ → ℝ} (W B : ℝ), HasPiecesOn L g univ →
      HasPiecesOn (1 + (1 + (L + L))) (fun q => fade W B (g q)) univ := fun {L g} W B hg =>
    ((hasPiecesOn_max (hasPiecesOn_const (0 : ℝ)) (hasPiecesOn_min (hasPiecesOn_const W)
      (hasPiecesOn_sub (hasPiecesOn_const (W + B))
        (hasPiecesOn_max hg (hasPiecesOn_const_mul (-1) hg))))).congr fun q _ => by
          simp [fade]).mono (by simp)
  have pcl : HasPiecesOn 3 (fun q : ℝ × ℂ => clampTo D.colBound q.2.re) univ :=
    hasPiecesOn_clampReal D.colBound pre
  have pcol : ∀ j, HasPiecesOn 4 (fun q : ℝ × ℂ => D.col j (σ q.1)) univ := fun j =>
    ((hasPiecesOn_affine (D.col j) univ).comp hσp (mapsTo_univ _ _)).mono le_rfl
  have pξ : ∀ {L : ℕ} {g : ℝ × ℂ → ℝ}, HasPiecesOn L g univ →
      HasPiecesOn (2 * (m + 2) * 1 * 4 * ((L + 2) * (L + 2) * L))
        (fun q => D.colShift (σ q.1) (g q)) univ := fun hg => by
    have := hasPiecesOn_pinShift (M := D.colSlope) (R := 3 * D.colBound) pcol
      (c := fun _ j => D.col j D.base) (fun j => hasPiecesOn_const (D.col j D.base)) hg
      (by norm_num) Nat.one_pos
    rwa [Fintype.card_fin] at this
  have ptarget : ∀ e, HasPiecesOn (15000 * (m + 2))
      (fun q : ℝ × ℂ => D.lineTarget e (σ q.1) (clampTo D.colBound q.2.re)) univ := fun e => by
    have h₁ : HasPiecesOn (2 * (m + 2) * 1 * 4 * ((3 + 2) * (3 + 2) * 3))
        (fun q : ℝ × ℂ => D.line e (D.base, D.colShift (σ q.1) (clampTo D.colBound q.2.re))) univ :=
      (hasPiecesOn_affine₂ (hasPiecesOn_const D.base) (pξ pcl) (D.line e)).mono (by simp)
    have h₂ : HasPiecesOn (1 + (4 * 3 + 3 * 4))
        (fun q : ℝ × ℂ => D.spanGap e (σ q.1) (clampTo D.colBound q.2.re)) univ :=
      hasPiecesOn_max (hasPiecesOn_const (0 : ℝ))
        (hasPiecesOn_max (hasPiecesOn_sub (pcol _) pcl) (hasPiecesOn_sub pcl (pcol _)))
    exact (hasPiecesOn_add h₁ (hasPiecesOn_const_mul (-D.push) h₂)).mono (by linarith)
  obtain ⟨L, hL, pheight⟩ : ∃ L, L ≤ 4000000 * (m + 2) ^ 2 ∧ HasPiecesOn L
      (fun q : ℝ × ℂ => D.heightShift (σ q.1) q.2.re q.2.im) univ := by
    have hp := hasPiecesOn_pinShift (M := D.lineSlope) (R := 3 * D.lineBound) (Lb := 4 * 3)
      (b := fun q e => D.line e (σ q.1, clampTo D.colBound q.2.re))
      (fun e => hasPiecesOn_affine₂ hσp pcl (D.line e)) ptarget pim (by norm_num) (by positivity)
    refine ⟨_, ?_, hasPiecesOn_squeezeShift (pfade (6 * D.lineBound) D.colBound pre) hp pim⟩
    rw [Fintype.card_fin]
    have : 1 ≤ (m + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc _ = 8 + 3240000 * (m + 2) ^ 2 := by ring
      _ ≤ _ := by linarith
  have hxy := (hasPiecesOn_affine₂ (hasPiecesOn_squeezeShift
    (pfade (6 * D.colBound) D.lineBound pheight) (pξ pre) pre) pheight
    Complex.equivRealProdCLM.symm.toLinearEquiv.toLinearMap.toAffineMap)
  refine (((hasPieces_one (LinearMap.fst ℝ ℝ ℂ).toAffineMap).prodMk hxy).congr
    fun q _ => by simp [f, levelShift, Complex.ext_iff]).mono ?_
  calc 1 * ((2 * (1 * (1 + (1 + (L + L)))) + 2 * (m + 2) * 1 * 4 * ((1 + 2) * (1 + 2) * 1)) * L)
      ≤ (4 * L + 80 * (m + 2) ^ 2) * L := by
        have : m + 2 ≤ (m + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
        rw [one_mul]
        refine Nat.mul_le_mul_right _ ?_
        linarith
    _ ≤ (4 * (4000000 * (m + 2) ^ 2) + 80 * (m + 2) ^ 2) * (4000000 * (m + 2) ^ 2) := by gcongr
    _ = (4 * 4000000 + 80) * 4000000 * (m + 2) ^ 4 := by ring
    _ ≤ 10 ^ 15 * (m + 2) ^ 4 := Nat.mul_le_mul_right _ (by norm_num)

end SlabShift

end LowDimensionalTopology.Tower
