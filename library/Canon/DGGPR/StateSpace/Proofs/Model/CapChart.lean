/-
A column round the coupon of a filling and the arch of a cap, in the cube of the bend.
-/
import Canon.DGGPR.StateSpace.Proofs.Model.CapColumn
import Canon.DGGPR.StateSpace.Proofs.Model.RowCube
import Canon.DGGPR.StateSpace.Proofs.Twists.TurnedColumn

/-!
# The column with a cap in the cube

The coordinates of a column with a cap put the column into the middle plane of the cube of the
bend, slightly thickened: away from the half of the cap low down, at the half up to the top.

## Main definitions

* `FieldTheoryResults.DGGPR.capWeight`, `FieldTheoryResults.DGGPR.capTime`: the height at an abscissa.
* `FieldTheoryResults.DGGPR.capPlace`, `FieldTheoryResults.DGGPR.capChart`: the coordinates in the cube.

## Main results

* `FieldTheoryResults.DGGPR.exists_capScale`: a thickening inside the domain of the bend.
* `FieldTheoryResults.DGGPR.image_straightPoints`, `FieldTheoryResults.DGGPR.capChart_turnBox`.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB Set Filter DGGPR DGGPR.Spanning
open DGGPR.StateSpace
open DefectTQFT.HandlebodyModel (layer layer_pos)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {g : ℕ} {b : Bool} {X h₀ h₁ : ℝ → ℝ} {κ : ℝ}

/-! ### The height at an abscissa -/

variable (b) in
/-- One about the half of the cap, zero from `3/10` off its centre. -/
def capWeight (a : ℝ) : ℝ :=
  Real.smoothTransition (10 * (a - capCentre b + 3 / 10)) *
    Real.smoothTransition (10 * (3 / 10 - (a - capCentre b)))

theorem contDiff_capWeight : ContDiff ℝ ∞ (capWeight b) :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem capWeight_mem (a : ℝ) : capWeight b a ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

theorem capWeight_near {a : ℝ} (ha : |a - capCentre b| ≤ 1 / 5) : capWeight b a = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ha
  rw [capWeight, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem capWeight_far {a : ℝ} (ha : 3 / 10 ≤ |a - capCentre b|) : capWeight b a = 0 := by
  rcases le_abs.1 ha with h | h
  · rw [capWeight, Real.smoothTransition.zero_of_nonpos (x := 10 * (3 / 10 - (a - capCentre b)))
      (by linarith), mul_zero]
  · rw [capWeight, Real.smoothTransition.zero_of_nonpos (x := 10 * (a - capCentre b + 3 / 10))
      (by linarith), zero_mul]

variable (b h₀ h₁) in
/-- The height in the cube of a height of the column, at an abscissa. -/
def capTime (a o : ℝ) : ℝ :=
  h₀ o + capWeight b a * (h₁ o - h₀ o)

theorem capTime_far {a : ℝ} (ha : 3 / 10 ≤ |a - capCentre b|) (o : ℝ) :
    capTime b h₀ h₁ a o = h₀ o := by
  rw [capTime, capWeight_far ha]
  ring

theorem capTime_near {a : ℝ} (ha : |a - capCentre b| ≤ 1 / 5) (o : ℝ) :
    capTime b h₀ h₁ a o = h₁ o := by
  rw [capTime, capWeight_near ha]
  ring

namespace IsCapColumn

variable (hc : IsCapColumn g b X h₀ h₁)
include hc

theorem strictMono_abscissa : StrictMono X :=
  strictMono_of_deriv_pos hc.deriv_abscissa_pos

theorem capTime_low {o : ℝ} (ho : o ∈ Icc (-1 : ℝ) (1 / 3)) (a : ℝ) :
    capTime b h₀ h₁ a o = h₀ o := by
  rw [capTime, hc.high_low o ho]
  ring

theorem hasDerivAt_capTime (a o : ℝ) :
    HasDerivAt (capTime b h₀ h₁ a) (deriv h₀ o + capWeight b a * (deriv h₁ o - deriv h₀ o)) o :=
  (hc.contDiff_low.differentiable (by simp) o).hasDerivAt.add
    (((hc.contDiff_high.differentiable (by simp) o).hasDerivAt.sub
      (hc.contDiff_low.differentiable (by simp) o).hasDerivAt).const_mul _)

theorem capSpeed_pos (a o : ℝ) :
    0 < deriv h₀ o + capWeight b a * (deriv h₁ o - deriv h₀ o) := by
  obtain ⟨w0, w1⟩ := capWeight_mem (b := b) a
  rcases w1.eq_or_lt with e | e
  · rw [e]
    linarith [hc.deriv_high_pos o]
  · nlinarith [hc.deriv_low_pos o, hc.deriv_high_pos o]

theorem strictMono_capTime (a : ℝ) : StrictMono (capTime b h₀ h₁ a) :=
  strictMono_of_deriv_pos fun o => by
    rw [(hc.hasDerivAt_capTime a o).deriv]
    exact hc.capSpeed_pos a o

end IsCapColumn

/-! ### The coordinates in the cube -/

variable (g b h₀ h₁ κ) in
/-- The cube coordinates of an abscissa, a height of the column and a depth across the plane. -/
def capPlace (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Handlebody.xinv g p.1, 1 / 2 - κ * p.2.2, capTime b h₀ h₁ p.1 p.2.1)

variable (g b X h₀ h₁ κ) in
/-- The column with a cap in the cube. -/
def capChart (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  capPlace g b h₀ h₁ κ (couponColumn X id p)

namespace IsCapColumn

variable (hc : IsCapColumn g b X h₀ h₁)
include hc

theorem contDiff_capPlace : ContDiff ℝ ∞ (capPlace g b h₀ h₁ κ) := by
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  refine ((contDiff_fst.add contDiff_const).div_const _).prodMk ((by fun_prop : ContDiff ℝ ∞
    fun p : ℝ × ℝ × ℝ => 1 / 2 - κ * p.2.2).prodMk ?_)
  exact (hc.contDiff_low.comp h2).add ((contDiff_capWeight.comp contDiff_fst).mul
    ((hc.contDiff_high.comp h2).sub (hc.contDiff_low.comp h2)))

theorem fderiv_capPlace (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (capPlace g b h₀ h₁ κ) p v = (v.1 / (3 * g + 6), -(κ * v.2.2),
      deriv (capWeight b) p.1 * (h₁ p.2.1 - h₀ p.2.1) * v.1 +
        (deriv h₀ p.2.1 + capWeight b p.1 * (deriv h₁ p.2.1 - deriv h₀ p.2.1)) * v.2.1) := by
  have f1 := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have f2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)).comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have f3 := (hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have h0 := (hc.contDiff_low.differentiable (by simp) p.2.1).hasDerivAt.comp_hasFDerivAt p f2
  have h1 := (hc.contDiff_high.differentiable (by simp) p.2.1).hasDerivAt.comp_hasFDerivAt p f2
  have hw := (contDiff_capWeight.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt
    (f := Prod.fst) p f1 (h₂ := capWeight b)
  have H : HasFDerivAt (capPlace g b h₀ h₁ κ) _ p :=
    ((((f1.add_const (3 / 2 : ℝ)).mul_const (3 * (g : ℝ) + 6)⁻¹).prodMk
      (((f3.const_mul κ).const_sub (1 / 2 : ℝ)).prodMk (h0.add (hw.mul (h1.sub h0))))
      ).congr_of_eventuallyEq (Eventually.of_forall fun q => by
        simp [capPlace, Handlebody.xinv, capTime, div_eq_mul_inv]))
  rw [H.fderiv]
  simp [div_eq_mul_inv]
  constructor <;> ring

theorem contDiff_capChart : ContDiff ℝ ∞ (capChart g b X h₀ h₁ κ) :=
  hc.contDiff_capPlace.comp (contDiff_couponColumn hc.contDiff_abscissa contDiff_id)

theorem injective_capChart (hκ : κ ≠ 0) : Function.Injective (capChart g b X h₀ h₁ κ) :=
  fun p q e => injective_couponColumn hc.strictMono_abscissa strictMono_id (by
    set v := couponColumn X id p
    set w := couponColumn X id q
    obtain ⟨e1, e2, e3⟩ : Handlebody.xinv g v.1 = Handlebody.xinv g w.1 ∧
        1 / 2 - κ * v.2.2 = 1 / 2 - κ * w.2.2 ∧
          capTime b h₀ h₁ v.1 v.2.1 = capTime b h₀ h₁ w.1 w.2.1 :=
      ⟨congrArg Prod.fst e, congrArg (fun r => r.2.1) e, congrArg (fun r => r.2.2) e⟩
    have e1' : v.1 = w.1 := by
      simpa [xinv_left_inverse] using congrArg (fun x => (3 * (g : ℝ) + 6) * x - 3 / 2) e1
    rw [e1'] at e3
    exact Prod.ext e1' (Prod.ext ((hc.strictMono_capTime _).injective e3)
      (mul_left_cancel₀ hκ (by linarith))))

theorem preservesAt_capChart (hκ : 0 < κ) (p : ℝ × ℝ × ℝ) :
    spaceManifoldOrientation.PreservesAt spaceManifoldOrientation (capChart g b X h₀ h₁ κ) p := by
  refine Manifold.Orientation.PreservesAt.comp (g := capPlace g b h₀ h₁ κ) ?_
    (preservesAt_couponColumn hc.contDiff_abscissa contDiff_id hc.deriv_abscissa_pos
      (fun t => by simp) p) (hc.contDiff_capPlace.contMDiff.mdifferentiableAt (by simp))
    ((contDiff_couponColumn hc.contDiff_abscissa contDiff_id).contMDiff.mdifferentiableAt
      (by simp))
  refine preservesAt_space_of_det3_pos ?_
  have hG : (0 : ℝ) < 3 * g + 6 := by positivity
  simp only [hc.fderiv_capPlace, det3]
  simp
  exact mul_pos (inv_pos.2 hG) (mul_pos (hc.capSpeed_pos _ _) hκ)

/-- **A thickening inside the domain of the bend.** -/
theorem exists_capScale : ∃ κ > (0 : ℝ), ∀ p ∈ column,
    capChart g b X h₀ h₁ κ p ∈ rowNhd g Shrink.id := by
  have hcont : Continuous fun q : ℝ × ℝ × ℝ × ℝ => capChart g b X h₀ h₁ q.1 q.2 := by
    have hw : Continuous (capWeight b) := contDiff_capWeight.continuous
    have hX := hc.contDiff_abscissa.continuous
    have hsh := contDiff_shearPlace.continuous
    have hl := hc.contDiff_low.continuous
    have hh := hc.contDiff_high.continuous
    unfold capChart capPlace capTime couponColumn Handlebody.xinv
    fun_prop
  obtain ⟨x0, -, -, x1⟩ := hc.abscissa_values
  obtain ⟨y0, -, -, y1⟩ := hc.low_values
  obtain ⟨hm1, hm2⟩ := abs_le.1 (abs_capCentre b).le
  have hg := Nat.cast_nonneg (α := ℝ) g
  have hzero : ∀ p ∈ column, capChart g b X h₀ h₁ 0 p ∈ rowNhd g Shrink.id := by
    rintro p ⟨⟨-, hp2⟩, hp3⟩
    obtain ⟨s0, s1⟩ := shearPlace_mem hp2
    have ha0 := hc.strictMono_abscissa.monotone s0
    have ha1 := hc.strictMono_abscissa.monotone s1
    rw [x0] at ha0
    rw [x1] at ha1
    show capPlace g b h₀ h₁ 0 (X (shearPlace p), p.2.2, _) ∈ _
    simp only [capPlace, zero_mul, sub_zero]
    set a := X (shearPlace p)
    have hlo := (hc.strictMono_capTime a).monotone hp3.1
    have hhi := (hc.strictMono_capTime a).monotone hp3.2
    rw [hc.capTime_low (o := -1) ⟨le_rfl, by norm_num⟩, y0] at hlo
    have h2 : capTime b h₀ h₁ a 2 < 1 := by
      obtain ⟨w0, w1⟩ := capWeight_mem (b := b) a
      rw [capTime, y1]
      rcases w0.eq_or_lt with e | e
      · rw [← e]; norm_num
      · nlinarith [hc.high_top]
    have hfar : 3 / 10 ≤ |a - capCentre b| → capTime b h₀ h₁ a 2 = 877 / 3000 := fun h => by
      rw [capTime_far h, y1]
    set t := capTime b h₀ h₁ a p.2.2
    have hstrip : (Handlebody.xinv g a, (1 / 2 : ℝ), t) ∈ rowStripSet g := by
      refine ⟨⟨⟨Handlebody.xinv_mem g (by linarith) (by linarith), by norm_num, by norm_num⟩,
        by linarith, by linarith⟩, ?_⟩
      simpa [rowOffset] using rowWidth_pos g
    refine ⟨hstrip, ?_⟩
    rcases lt_or_ge |a - capCentre b| (3 / 10) with h | h
    · obtain ⟨a1, a2⟩ := abs_lt.1 h
      rcases lt_or_ge t (9 / 10) with ht | ht
      · refine rowMap_mem_openSolid g Shrink.id ⟨rfl, ht.le, a, rfl, ?_, fun j => ?_⟩
          (by simp only; linarith)
        · simp only
          nlinarith
        · have : (3 : ℝ) ≤ 3 * ((j : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]
          nlinarith [sq_nonneg (6 * t - 3)]
      · exact rowMap_mem_openSolid_of_bend (abs_le.2 ⟨by linarith, by linarith⟩)
          ⟨ht, by linarith⟩
    · rw [hfar h] at hhi
      refine rowMap_mem_openSolid g Shrink.id ⟨rfl, by simp only; linarith, a, rfl, ?_, fun j => ?_⟩
        (by simp only; linarith)
      · simp only
        have h1 : a ^ 2 ≤ (3 * (g : ℝ) + 4471 / 1000) ^ 2 := sq_le_sq' (by linarith) ha1
        have h3 : (6 * t - 3) ^ 2 ≤ (2109 / 1000 : ℝ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
        nlinarith
      · have h3 : (1246 / 1000 : ℝ) ^ 2 ≤ (6 * t - 3) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (a - 3 * ((j : ℝ) + 1))]
  have hev : ∀ p ∈ column, ∀ᶠ q : ℝ × ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), p),
      capChart g b X h₀ h₁ q.1 q.2 ∈ rowNhd g Shrink.id := fun p hp =>
    hcont.continuousAt.eventually_mem ((isOpen_rowNhd g Shrink.id).mem_nhds (hzero p hp))
  have h := (isCompact_column.eventually_forall_of_forall_eventually
    (P := fun κ p => capChart g b X h₀ h₁ κ p ∈ rowNhd g Shrink.id) hev)
  obtain ⟨κ, hκ, hκ0⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨κ, hκ0, hκ⟩

/-- **Straight ribbons of the plane of the holes go to upright ribbons.** -/
theorem image_straightPoints {C : Type u} (hκ : 0 < κ) (l : List (ℝ × C × Bool)) (u w : ℝ) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C => (capPlace g b h₀ h₁ κ z.1,
      fderiv ℝ (capPlace g b h₀ h₁ κ) z.1 z.2.1, fderiv ℝ (capPlace g b h₀ h₁ κ) z.1 z.2.2.1,
      z.2.2.2)) '' straightPoints l (Ico u w) =
    cubeLines g l fun a => Ico (capTime b h₀ h₁ a u) (capTime b h₀ h₁ a w) := by
  ext z
  constructor
  · rintro ⟨_, ⟨a, ha, o, ho, x, hx, y, hy, v, rfl⟩, rfl⟩
    have hs := hc.capSpeed_pos a.1 o
    refine ⟨a, ha, _, ⟨(hc.strictMono_capTime _).monotone ho.1, hc.strictMono_capTime _ ho.2⟩,
      x * (deriv h₀ o + capWeight b a.1 * (deriv h₁ o - deriv h₀ o)), mul_pos hx hs, κ * y,
      mul_pos hκ hy, v * (deriv h₀ o + capWeight b a.1 * (deriv h₁ o - deriv h₀ o)), ?_⟩
    simp only [hc.fderiv_capPlace]
    simp [capPlace]
    refine ⟨?_, ?_⟩ <;> ring
  · rintro ⟨a, ha, t, ht, x, hx, y, hy, v, rfl⟩
    have huw : u ≤ w := (hc.strictMono_capTime a.1).le_iff_le.1 (ht.1.trans ht.2.le)
    obtain ⟨o, ho, rfl⟩ := intermediate_value_Icc huw
      (fun o _ => (hc.hasDerivAt_capTime a.1 o).continuousAt.continuousWithinAt)
      (Ico_subset_Icc_self ht)
    have how : o < w := (hc.strictMono_capTime a.1).lt_iff_lt.1 ht.2
    have hs := hc.capSpeed_pos a.1 o
    refine ⟨_, ⟨a, ha, o, ⟨ho.1, how⟩, x / _, div_pos hx hs, y / κ, div_pos hy hκ,
      v / (deriv h₀ o + capWeight b a.1 * (deriv h₁ o - deriv h₀ o)), rfl⟩, ?_⟩
    simp only [hc.fderiv_capPlace]
    simp [capPlace]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- **At the half the column is affine.** -/
theorem capChart_turnBox {q : ℝ × ℝ × ℝ} (h1 : q.1 = 1 / 2)
    (h2 : q.2.1 ∈ Icc (23 / 100 : ℝ) (77 / 100))
    (h3 : q.2.2 ∈ Icc (-(1 / 12) : ℝ) 1) :
    capChart g b X h₀ h₁ κ (turnBox q) =
      (Handlebody.xinv g (capCentre b + 18 / 25 * (q.2.1 - 1 / 2)), 1 / 2,
        rowTime g 2 + capRange g * q.2.2) ∧
      fderiv ℝ (fun q => capChart g b X h₀ h₁ κ (turnBox q)) q (1, 0, 0) =
        (0, -(κ * (4 / 5 * layer)), 0) := by
  have hp : 4 / 9 ≤ (turnBox q).2.2 := by simp only [turnBox]; linarith [h3.1]
  have hX : X (shearPlace (turnBox q)) = capCentre b + 18 / 25 * (q.2.1 - 1 / 2) := by
    rw [shearPlace_of_ge hp, hc.abscissa_middle _ ⟨by simp only [turnBox]; linarith [h2.1],
      by simp only [turnBox]; linarith [h2.2]⟩]
    simp only [turnBox]
    ring
  have hw : |X (shearPlace (turnBox q)) - capCentre b| ≤ 1 / 5 := by
    rw [hX, abs_le]
    constructor <;> linarith [h2.1, h2.2]
  refine ⟨?_, ?_⟩
  · show capPlace g b h₀ h₁ κ (X (shearPlace (turnBox q)), (turnBox q).2.2,
      4 / 5 * layer * ((turnBox q).1 - 1 / 2)) = _
    simp only [capPlace]
    rw [capTime_near hw, hc.high_middle _ ⟨by simp only [turnBox]; linarith [h3.1],
      by simp only [turnBox]; linarith [h3.2]⟩, hX]
    simp only [turnBox, h1, sub_self, mul_zero, sub_zero]
    ring_nf
  · have hd := fderiv_comp q (g := capChart g b X h₀ h₁ κ) (f := turnBox)
      (hc.contDiff_capChart.differentiable (by simp) _)
      (contDiff_turnBox.differentiable (by simp) _)
    refine (congrArg (fun L => L ((1 : ℝ), (0 : ℝ), (0 : ℝ))) hd).trans ?_
    rw [ContinuousLinearMap.comp_apply, fderiv_turnBox]
    have hcc := fderiv_comp (turnBox q) (g := capPlace g b h₀ h₁ κ) (f := couponColumn X id)
      (hc.contDiff_capPlace.differentiable (by simp) _)
      ((contDiff_couponColumn hc.contDiff_abscissa contDiff_id).differentiable (by simp) _)
    rw [show fderiv ℝ (capChart g b X h₀ h₁ κ) (turnBox q) = _ from hcc]
    rw [ContinuousLinearMap.comp_apply, fderiv_couponColumn hc.contDiff_abscissa contDiff_id,
      hc.fderiv_capPlace]
    simp [(fderiv_shearPlace (turnBox q)).1]

end IsCapColumn

end FieldTheoryResults.DGGPR

end
