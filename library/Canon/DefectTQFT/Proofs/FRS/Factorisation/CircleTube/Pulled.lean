/-
The core and the bent arc pulled to the drawing.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PullDomain
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RisingPlaces
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.BentArc

/-!
# The core and the bent arc in the drawing

The curves of the picture of the ring that are not in the slices, as the pull draws them, and the
two changes of coordinates of the column in which their heights and places are read.

Everything here is a helper for the factorisation of the correlators.

## Main definitions

* `DefectTQFT.FRS.Horseshoe.corePulled ε R`, `DefectTQFT.FRS.Horseshoe.arcPulled ε R`: the curves.
* `DefectTQFT.FRS.Horseshoe.columnLevel ε`, `DefectTQFT.FRS.Horseshoe.columnAcross`: the height and
  the place in the column.

## Main results

* `DefectTQFT.FRS.Horseshoe.exists_hasDerivAt_columnAcross`,
  `DefectTQFT.FRS.Horseshoe.strictMonoOn_columnAcross`: the place grows.
* `DefectTQFT.FRS.Horseshoe.columnAcross_mem`: the places within `1 / 20` of the slab are inside.
* `DefectTQFT.FRS.Horseshoe.contDiffAt_risingPull`: the pull is smooth over the slab.
-/

open Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

/-- The core in the drawing. -/
def corePulled (ε R u : ℝ) : ℝ × ℝ × ℝ :=
  risingPull ε R (u, 0, 0)

/-- The bent arc, with the line on to both sides, in the drawing. -/
def arcPulled (ε R x : ℝ) : ℝ × ℝ × ℝ :=
  risingPull ε R (arcPlace R x)

/-- The height in the column of a height of the slab. -/
def columnLevel (ε z : ℝ) : ℝ :=
  z / (50 * ε) + 1 / 2

/-- The place in the column of a place of the slab. -/
def columnAcross (x : ℝ) : ℝ :=
  1 / 2 + artanh ((x - π / 2) / (π / 2 + 1 / 8)) / (4 * artanh (π / 2 / (π / 2 + 1 / 8)))

variable {ε R : ℝ}

theorem columnUndo_mk (h x z : ℝ) :
    columnUndo ε (h, x, z) = (5 / 12 * h + 1 / 2, columnAcross x, columnLevel ε z) :=
  rfl

/-- A curve of the slab in the coordinates of the column. -/
theorem hasDerivAt_columnUndo {h x z : ℝ → ℝ} {h' x' z' d t : ℝ}
    (hA : HasDerivAt columnAcross d (x t)) (hh : HasDerivAt h h' t) (hx : HasDerivAt x x' t)
    (hz : HasDerivAt z z' t) :
    HasDerivAt (fun t => columnUndo ε (h t, x t, z t)) (5 / 12 * h', d * x', z' / (50 * ε)) t :=
  ((hh.const_mul (5 / 12 : ℝ)).add_const (1 / 2 : ℝ)).prodMk
    ((hA.comp t hx).prodMk ((hz.div_const (50 * ε)).add_const (1 / 2 : ℝ)))

theorem columnAcross_pi : columnAcross π = 3 / 4 := by
  have h0 : 0 < artanh (π / 2 / (π / 2 + 1 / 8)) := artanh_pos columnRatio_mem
  rw [columnAcross, show π - π / 2 = π / 2 by ring]
  generalize artanh (π / 2 / (π / 2 + 1 / 8)) = a at h0 ⊢
  field_simp
  ring

theorem columnAcross_zero : columnAcross 0 = 1 / 4 := by
  have h0 : 0 < artanh (π / 2 / (π / 2 + 1 / 8)) := artanh_pos columnRatio_mem
  obtain ⟨t0, t1⟩ := columnRatio_mem
  set t := π / 2 / (π / 2 + 1 / 8) with ht
  have hneg : artanh (-t) = -artanh t := by
    rw [artanh_eq_half_log ⟨by linarith, by linarith⟩, artanh_eq_half_log ⟨by linarith, t1.le⟩,
      ← mul_neg, ← log_inv, inv_div]
    ring_nf
  rw [columnAcross, show (0 - π / 2) / (π / 2 + 1 / 8) = -t by rw [ht]; ring, hneg, ← ht]
  generalize artanh t = a at h0 ⊢
  field_simp
  ring

/-- The place in the column grows with the place in the slab. -/
theorem exists_hasDerivAt_columnAcross {x : ℝ} (hx : x ∈ Ioo (-(1 / 8)) (π + 1 / 8)) :
    ∃ d > 0, HasDerivAt columnAcross d x := by
  have hA : 0 < π / 2 + 1 / 8 := by positivity
  set k := 4 * artanh (π / 2 / (π / 2 + 1 / 8))
  have hk : 0 < k := mul_pos four_pos (artanh_pos columnRatio_mem)
  set r := fun x : ℝ => (x - π / 2) / (π / 2 + 1 / 8) with hr0
  have hr : r x ∈ Ioo (-1 : ℝ) 1 :=
    ⟨(lt_div_iff₀ hA).2 (by linarith [hx.1]), (div_lt_one hA).2 (by linarith [hx.2])⟩
  have hd : HasDerivAt r (1 / (π / 2 + 1 / 8)) x :=
    ((hasDerivAt_id x).sub_const _).div_const _
  have h1 : 0 < 1 + r x := by linarith [hr.1]
  have h2 : 0 < 1 - r x := by linarith [hr.2]
  have hl : HasDerivAt (fun x => 1 / 2 * log ((1 + r x) / (1 - r x)))
      (1 / (π / 2 + 1 / 8) / ((1 + r x) * (1 - r x))) x :=
    ((((hd.const_add 1).div (hd.const_sub 1) h2.ne').log
      (div_ne_zero h1.ne' h2.ne')).const_mul (1 / 2 : ℝ)).congr_deriv (by
        simp only [Pi.div_apply]
        generalize r x = y at h1 h2 ⊢
        field_simp
        ring)
  refine ⟨1 / (π / 2 + 1 / 8) / ((1 + r x) * (1 - r x)) / k, by positivity,
    ((hl.congr_of_eventuallyEq ?_).div_const k).const_add (1 / 2)⟩
  filter_upwards [(isOpen_Ioo.preimage ((continuous_id.sub continuous_const).div_const _)).mem_nhds
    hr] with y hy
  exact artanh_eq_half_log (Ioo_subset_Icc_self hy)

/-- The place in the column grows strictly with the place in the slab. -/
theorem strictMonoOn_columnAcross :
    StrictMonoOn columnAcross (Ioo (-(1 / 8)) (π + 1 / 8)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨d, -, h⟩ := exists_hasDerivAt_columnAcross hx
    exact h.continuousAt.continuousWithinAt
  · rw [interior_Ioo] at hx
    obtain ⟨d, h0, h⟩ := exists_hasDerivAt_columnAcross hx
    rwa [h.deriv]

/-- The middle of the slab is at the middle of the column. -/
theorem columnAcross_half : columnAcross (π / 2) = 1 / 2 := by
  simp [columnAcross]

/-- A place of the slab within `1 / 20` of it is inside the column. -/
theorem columnAcross_mem {x : ℝ} (hx : x ∈ Icc (-(1 / 20)) (π + 1 / 20)) :
    columnAcross x ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨x0, x1⟩ := hx
  have h0 : 0 ≤ columnAcross (-(1 / 10)) :=
    (columnUndo_place_mem (ε := 1) (p := (0, -(1 / 10), 0))
      ⟨le_rfl, by linarith [pi_pos]⟩).1
  have h1 : columnAcross (π + 1 / 10) ≤ 1 :=
    (columnUndo_place_mem (ε := 1) (p := (0, π + 1 / 10, 0))
      ⟨by linarith [pi_pos], le_rfl⟩).2
  exact ⟨h0.trans_lt (strictMonoOn_columnAcross ⟨by norm_num, by linarith [pi_pos]⟩
      ⟨by linarith, by linarith⟩ (by linarith)),
    (strictMonoOn_columnAcross ⟨by linarith, by linarith⟩ ⟨by linarith [pi_pos], by linarith⟩
      (by linarith)).trans_le h1⟩

/-- The place in the column is smooth about the slab. -/
theorem contDiffAt_columnAcross {x : ℝ} (hx : x ∈ Ioo (-(1 / 8)) (π + 1 / 8)) :
    ContDiffAt ℝ ∞ columnAcross x := by
  have h : ContDiffAt ℝ ∞ (fun y : ℝ => columnUndo 1 (0, y, 0)) x :=
    (contDiffAt_columnUndo (p := ((0 : ℝ), x, (0 : ℝ))) hx).comp
      (f := fun y : ℝ => ((0 : ℝ), y, (0 : ℝ))) x (by fun_prop)
  exact h.snd.fst

/-- The pull is smooth over the slab. -/
theorem contDiffAt_risingPull {q : ℝ × ℝ × ℝ}
    (hq : (polesUndo ε (spiralsUndo (tubeUndo q))).2.1 ∈ Ioo (-(1 / 8)) (π + 1 / 8)) :
    ContDiffAt ℝ ∞ (risingPull ε R) q := by
  have h1 : ContDiff ℝ ∞ spiralsUndo := (contDiff_spiral 0 1).comp (contDiff_spiral π (-1))
  have hs : ContDiff ℝ ∞
      (bendUndo ε ∘ risingShear ε R ∘ polesUndo ε ∘ spiralsUndo ∘ tubeUndo) :=
    contDiff_bendUndo.comp (contDiff_risingShear.comp
      (contDiff_polesUndo.comp (h1.comp contDiff_tubeUndo)))
  refine ContDiffAt.comp q (contDiffAt_columnUndo ?_) hs.contDiffAt
  exact hq

end DefectTQFT.FRS.Horseshoe

end
