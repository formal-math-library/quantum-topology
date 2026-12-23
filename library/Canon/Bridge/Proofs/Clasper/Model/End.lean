/-
The map of the box model of a leaf or a disk-leaf into its star chart.
-/
import Canon.Bridge.Proofs.Clasper.Model.NodeEmbedding

/-!
# The box models of leaves and disk-leaves in the star chart

In the coordinates `(u, v, h)` of a star chart, position along the slot, across it and height,
the map `Clasper.ModelBridge.endStages` of the box of a leaf or a disk-leaf is triangular: the
plane coordinates depend on the plane coordinates only, so it carries vertical lines over the
middle of the disc to vertical lines.

## Main results

* `Clasper.ModelBridge.endMap_mem`, `endMap_mem_leafDomain`: the values lie in the chart domains.
* `Clasper.ModelBridge.endMap_arm`: the values on the far part of the arm are those of a node.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Clasper.ModelBridge

open Canon.UnknotTube (V contDiff_coord)

/-- The coordinates `(u, v, h)` of a point of `ℝ × ℂ`, read as a continuous linear equivalence. -/
def planeChart : V ≃L[ℝ] ℝ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => (q 2, ⟨q 0, q 1⟩)
      invFun := fun z => !₂[z.2.re, z.2.im, z.1]
      map_add' := fun p q => by refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp
      map_smul' := fun c p => by refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp
      left_inv := fun q => by ext i; fin_cases i <;> simp
      right_inv := fun z => by simp }

@[simp] theorem planeChart_apply (q : V) : planeChart q = (q 2, ⟨q 0, q 1⟩) := rfl

/-- The coordinates `(u, v, h)` of the image of a point of the box of a leaf or disk-leaf. -/
def endStages (p : V) : V :=
  !₂[endU (p 0), breadth * squeeze (p 1),
    (3 * squeeze (p 2) + step 1 (8 / 5) (p 0) * (4 + 2 * p 0 + 3 / 2 * squeeze (p 1))) / 100]

/-- The map of the box of a leaf or disk-leaf into its star chart. -/
def endMap (p : V) : ℝ × ℂ := planeChart (endStages p)

/-- A neighbourhood of the box of a disk-leaf. -/
def endNhd : Set V := {p | p 0 < 61 / 10}

/-- A neighbourhood of the box of a leaf. -/
def leafNhd : Set V := {p | p 0 < 61 / 10 ∧ 81 / 400 < p 0 ^ 2 + p 1 ^ 2}

theorem isOpen_endNhd : IsOpen endNhd :=
  isOpen_lt (contDiff_coord 0).continuous continuous_const

theorem isOpen_leafNhd : IsOpen leafNhd :=
  (isOpen_lt (contDiff_coord 0).continuous continuous_const).inter
    (isOpen_lt continuous_const
      (((contDiff_coord 0).continuous.pow 2).add ((contDiff_coord 1).continuous.pow 2)))

theorem slab_subset_endNhd : Canon.Clasper.slab ⊆ endNhd := fun p hp => by
  show p 0 < 61 / 10
  linarith [hp.1.2]

theorem region_subset_leafNhd : Canon.Clasper.Constituent.leaf.region ⊆ leafNhd := by
  rintro p ⟨hp, hr⟩
  exact ⟨by linarith [hp.1.2], by linarith [show (1 : ℝ) / 4 ≤ p 0 ^ 2 + p 1 ^ 2 from hr]⟩

theorem contDiff_endStages : ContDiff ℝ ∞ endStages := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [endStages]
  · simpa [Function.comp_def] using contDiff_endU.comp (contDiff_coord 0)
  · simpa [Function.comp_def] using contDiff_const.mul (contDiff_squeeze.comp (contDiff_coord 1))
  · simpa [Function.comp_def] using ((contDiff_const.mul
      (contDiff_squeeze.comp (contDiff_coord 2))).add
        ((contDiff_step.comp (contDiff_coord 0)).mul ((contDiff_const.add
          (contDiff_const.mul (contDiff_coord 0))).add
            (contDiff_const.mul (contDiff_squeeze.comp (contDiff_coord 1)))))).div_const 100

theorem contDiff_endMap : ContDiff ℝ ∞ endMap := planeChart.contDiff.comp contDiff_endStages

theorem injective_endStages : Injective endStages := by
  intro p q h
  have h0 := congrArg (fun r : V => r 0) h
  have h1 := congrArg (fun r : V => r 1) h
  have h2 := congrArg (fun r : V => r 2) h
  simp [endStages] at h0 h1 h2
  have e0 := strictMono_endU.injective h0
  have e1 : squeeze (p 1) = squeeze (q 1) :=
    h1.resolve_right (by norm_num [breadth])
  rw [e0, e1] at h2
  ext i
  fin_cases i
  · exact e0
  · exact strictMono_squeeze.injective e1
  · exact strictMono_squeeze.injective (show squeeze (p 2) = squeeze (q 2) by linarith)

theorem injective_endMap : Injective endMap := planeChart.injective.comp injective_endStages

theorem posDerivAt_endStages (p : V) : PosDerivAt endStages p := by
  refine .of_triangular (contDiff_endStages.differentiable (by simp) p) (Equiv.refl _)
    (fun i j hij => Eventually.of_forall fun t => ?_) fun i => ?_
  · fin_cases i <;> fin_cases j <;> simp [endStages] at hij ⊢
  · fin_cases i
    · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_endU (p 0)
      exact ⟨d, hd, by simpa [endStages] using HasDerivAt.comp_const_add (p 0) 0 (by simpa using h)⟩
    · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_squeeze (p 1)
      exact ⟨breadth * d, mul_pos (by norm_num [breadth]) hd, by
        simpa [endStages] using
          (HasDerivAt.comp_const_add (p 1) 0 (by simpa using h)).const_mul breadth⟩
    · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_squeeze (p 2)
      refine ⟨3 * d / 100, by positivity, ?_⟩
      simpa [endStages] using (((HasDerivAt.comp_const_add (p 2) 0 (by simpa using h)).const_mul
        3).add_const (step 1 (8 / 5) (p 0) *
          (4 + 2 * p 0 + 3 / 2 * squeeze (p 1)))).div_const 100

theorem endU_bounds (x : ℝ) (h : x < 61 / 10) : -101 / 100 < endU x ∧ endU x < 17 / 8 + 1 /
    200 := by
  refine ⟨?_, ?_⟩
  · rcases le_or_gt x 1 with hx | hx
    · rw [endU_eq_squeeze hx]; linarith [(abs_lt.1 (abs_squeeze_lt x)).1]
    · have := strictMono_endU hx
      rw [endU_eq_squeeze le_rfl, squeeze_eq_self (by norm_num)] at this
      linarith
  · have := strictMono_endU h
    rw [endU_eq_line (x := 61 / 10) (by norm_num)] at this
    linarith

/-- The box of a disk-leaf goes into the chart domain of a disk-leaf. -/
theorem endMap_mem {p : V} (hp : p ∈ endNhd) : endMap p ∈ diskLeafDomain := by
  have hb := abs_lt.1 (abs_squeeze_lt (p 1))
  have hc := abs_lt.1 (abs_squeeze_lt (p 2))
  have hU := endU_bounds (p 0) hp
  have ht0 : 0 ≤ step 1 (8 / 5) (p 0) := step_nonneg
  have ht1 : step 1 (8 / 5) (p 0) ≤ 1 := step_le_one
  have hh : |endStages p 2| < 1 := by
    rcases le_or_gt (p 0) 1 with h | h
    · simp [endStages, step_eq_zero (by norm_num : (1 : ℝ) < 8 / 5) h, abs_lt]
      constructor <;> linarith
    · have h6 : p 0 < 61 / 10 := hp
      simp [endStages, abs_lt]
      constructor <;> nlinarith
  refine .inl ⟨by simpa [endMap] using hh, ?_⟩
  have : ‖(endMap p).2‖ ^ 2 = endU (p 0) ^ 2 + (breadth * squeeze (p 1)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [endMap, endStages]
    ring
  rw [breadth] at this
  nlinarith [norm_nonneg (endMap p).2]

/-- The box of a leaf goes into the chart domain of a leaf. -/
theorem endMap_mem_leafDomain {p : V} (hp : p ∈ leafNhd) : endMap p ∈ leafDomain := by
  refine ⟨endMap_mem hp.1, ?_⟩
  have e : ‖(endMap p).2‖ ^ 2 = endU (p 0) ^ 2 + (breadth * squeeze (p 1)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [endMap, endStages]
    ring
  suffices 81 / 400 < endU (p 0) ^ 2 + squeeze (p 1) ^ 2 by
    rw [breadth] at e
    nlinarith [norm_nonneg (endMap p).2, sq_nonneg (squeeze (p 1))]
  rcases le_or_gt 1 |p 0| with ha | ha
  · have h1 : 1 ≤ |endU (p 0)| := by
      rcases le_abs'.1 ha with h | h
      · rw [endU_eq_squeeze (by linarith)]
        exact le_abs_squeeze le_rfl ha
      · have := strictMono_endU.monotone h
        rw [endU_eq_squeeze le_rfl, squeeze_eq_self (by norm_num)] at this
        exact this.trans (le_abs_self _)
    nlinarith [sq_abs (endU (p 0)), sq_nonneg (squeeze (p 1))]
  · rw [endU_eq_squeeze (le_of_abs_le ha.le), squeeze_eq_self ha.le]
    rcases le_or_gt 1 |p 1| with hb | hb
    · nlinarith [sq_abs (squeeze (p 1)), le_abs_squeeze le_rfl hb, sq_nonneg (p 0)]
    · rw [squeeze_eq_self hb.le]; exact hp.2

/-- On the far part of the arm the map of an end is that of a node. -/
theorem endMap_arm {p : V} (h : 8 / 5 ≤ p 0) :
    endMap p = ((4 + 2 * p 0 + 3 / 2 * squeeze (p 1) + 3 * squeeze (p 2)) / 100,
      ⟨419 / 200 + p 0 / 200, breadth * squeeze (p 1)⟩) := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
    simp [endMap, endStages, endU_eq_line h, step_eq_one (by norm_num : (1 : ℝ) < 8 / 5) h]
  ring

end Clasper.ModelBridge
