/-
Velocities, crossings and sides of the three straight circles of the triple on the torus.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.FloerAnalysis.Diagram.TorusCircles
import Canon.Lemmas.FloerAnalysis.Triangle.TorusTriple
import Canon.Lemmas.HeegaardFloer.CurveFamily

/-!
# The sides of the circles of the straight triple on the torus

Each of the three circles of `FloerAnalysis.TorusTriple` is cut by the other two into two
segments.  Next to a segment the regions on its left, the side of `i` times the velocity, and on
its right are two consecutive of the three regions.

## Main results

* `FloerAnalysis.TorusTriple.velocity_curve`: the velocities of the circles.
* `FloerAnalysis.TorusTriple.jump_iff`: a function constant on the regions jumps by `j` across a
  circle exactly when its differences at the two segments are `j`.
* `FloerAnalysis.TorusTriple.eq_mul_domain`: a function that has such jumps and vanishes at the
  basepoint is a multiple of `domain`.
-/

noncomputable section

namespace FloerAnalysis.TorusTriple

open Set HeegaardFloer TorusCircles Filter
open scoped Manifold ContDiff Real Topology

/-- The velocity of the third circle is `1 - i`. -/
theorem velocity_curve_two (s : Circle) : velocity (curve 2) s = 1 - Complex.I := by
  have h := AngleTorus.deriv_chartAt_of_eq_proj (c := curve 2) (s := s)
    (φ := fun θ : ℝ => ((((s : ℂ).arg + 1 * θ : ℝ) : ℂ) +
      (((π - (s : ℂ).arg) + (-1) * θ : ℝ) : ℂ) * Complex.I))
    (fun θ => by
      rw [AngleTorus.proj_ofReal_add, one_mul, neg_one_mul, Circle.exp_add, Circle.exp_arg,
        ← sub_eq_add_neg (π - _) θ, sub_sub, Circle.exp_sub, Circle.exp_add, Circle.exp_arg,
        div_eq_mul_inv]
      rfl)
    (AngleTorus.hasDerivAt_affine _ _ 1 (-1) 0)
  simpa [velocity, sub_eq_add_neg] using h

/-- The velocities of the three circles. -/
theorem velocity_curve (i : Fin 3) (s : Circle) :
    velocity (curve i) s = ![Complex.I, 1, 1 - Complex.I] i := by
  fin_cases i
  · exact velocity_longitudeCurve 1 0 s
  · exact velocity_meridianCurve 1 0 s
  · exact velocity_curve_two s

/-- The three circles are smoothly embedded. -/
theorem isSmoothEmbedding_curve (i : Fin 3) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (curve i) := by
  fin_cases i
  · exact isSmoothEmbedding_longitudeCurve 1 0
  · exact isSmoothEmbedding_meridianCurve 1 0
  · have : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real _
    exact SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
      (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl)
      (fun _ _ h => congrArg Prod.fst h)
      (AngleTorus.contMDiff_of_eq_proj (c := curve 2)
        (φ := fun θ : ℝ => ((0 + 1 * θ : ℝ) : ℂ) + ((π + (-1) * θ : ℝ) : ℂ) * Complex.I)
        (fun θ => by
          rw [AngleTorus.proj_ofReal_add, zero_add, one_mul, neg_one_mul, ← sub_eq_add_neg,
            Circle.exp_sub, div_eq_mul_inv]
          rfl)
        (AngleTorus.contDiff_affine 0 π 1 (-1)))
      fun s => by
        show velocity (curve 2) s ≠ 0
        rw [velocity_curve_two]
        exact fun h => by simpa using congrArg Complex.re h

/-- No point lies on all three circles. -/
theorem notMem_range_curve_two {p : AngleTorus} (h0 : p ∈ range (curve 0))
    (h1 : p ∈ range (curve 1)) : p ∉ range (curve 2) := by
  rintro ⟨u, rfl⟩
  obtain ⟨v, hv⟩ := h0
  obtain ⟨w, hw⟩ := h1
  have hu : u = 1 := (congrArg Prod.fst hv).symm
  have he : Circle.exp π * u⁻¹ = 1 := (congrArg Prod.snd hw).symm
  rw [hu, inv_one, mul_one] at he
  have := congrArg (fun z : Circle => (z : ℂ).re) he
  norm_num [Circle.coe_exp] at this

/-- The basepoint: the point `(π, π)` of the hexagon. -/
def basepoint : AngleTorus := AngleTorus.proj ⟨π, π⟩

/-- The basepoint is in the hexagon. -/
theorem basepoint_mem : basepoint ∈ regionSet 1 := by
  refine ⟨⟨π, π⟩, ?_, rfl⟩
  have := Real.pi_pos
  simp only [piece, Matrix.cons_val_one, Matrix.cons_val_zero, mem_ofPred_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The common point of the first and the third circle. -/
theorem curve_zero_eq_curve_two_iff (s t : Circle) :
    curve 0 s = curve 2 t ↔ s = Circle.exp π ∧ t = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · have ht : t = 1 := (congrArg Prod.fst h).symm
    have hs : s = Circle.exp π * t⁻¹ := congrArg Prod.snd h
    rw [ht, inv_one, mul_one] at hs
    exact ⟨hs, ht⟩
  · rintro ⟨rfl, rfl⟩
    show AngleTorus.mk 1 (Circle.exp π) = AngleTorus.mk 1 (Circle.exp π * 1⁻¹)
    rw [inv_one, mul_one]

/-- A translate of a point over a point of the torus lies over the translate of that point. -/
theorem proj_add_eq {a a' : ℂ} (h : AngleTorus.proj a = AngleTorus.proj a') (w : ℂ) :
    AngleTorus.proj (a + w) = AngleTorus.proj (a' + w) := by
  have h1 : Circle.exp a.re = Circle.exp a'.re := congrArg Prod.fst h
  have h2 : Circle.exp a.im = Circle.exp a'.im := congrArg Prod.snd h
  show AngleTorus.mk _ _ = AngleTorus.mk _ _
  rw [Complex.add_re, Complex.add_im, Complex.add_re, Complex.add_im, Circle.exp_add,
    Circle.exp_add, Circle.exp_add, Circle.exp_add, h1, h2]

/-- Whole turns of the two angles do not change the point of the torus. -/
theorem proj_shift (w : ℂ) (k l : ℤ) :
    AngleTorus.proj ⟨w.re + k * (2 * π), w.im + l * (2 * π)⟩ = AngleTorus.proj w :=
  Prod.ext (Circle.exp_eq_exp.2 ⟨k, rfl⟩) (Circle.exp_eq_exp.2 ⟨l, rfl⟩)

/-- The chart at a point over `a` moves by translations from `a`. -/
theorem chartAt_symm_add (a w : ℂ) :
    (chartAt ℂ (AngleTorus.proj a)).symm
        (chartAt ℂ (AngleTorus.proj a) (AngleTorus.proj a) + w) = AngleTorus.proj (a + w) := by
  set p := AngleTorus.proj a with hp
  show (AngleTorus.chart p).symm (AngleTorus.chart p p + w) = _
  have h0 : AngleTorus.chart p p = 0 := by
    simp [AngleTorus.chart_apply, AngleTorus.angleChart_apply]
  rw [h0, zero_add, AngleTorus.chart_symm_eq_proj, add_comm w]
  refine proj_add_eq ?_ w
  rw [AngleTorus.proj_ofReal_add, Circle.exp_arg, Circle.exp_arg]
  rfl

/-- The point with angle parameter `θ` on the segment `k` of the circle `i`, in the plane. -/
def segmentPoint (i : Fin 3) (k : Fin 2) (θ : ℝ) : ℂ :=
  ![⟨0, θ⟩, ⟨θ, 0⟩, ⟨θ, (2 * (k : ℕ) + 1) * π - θ⟩] i

/-- The region on the left of the segment `k` of the circle `i`. -/
def leftRegion : Fin 3 → Fin 2 → Fin 3 := ![![1, 2], ![0, 1], ![1, 2]]

/-- The region on the right of the segment `k` of the circle `i`. -/
def rightRegion : Fin 3 → Fin 2 → Fin 3 := ![![0, 1], ![1, 2], ![0, 1]]

/-- The segment points lie over the circles. -/
theorem proj_segmentPoint (i : Fin 3) (k : Fin 2) (θ : ℝ) :
    AngleTorus.proj (segmentPoint i k θ) = curve i (Circle.exp θ) := by
  fin_cases i
  · exact Prod.ext Circle.exp_zero rfl
  · exact Prod.ext rfl Circle.exp_zero
  · refine Prod.ext rfl ?_
    show Circle.exp ((2 * (k : ℕ) + 1) * π - θ) = Circle.exp π * (Circle.exp θ)⁻¹
    rw [Circle.exp_sub, div_eq_mul_inv, show (2 * ((k : ℕ) : ℝ) + 1) * π =
      π + ((k : ℕ) : ℤ) * (2 * π) by push_cast; ring, Circle.exp_add,
      Circle.exp_eq_one.2 ⟨((k : ℕ) : ℤ), rfl⟩, mul_one]

/-- A point of the plane that differs by whole turns from a point of a piece lies over the
region. -/
theorem proj_mem_regionSet {w : ℂ} {r : Fin 3} (k l : ℤ)
    (h : (⟨w.re + k * (2 * π), w.im + l * (2 * π)⟩ : ℂ) ∈ piece r) :
    AngleTorus.proj w ∈ regionSet r :=
  ⟨_, h, proj_shift w k l⟩

/-- Near a segment, the two sides lie in the two regions. -/
theorem eventually_side (i : Fin 3) (k : Fin 2) {θ : ℝ} (h₁ : (k : ℕ) * π < θ)
    (h₂ : θ < ((k : ℕ) + 1) * π) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      (chartAt ℂ (curve i (Circle.exp θ))).symm
          (chartAt ℂ (curve i (Circle.exp θ)) (curve i (Circle.exp θ)) +
            r * (Complex.I * velocity (curve i) (Circle.exp θ))) ∈ regionSet (leftRegion i k) ∧
        (chartAt ℂ (curve i (Circle.exp θ))).symm
          (chartAt ℂ (curve i (Circle.exp θ)) (curve i (Circle.exp θ)) -
            r * (Complex.I * velocity (curve i) (Circle.exp θ))) ∈ regionSet (rightRegion i k) := by
  have hπ := Real.pi_gt_three
  have hk : (k : ℕ) * π < θ ∧ θ < ((k : ℕ) + 1) * π := ⟨h₁, h₂⟩
  have hpos : 0 < min (θ - (k : ℕ) * π) (((k : ℕ) + 1) * π - θ) :=
    lt_min (by linarith) (by linarith)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (Iio_mem_nhds hpos), eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r (hr : 0 < r) hr' (hr1 : r < 1)
  obtain ⟨hr2, hr3⟩ := lt_min_iff.1 (show r < _ from hr')
  rw [← proj_segmentPoint i k, sub_eq_add_neg, chartAt_symm_add, chartAt_symm_add,
    velocity_curve]
  fin_cases i <;> fin_cases k <;> norm_num at hr2 hr3 h₁ h₂
  all_goals constructor
  all_goals first
    | (refine proj_mem_regionSet 0 0 ?_
       simp [piece, leftRegion, rightRegion, segmentPoint]
       repeat' constructor
       all_goals linarith)
    | (refine proj_mem_regionSet 1 0 ?_
       simp [piece, leftRegion, rightRegion, segmentPoint]
       repeat' constructor
       all_goals linarith)
    | (refine proj_mem_regionSet 0 1 ?_
       simp [piece, rightRegion, segmentPoint]
       repeat' constructor
       all_goals linarith)

/-- A real number strictly within one turn of zero, other than zero, is no whole number of
turns. -/
theorem exp_ne_one {t : ℝ} (h₁ : -(2 * π) < t) (h₂ : t < 2 * π) (h : t ≠ 0) :
    Circle.exp t ≠ 1 := by
  intro he
  obtain ⟨n, rfl⟩ := Circle.exp_eq_one.1 he
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have a : ((-1 : ℤ) : ℝ) < n := lt_of_mul_lt_mul_right (by push_cast; linarith) hπ.le
  have b : (n : ℝ) < ((1 : ℤ) : ℝ) := lt_of_mul_lt_mul_right (by push_cast; linarith) hπ.le
  have a' := Int.cast_lt.1 a
  have b' := Int.cast_lt.1 b
  exact h (by rw [show n = 0 by omega]; simp)

/-- The segments avoid the other two circles. -/
theorem segment_notMem_others (i : Fin 3) (k : Fin 2) {θ : ℝ} (h₁ : (k : ℕ) * π < θ)
    (h₂ : θ < ((k : ℕ) + 1) * π) : curve i (Circle.exp θ) ∉ others i := by
  have hπ := Real.pi_pos
  rw [← proj_segmentPoint i k]
  simp only [others, mem_iUnion, mem_ofPred_eq, exists_prop, not_exists, not_and]
  intro j hj
  rw [proj_mem_range_curve]
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hj
    | (refine exp_ne_one ?_ ?_ ?_ <;> fin_cases k <;>
        simp [form, segmentPoint] at h₁ h₂ ⊢ <;> (try intro _) <;> linarith)

/-- A point of a circle off the other two lies on one of its two segments. -/
theorem exists_segment (i : Fin 3) {s : Circle} (hs : curve i s ∉ others i) :
    ∃ (k : Fin 2) (θ : ℝ), (k : ℕ) * π < θ ∧ θ < ((k : ℕ) + 1) * π ∧ Circle.exp θ = s := by
  obtain ⟨θ, ⟨h0, h2⟩, rfl⟩ := exists_mem_Ico s
  have hne0 : θ ≠ 0 := by
    rintro rfl
    refine hs (mem_iUnion₂.2 ⟨![1, 0, 0] i, by fin_cases i <;> simp, ?_⟩)
    rw [← proj_segmentPoint i 0, proj_mem_range_curve]
    fin_cases i <;> simp [form, segmentPoint]
  have hneπ : θ ≠ π := by
    rintro rfl
    refine hs (mem_iUnion₂.2 ⟨![2, 2, 1] i, by fin_cases i <;> simp, ?_⟩)
    rw [← proj_segmentPoint i 0, proj_mem_range_curve]
    fin_cases i <;> simp [form, segmentPoint]
  rcases lt_or_gt_of_ne hneπ with h | h
  · exact ⟨0, θ, by simpa using lt_of_le_of_ne h0 (Ne.symm hne0), by simpa using h, rfl⟩
  · exact ⟨1, θ, by simpa using h, by norm_num; linarith, rfl⟩

/-- A point in each of the regions. -/
def regionPoint : Fin 3 → AngleTorus :=
  ![AngleTorus.proj ⟨π / 4, π / 4⟩, basepoint, AngleTorus.proj ⟨7 * π / 4, 7 * π / 4⟩]

/-- The points lie in the regions. -/
theorem regionPoint_mem (r : Fin 3) : regionPoint r ∈ regionSet r := by
  have hπ := Real.pi_pos
  fin_cases r
  · exact ⟨_, ⟨by positivity, by positivity, by simp; linarith⟩, rfl⟩
  · exact basepoint_mem
  · exact ⟨_, ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩, rfl⟩

/-- A function constant on the regions jumps by `j` across a circle, next to all its points off
the other two, exactly when the differences between the regions at its two segments are `j`. -/
theorem jump_iff {φ : AngleTorus → ℤ}
    (hφ : ∀ x ∈ (⋃ l, range (curve l))ᶜ, ∀ y ∈ connectedComponentIn (⋃ l, range (curve l))ᶜ x,
      φ y = φ x) (i : Fin 3) (j : ℤ) :
    (∀ s, curve i s ∉ others i → ∀ᶠ r : ℝ in 𝓝[>] 0,
      φ ((chartAt ℂ (curve i s)).symm
          (chartAt ℂ (curve i s) (curve i s) + r * (Complex.I * velocity (curve i) s))) -
        φ ((chartAt ℂ (curve i s)).symm
          (chartAt ℂ (curve i s) (curve i s) - r * (Complex.I * velocity (curve i) s))) = j) ↔
      ∀ k, φ (regionPoint (leftRegion i k)) - φ (regionPoint (rightRegion i k)) = j := by
  have key : ∀ r p, p ∈ regionSet r → φ p = φ (regionPoint r) := fun r p hp =>
    eq_of_mem_regionSet hφ (regionPoint_mem r) hp
  constructor
  · intro h k
    have hπ := Real.pi_pos
    have h₁ : (k : ℕ) * π < ((k : ℕ) + 1 / 2) * π := by linarith
    have h₂ : ((k : ℕ) + 1 / 2) * π < ((k : ℕ) + 1) * π := by linarith
    obtain ⟨r, hr, hl, hr'⟩ := ((h _ (segment_notMem_others i k h₁ h₂)).and
      (eventually_side i k h₁ h₂)).exists
    rwa [key _ _ hl, key _ _ hr'] at hr
  · intro h s hs
    obtain ⟨k, θ, h₁, h₂, rfl⟩ := exists_segment i hs
    filter_upwards [eventually_side i k h₁ h₂] with r hr
    rw [key _ _ hr.1, key _ _ hr.2]
    exact h k

/-- The jumps of the domain are `-1`, `1`, `-1`. -/
theorem domain_jump (i : Fin 3) (k : Fin 2) :
    domain (regionPoint (leftRegion i k)) - domain (regionPoint (rightRegion i k)) =
      ![-1, 1, -1] i := by
  rw [domain_of_mem_regionSet (regionPoint_mem _), domain_of_mem_regionSet (regionPoint_mem _)]
  fin_cases i <;> fin_cases k <;> simp [leftRegion, rightRegion]

/-- A function constant on the regions, zero at the basepoint, whose differences at the two
segments of the second circle agree is a multiple of the domain. -/
theorem eq_mul_domain {φ : AngleTorus → ℤ}
    (hφ : ∀ x ∈ (⋃ l, range (curve l))ᶜ, ∀ y ∈ connectedComponentIn (⋃ l, range (curve l))ᶜ x,
      φ y = φ x) (hz : φ basepoint = 0) {j : ℤ}
    (hj : ∀ k, φ (regionPoint (leftRegion 1 k)) - φ (regionPoint (rightRegion 1 k)) = j)
    {p : AngleTorus} (hp : p ∈ (⋃ l, range (curve l))ᶜ) : φ p = j * domain p := by
  obtain ⟨r, hr⟩ := exists_mem_regionSet hp
  rw [eq_of_mem_regionSet hφ (regionPoint_mem r) hr, domain_of_mem_regionSet hr]
  have h0 := hj 0
  have h1 := hj 1
  have hb : φ (regionPoint 1) = 0 := hz
  simp [leftRegion, rightRegion] at h0 h1
  fin_cases r <;> simp [hb] at h0 h1 ⊢ <;> omega

end FloerAnalysis.TorusTriple
