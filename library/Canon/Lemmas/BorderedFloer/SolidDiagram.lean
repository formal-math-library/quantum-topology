/-
The diagram of the solid torus with meridian of slope one.
-/
import Canon.BorderedFloer.DecoratedCurve
import Canon.Lemmas.BorderedFloer.ClosedDiagram
import Canon.Lemmas.BorderedFloer.SolidCrossing
import Canon.Lemmas.BorderedFloer.SolidTorus
import Canon.Lemmas.BorderedFloer.SolidTorusManifold
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# A nice diagram of the solid torus

The solid torus whose meridian has slope one in its parametrisation has a nice diagram on the
torus with three crossings; its type D structure is `ρ₁ + ρ₃` from one generator to the other.

## Main results

* `BorderedFloer.SolidDiagram.isNice_solid`: the diagram is nice.
* `BorderedFloer.SolidDiagram.isCFD_solid`: the type D invariant read off it.
-/

namespace BorderedFloer.SolidDiagram

noncomputable section

open BorderedFloer HeegaardFloer SolidTorus
open Set Topology

/-- The parametrisation of the boundary of the solid torus in which the meridian has slope one. -/
def solidParam (x : ℝ × ℝ) : Space :=
  polar ⟨2, zero_le_two, le_rfl⟩ (Circle.exp (2 * Real.pi * x.1))
    (Circle.exp (2 * Real.pi * (x.2 - x.1)))

/-- The β-circle of the diagram of the solid torus. -/
def solidBeta (_ : Fin (0 + 1)) (u : Circle) : Space := meridian u

/-- The two loops of the diagram of the solid torus. -/
def solidLoop (s : Fin 2) (u : Circle) : Space := annulus s (u, 0)

/-- The solid torus with its parametrised boundary is a bordered manifold: an example. -/
theorem isBorderedStructure_solid : IsBorderedStructure edge solidParam := by
  refine ⟨isTopologicalManifold_space, inferInstance, connectedSpace_space,
    nonempty_orientation_space, boundary_space,
    continuous_polar continuous_const (by fun_prop) (by fun_prop), ?_, fun x y => ?_⟩
  · refine Subset.antisymm (range_subset_iff.2 fun x => norm_polar _ _ _) fun p hp => ?_
    have hn : ‖((p.1 : ℂ) / 2)‖ = 1 := by
      rw [norm_div, show ‖(p.1 : ℂ)‖ = 2 from hp]; norm_num
    let u : Circle := ⟨(p.1 : ℂ) / 2, mem_sphere_zero_iff_norm.2 hn⟩
    obtain ⟨a, ha⟩ := Circle.exp_surjective u
    obtain ⟨b, hb⟩ := Circle.exp_surjective p.2
    refine ⟨(a / (2 * Real.pi), (a + b) / (2 * Real.pi)), Prod.ext (Subtype.ext ?_) ?_⟩
    · have e : 2 * Real.pi * (a / (2 * Real.pi)) = a := by field_simp
      simp [solidParam, polar, e, ha, u]
      ring
    · have e : 2 * Real.pi * ((a + b) / (2 * Real.pi) - a / (2 * Real.pi)) = b := by
        field_simp; ring
      simp [solidParam, polar, e, hb]
  · simp only [solidParam,
      polar_eq_iff (r := ⟨2, zero_le_two, le_rfl⟩) (show (0 : ℝ) < 2 by norm_num),
      Circle.exp_eq_exp, true_and]
    constructor
    · rintro ⟨⟨i, hi⟩, j, hj⟩
      refine ⟨i, i + j, Prod.ext ?_ ?_⟩ <;> simp <;> nlinarith [Real.pi_pos]
    · rintro ⟨i, j, rfl⟩
      exact ⟨⟨i, by simp; ring⟩, j - i, by simp; ring⟩

/-- The surface of the diagram of the solid torus. -/
abbrev surface : Set Space := collar ∩ core

/-- The point of the surface over a point of the plane; the loops lie over the lines of integral
abscissa and of integral ordinate. -/
def torusMap (w : ℂ) : surface :=
  ⟨polar ⟨1, zero_le_one, one_le_two⟩ (Circle.exp (2 * Real.pi * w.re))
    (Circle.exp (2 * Real.pi * (w.im - w.re))),
    by simp [surface, collar, core, norm_polar]⟩

theorem continuous_torusMap : Continuous fun w => (torusMap w : Space) :=
  continuous_polar continuous_const (by fun_prop) (by fun_prop)

/-- Two points of the plane lie over one point exactly when they differ by a lattice point. -/
theorem torusMap_eq_iff {v w : ℂ} :
    torusMap v = torusMap w ↔ ∃ i j : ℤ, v.re = w.re + i ∧ v.im = w.im + j := by
  rw [Subtype.ext_iff]
  simp only [torusMap,
    polar_eq_iff (r := ⟨1, zero_le_one, one_le_two⟩) one_pos, Circle.exp_eq_exp, true_and]
  constructor
  · rintro ⟨⟨i, hi⟩, j, hj⟩
    refine ⟨i, i + j, ?_, ?_⟩ <;> push_cast <;> nlinarith [Real.pi_pos]
  · rintro ⟨i, j, h1, h2⟩
    exact ⟨⟨i, by rw [h1]; ring⟩, j - i, by rw [h1, h2]; simp; ring⟩

/-- Nearby points with one image are equal. -/
theorem eq_of_torusMap {v w : ℂ} (hr : |v.re - w.re| < 1) (hi : |v.im - w.im| < 1)
    (h : torusMap v = torusMap w) : v = w := by
  obtain ⟨i, j, h1, h2⟩ := torusMap_eq_iff.1 h
  rw [h1, add_sub_cancel_left] at hr
  rw [h2, add_sub_cancel_left] at hi
  have hi' : i = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hr)
  have hj' : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hi)
  exact Complex.ext (by simp [h1, hi']) (by simp [h2, hj'])

/-- Every point of the surface lies over a point of the half-open unit square. -/
theorem exists_torusMap (p : surface) :
    ∃ w : ℂ, torusMap w = p ∧ w.re ∈ Ico (0 : ℝ) 1 ∧ w.im ∈ Ico (0 : ℝ) 1 := by
  have hn : ‖(p.1.1 : ℂ)‖ = 1 := le_antisymm p.2.2 p.2.1
  let u : Circle := ⟨p.1.1, mem_sphere_zero_iff_norm.2 hn⟩
  obtain ⟨a, ha⟩ := Circle.exp_surjective u
  obtain ⟨b, hb⟩ := Circle.exp_surjective p.1.2
  let x := a / (2 * Real.pi)
  let y := (a + b) / (2 * Real.pi)
  have h : torusMap ⟨x, y⟩ = p := by
    have e1 : 2 * Real.pi * x = a := by simp only [x]; field_simp
    have e2 : 2 * Real.pi * (y - x) = b := by simp only [x, y]; field_simp; ring
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_) <;> simp [torusMap, polar, e1, e2, ha, hb, u]
  refine ⟨⟨Int.fract x, Int.fract y⟩, ?_, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩
  rw [← h, torusMap_eq_iff]
  exact ⟨-⌊x⌋, -⌊y⌋, by simp [Int.fract, sub_eq_add_neg],
    by simp [Int.fract, sub_eq_add_neg]⟩

/-- The covering of the surface by the plane is open. -/
theorem isOpenMap_torusMap : IsOpenMap torusMap := by
  let e : Circle × Circle ≃ₜ surface :=
    { toFun := fun q => ⟨polar ⟨1, zero_le_one, one_le_two⟩ q.1 q.2,
        by simp [surface, collar, core, norm_polar]⟩
      invFun := fun p => (⟨(p.1.1 : ℂ), mem_sphere_zero_iff_norm.2 (le_antisymm p.2.2 p.2.1)⟩,
        p.1.2)
      left_inv := fun q => Prod.ext (Circle.ext (by simp [polar])) rfl
      right_inv := fun p => Subtype.ext (Prod.ext (Subtype.ext (by simp [polar])) rfl)
      continuous_toFun := Continuous.subtype_mk
        (continuous_polar continuous_const continuous_fst continuous_snd)
        fun q => by simp [surface, collar, core, norm_polar]
      continuous_invFun := by fun_prop }
  let k : ℂ ≃ₜ ℝ × ℝ :=
    { toFun := fun w => (2 * Real.pi * w.re, 2 * Real.pi * (w.im - w.re))
      invFun := fun q => ⟨q.1 / (2 * Real.pi), (q.1 + q.2) / (2 * Real.pi)⟩
      left_inv := fun w => Complex.ext (by simp) (by simp; field_simp; ring)
      right_inv := fun q => Prod.ext (by simp; field_simp) (by simp; field_simp; ring)
      continuous_toFun := by fun_prop
      continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_fst.div_const _).prodMk ((continuous_fst.add continuous_snd).div_const _)) }
  exact e.isOpenMap.comp
    ((isLocalHomeomorph_circleExp.isOpenMap.prodMap isLocalHomeomorph_circleExp.isOpenMap).comp
      k.isOpenMap)

/-- The union of the α-curves and the union of the β-circle. -/
abbrev solidA : Set Space := (⋃ i : Fin 0, range (i.elim0 : Circle → Space)) ∪ ⋃ s, range (solidLoop s)

/-- The β-circle, as a union over the one index. -/
abbrev solidB : Set Space := ⋃ j, range (solidBeta j)

theorem mem_loop_zero (w : ℂ) :
    (torusMap w : Space) ∈ range (solidLoop 0) ↔ ∃ n : ℤ, w.re = n := by
  have h1 : radius 0 = ⟨1, zero_le_one, one_le_two⟩ := Subtype.ext (by simp [radius])
  simp only [mem_range, solidLoop, annulus, if_pos, torusMap, h1,
    polar_eq_iff (r := ⟨1, zero_le_one, one_le_two⟩) one_pos, true_and]
  constructor
  · rintro ⟨u, h, -⟩
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h.symm
    exact ⟨n, by nlinarith [Real.pi_pos]⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, (Circle.exp_eq_one.2 ⟨n, by rw [hn]; ring⟩).symm, rfl⟩

theorem mem_loop_one (w : ℂ) :
    (torusMap w : Space) ∈ range (solidLoop 1) ↔ ∃ n : ℤ, w.im = n := by
  have h1 : radius 0 = ⟨1, zero_le_one, one_le_two⟩ := Subtype.ext (by simp [radius])
  simp only [mem_range, solidLoop, annulus, one_ne_zero, if_false, torusMap, h1,
    polar_eq_iff (r := ⟨1, zero_le_one, one_le_two⟩) one_pos, true_and]
  constructor
  · rintro ⟨u, rfl, h⟩
    rw [← Circle.exp_neg, Circle.exp_eq_exp] at h
    obtain ⟨n, hn⟩ := h
    exact ⟨-n, by push_cast; nlinarith [Real.pi_pos]⟩
  · rintro ⟨n, hn⟩
    refine ⟨_, rfl, ?_⟩
    rw [← Circle.exp_neg, Circle.exp_eq_exp]
    exact ⟨-n, by rw [hn]; push_cast; ring⟩

theorem mem_solidA (w : ℂ) :
    (torusMap w : Space) ∈ solidA ↔ (∃ n : ℤ, w.re = n) ∨ ∃ n : ℤ, w.im = n := by
  rw [← mem_loop_zero, ← mem_loop_one]
  simp [solidA, Fin.exists_fin_two]

/-- The two loops do not separate the surface. -/
theorem isConnected_sdiff_solidA : IsConnected ((collar ∩ core) \ solidA) := by
  have hI : IsConnected (Ioo (0 : ℝ) 1) := isConnected_Ioo one_pos
  convert (hI.prod hI).image (fun q => (torusMap ⟨q.1, q.2⟩ : Space))
    (continuous_torusMap.comp Complex.equivRealProdCLM.symm.continuous).continuousOn using 1
  ext x
  constructor
  · rintro ⟨hx, hA⟩
    obtain ⟨w, hw, h1, h2⟩ := exists_torusMap ⟨x, hx⟩
    obtain rfl : (torusMap w : Space) = x := congrArg Subtype.val hw
    rw [mem_solidA, not_or] at hA
    exact ⟨(w.re, w.im), ⟨⟨h1.1.lt_of_ne fun h => hA.1 ⟨0, by simp [← h]⟩, h1.2⟩,
      h2.1.lt_of_ne fun h => hA.2 ⟨0, by simp [← h]⟩, h2.2⟩, rfl⟩
  · rintro ⟨⟨x, y⟩, ⟨h1, h2⟩, rfl⟩
    have key : ∀ {c : ℝ}, c ∈ Ioo (0 : ℝ) 1 → ¬∃ n : ℤ, c = n := by
      rintro _ hc ⟨n, rfl⟩
      have h1 : (0 : ℤ) < n := by exact_mod_cast hc.1
      have h2 : n < (1 : ℤ) := by exact_mod_cast hc.2
      omega
    exact ⟨(torusMap _).2, fun h => ((mem_solidA _).1 h).elim (key h1) (key h2)⟩

/-- The standard diagram of the solid torus: an example. -/
theorem isBorderedDiagram_solid :
    IsBorderedDiagramOf edge solidParam 0 collar core (fun i => i.elim0) solidBeta solidLoop := by
  obtain ⟨G, hG, hmeet, hball⟩ := exists_annuli (J := id) .id (X := ∅) disjoint_bot_left
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_core (J := id) .id (X := ∅) disjoint_bot_left
  have hcross := exists_crossings (J := id) .id (X := ∅) disjoint_bot_left
  simp only [image_id, union_empty] at hG hΦ
  rw [image_id, image_id, image_id, union_empty, union_empty] at hball
  dsimp only at hcross
  rw [show ((id '' collar ∪ ∅) ∩ id '' core : Set Space) = collar ∩ core by
    rw [image_id, image_id, union_empty]] at hcross
  have hl : ∀ s u, solidLoop s u ∈ collar ∩ core := fun s u => by
    simp [solidLoop, collar, core, norm_annulus]
  refine .of_curves isBorderedStructure_solid ?_ (isClosed_le continuous_const (by fun_prop))
    ⟨(Homeomorph.setCongr (image_id core).symm).trans Φ, fun x => hΦ ⟨x, _⟩⟩ ?_ (fun j => ⟨isEmbedding_meridian, ?_⟩)
    (fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h) (fun j => ?_) ?_
    ⟨fun i => i.elim0, fun s => ⟨(isEmbedding_annulus s).comp (isEmbedding_prodMkLeft 0),
      range_subset_iff.2 (hl s)⟩⟩
    ⟨fun i => i.elim0, fun i => i.elim0, ?_, ?_⟩ ?_ hcross isConnected_sdiff_solidA
  · exact eq_univ_of_forall fun x => le_total 1 ‖(x.1 : ℂ)‖
  · refine disjoint_left.2 fun x h h' => ?_
    simp only [core, edge, mem_ofPred_eq] at h h'
    linarith
  · exact range_subset_iff.2 fun u => ⟨by simp [solidBeta, meridian, collar, norm_polar],
      by simp [solidBeta, meridian, core, norm_polar]⟩
  · obtain ⟨h1, h2, h3, h4⟩ := disc_spec
    exact ⟨disc, h1, h2, h3, h4⟩
  · have : (⋃ j : Fin (0 + 1), range (solidBeta j)) = range meridian := by
      ext y
      simp [solidBeta]
    rw [this]
    exact isConnected_diff_meridian
  · ext y
    constructor
    · rintro ⟨⟨u, rfl⟩, v, hv⟩
      simp [solidLoop, show u = 1 from ((annulus_eq_iff _ _).1 hv.symm).1]
    · rintro rfl
      exact ⟨⟨1, rfl⟩, 1, ((annulus_eq_iff _ _).2 ⟨rfl, rfl, rfl⟩).symm⟩
  · exact ((annulus_eq_iff _ _).2 ⟨rfl, rfl, rfl⟩).symm
  · refine ⟨fun i => i.elim0, G, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun s => ⟨(hG s).1, (hG s).2.1, (hG s).2.2.1, (hG s).2.2.2.1,
        fun u => (hG s).2.2.2.2 _, fun t => ?_⟩, hmeet, ?_⟩
    · rw [(hG s).2.2.2.2]
      have h2 : radius 1 = ⟨2, zero_le_two, le_rfl⟩ := Subtype.ext (by norm_num [radius])
      fin_cases s <;> simp [annulus, solidParam, axisPoint, h2, ← Circle.exp_neg]
    · rwa [iUnion_of_empty (fun i : Fin 0 => range _), union_empty]

theorem mem_solidB (w : ℂ) :
    (torusMap w : Space) ∈ solidB ↔ ∃ n : ℤ, w.im - w.re - 1 / 2 = n := by
  have hpi : (-1 : Circle) = Circle.exp Real.pi :=
    Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])
  simp only [solidB, mem_iUnion, mem_range, solidBeta, meridian, torusMap,
    polar_eq_iff (r := ⟨1, zero_le_one, one_le_two⟩) one_pos, true_and, hpi]
  constructor
  · rintro ⟨-, u, -, h⟩
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h.symm
    exact ⟨n, by nlinarith [Real.pi_pos]⟩
  · rintro ⟨n, hn⟩
    refine ⟨0, _, rfl, (Circle.exp_eq_exp.2 ⟨n, ?_⟩).symm⟩
    linear_combination (2 * Real.pi) * hn

/-- A number in `(-1, 1)` that is an integer is zero. -/
theorem eq_zero_of_small {x : ℝ} (h : |x| < 1) : (∃ n : ℤ, x = n) ↔ x = 0 := by
  refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ⟨0, by simp [h]⟩⟩
  subst hn
  have : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h)
  simp [this]

/-- No integer lies strictly between two consecutive ones. -/
theorem not_int_of_between {x : ℝ} (m : ℤ) (h1 : (m : ℝ) < x) (h2 : x < m + 1) :
    ¬ ∃ n : ℤ, x = n := by
  rintro ⟨n, rfl⟩
  have a : m < n := by exact_mod_cast h1
  have b : n < m + 1 := by exact_mod_cast h2
  omega

/-- The three crossings in the plane. -/
def centre : Fin 3 → ℂ := ![0, ⟨1 / 2, 0⟩, ⟨0, 1 / 2⟩]

/-- The image of the real direction under the chart at a crossing. -/
def axis₁ : Fin 3 → ℂ := ![⟨0, -1⟩, ⟨1, 0⟩, ⟨0, -1⟩]

/-- The image of the imaginary direction under the chart at a crossing. -/
def axis₂ : Fin 3 → ℂ := ![⟨-1, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩]

/-- The linear part of a chart. -/
def lin (p : Fin 3) : ℂ →ₗ[ℝ] ℂ :=
  Complex.reLm.smulRight (axis₁ p) + Complex.imLm.smulRight (axis₂ p)

theorem lin_apply (p : Fin 3) (z : ℂ) : lin p z = z.re • axis₁ p + z.im • axis₂ p := by
  simp [lin]

theorem lin_surjective (p : Fin 3) : Function.Surjective (lin p) := fun w => by
  fin_cases p
  · exact ⟨⟨-w.im, -w.re⟩, by simp [lin_apply, axis₁, axis₂, Complex.ext_iff]⟩
  · exact ⟨⟨w.re - w.im, -w.im⟩, by simp [lin_apply, axis₁, axis₂, Complex.ext_iff]⟩
  · exact ⟨⟨w.re - w.im, -w.re⟩, by simp [lin_apply, axis₁, axis₂, Complex.ext_iff]⟩

/-- The plane point of the chart at a crossing. -/
def planeChart (p : Fin 3) (z : ℂ) : ℂ := centre p + (1 / 16 : ℝ) • lin p z

theorem continuous_planeChart (p : Fin 3) : Continuous (planeChart p) :=
  continuous_const.add ((lin p).continuous_of_finiteDimensional.fun_const_smul _)

theorem planeChart_re (p : Fin 3) (z : ℂ) :
    (planeChart p z).re = (centre p).re + ((axis₁ p).re * z.re + (axis₂ p).re * z.im) / 16 := by
  simp [planeChart, lin_apply]; ring

theorem planeChart_im (p : Fin 3) (z : ℂ) :
    (planeChart p z).im = (centre p).im + ((axis₁ p).im * z.re + (axis₂ p).im * z.im) / 16 := by
  simp [planeChart, lin_apply]; ring

theorem abs_re_im_lt {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (-1 < z.re ∧ z.re < 1) ∧ -1 < z.im ∧ z.im < 1 :=
  ⟨abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)),
    abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt (mem_ball_zero_iff.1 hz))⟩

/-- The interpolated linear parts keep the orientation. -/
theorem interp_det (p q : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t) * (axis₁ p).re + t * (axis₁ q).re) * ((1 - t) * (axis₂ p).im + t * (axis₂ q).im) -
      ((1 - t) * (axis₂ p).re + t * (axis₂ q).re) * ((1 - t) * (axis₁ p).im + t * (axis₁ q).im) <
      0 := by
  obtain ⟨t0, t1⟩ := ht
  fin_cases p <;> fin_cases q <;> simp [axis₁, axis₂] <;> nlinarith [sq_nonneg (t - 1 / 2)]

/-- Interpolated charts are injective on the disc. -/
theorem injOn_interp (p q : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    InjOn (fun z => torusMap ((1 - t) • planeChart p z + t • planeChart q z))
      (Metric.ball 0 1) := by
  intro z hz w hw h
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := abs_re_im_lt hz
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := abs_re_im_lt hw
  obtain ⟨t0, t1⟩ := ht
  have h' := eq_of_torusMap ?_ ?_ h
  rotate_left
  · fin_cases p <;> fin_cases q <;>
      simp [planeChart_re, centre, axis₁, axis₂, abs_lt] <;> constructor <;> nlinarith
  · fin_cases p <;> fin_cases q <;>
      simp [planeChart_im, centre, axis₁, axis₂, abs_lt] <;> constructor <;> nlinarith
  simp only [Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul, planeChart_re, planeChart_im] at h'
  obtain ⟨h1, h2⟩ := h'
  let a := (1 - t) * (axis₁ p).re + t * (axis₁ q).re
  let b := (1 - t) * (axis₂ p).re + t * (axis₂ q).re
  let c := (1 - t) * (axis₁ p).im + t * (axis₁ q).im
  let d := (1 - t) * (axis₂ p).im + t * (axis₂ q).im
  have e1 : a * (z.re - w.re) + b * (z.im - w.im) = 0 := by linear_combination 16 * h1
  have e2 : c * (z.re - w.re) + d * (z.im - w.im) = 0 := by linear_combination 16 * h2
  have hdet : a * d - b * c < 0 := interp_det p q ⟨t0, t1⟩
  have e3 : (a * d - b * c) * (z.re - w.re) = 0 := by linear_combination d * e1 - b * e2
  have e4 : (a * d - b * c) * (z.im - w.im) = 0 := by linear_combination a * e2 - c * e1
  exact Complex.ext (sub_eq_zero.1 ((mul_eq_zero.1 e3).resolve_left hdet.ne))
    (sub_eq_zero.1 ((mul_eq_zero.1 e4).resolve_left hdet.ne))

theorem injOn_chart (p : Fin 3) :
    InjOn (fun z => torusMap (planeChart p z)) (Metric.ball 0 1) := by
  simpa using injOn_interp p p (t := 0) ⟨le_rfl, zero_le_one⟩

theorem isOpenMap_chart (p : Fin 3) : IsOpenMap fun z => torusMap (planeChart p z) := by
  have h : IsOpenMap fun z : ℂ => (1 / 16 : ℝ) • lin p z :=
    (Homeomorph.smulOfNeZero (1 / 16 : ℝ) (by norm_num)).isOpenMap.comp
      ((lin p).isOpenMap_of_finiteDimensional (lin_surjective p))
  exact isOpenMap_torusMap.comp ((Homeomorph.addLeft (centre p)).isOpenMap.comp h)

/-- The charts of the diagram. -/
def chart (p : Fin 3) : OpenPartialHomeomorph surface ℂ :=
  (OpenPartialHomeomorph.ofContinuousOpen
    ((injOn_chart p).toPartialEquiv _ (Metric.ball 0 1))
    ((continuous_torusMap.comp (continuous_planeChart p)).subtype_mk fun z =>
      (torusMap (planeChart p z)).2).continuousOn
    (isOpenMap_chart p) Metric.isOpen_ball).symm

theorem chart_symm (p : Fin 3) (z : ℂ) : (chart p).symm z = torusMap (planeChart p z) := rfl

/-- The crossings. -/
def crossing (p : Fin 3) : Space := torusMap (centre p)

/-- The α-curve through a crossing of the diagram. -/
def solidLow : Fin 3 → Fin 0 ⊕ Fin 2 := ![Sum.inr 0, Sum.inr 1, Sum.inr 0]

/-- The β-circle through a crossing of the diagram. -/
def solidUp (_ : Fin 3) : Fin (0 + 1) := 0

/-- The arcs of the diagram. -/
def solidEdge (d : Fin 3 × ZMod 4) : Fin 3 × ZMod 4 :=
  (![![(2, 2), (1, 0), (2, 0), (1, 2)], ![(0, 1), (2, 3), (0, 3), (2, 1)],
    ![(0, 2), (1, 3), (0, 0), (1, 1)]] : Fin 3 → Fin 4 → Fin 3 × ZMod 4) d.1 d.2

/-- The corners in the region of the base point. -/
def solidBase : Finset (Fin 3 × ZMod 4) :=
  {(0, 0), (2, 1), (1, 2), (0, 2), (2, 3), (1, 0)}

/-- The piece of the square of a corner: the hexagon `0`, or one of the two triangles. -/
def pieceOf (d : Fin 3 × ZMod 4) : Fin 3 :=
  (![![0, 1, 0, 2], ![0, 2, 0, 1], ![1, 0, 2, 0]] : Fin 3 → Fin 4 → Fin 3) d.1 d.2

/-- Twice the position of the crossing of a corner in the closed square. -/
def spotInt (d : Fin 3 × ZMod 4) : ℤ × ℤ :=
  (![![(2, 2), (2, 0), (0, 0), (0, 2)], ![(1, 2), (1, 2), (1, 0), (1, 0)],
    ![(2, 1), (2, 1), (0, 1), (0, 1)]] : Fin 3 → Fin 4 → ℤ × ℤ) d.1 d.2

/-- Where the crossing of a corner sits in the closed square. -/
def spot (d : Fin 3 × ZMod 4) : ℂ := ⟨(spotInt d).1 / 2, (spotInt d).2 / 2⟩

/-- Twice the way along the arc of an end. -/
def stepInt (d : Fin 3 × ZMod 4) : ℤ × ℤ :=
  (![![(0, -1), (-1, 0), (0, 1), (1, 0)], ![(1, 0), (-1, -1), (-1, 0), (1, 1)],
    ![(0, -1), (-1, -1), (0, 1), (1, 1)]] : Fin 3 → Fin 4 → ℤ × ℤ) d.1 d.2

/-- The unit vector of an end. -/
def ray (j : ZMod 4) : ℂ := (![1, Complex.I, -1, -Complex.I] : Fin 4 → ℂ) j

/-- The diagonal of a quarter. -/
def diag (j : ZMod 4) : ℂ :=
  (![⟨1, 1⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨1, -1⟩] : Fin 4 → ℂ) j

theorem ray_eq (j : ZMod 4) : Complex.I ^ j.val = ray j := by
  fin_cases j <;> simp [ray, ZMod.val, pow_succ]

theorem diag_mem_sector (j : ZMod 4) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) :
    (s / 4) • diag j ∈ sector j := by
  refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_, ?_, ?_⟩ <;> fin_cases j <;>
    simp [diag, ZMod.val, pow_succ, abs_div, abs_of_pos h0] <;> linarith

/-- The signs of the coordinates in a quarter. -/
theorem sector_signs {j : ZMod 4} {z : ℂ} (hz : z ∈ sector j) :
    z ∈ Metric.ball (0 : ℂ) 1 ∧ 0 < (diag j).re * z.re ∧ 0 < (diag j).im * z.im := by
  obtain ⟨hn, h1, h2⟩ := hz
  refine ⟨mem_ball_zero_iff.2 hn, ?_⟩
  fin_cases j <;> simp [diag, ZMod.val, pow_succ] at h1 h2 ⊢ <;> constructor <;> linarith

/-- The pieces of the open square. -/
def piece (i : Fin 3) : Set ℂ :=
  {w | (0 < w.re ∧ w.re < 1) ∧ (0 < w.im ∧ w.im < 1) ∧
    (![-1 / 2, -1, 1 / 2] : Fin 3 → ℝ) i < w.im - w.re ∧
    w.im - w.re < (![1 / 2, -1 / 2, 1] : Fin 3 → ℝ) i}

/-- Their closures. -/
def closedPiece (i : Fin 3) : Set ℂ :=
  {w | (0 ≤ w.re ∧ w.re ≤ 1) ∧ (0 ≤ w.im ∧ w.im ≤ 1) ∧
    (![-1 / 2, -1, 1 / 2] : Fin 3 → ℝ) i ≤ w.im - w.re ∧
    w.im - w.re ≤ (![1 / 2, -1 / 2, 1] : Fin 3 → ℝ) i}

/-- The surface off the curves. -/
abbrev offCurves : Set Space := surface \ (solidA ∪ solidB)

/-- The image of a piece. -/
abbrev face (i : Fin 3) : Set Space := (fun w => (torusMap w : Space)) '' piece i

theorem face_subset (i : Fin 3) : face i ⊆ offCurves := by
  rintro _ ⟨w, ⟨⟨x1, x2⟩, ⟨y1, y2⟩, d1, d2⟩, rfl⟩
  refine ⟨(torusMap w).2, ?_⟩
  rintro (h | h)
  · rcases (mem_solidA w).1 h with h | h
    · exact not_int_of_between 0 (by simpa using x1) (by simpa using x2) h
    · exact not_int_of_between 0 (by simpa using y1) (by simpa using y2) h
  · rw [mem_solidB] at h
    fin_cases i <;> simp at d1 d2
    · exact not_int_of_between (-1) (by norm_num; linarith) (by norm_num; linarith) h
    · exact not_int_of_between (-2) (by norm_num; linarith) (by norm_num; linarith) h
    · exact not_int_of_between 0 (by norm_num; linarith) (by norm_num; linarith) h

theorem exists_face {p : Space} (hp : p ∈ offCurves) : ∃ i, p ∈ face i := by
  obtain ⟨w, hw, hx, hy⟩ := exists_torusMap ⟨p, hp.1⟩
  have hwp : (torusMap w : Space) = p := congrArg Subtype.val hw
  have hA := hp.2
  rw [← hwp, mem_union, mem_solidA, mem_solidB, not_or, not_or] at hA
  obtain ⟨⟨nx, ny⟩, nd⟩ := hA
  have x0 : 0 < w.re := hx.1.lt_of_ne fun e => nx ⟨0, by simp [← e]⟩
  have y0 : 0 < w.im := hy.1.lt_of_ne fun e => ny ⟨0, by simp [← e]⟩
  rcases lt_trichotomy (w.im - w.re) (-1 / 2) with h | h | h
  · exact ⟨1, w, ⟨⟨x0, hx.2⟩, ⟨y0, hy.2⟩, by simp; linarith [hx.2], by simpa using h⟩, hwp⟩
  · exact absurd ⟨-1, by rw [h]; norm_num⟩ nd
  rcases lt_trichotomy (w.im - w.re) (1 / 2) with h' | h' | h'
  · exact ⟨0, w, ⟨⟨x0, hx.2⟩, ⟨y0, hy.2⟩, by simpa using h, by simpa using h'⟩, hwp⟩
  · exact absurd ⟨0, by rw [h']; norm_num⟩ nd
  · exact ⟨2, w, ⟨⟨x0, hx.2⟩, ⟨y0, hy.2⟩, by simpa using h', by simp; linarith [hy.2]⟩, hwp⟩

theorem eq_of_mem_face {i k : Fin 3} {p : Space} (hi : p ∈ face i) (hk : p ∈ face k) : i = k := by
  obtain ⟨v, ⟨vx, vy, vd⟩, rfl⟩ := hi
  obtain ⟨w, ⟨wx, wy, wd⟩, h⟩ := hk
  obtain rfl := eq_of_torusMap (v := w) (w := v)
    (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩) (Subtype.ext h)
  fin_cases i <;> fin_cases k <;> simp at vd wd ⊢ <;> linarith

theorem mem_face_of_mem_closedPiece {i : Fin 3} {w : ℂ} (hw : w ∈ closedPiece i)
    (h : (torusMap w : Space) ∈ offCurves) : (torusMap w : Space) ∈ face i := by
  obtain ⟨⟨x1, x2⟩, ⟨y1, y2⟩, d1, d2⟩ := hw
  have hA := h.2
  rw [mem_union, mem_solidA, mem_solidB, not_or, not_or] at hA
  obtain ⟨⟨nx, ny⟩, nd⟩ := hA
  have a1 : 0 < w.re := x1.lt_of_ne fun e => nx ⟨0, by simp [← e]⟩
  have a2 : w.re < 1 := x2.lt_of_ne fun e => nx ⟨1, by simp [e]⟩
  have a3 : 0 < w.im := y1.lt_of_ne fun e => ny ⟨0, by simp [← e]⟩
  have a4 : w.im < 1 := y2.lt_of_ne fun e => ny ⟨1, by simp [e]⟩
  refine ⟨w, ⟨⟨a1, a2⟩, ⟨a3, a4⟩, d1.lt_of_ne fun e => ?_, d2.lt_of_ne fun e => ?_⟩, rfl⟩ <;>
    fin_cases i <;> simp at e <;>
    first
      | exact nd ⟨-1, by push_cast; linarith⟩
      | exact nd ⟨0, by push_cast; linarith⟩

theorem convex_piece (i : Fin 3) : Convex ℝ (piece i) := by
  intro v hv w hw a b ha hb hab
  obtain ⟨⟨v1, v2⟩, ⟨v3, v4⟩, v5, v6⟩ := hv
  obtain ⟨⟨w1, w2⟩, ⟨w3, w4⟩, w5, w6⟩ := hw
  obtain rfl : b = 1 - a := by linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
    rcases eq_or_lt_of_le ha with h | h <;> first | (subst h; simpa) | nlinarith

theorem isOpen_piece (i : Fin 3) : IsOpen (piece i) := by
  simp only [piece, ofPred_and]
  refine ((isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_)).inter
    (((isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_)).inter ((isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_)))
    <;> fun_prop

theorem piece_nonempty (i : Fin 3) : (piece i).Nonempty :=
  ⟨(![⟨1 / 2, 1 / 2⟩, ⟨5 / 6, 1 / 6⟩, ⟨1 / 6, 5 / 6⟩] : Fin 3 → ℂ) i, by
    fin_cases i <;> norm_num [piece]⟩

/-- A face is a disc. -/
theorem nonempty_homeomorph_face (i : Fin 3) :
    Nonempty (face i ≃ₜ Metric.ball (0 : ℂ) 1) := by
  have hb : Bornology.IsBounded (piece i) := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun w hw => ?_
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := hw
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
    rw [abs_of_pos h1, abs_of_pos h3]; linarith
  obtain ⟨e, he, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall (convex_piece i)
    ((isOpen_piece i).interior_eq.symm ▸ piece_nonempty i) hb
  rw [(isOpen_piece i).interior_eq] at he
  have hinj : InjOn torusMap (piece i) := fun v hv w hw h => eq_of_torusMap
    (abs_lt.2 ⟨by linarith [hv.1, hw.1], by linarith [hv.1, hw.1]⟩)
    (abs_lt.2 ⟨by linarith [hv.2.1, hw.2.1], by linarith [hv.2.1, hw.2.1]⟩) h
  have hopen : IsOpenEmbedding fun w : piece i => torusMap w :=
    .of_continuous_injective_isOpenMap
      ((continuous_torusMap.subtype_mk fun w => (torusMap w).2).comp continuous_subtype_val)
      hinj.injective (isOpenMap_torusMap.comp (isOpen_piece i).isOpenMap_subtype_val)
  have hemb : IsEmbedding fun w : piece i => (torusMap w : Space) :=
    IsEmbedding.subtypeVal.comp hopen.isEmbedding
  have hr : range (fun w : piece i => (torusMap w : Space)) = face i := by
    ext y; simp [face]
  exact ⟨((Homeomorph.setCongr hr).symm.trans hemb.toHomeomorph.symm).trans
    ((e.image (piece i)).trans (Homeomorph.setCongr he))⟩

/-- The faces are the regions. -/
theorem region_eq_face {i : Fin 3} {p : Space} (hp : p ∈ face i) :
    region surface (solidA ∪ solidB) p = face i := by
  refine Subset.antisymm (fun q hq => ?_) (((convex_piece i).isPreconnected.image _
    continuous_torusMap.continuousOn).subset_connectedComponentIn hp (face_subset i))
  let t : Fin 3 → Set Space := fun k => (fun w => (torusMap w : Space)) '' closedPiece k
  have ht : ∀ k, IsClosed (t k) := fun k => by
    refine (IsCompact.image ?_ continuous_torusMap).isClosed
    refine (IsCompact.reProdIm (s := Icc (0 : ℝ) 1) (t := Icc (0 : ℝ) 1) isCompact_Icc
      isCompact_Icc).of_isClosed_subset ?_ fun w hw => ⟨hw.1, hw.2.1⟩
    simp only [closedPiece, ofPred_and]
    refine ((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_)).inter (((isClosed_le ?_ ?_).inter
      (isClosed_le ?_ ?_)).inter ((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_))) <;> fun_prop
  have hsub : ∀ k, face k ⊆ t k := fun k => image_mono fun w ⟨a, b, c, d⟩ =>
    ⟨⟨a.1.le, a.2.le⟩, ⟨b.1.le, b.2.le⟩, c.le, d.le⟩
  have hback : ∀ k y, y ∈ t k → y ∈ offCurves → y ∈ face k := by
    rintro k _ ⟨w, hw, rfl⟩ h
    exact mem_face_of_mem_closedPiece hw h
  obtain ⟨k, hk⟩ := exists_face (connectedComponentIn_subset _ _ hq)
  by_contra hne
  have hki : k ≠ i := fun e => hne (e ▸ hk)
  obtain ⟨r, hr, hri, hrj⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
    (t i) (⋃ j ∈ ({i}ᶜ : Set (Fin 3)), t j) (ht i)
    ((Set.toFinite _).isClosed_biUnion fun j _ => ht j)
    (fun y hy => by
      obtain ⟨j, hj⟩ := exists_face (connectedComponentIn_subset _ _ hy)
      by_cases e : j = i
      · exact Or.inl (hsub i (e ▸ hj))
      · exact Or.inr (mem_biUnion e (hsub j hj)))
    ⟨p, mem_connectedComponentIn (face_subset i hp), hsub i hp⟩
    ⟨q, hq, mem_biUnion hki (hsub k hk)⟩
  obtain ⟨j, hj, hrj⟩ := mem_iUnion₂.1 hrj
  have hro := connectedComponentIn_subset _ _ hr
  exact hj (eq_of_mem_face (hback j r hrj hro) (hback i r hri hro))

/-- A corner lies in the piece it is assigned to. -/
theorem spot_mem_piece (d : Fin 3 × ZMod 4) {z : ℂ} (hz : z ∈ sector d.2) :
    spot d + (1 / 16 : ℝ) • lin d.1 z ∈ piece (pieceOf d) := by
  obtain ⟨hb, h1, h2⟩ := sector_signs hz
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := abs_re_im_lt hb
  obtain ⟨p, j⟩ := d
  fin_cases p <;> fin_cases j <;>
    simp [diag, spot, spotInt, pieceOf, piece, lin_apply, axis₁, axis₂] at h1 h2 ⊢ <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The spot of a corner lies over its crossing. -/
theorem torusMap_spot (d : Fin 3 × ZMod 4) (v : ℂ) :
    torusMap (spot d + v) = torusMap (centre d.1 + v) := by
  rw [torusMap_eq_iff]
  obtain ⟨p, j⟩ := d
  fin_cases p <;> fin_cases j <;>
    norm_num [spot, spotInt, centre] <;>
    first
      | exact ⟨1, by push_cast; ring⟩
      | exact ⟨⟨1, by push_cast; ring⟩, 1, by push_cast; ring⟩

theorem cornerSet_subset_face (d : Fin 3 × ZMod 4) :
    cornerSet (chart d.1) d.2 ⊆ face (pieceOf d) := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, spot_mem_piece d hz, congrArg Subtype.val (torusMap_spot d _)⟩

/-- Along an arc the spot moves to that of the next corner. -/
theorem spot_faceNext (d : Fin 3 × ZMod 4) :
    spot (faceNext solidEdge d) = spot d + (1 / 2 : ℝ) • lin d.1 (ray d.2) ∧
      spot d = spot (faceNext solidEdge d) +
        (1 / 2 : ℝ) • lin (solidEdge d).1 (ray (solidEdge d).2) ∧
      pieceOf (faceNext solidEdge d) = pieceOf d := by
  have hs : ∀ e : Fin 3 × ZMod 4, lin e.1 (ray e.2) = ⟨(stepInt e).1, (stepInt e).2⟩ := by
    rintro ⟨p, j⟩
    fin_cases p <;> fin_cases j <;>
      simp [stepInt, lin_apply, axis₁, axis₂, ray, Complex.ext_iff]
  have h : ∀ e, spotInt (faceNext solidEdge e) = spotInt e + stepInt e ∧
      spotInt e = spotInt (faceNext solidEdge e) + stepInt (solidEdge e) ∧
      pieceOf (faceNext solidEdge e) = pieceOf e := by decide +kernel
  obtain ⟨h1, h2, h3⟩ := h d
  refine ⟨?_, ?_, h3⟩
  · rw [hs, spot, spot, h1]
    refine Complex.ext ?_ ?_ <;> simp <;> ring
  · rw [hs (solidEdge d), spot, spot]
    nth_rw 1 2 [h2]
    refine Complex.ext ?_ ?_ <;> simp <;> ring

/-- An arc lies on the curves and, inside, avoids the crossings. -/
theorem arc_mem (d : Fin 3 × ZMod 4) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (torusMap (spot d + (t / 2) • lin d.1 (ray d.2)) : Space) ∈ solidA ∪ solidB ∧
      (torusMap (spot d + (t / 2) • lin d.1 (ray d.2)) : Space) ∉ range crossing := by
  obtain ⟨t0, t1⟩ := ht
  obtain ⟨p, j⟩ := d
  have hno : ∀ c : Fin 3, (∃ a : ℤ, 2 * (centre c).re = a) ∧ ∃ b : ℤ, 2 * (centre c).im = b :=
    fun c => by
      refine ⟨⟨(![0, 1, 0] : Fin 3 → ℤ) c, ?_⟩, (![0, 0, 1] : Fin 3 → ℤ) c, ?_⟩ <;>
        fin_cases c <;> simp [centre]
  refine ⟨?_, fun ⟨c, hc⟩ => ?_⟩
  · rw [mem_union, mem_solidA, mem_solidB]
    fin_cases p <;> fin_cases j <;> simp [spot, spotInt, lin_apply, axis₁, axis₂, ray] <;>
      first
        | exact Or.inl (Or.inl ⟨0, by push_cast; linarith⟩)
        | exact Or.inl (Or.inl ⟨1, by push_cast; linarith⟩)
        | exact Or.inl (Or.inr ⟨0, by push_cast; linarith⟩)
        | exact Or.inl (Or.inr ⟨1, by push_cast; linarith⟩)
        | exact Or.inr ⟨0, by push_cast; linarith⟩
        | exact Or.inr ⟨-1, by push_cast; linarith⟩
  · obtain ⟨i, k, h1, h2⟩ := torusMap_eq_iff.1 (Subtype.ext hc)
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hno c
    have ex : ∃ n : ℤ, 2 * (spot (p, j) + (t / 2) • lin p (ray j)).re = n :=
      ⟨a - 2 * i, by push_cast; linarith⟩
    have ey : ∃ n : ℤ, 2 * (spot (p, j) + (t / 2) • lin p (ray j)).im = n :=
      ⟨b - 2 * k, by push_cast; linarith⟩
    fin_cases p <;> fin_cases j <;> simp [spot, spotInt, lin_apply, axis₁, axis₂, ray] at ex ey <;>
      first
        | exact not_int_of_between 0 (by push_cast; linarith) (by push_cast; linarith) ex
        | exact not_int_of_between 1 (by push_cast; linarith) (by push_cast; linarith) ex
        | exact not_int_of_between 0 (by push_cast; linarith) (by push_cast; linarith) ey
        | exact not_int_of_between 1 (by push_cast; linarith) (by push_cast; linarith) ey

/-- The crossings, charts and point of the diagram of the solid torus show its code. -/
theorem isBorderedCodeAt_solid :
    IsBorderedCodeAt (collar ∩ core) (fun i : Fin 0 => i.elim0) solidBeta solidLoop 0 solidEdge
      solidLow solidUp solidBase crossing chart (torusMap ⟨1 / 2, 1 / 2⟩ : Space) := by
  have hz0 : ∀ p, planeChart p 0 = centre p := fun p => by simp [planeChart]
  have hl : ∀ s, solidLoop s 1 = crossing 0 := fun s => by
    have h1 : radius 0 = ⟨1, zero_le_one, one_le_two⟩ := Subtype.ext (by simp [radius])
    fin_cases s <;> simp [solidLoop, annulus, crossing, torusMap, centre, h1]
  have hcr : ∀ p : Fin 3, p ≠ 0 →
      crossing p ∈ solidA ∧ crossing p ∈ solidB := fun p hp => by
    simp only [crossing, mem_solidA, mem_solidB]
    fin_cases p
    · exact absurd rfl hp
    · exact ⟨Or.inr ⟨0, by simp [centre]⟩, -1, by simp [centre]; norm_num⟩
    · exact ⟨Or.inl ⟨0, by simp [centre]⟩, 0, by simp [centre]⟩
  have h0B : crossing 0 ∉ solidB := by
    rw [crossing, mem_solidB]
    exact not_int_of_between (-1) (by norm_num [centre]) (by norm_num [centre])
  refine ⟨⟨fun p q h => ?_, (hl 0).symm, h0B, fun y => ⟨?_, ?_⟩⟩,
    fun p hp => ⟨?_, ?_⟩, fun p => ⟨rfl, by simp [chart_symm, hz0, crossing], fun z hz => ?_⟩,
    ⟨1 / 16, by norm_num, fun t ht => ⟨?_, ?_⟩⟩, fun p q => ?_, fun d => ?_,
    ?_, fun d => ?_⟩
  · obtain ⟨i, j, h1, h2⟩ := torusMap_eq_iff.1 (Subtype.ext h)
    fin_cases p <;> fin_cases q <;> simp [centre] at h1 h2 ⊢ <;>
      first
        | (have : (2 * i : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * i = 1)
           omega)
        | (have : (2 * i : ℤ) = -1 := by exact_mod_cast (by linarith : (2 : ℝ) * i = -1)
           omega)
        | (have : (2 * j : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * j = 1)
           omega)
        | (have : (2 * j : ℤ) = -1 := by exact_mod_cast (by linarith : (2 : ℝ) * j = -1)
           omega)
  · rintro ⟨p, rfl⟩
    by_cases hp : p = 0
    · exact Or.inl (by rw [hp, hl])
    · exact Or.inr (hcr p hp)
  · rintro (rfl | ⟨hA, hB⟩)
    · exact ⟨0, (hl 0).symm⟩
    · obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hB
      obtain rfl : j = 0 := Fin.ext (by omega)
      have hm : solidBeta 0 u ∈ surface := by
        simp [solidBeta, meridian, surface, collar, core, norm_polar]
      obtain ⟨w, hw, -, -⟩ := exists_torusMap ⟨_, hm⟩
      have e : solidBeta 0 u = (torusMap w : Space) := (congrArg Subtype.val hw).symm
      rw [e] at hA hB ⊢
      rw [mem_solidA] at hA
      rw [mem_solidB] at hB
      obtain ⟨k, hk⟩ := hB
      rcases hA with ⟨n, hn⟩ | ⟨n, hn⟩
      · refine ⟨2, congrArg Subtype.val (torusMap_eq_iff.2 ⟨-n, -(k + n), ?_, ?_⟩)⟩ <;>
          simp [centre] <;> linarith
      · refine ⟨1, congrArg Subtype.val (torusMap_eq_iff.2 ⟨k - n + 1, -n, ?_, ?_⟩)⟩ <;>
          simp [centre] <;> linarith
  · fin_cases p
    · exact absurd rfl hp
    · exact (mem_loop_one _).2 ⟨0, by simp [centre]⟩
    · exact (mem_loop_zero _).2 ⟨0, by simp [centre]⟩
  · simpa [solidUp] using (hcr p hp).2
  · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := abs_re_im_lt hz
    simp only [chart_symm]
    fin_cases p <;> simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.mk_one, Fin.reduceFinMk,
      one_ne_zero, mem_loop_zero, mem_loop_one, mem_solidA, mem_solidB, planeChart_re,
      planeChart_im, centre, axis₁, axis₂, show (2 : Fin 3) ≠ 0 by decide]
    · refine ⟨?_, ?_, fun _ h => ?_, fun _ => ?_⟩
      · rw [eq_zero_of_small (by simp [abs_lt]; constructor <;> linarith)]
        simp
      · rw [eq_zero_of_small (by simp [abs_lt]; constructor <;> linarith)]
        simp
      · rw [eq_zero_of_small (by simp [abs_lt]; constructor <;> linarith),
          eq_zero_of_small (by simp [abs_lt]; constructor <;> linarith)] at h
        simp at h
        rcases h with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      · exact not_int_of_between (-1) (by simp; linarith) (by simp; linarith)
    · refine ⟨?_, ?_, fun h => h.elim, fun h => h.elim⟩
      · have hx : ¬ ∃ n : ℤ, ((1 : ℝ) / 2 + (z.re + -1 * z.im) / 16) = n :=
          not_int_of_between 0 (by norm_num; linarith) (by norm_num; linarith)
        simp at hx ⊢
        constructor
        · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
          · exact absurd (by linarith : _ = (n : ℝ)) (hx n)
          · have := (eq_zero_of_small (x := -z.im / 16) (by simp [abs_lt]; constructor <;> linarith)).1
              ⟨n, by linarith⟩
            linarith
        · intro h
          exact Or.inr ⟨0, by simp [h]⟩
      · constructor
        · rintro ⟨n, hn⟩
          simp at hn
          have := (eq_zero_of_small (x := -z.re / 16) (by simp [abs_lt]; constructor <;> linarith)).1
            ⟨n + 1, by push_cast; linarith⟩
          linarith
        · intro h
          exact ⟨-1, by simp [h]; linarith⟩
    · refine ⟨?_, ?_, fun h => h.elim, fun h => h.elim⟩
      · have hy : ¬ ∃ n : ℤ, ((1 : ℝ) / 2 + (-1 * z.re + -1 * z.im) / 16) = n :=
          not_int_of_between 0 (by norm_num; linarith) (by norm_num; linarith)
        simp at hy ⊢
        constructor
        · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
          · have := (eq_zero_of_small (x := -z.im / 16) (by simp [abs_lt]; constructor <;> linarith)).1
              ⟨n, by linarith⟩
            linarith
          · exact absurd (by linarith : _ = (n : ℝ)) (hy n)
        · intro h
          exact Or.inl ⟨0, by simp [h]⟩
      · constructor
        · rintro ⟨n, hn⟩
          simp at hn
          have := (eq_zero_of_small (x := -z.re / 16) (by simp [abs_lt]; constructor <;> linarith)).1
            ⟨n, by linarith⟩
          linarith
        · intro h
          exact ⟨0, by simp [h]⟩
  · refine ⟨16 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    have h1 : radius 0 = ⟨1, zero_le_one, one_le_two⟩ := Subtype.ext (by simp [radius])
    simp [chart_symm, torusMap, solidLoop, annulus, planeChart, lin_apply, centre, axis₁, axis₂, h1]
  · refine ⟨16 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    have h1 : radius 0 = ⟨1, zero_le_one, one_le_two⟩ := Subtype.ext (by simp [radius])
    simp [chart_symm, torusMap, solidLoop, annulus, planeChart, lin_apply, centre, axis₁, axis₂, h1,
      ← Circle.exp_neg]
  · refine ⟨fun t z => (torusMap ((1 - t) • planeChart p z + t • planeChart q z) : Space), ?_,
      fun t ht => ⟨fun z hz w hw h => injOn_interp p q ht hz hw (Subtype.ext h),
        fun z _ => (torusMap _).2⟩, fun z _ => ⟨by simp [chart_symm], by simp [chart_symm]⟩⟩
    refine (continuous_torusMap.comp ?_).continuousOn
    exact ((continuous_const.sub continuous_fst).smul
      ((continuous_planeChart p).comp continuous_snd)).add
      (continuous_fst.smul ((continuous_planeChart q).comp continuous_snd))
  · obtain ⟨hn1, hn2, hn3⟩ := spot_faceNext d
    refine ⟨?_, ?_, fun t s => (torusMap ((1 - t) • (spot d + (s / 64) • lin d.1 (diag d.2)) +
      t • (spot (faceNext solidEdge d) + (s / 64) • lin (faceNext solidEdge d).1
        (diag (faceNext solidEdge d).2))) : Space), ?_, ?_, ?_, fun t ht => ?_,
      ⟨1 / 8, by norm_num, fun t ht => ⟨8 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩⟩,
      ⟨1 / 8, by norm_num, fun t ht => ⟨8 * (1 - t), ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩⟩,
      fun s hs => ?_⟩
    · obtain ⟨p, j⟩ := d
      fin_cases p <;> fin_cases j <;> rfl
    · obtain ⟨p, j⟩ := d
      fin_cases p <;> fin_cases j <;> decide
    · refine (continuous_torusMap.comp ?_).continuousOn
      fun_prop
    · simp only [sub_zero, one_smul, zero_smul, add_zero, zero_div]
      exact congrArg Subtype.val ((by simpa using torusMap_spot d 0 :))
    · simp only [sub_self, one_smul, zero_smul, zero_add, add_zero, zero_div]
      exact congrArg Subtype.val ((by simpa using torusMap_spot (faceNext solidEdge d) 0 :))
    · have e : (1 - t) • (spot d + (0 / 64 : ℝ) • lin d.1 (diag d.2)) +
          t • (spot (faceNext solidEdge d) + (0 / 64 : ℝ) • lin (faceNext solidEdge d).1
            (diag (faceNext solidEdge d).2)) = spot d + (t / 2) • lin d.1 (ray d.2) := by
        rw [hn1]; simp only [zero_div, zero_smul, add_zero]; module
      simp only [e]
      exact arc_mem d ht
    · rw [chart_symm]
      refine congrArg Subtype.val (Eq.trans (congrArg torusMap ?_) (torusMap_spot d _))
      rw [hn1, ← ray_eq, show ((8 * t : ℝ) : ℂ) * Complex.I ^ d.2.val =
        (8 * t) • Complex.I ^ d.2.val by simp [Complex.real_smul], map_smul, zero_div, zero_smul,
        zero_smul, add_zero, add_zero]
      module
    · rw [chart_symm]
      refine congrArg Subtype.val (Eq.trans (congrArg torusMap ?_)
        (torusMap_spot (faceNext solidEdge d) _))
      rw [show ((8 * (1 - t) : ℝ) : ℂ) * Complex.I ^ (solidEdge d).2.val =
        (8 * (1 - t)) • Complex.I ^ (solidEdge d).2.val by simp [Complex.real_smul], map_smul,
        ray_eq, zero_div, zero_smul, zero_smul, add_zero, add_zero]
      nth_rw 1 [hn2]
      module
    · have hm : ∀ e : Fin 3 × ZMod 4, (s / 4) • diag e.2 ∈ sector e.2 := fun e =>
        diag_mem_sector _ hs.1 hs.2
      have he : ∀ e : Fin 3 × ZMod 4, (1 / 16 : ℝ) • lin e.1 ((s / 4) • diag e.2) =
          (s / 64) • lin e.1 (diag e.2) := fun e => by
        rw [map_smul, smul_smul]; congr 1; ring
      refine ⟨⟨_, hm d, ?_⟩, ⟨_, hm (faceNext solidEdge d), ?_⟩, fun t ht => ?_⟩
      · simp only [chart_symm, sub_zero, one_smul, zero_smul, add_zero, planeChart, he]
        exact congrArg Subtype.val (torusMap_spot d _).symm
      · simp only [chart_symm, sub_self, one_smul, zero_smul, zero_add, planeChart, he]
        exact congrArg Subtype.val (torusMap_spot _ _).symm
      · have h1 := spot_mem_piece d (hm d)
        have h2 := spot_mem_piece (faceNext solidEdge d) (hm _)
        rw [he] at h1 h2
        rw [hn3] at h2
        exact face_subset _ ⟨_, convex_piece _ h1 h2 (sub_nonneg.2 ht.2) ht.1 (by ring), rfl⟩
  · rw [region_eq_face (i := 0) ⟨_, by norm_num [piece], rfl⟩]
    exact cornerSet_subset_face (0, 0)
  · rw [region_eq_face (i := 0) ⟨_, by norm_num [piece], rfl⟩]
    have hP : d ∈ solidBase ↔ pieceOf d = 0 := by revert d; decide
    rw [hP]
    refine ⟨fun h => h ▸ cornerSet_subset_face d, fun h => ?_⟩
    have hne : cornerSet (chart d.1) d.2 |>.Nonempty :=
      ⟨_, _, diag_mem_sector d.2 one_pos le_rfl, rfl⟩
    obtain ⟨q, hq⟩ := hne
    exact eq_of_mem_face (cornerSet_subset_face d hq) (h hq)

/-- The code of the diagram of the solid torus, read off it: an example. -/
theorem isBorderedCode_solid :
    IsBorderedCode (collar ∩ core) (fun i : Fin 0 => i.elim0) solidBeta solidLoop 0 solidEdge
      solidLow solidUp solidBase :=
  ⟨_, _, _, isBorderedCodeAt_solid⟩

/-- The diagram is nice. -/
theorem isNice_solid :
    IsNiceBorderedDiagram (collar ∩ core) (fun i : Fin 0 => i.elim0) solidBeta solidLoop :=
  ⟨3, 0, solidEdge, solidLow, solidUp, solidBase, _, _, _, isBorderedCodeAt_solid, fun y hy _ => by
      obtain ⟨i, hi⟩ := exists_face hy
      obtain ⟨d, rfl⟩ := (by decide : ∀ i, ∃ d, pieceOf d = i) i
      exact ⟨by rw [region_eq_face hi]; exact nonempty_homeomorph_face _,
        d, by rw [region_eq_face hi]; exact cornerSet_subset_face d⟩,
    by unfold HasSmallFaces; decide +kernel⟩

/-- The generator on a loop. -/
abbrev SolidGen : Type := {x : Finset (Fin 3) // IsBorderedGenerator 0 solidLow solidUp x}

/-- The structure matrix of the diagram as a function. -/
def solidArrow : SolidGen → SolidGen → TorusAlgebra :=
  fun x y => typeDMatrix 0 solidEdge solidLow solidUp solidBase x y

theorem solidArrow_eq : ∀ x y : SolidGen,
    TorusAlgebra.ι (generatorIdem solidLow x.1) * solidArrow x y *
        TorusAlgebra.ι (generatorIdem solidLow y.1) = solidArrow x y ∧
      (∑ z, solidArrow x z * solidArrow z y) = 0 ∧
      solidArrow x y =
        (if x.1 = {2} ∧ y.1 = {1} then TorusAlgebra.ρ {1} + TorusAlgebra.ρ {3} else 0) := by
  decide +kernel

/-- The type D structure of the diagram. -/
def solidCFD : TypeD {x : Finset (Fin 3) // IsBorderedGenerator 0 solidLow solidUp x} where
  idem x := generatorIdem solidLow x.1
  δ := typeDMatrix 0 solidEdge solidLow solidUp solidBase
  idem_mul_δ_mul_idem x y := (solidArrow_eq x y).1
  δ_mul_δ := Matrix.ext fun x y => (solidArrow_eq x y).2.1

/-- The differential of the solid torus with meridian of slope one: from the generator in `ι₀` to
the one in `ι₁` by `ρ₁ + ρ₃`, as for the curve of that slope. -/
theorem solidCFD_values :
    (∀ x y, solidCFD.δ x y =
        if x.1 = {2} ∧ y.1 = {1} then TorusAlgebra.ρ {1} + TorusAlgebra.ρ {3} else 0) ∧
      (∀ x : SolidGen, solidCFD.idem x = if x.1 = {2} then 0 else 1) ∧
      wordArrows (n := 1) ![3, 2] 1 (0, 0) (1, 0) = TorusAlgebra.ρ {1} + TorusAlgebra.ρ {3} :=
  ⟨fun x y => (solidArrow_eq x y).2.2,
    (by decide +kernel : ∀ x : SolidGen, generatorIdem solidLow x.1 = if x.1 = {2} then 0 else 1),
    by decide +kernel⟩

/-- Every type D structure is homotopy equivalent to itself. -/
theorem isHomotopyEquivalent_self {G : Type} [Fintype G] [DecidableEq G] (N : TypeD G) :
    N.IsHomotopyEquivalent N := by
  have hidem : ∀ i, TorusAlgebra.ι i * TorusAlgebra.ι i = TorusAlgebra.ι i := by decide
  have hc : N.IsCompatible N N.idMatrix := fun x y => by
    by_cases h : x = y
    · subst h; simp [TypeD.idMatrix, hidem]
    · simp [TypeD.idMatrix, h]
  have hcomm : N.δ * N.idMatrix + N.idMatrix * N.δ = 0 := by
    ext1 x y
    have e1 : TorusAlgebra.ι (N.idem x) * N.δ x y = N.δ x y := by
      rw [← N.idem_mul_δ_mul_idem x y, ← mul_assoc, ← mul_assoc, hidem]
    have e2 : N.δ x y * TorusAlgebra.ι (N.idem y) = N.δ x y := by
      rw [← N.idem_mul_δ_mul_idem x y, mul_assoc, hidem]
    have e3 : ∀ a : TorusAlgebra, a + a = 0 := fun a => by
      ext <;> simp [TorusAlgebra.add_def, TorusAlgebra.zero_def, CharTwo.add_self_eq_zero]
    simp [TypeD.idMatrix, e1, e2, e3]
  refine ⟨N.idMatrix, N.idMatrix, 0, 0, hc, hc, fun x y => by simp, fun x y => by simp, hcomm,
    hcomm, ?_, ?_⟩ <;> simp [TypeD.idMatrix, hidem]

/-- The solid torus has this type D invariant: an example. -/
theorem isCFD_solid : IsCFD edge solidParam solidCFD := by
  refine ⟨isBorderedStructure_solid, 0, collar, core, fun i => i.elim0, solidBeta, solidLoop, 3, 0,
    solidEdge, solidLow, solidUp, solidBase, solidCFD, isBorderedDiagram_solid,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact isNice_solid
  · exact isBorderedCode_solid
  · exact fun _ => rfl
  · rfl
  · exact isHomotopyEquivalent_self solidCFD

end

end BorderedFloer.SolidDiagram
