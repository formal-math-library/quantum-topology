import Canon.HeegaardFloer.Hat
import Canon.Lemmas.BorderedFloer.PuncturedSurface
import Canon.Lemmas.BorderedFloer.SolidCrossing
import Canon.Lemmas.BorderedFloer.SolidTorusManifold

/-!
# The solid torus as a bordered manifold

The solid torus of radius two is the union of an inner solid torus and a collar of its boundary.
On the inner torus lie the curves of its bordered diagram.  The torus is the plane modulo the
lattice; the loops lie over the lines of integral abscissa and of integral ordinate, and the
β-circle over a line of slope one.
-/

namespace BorderedFloer.BorderedDiagramTest

noncomputable section

open HeegaardFloer SolidTorus
open Set Topology

/-- The parametrisation of the boundary of the solid torus in which the meridian has slope one. -/
def solidParam (x : ℝ × ℝ) : Space :=
  polar ⟨2, zero_le_two, le_rfl⟩ (Circle.exp (2 * Real.pi * x.1))
    (Circle.exp (2 * Real.pi * (x.2 - x.1)))

/-- The parametrisation is onto the boundary of the solid torus and has the lattice as fibres. -/
theorem solidParam_spec : Continuous solidParam ∧ range solidParam = edge ∧
    ∀ x y, solidParam x = solidParam y ↔ ∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ)) := by
  refine ⟨continuous_polar continuous_const (by fun_prop) (by fun_prop), ?_, fun x y => ?_⟩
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

/-- The β-circle of the diagram of the solid torus. -/
def solidBeta (_ : Fin (0 + 1)) (u : Circle) : Space := meridian u

/-- The two loops of the diagram of the solid torus. -/
def solidLoop (s : Fin 2) (u : Circle) : Space := annulus s (u, 0)

/-! ### The pieces -/

/-- The collar is closed, covers the solid torus with the inner one, and contains its boundary. -/
theorem pieces_spec : IsClosed collar ∧ collar ∪ core = univ ∧ Disjoint core edge := by
  refine ⟨isClosed_le continuous_const (by fun_prop),
    eq_univ_of_forall fun x => (le_total 1 ‖(x.1 : ℂ)‖).imp id id,
    disjoint_left.2 fun x h h' => ?_⟩
  simp only [core, edge, mem_ofPred_eq] at h h'
  linarith

/-- The inner torus is a handlebody. -/
theorem exists_homeomorph_inner : ∃ e : core ≃ₜ Manifold3.handlebody (0 + 1),
    ∀ x : core, (x : Space) ∈ collar ↔
      (e x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody (0 + 1)) := by
  have h := exists_homeomorph_core IsEmbedding.id (empty_disjoint (range id))
  rwa [image_id, image_id, union_empty] at h

/-- Two annuli join the loops to the axes of the boundary and cut the collar into a ball. -/
theorem exists_cut_inner : ∃ G : Fin 2 → Circle × Icc (0 : ℝ) 1 → Space,
    (∀ s, IsEmbedding (G s) ∧ range (G s) ⊆ collar ∧ (∀ u r, G s (u, r) ∈ core ↔ r = 0) ∧
      (∀ u r, G s (u, r) ∈ edge ↔ r = 1) ∧ (∀ u, G s (u, 0) = solidLoop s u) ∧
      ∀ t : ℝ, G s (Circle.exp (2 * Real.pi * t), 1) =
        solidParam (if s = 0 then (0, t) else (t, 0))) ∧
    (∀ x y, G 0 x = G 1 y ↔ x.1 = 1 ∧ y.1 = 1 ∧ x.2 = y.2) ∧
    Nonempty (↥(collar \ (core ∪ edge ∪ ⋃ s, range (G s))) ≃ₜ Metric.ball (0 : ℂ × ℝ) 1) := by
  have h := exists_annuli IsEmbedding.id (empty_disjoint (range id))
  rw [image_id, image_id, image_id, union_empty, union_empty] at h
  simp only [id_eq] at h
  obtain ⟨G, hG, hmeet, hball⟩ := h
  refine ⟨G, fun s => ⟨(hG s).1, (hG s).2.1, (hG s).2.2.1, (hG s).2.2.2.1,
    fun u => (hG s).2.2.2.2 _, fun t => ?_⟩, hmeet, hball⟩
  rw [(hG s).2.2.2.2]
  have h2 : radius 1 = ⟨2, zero_le_two, le_rfl⟩ := Subtype.ext (by norm_num [radius])
  fin_cases s <;> simp [annulus, solidParam, h2, ← Circle.exp_neg]

/-- The surface of the diagram of the solid torus. -/
abbrev surface : Set Space := collar ∩ core

/-- The surface on which a handlebody meets another piece has its genus. -/
theorem nonempty_homeomorph_inter {M : Type*} [TopologicalSpace M] {C U : Set M} {n : ℕ}
    (h : ∃ e : U ≃ₜ Manifold3.handlebody n, ∀ x : U, (x : M) ∈ C ↔
      (e x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody n)) :
    Nonempty (↥(C ∩ U) ≃ₜ frontier (Manifold3.handlebody n)) := by
  obtain ⟨f, hf⟩ := h
  have hcl := (Manifold3.isClosed_handlebody n).frontier_subset
  exact ⟨{
    toFun := fun x => ⟨f ⟨x, x.2.2⟩, (hf _).1 x.2.1⟩
    invFun := fun y => ⟨f.symm ⟨y, hcl y.2⟩, (hf _).2 (by simp), (f.symm _).2⟩
    left_inv := fun x => by simp
    right_inv := fun y => by simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }⟩

/-- The surface has genus one. -/
theorem nonempty_homeomorph_surface :
    Nonempty (surface ≃ₜ frontier (Manifold3.handlebody (0 + 1))) :=
  nonempty_homeomorph_inter exists_homeomorph_inner

/-! ### The surface as the plane modulo the lattice -/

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
abbrev solidA : Set Space :=
  (⋃ i : Fin 0, range (i.elim0 : Circle → Space)) ∪ ⋃ s, range (solidLoop s)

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

/-- The base point of the diagram: on the circle of radius one half of the chart at the crossing of
the loops, in the first quarter. -/
def solidPoint : Space :=
  ((chart 0).symm (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) / 2) : surface)

/-! ### The loops -/

/-- The loops run along the axes of the chart at their common point, against the directions. -/
theorem solidLoop_exp (t : ℝ) :
    solidLoop 0 (Circle.exp (2 * Real.pi * t)) = (chart 0).symm ((-16 * t : ℝ) : ℂ) ∧
      solidLoop 1 (Circle.exp (2 * Real.pi * t)) =
        (chart 0).symm (((-16 * t : ℝ) : ℂ) * Complex.I) := by
  have h1 : radius 0 = ⟨1, zero_le_one, one_le_two⟩ := Subtype.ext (by simp [radius])
  constructor <;>
    simp [chart_symm, torusMap, solidLoop, annulus, planeChart, lin_apply, centre, axis₁, axis₂, h1,
      ← Circle.exp_neg]

/-- The loops are simple closed curves on the surface that meet only at their base point. -/
theorem solidLoop_spec : (∀ s, IsEmbedding (solidLoop s) ∧ range (solidLoop s) ⊆ surface) ∧
    range (solidLoop 0) ∩ range (solidLoop 1) = {solidLoop 0 1} ∧
    solidLoop 1 1 = solidLoop 0 1 := by
  refine ⟨fun s => ⟨(isEmbedding_annulus s).comp (isEmbedding_prodMkLeft 0), ?_⟩, ?_,
    ((annulus_eq_iff _ _).2 ⟨rfl, rfl, rfl⟩).symm⟩
  · rintro _ ⟨u, rfl⟩
    simp [solidLoop, collar, core, norm_annulus]
  · ext y
    constructor
    · rintro ⟨⟨u, rfl⟩, v, hv⟩
      have := ((annulus_eq_iff _ _).1 hv.symm).1
      simp [solidLoop, show u = 1 from this]
    · rintro rfl
      exact ⟨⟨1, rfl⟩, 1, ((annulus_eq_iff _ _).2 ⟨rfl, rfl, rfl⟩).symm⟩

/-- In the chart at their common point the loops are the axes. -/
theorem isCrossingChart_zero : Manifold3.IsCrossingChart surface (range (solidLoop 0))
    (range (solidLoop 1)) (solidLoop 0 1) (chart 0) := by
  refine ⟨rfl, ?_, fun z hz => ?_⟩
  · have := (solidLoop_exp 0).1
    simp only [mul_zero, Circle.exp_zero, Complex.ofReal_zero] at this
    exact this.symm
  · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := abs_re_im_lt hz
    simp only [chart_symm, mem_loop_zero, mem_loop_one, planeChart_re, planeChart_im, centre, axis₁,
      axis₂]
    constructor <;>
      rw [eq_zero_of_small (by simp [abs_lt]; constructor <;> linarith)] <;> simp

/-- A point in the chart at the crossing of the loops is near a lattice point. -/
theorem exists_int_of_mem_source {w : ℂ} (h : torusMap w ∈ (chart 0).source) :
    ∃ i j : ℤ, |w.re - i| < 1 / 16 ∧ |w.im - j| < 1 / 16 := by
  have hz := (chart 0).map_source h
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := abs_re_im_lt (z := chart 0 (torusMap w)) hz
  obtain ⟨i, j, h1, h2⟩ := torusMap_eq_iff.1 ((chart 0).left_inv h).symm
  refine ⟨i, j, ?_, ?_⟩
  · rw [h1, planeChart_re, add_sub_cancel_right, abs_lt]
    simp [centre, axis₁, axis₂]
    constructor <;> linarith
  · rw [h2, planeChart_im, add_sub_cancel_right, abs_lt]
    simp [centre, axis₁, axis₂]
    constructor <;> linarith

/-! ### Complements of curves -/

/-- The disc of radius one half of the chart at the crossing of the loops. -/
abbrev halfDisc : Set Space :=
  (fun x => (((chart 0).symm x : surface) : Space)) '' Metric.ball 0 (1 / 2)

/-- A set of curves that does not separate a surface does not separate it without the disc of radius
one half of a chart, if it misses the chart, or if it consists of the axes there. -/
theorem isConnected_sdiff_halfDisc {S T : Set Space} {e : OpenPartialHomeomorph S ℂ}
    (he : e.target = Metric.ball 0 1) (h : IsConnected (S \ T))
    (hT : IsClosed T ∧ (∀ x ∈ e.source, (x : Space) ∉ T) ∨
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ((e.symm z : S) : Space) ∈ T ↔ z.im = 0 ∨ z.re = 0) :
    IsConnected ((S \ (fun x => ((e.symm x : S) : Space)) '' Metric.ball 0 (1 / 2)) \ T) := by
  have himage : ∀ s : Set S, IsConnected ((↑) '' s : Set Space) ↔ IsConnected s := fun s =>
    and_congr image_nonempty IsEmbedding.subtypeVal.isInducing.isPreconnected_image
  have e1 : S \ T = (↑) '' {x : S | (x : Space) ∉ T} := by
    ext x
    simp only [mem_sdiff, mem_image, mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ ⟨y.2, hy⟩⟩
  have e2 : (S \ (fun x => ((e.symm x : S) : Space)) '' Metric.ball 0 (1 / 2)) \ T =
      (↑) '' ({x : S | (x : Space) ∉ T} \ e.symm '' Metric.ball 0 (1 / 2)) := by
    ext x
    simp only [mem_sdiff, mem_image, not_exists, not_and, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hx, h1⟩, h2⟩
      exact ⟨⟨x, hx⟩, ⟨h2, fun z hz h => h1 z hz (congrArg Subtype.val h)⟩, rfl⟩
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨y.2, fun z hz h => h2 z hz (Subtype.ext h)⟩, h1⟩
  rw [e2, himage]
  rw [e1, himage] at h
  refine isConnected_sdiff_disc he h
    (hT.imp (fun h => ⟨h.1.isOpen_compl.preimage continuous_subtype_val, h.2⟩)
      fun hA => ⟨fun h => h ((hA 0 (by simp)).2 (Or.inl rfl)), fun z hz h => ?_⟩)
  rw [mem_ofPred_eq, hA z (Metric.ball_subset_ball (by norm_num) hz), not_or] at h
  have hz0 : z ≠ 0 := fun h0 => h.1 (by simp [h0])
  have hp := norm_pushOut_of_le hz0 (mem_ball_zero_iff.1 hz).le
  rw [mem_ofPred_eq, hA _ (mem_ball_zero_iff.2 (by rw [hp]; norm_num)), not_or, pushOut,
    Complex.smul_im, Complex.smul_re]
  have := one_pos.trans_le (le_max_left (1 : ℝ) (1 / (2 * ‖z‖)))
  exact ⟨mul_ne_zero this.ne' h.1, mul_ne_zero this.ne' h.2⟩

/-- The surface without the loops is the open square. -/
theorem surface_sdiff_solidA : surface \ solidA = (fun w => (torusMap w : Space)) ''
    {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1 ∧ w.im ∈ Ioo (0 : ℝ) 1} := by
  ext p
  constructor
  · rintro ⟨hp, hpA⟩
    obtain ⟨w, hw, hx, hy⟩ := exists_torusMap ⟨p, hp⟩
    have hwp : (torusMap w : Space) = p := congrArg Subtype.val hw
    rw [← hwp, mem_solidA, not_or] at hpA
    exact ⟨w, ⟨⟨hx.1.lt_of_ne fun e => hpA.1 ⟨0, by simp [← e]⟩, hx.2⟩,
      hy.1.lt_of_ne fun e => hpA.2 ⟨0, by simp [← e]⟩, hy.2⟩, hwp⟩
  · rintro ⟨w, ⟨hx, hy⟩, rfl⟩
    refine ⟨(torusMap w).2, ?_⟩
    rw [mem_solidA, not_or]
    exact ⟨not_int_of_between 0 (by simpa using hx.1) (by simpa using hx.2),
      not_int_of_between 0 (by simpa using hy.1) (by simpa using hy.2)⟩

/-- The loops do not separate the surface without the disc. -/
theorem isConnected_lower : IsConnected ((surface \ halfDisc) \ solidA) := by
  have hA : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (((chart 0).symm z : surface) : Space) ∈ solidA ↔ z.im = 0 ∨ z.re = 0 := fun z hz => by
    obtain ⟨h0, h1⟩ := isCrossingChart_zero.2.2 z hz
    rw [← h0, ← h1]
    simp [solidA, Fin.exists_fin_two]
  refine isConnected_sdiff_halfDisc rfl ?_ (Or.inr hA)
  rw [surface_sdiff_solidA]
  refine IsConnected.image ⟨⟨⟨1 / 2, 1 / 2⟩, by norm_num⟩, ?_⟩ _ continuous_torusMap.continuousOn
  exact (((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.reLm).inter
    ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.imLm)).isPreconnected

/-! ### The β-circle -/

/-- The β-circle is embedded in the surface, off the chart at the crossing of the loops. -/
theorem solidBeta_spec (j : Fin (0 + 1)) : IsEmbedding (solidBeta j) ∧
    range (solidBeta j) ⊆ surface \ (↑) '' (chart 0).source := by
  refine ⟨isEmbedding_meridian, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hm : solidBeta j u ∈ surface := by
    simp [solidBeta, meridian, surface, collar, core, norm_polar]
  refine ⟨hm, ?_⟩
  rintro ⟨x, hx, e⟩
  obtain ⟨w, rfl, -⟩ := exists_torusMap x
  obtain ⟨n, hn⟩ := (mem_solidB w).1 (e.symm ▸ mem_iUnion.2 ⟨j, u, rfl⟩)
  obtain ⟨i, k, h1, h2⟩ := exists_int_of_mem_source hx
  rw [abs_lt] at h1 h2
  refine not_int_of_between (x := w.im - w.re - 1 / 2 - (k - i)) (-1) ?_ ?_ ⟨n - (k - i), ?_⟩
  · push_cast; linarith
  · push_cast; linarith
  · rw [hn]; push_cast; ring

/-- The β-circle does not separate the surface without the disc. -/
theorem isConnected_upper : IsConnected ((surface \ halfDisc) \ solidB) := by
  have e : solidB = range meridian := by
    ext y
    simp [solidB, solidBeta]
  refine isConnected_sdiff_halfDisc rfl (e ▸ isConnected_diff_meridian)
    (Or.inl ⟨?_, fun x hx h => ?_⟩)
  · rw [e]
    exact (isCompact_range isEmbedding_meridian.continuous).isClosed
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact ((solidBeta_spec j).2 hj).2 ⟨x, hx, rfl⟩

/-- The β-circle crosses the loops transversely. -/
theorem solid_transverse : ∀ y ∈ solidA ∩ solidB,
    ∃ c, Manifold3.IsCrossingChart surface solidA solidB y c := by
  have h := (exists_crossings IsEmbedding.id (empty_disjoint (range id))).2
  rw [image_id, image_id, union_empty] at h
  exact fun y hy => (h y hy).2

/-- The circle has no global angle. -/
theorem no_angle (L : Circle → ℝ) (hL : Continuous L) (hu : ∀ u, Circle.exp (L u) = u) : False := by
  let D : Circle → ℝ := fun u => L u - L (-u)
  have hD : Continuous D := hL.sub (hL.comp continuous_neg)
  have hneg : D (-1) = -D 1 := by simp [D]
  obtain ⟨u, hu0⟩ : ∃ u, D u = 0 := by
    rcases le_total 0 (D 1) with h0 | h0
    · exact mem_range.1 (mem_range_of_exists_le_of_exists_ge hD
        ⟨-1, by rw [hneg]; linarith⟩ ⟨1, h0⟩)
    · exact mem_range.1 (mem_range_of_exists_le_of_exists_ge hD
        ⟨1, h0⟩ ⟨-1, by rw [hneg]; linarith⟩)
  have e1 : -u = u := by
    rw [← hu (-u), ← sub_eq_zero.1 hu0, hu u]
  have e3 : -(u : ℂ) = u := by rw [← Circle.coe_neg, e1]
  exact Circle.coe_ne_zero u (by linear_combination (-1 / 2 : ℂ) * e3)

/-- A map of the circle that is homotopic to a constant has an angle. -/
theorem exists_angle {f : Circle → Circle} {H : Circle × unitInterval → Circle} (hH : Continuous H)
    (h0 : ∀ u, H (u, 0) = f u) {c : Circle} (h1 : ∀ u, H (u, 1) = c) :
    ∃ L : Circle → ℝ, Continuous L ∧ ∀ u, Circle.exp (L u) = f u := by
  let K : C(unitInterval × Circle, Circle) :=
    ⟨fun q => H (q.2, unitInterval.symm q.1) * c⁻¹, by fun_prop⟩
  obtain ⟨L, hL⟩ : ∃ L : C(unitInterval × Circle, ℝ), ∀ q, Circle.exp (L q) = K q :=
    ⟨_, congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts (H := K) (f := .const _ 0)
      fun u => by simp [K, h1])⟩
  obtain ⟨a, rfl⟩ := Circle.exp_surjective c
  exact ⟨fun u => L (1, u) + a, by fun_prop, fun u => by simp [Circle.exp_add, hL, K, h0]⟩

/-- The disc does not retract on its boundary circle. -/
theorem no_retraction (g : Metric.closedBall (0 : ℂ) 1 → Circle) (hg : Continuous g)
    (h : ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → g z = u) : False := by
  let k : Circle × unitInterval → Metric.closedBall (0 : ℂ) 1 := fun q =>
    ⟨((1 - q.2 : ℝ) : ℂ) * q.1, by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 q.2.2.2)]
      linarith [q.2.2.1]⟩
  have hk : Continuous k := by fun_prop
  obtain ⟨L, hL, hu⟩ := exists_angle (f := id) (hg.comp hk) (fun u => h _ u (by simp [k]))
    (c := g ⟨0, by simp⟩) fun u => congrArg g (Subtype.ext (by simp [k]))
  exact no_angle L hL hu

/-- The identity of the circle is not homotopic to the inversion. -/
theorem not_homotopic_inv (H : Circle × unitInterval → Circle) (hH : Continuous H)
    (h0 : ∀ u, H (u, 0) = u) (h1 : ∀ u, H (u, 1) = u⁻¹) : False := by
  obtain ⟨L, hL, hu⟩ := exists_angle (f := fun u => u * u) (hH.mul continuous_fst)
    (fun u => by simp [h0]) (c := 1) fun u => by simp [h1]
  let s : Circle → Circle := fun u => Circle.exp (L u / 2) * u⁻¹
  have hs : Continuous s := by fun_prop
  have hs2 : ∀ u, s u = 1 ∨ s u = -1 := fun u => by
    have h2 : s u * s u = 1 := by
      have : Circle.exp (L u / 2) * Circle.exp (L u / 2) = u * u := by
        rw [← Circle.exp_add, add_halves, hu]
      simp only [s]
      rw [mul_mul_mul_comm, this, mul_mul_mul_comm, mul_inv_cancel, one_mul]
    have h3 : ((s u : ℂ) - 1) * (s u + 1) = 0 := by
      have := congrArg (fun z : Circle => (z : ℂ)) h2
      simp at this
      linear_combination this
    rcases mul_eq_zero.1 h3 with h | h
    · exact Or.inl (Circle.ext (by simpa using sub_eq_zero.1 h))
    · exact Or.inr (Circle.ext (by simpa using eq_neg_of_add_eq_zero_left h))
  have hc : IsClopen {u | s u = 1} := by
    refine ⟨isClosed_eq hs continuous_const, ?_⟩
    have : {u | s u = 1} = {u | s u = -1}ᶜ := by
      ext u
      have : (1 : Circle) ≠ -1 := fun h => by
        have h' := congrArg (fun z : Circle => (z : ℂ).re) h
        norm_num at h'
      rcases hs2 u with h | h <;> simp [h, this, this.symm]
    rw [this]
    exact (isClosed_eq hs continuous_const).isOpen_compl
  rcases isClopen_iff.1 hc with h | h
  · refine no_angle (fun u => L u / 2 + Real.pi) (by fun_prop) fun u => ?_
    have h1 := mul_inv_eq_iff_eq_mul.1
      ((hs2 u).resolve_left fun h' => (h.subset h' : u ∈ (∅ : Set Circle)))
    have hpi : Circle.exp Real.pi = -1 :=
      Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])
    rw [Circle.exp_add, hpi, h1, neg_one_mul, mul_neg_one, neg_neg]
  · exact no_angle (fun u => L u / 2) (by fun_prop) fun u =>
      (mul_inv_eq_one.1 (h.ge (mem_univ u) : s u = 1))

end

end BorderedFloer.BorderedDiagramTest
