import Canon.BordismPresentation.StringNet.Orientation
import Canon.Lemmas.PL.AffineGerm
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The octahedral sphere

The boundary of the octahedron is an oriented piecewise-linear sphere: the projections of its six
open halves along the axes are the charts.  A map into it that is affine on finitely many parts,
each carried into one face so that the cross product of the two derivatives points out of the
octahedron, is piecewise linear and positive.

## Main definitions and results

* `BordismPresentation.StringNets.Octahedron`: the sphere.
* `BordismPresentation.StringNets.Octahedron.orientation`: its orientation.
* `BordismPresentation.StringNets.Octahedron.IsFaceSelection`: maps that are affine on parts.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

/-- The boundary of the octahedron. -/
def Octahedron : Type :=
  {v : Fin 3 → ℝ // |v 0| + |v 1| + |v 2| = 1}

namespace Octahedron

/-- Its topology, that of a subspace. -/
instance topologicalSpace : TopologicalSpace Octahedron :=
  inferInstanceAs (TopologicalSpace {v : Fin 3 → ℝ // |v 0| + |v 1| + |v 2| = 1})

/-- It is Hausdorff. -/
instance t2Space : T2Space Octahedron :=
  inferInstanceAs (T2Space {v : Fin 3 → ℝ // |v 0| + |v 1| + |v 2| = 1})

/-- The three coordinates in cyclic order from any one of them. -/
theorem forall_cyclic {P : Fin 3 → Prop} (i : Fin 3) (h₀ : P i) (h₁ : P (i + 1))
    (h₂ : P (i + 2)) (j : Fin 3) : P j := by
  fin_cases i <;> fin_cases j <;> assumption

/-- The absolute values of the coordinates add up to one, from any of them. -/
theorem sum_abs (v : Octahedron) (i : Fin 3) :
    |v.1 i| + |v.1 (i + 1)| + |v.1 (i + 2)| = 1 := by
  have h := v.2
  fin_cases i <;> simp <;> linarith

/-- The sign as a real number. -/
def sgn (b : Bool) : ℝ :=
  cond b 1 (-1)

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

theorem abs_sgn (b : Bool) : |sgn b| = 1 := by
  cases b <;> simp [sgn]

/-- Every number is its absolute value times a sign. -/
theorem exists_sgn_mul_eq_abs (r : ℝ) : ∃ b, sgn b * r = |r| := by
  rcases le_or_gt 0 r with h | h
  · exact ⟨true, by simp [sgn, abs_of_nonneg h]⟩
  · exact ⟨false, by simp [sgn, abs_of_neg h]⟩

/-- The affine map of the plane with given value at `0` and derivatives along the axes. -/
noncomputable def affineOf (p l m : Fin 3 → ℝ) : ℂ →ᵃ[ℝ] (Fin 3 → ℝ) :=
  AffineMap.const ℝ ℂ p +
    (Complex.reLm.smulRight l + Complex.imLm.smulRight m).toAffineMap

theorem affineOf_apply (p l m : Fin 3 → ℝ) (z : ℂ) (j : Fin 3) :
    affineOf p l m z j = p j + z.re * l j + z.im * m j := by
  simp [affineOf, add_assoc]

theorem affineOf_linear_one (p l m : Fin 3 → ℝ) : (affineOf p l m).linear 1 = l := by
  ext j
  simp [affineOf]

theorem affineOf_linear_I (p l m : Fin 3 → ℝ) : (affineOf p l m).linear Complex.I = m := by
  ext j
  simp [affineOf]

/-- An affine map of the plane into the space goes along the face with the signs `n`, with the
outward normal: the cross product of its derivatives is a positive multiple of `n`. -/
def IsFaceMap (n : Fin 3 → ℝ) (a : ℂ →ᵃ[ℝ] (Fin 3 → ℝ)) : Prop :=
  (∀ j, |n j| = 1) ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ j,
    a.linear 1 (j + 1) * a.linear Complex.I (j + 2) -
      a.linear 1 (j + 2) * a.linear Complex.I (j + 1) = κ * n j

/-- A map into the sphere is, near a point, chosen among finitely many affine maps along faces,
each only where it is in its face. -/
def IsFaceSelection {X : Type*} [TopologicalSpace X] (ι : X → ℂ) (f : X → Octahedron) (x : X) :
    Prop :=
  ∃ u ∈ 𝓝 x, ∃ A : Finset ((Fin 3 → ℝ) × (ℂ →ᵃ[ℝ] (Fin 3 → ℝ))),
    (∀ p ∈ A, IsFaceMap p.1 p.2) ∧
      ∀ y ∈ u, ∃ p ∈ A, (f y).1 = p.2 (ι y) ∧ ∀ j, 0 ≤ p.1 j * (f y).1 j

/-- The projection along an axis, seen from the side of a sign. -/
noncomputable def projection (c : Fin 3 × Bool) : (Fin 3 → ℝ) →ₗ[ℝ] ℂ :=
  (LinearMap.proj (c.1 + 1)).smulRight (1 : ℂ) +
    (LinearMap.proj (c.1 + 2)).smulRight (sgn c.2 • Complex.I)

theorem projection_re (c : Fin 3 × Bool) (v : Fin 3 → ℝ) :
    (projection c v).re = v (c.1 + 1) := by
  simp [projection]

theorem projection_im (c : Fin 3 × Bool) (v : Fin 3 → ℝ) :
    (projection c v).im = sgn c.2 * v (c.1 + 2) := by
  simp [projection]; ring

/-- The point of a half over a point of the open diamond. -/
noncomputable def lift (c : Fin 3 × Bool) (z : ℂ) (j : Fin 3) : ℝ :=
  if j = c.1 then sgn c.2 * (1 - |z.re| - |z.im|)
  else if j = c.1 + 1 then z.re else sgn c.2 * z.im

theorem lift_self (c : Fin 3 × Bool) (z : ℂ) :
    lift c z c.1 = sgn c.2 * (1 - |z.re| - |z.im|) := if_pos rfl

theorem lift_succ (c : Fin 3 × Bool) (z : ℂ) : lift c z (c.1 + 1) = z.re := by
  obtain ⟨i, b⟩ := c
  fin_cases i <;> simp [lift]

theorem lift_succ_succ (c : Fin 3 × Bool) (z : ℂ) : lift c z (c.1 + 2) = sgn c.2 * z.im := by
  obtain ⟨i, b⟩ := c
  fin_cases i <;> simp [lift]

/-- The diamond lifts to the sphere. -/
theorem lift_mem (c : Fin 3 × Bool) {z : ℂ} (hz : |z.re| + |z.im| ≤ 1) :
    |lift c z 0| + |lift c z 1| + |lift c z 2| = 1 := by
  have : |lift c z c.1| + |lift c z (c.1 + 1)| + |lift c z (c.1 + 2)| = 1 := by
    rw [lift_self, lift_succ, lift_succ_succ, abs_mul, abs_mul, abs_sgn,
      abs_of_nonneg (show 0 ≤ 1 - |z.re| - |z.im| by linarith)]
    ring
  obtain ⟨i, b⟩ := c
  fin_cases i <;> simp at this ⊢ <;> linarith

/-- The point of the first coordinate axis. -/
noncomputable def firstPoint : Octahedron :=
  ⟨lift (0, true) 0, lift_mem _ (by simp)⟩

/-- The point over a point of the diamond, and the point of the first axis outside it. -/
noncomputable def liftPoint (c : Fin 3 × Bool) (z : ℂ) : Octahedron :=
  if h : |z.re| + |z.im| ≤ 1 then ⟨lift c z, lift_mem c h⟩ else firstPoint

theorem liftPoint_val (c : Fin 3 × Bool) {z : ℂ} (hz : |z.re| + |z.im| ≤ 1) :
    (liftPoint c z).1 = lift c z :=
  congrArg Subtype.val (dif_pos hz)

/-- The chart of the open half at a sign of a coordinate: the projection along that axis. -/
noncomputable def chart (c : Fin 3 × Bool) : OpenPartialHomeomorph Octahedron ℂ where
  toFun v := projection c v.1
  invFun := liftPoint c
  source := {v | 0 < sgn c.2 * v.1 c.1}
  target := {z | |z.re| + |z.im| < 1}
  map_source' v hv := by
    have h := sum_abs v c.1
    have : 0 < |v.1 c.1| := abs_pos.2 fun e => by simp [e] at hv
    show _ < (1 : ℝ)
    rw [projection_re, projection_im, abs_mul, abs_sgn, one_mul]
    linarith
  map_target' z hz := by
    show 0 < sgn c.2 * (liftPoint c z).1 c.1
    rw [liftPoint_val c (le_of_lt hz), lift_self, ← mul_assoc, sgn_mul_self, one_mul]
    have hz : |z.re| + |z.im| < 1 := hz
    linarith
  left_inv' v hv := by
    have h := sum_abs v c.1
    have hz : |(projection c v.1).re| + |(projection c v.1).im| ≤ 1 := by
      rw [projection_re, projection_im, abs_mul, abs_sgn, one_mul]
      linarith [abs_nonneg (v.1 c.1)]
    refine Subtype.ext ((liftPoint_val c hz).trans (funext (forall_cyclic c.1 ?_ ?_ ?_)))
    · have hv : 0 < sgn c.2 * v.1 c.1 := hv
      have habs : |v.1 c.1| = sgn c.2 * v.1 c.1 := by
        rw [← abs_of_pos hv, abs_mul, abs_sgn, one_mul]
      rw [lift_self, projection_re, projection_im, abs_mul, abs_sgn, one_mul,
        show 1 - |v.1 (c.1 + 1)| - |v.1 (c.1 + 2)| = |v.1 c.1| by linarith, habs, ← mul_assoc,
        sgn_mul_self, one_mul]
    · rw [lift_succ, projection_re]
    · rw [lift_succ_succ, projection_im, ← mul_assoc, sgn_mul_self, one_mul]
  right_inv' z hz := by
    show projection c (liftPoint c z).1 = z
    rw [liftPoint_val c (le_of_lt hz)]
    apply Complex.ext
    · rw [projection_re, lift_succ]
    · rw [projection_im, lift_succ_succ, ← mul_assoc, sgn_mul_self, one_mul]
  open_source := isOpen_lt continuous_const
    (continuous_const.mul ((continuous_apply _).comp continuous_subtype_val))
  open_target := isOpen_lt (by fun_prop) continuous_const
  continuousOn_toFun :=
    ((projection c).continuous_of_finiteDimensional.comp continuous_subtype_val).continuousOn
  continuousOn_invFun := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have hval : Continuous fun z : {z : ℂ | |z.re| + |z.im| < 1} => lift c z.1 := by
      refine continuous_pi fun j => ?_
      unfold lift
      split_ifs <;> fun_prop
    exact continuous_induced_rng.2 (hval.congr fun z => (liftPoint_val c z.2.le).symm)

/-- A point is in the chart of a coordinate that is not zero. -/
theorem exists_chart (v : Octahedron) : ∃ c : Fin 3 × Bool, v ∈ (chart c).source := by
  obtain ⟨j, hj⟩ : ∃ j, v.1 j ≠ 0 := by
    by_contra h
    push Not at h
    simpa [h] using v.2
  obtain ⟨b, hb⟩ := exists_sgn_mul_eq_abs (v.1 j)
  exact ⟨(j, b), show 0 < sgn b * v.1 j by rw [hb]; exact abs_pos.2 hj⟩

/-- The charts of the sphere. -/
noncomputable instance chartedSpace : ChartedSpace ℂ Octahedron where
  atlas := range chart
  chartAt v := chart (exists_chart v).choose
  mem_chart_source v := (exists_chart v).choose_spec
  chart_mem_atlas _ := mem_range_self _

/-- The affine map along a face over which a chart is the projection. -/
noncomputable def faceLift (c : Fin 3 × Bool) (q : Bool × Bool) :
    (Fin 3 → ℝ) × (ℂ →ᵃ[ℝ] (Fin 3 → ℝ)) :=
  (fun j => if j = c.1 then sgn c.2 else if j = c.1 + 1 then sgn q.1 else sgn q.2,
    affineOf (fun j => if j = c.1 then sgn c.2 else 0)
      (fun j => if j = c.1 then -(sgn c.2 * sgn q.1) else if j = c.1 + 1 then 1 else 0)
      (fun j => if j = c.1 then -sgn q.2 else if j = c.1 + 1 then 0 else sgn c.2))

theorem isFaceMap_faceLift (c : Fin 3 × Bool) (q : Bool × Bool) :
    IsFaceMap (faceLift c q).1 (faceLift c q).2 := by
  obtain ⟨i, b⟩ := c
  refine ⟨fun j => ?_, 1, one_pos, fun j => ?_⟩
  · simp only [faceLift]
    split_ifs <;> exact abs_sgn _
  · simp only [faceLift, affineOf_linear_one, affineOf_linear_I, one_mul]
    have := sgn_mul_self b
    fin_cases i <;> fin_cases j <;> simp <;> linear_combination (sgn q.1) * this

/-- Over the closed diamond the lift is affine along faces. -/
theorem exists_faceLift_eq (c : Fin 3 × Bool) {y : ℂ} (hy : |y.re| + |y.im| ≤ 1) :
    ∃ q, (liftPoint c y).1 = (faceLift c q).2 y ∧
      ∀ j, 0 ≤ (faceLift c q).1 j * (liftPoint c y).1 j := by
  obtain ⟨q₁, h₁⟩ := exists_sgn_mul_eq_abs y.re
  obtain ⟨q₂, h₂⟩ := exists_sgn_mul_eq_abs (sgn c.2 * y.im)
  have h₂' : sgn q₂ * (sgn c.2 * y.im) = |y.im| := by rw [h₂, abs_mul, abs_sgn, one_mul]
  refine ⟨(q₁, q₂), ?_⟩
  rw [liftPoint_val c hy]
  have hs := sgn_mul_self c.2
  refine ⟨funext (forall_cyclic c.1 ?_ ?_ ?_), forall_cyclic c.1 ?_ ?_ ?_⟩
  · rw [lift_self]
    simp only [faceLift, affineOf_apply, if_true]
    linear_combination sgn c.2 * h₁ + sgn c.2 * h₂' - sgn q₂ * y.im * hs
  all_goals obtain ⟨i, b⟩ := c
  · fin_cases i <;> simp [faceLift, affineOf_apply, lift]
  · fin_cases i <;> simp [faceLift, affineOf_apply, lift] <;> ring
  · rw [lift_self]
    simp only [faceLift, if_true, ← mul_assoc, sgn_mul_self, one_mul]
    linarith
  · fin_cases i <;> simp [faceLift, lift] <;> linarith [abs_nonneg y.re]
  · fin_cases i <;> simp [faceLift, lift] <;> linarith [abs_nonneg y.im]

/-- The inverse of a chart is affine along faces. -/
theorem isFaceSelection_symm (c : Fin 3 × Bool) {z : ℂ} (hz : z ∈ (chart c).target) :
    IsFaceSelection (id : ℂ → ℂ) (chart c).symm z := by
  classical
  refine ⟨_, (chart c).open_target.mem_nhds hz, Finset.univ.image (faceLift c), fun p hp => ?_,
    fun y hy => ?_⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp
    exact isFaceMap_faceLift c q
  · obtain ⟨q, hq⟩ := exists_faceLift_eq c (le_of_lt (hy : |y.re| + |y.im| < 1))
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ q), hq⟩

/-- The linear part of a chart along a face. -/
theorem det_projection_comp {n : Fin 3 → ℝ} {a : ℂ →ᵃ[ℝ] (Fin 3 → ℝ)} (h : IsFaceMap n a)
    {c : Fin 3 × Bool} (hc : n c.1 = sgn c.2) :
    0 < LinearMap.det ((projection c).toAffineMap.comp a).linear := by
  obtain ⟨κ, hκ, hcross⟩ := h.2
  rw [AffineMap.comp_linear, LinearMap.toAffineMap_linear,
    ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    LinearMap.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    projection_re, projection_im]
  have := congrArg (sgn c.2 * ·) (hcross c.1)
  simp only [hc, mul_sub] at this
  nlinarith [sgn_mul_self c.2]

/-- Read in a chart, a map that is affine along faces is a selection of positive determinant. -/
theorem IsFaceSelection.chart_comp {X : Type*} [TopologicalSpace X] {ι : X → ℂ}
    {f : X → Octahedron} {x : X} (h : IsFaceSelection ι f x) (hf : ContinuousAt f x)
    {c : Fin 3 × Bool} (hx : f x ∈ (chart c).source) :
    ∃ u ∈ 𝓝 x, ∃ A : Finset (ℂ →ᵃ[ℝ] ℂ), (∀ a ∈ A, 0 < LinearMap.det a.linear) ∧
      ∀ y ∈ u, ∃ a ∈ A, chart c (f y) = a (ι y) := by
  classical
  obtain ⟨u, hu, A, hA, hsel⟩ := h
  refine ⟨u ∩ f ⁻¹' (chart c).source,
    inter_mem hu (hf ((chart c).open_source.mem_nhds hx)),
    (A.filter fun p => p.1 c.1 = sgn c.2).image fun p => (projection c).toAffineMap.comp p.2,
    fun a ha => ?_, fun y hy => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨hp, hpc⟩ := Finset.mem_filter.1 hp
    exact det_projection_comp (hA p hp) hpc
  · obtain ⟨p, hp, he, hsign⟩ := hsel y hy.1
    have hpos : 0 < sgn c.2 * (f y).1 c.1 := hy.2
    have hn : p.1 c.1 = sgn c.2 := by
      rcases (abs_eq (zero_le_one' ℝ)).1 ((hA p hp).1 c.1) with e | e <;>
        rcases hb : c.2 <;> rw [hb] at hpos <;> have := hsign c.1 <;> rw [e] at this <;>
        simp only [sgn, cond_false, cond_true] at hpos ⊢ <;> first | exact e | (exfalso; linarith)
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hp, hn⟩), ?_⟩
    show projection c (f y).1 = projection c (p.2 (ι y))
    rw [he]

/-- The changes of charts keep the orientation. -/
theorem compatible_chart (c c' : Fin 3 × Bool) {v : Octahedron}
    (hv : v ∈ (chart c).source ∩ (chart c').source) :
    PL.IsSignedAffineSelectionAt 1 (id : ℂ → ℂ) (chart c' ∘ (chart c).symm) (chart c v) := by
  obtain ⟨u, hu, A, hA, hsel⟩ :=
    (isFaceSelection_symm c ((chart c).map_source hv.1)).chart_comp
      ((chart c).continuousAt_symm ((chart c).map_source hv.1)) (c := c')
      (by rw [(chart c).left_inv hv.1]; exact hv.2)
  exact ⟨u, hu, A, fun a ha => by simpa using hA a ha, hsel⟩

/-- The sphere is a piecewise-linear surface. -/
instance hasGroupoid : HasGroupoid Octahedron (PL.plGroupoid 𝓘(ℝ, ℂ)) where
  compatible {e e'} he he' := by
    obtain ⟨c, rfl⟩ := he
    obtain ⟨c', rfl⟩ := he'
    have key : ∀ c c' : Fin 3 × Bool, ∀ x ∈ ((chart c).symm ≫ₕ chart c').source,
        PL.IsAffineSelectionAt (id : ℂ → ℂ) ((chart c).symm ≫ₕ chart c') x := fun c c' x hx => by
      rw [OpenPartialHomeomorph.trans_source] at hx
      obtain ⟨u, hu, A, -, hsel⟩ :=
        compatible_chart c c' ⟨(chart c).map_target hx.1, hx.2⟩
      rw [(chart c).right_inv hx.1] at hu
      exact ⟨u, hu, A, hsel⟩
    refine PL.mem_plGroupoid.2 ⟨fun x hx => key c c' x hx, fun x hx => ?_⟩
    have hx' : x ∈ ((chart c').symm ≫ₕ chart c).source := by
      rw [← OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.symm_symm] at hx
      exact hx
    exact key c' c x hx'

/-- The orientation of the sphere: the projections of the halves are positive. -/
noncomputable def orientation : SurfaceOrientation Octahedron where
  charts := range chart
  subset_maximalAtlas := StructureGroupoid.subset_maximalAtlas _
  exists_chart v := (exists_chart v).elim fun c hc => ⟨_, mem_range_self c, hc⟩
  compatible := by
    rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩ v hv
    exact compatible_chart c c' hv

/-- Maps affine along faces are piecewise linear. -/
theorem isPLMap_of_isFaceSelection {P : Set ℂ} {f : ℂ → Octahedron}
    (hc : Continuous (P.domRestrict f))
    (h : ∀ p : P, IsFaceSelection (Subtype.val : P → ℂ) (P.domRestrict f) p) :
    PL.IsPLMap 𝓘(ℝ, ℂ) (P.domRestrict f) := by
  refine ⟨hc, fun e he p hp => ?_⟩
  obtain ⟨c, hp'⟩ := exists_chart (f p)
  have hmem : (chart c).symm ≫ₕ e ∈ PL.plGroupoid 𝓘(ℝ, ℂ) :=
    (PL.plGroupoid _).compatible_of_mem_maximalAtlas
      (StructureGroupoid.subset_maximalAtlas _ (mem_range_self c)) he
  have hx : chart c (f p) ∈ ((chart c).symm ≫ₕ e).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨(chart c).map_source hp', by rw [mem_preimage, (chart c).left_inv hp']; exact hp⟩
  obtain ⟨u, hu, A, -, hsel⟩ := (h p).chart_comp hc.continuousAt hp'
  have hcc : ContinuousAt (fun q : P => chart c (f q)) p :=
    ContinuousAt.comp (g := chart c) ((chart c).continuousAt hp') hc.continuousAt
  refine ((hmem.1 _ hx).comp (f' := fun q : P => chart c (f q)) ⟨u, hu, A, hsel⟩
    hcc).congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.preimage_mem_nhds ((chart c).open_source.mem_nhds hp')] with q hq
  exact congrArg e ((chart c).left_inv hq).symm

/-- Maps affine along faces are positive. -/
theorem isPositiveAt_of_isFaceSelection {f : ℂ → Octahedron} {z : ℂ} (hc : ContinuousAt f z)
    (h : IsFaceSelection (id : ℂ → ℂ) f z) : orientation.IsPositiveAt f z := by
  rintro _ ⟨c, rfl⟩ hz
  obtain ⟨u, hu, A, hA, hsel⟩ := h.chart_comp hc hz
  exact ⟨u, hu, A, fun a ha => by simpa using hA a ha, hsel⟩

end Octahedron

end BordismPresentation.StringNets
