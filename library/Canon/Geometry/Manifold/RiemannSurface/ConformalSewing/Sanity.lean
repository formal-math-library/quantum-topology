import Canon.Geometry.Manifold.RiemannSurface.ConformalSewing
import Canon.Lemmas.RiemannSurface.Sewing.Hausdorff
import Canon.Lemmas.RiemannSurface.Sewing.Holomorphic
import Canon.Lemmas.RiemannSurface.Sewing.PlanePuncture

/-!
# Tests for the conformal sewing of Riemann surfaces

The rule `z z' = 1` on the parametrised boundary circles, the points that are and are not glued,
the two punctures (which are no points of the sewn surface), the exchange of the two sides; the
sewn surface of two Riemann surfaces is a Riemann surface, compact when both are, on which the two
pieces keep their complex structure; and two planes punctured at the origin are sewn to the
punctured plane.
-/

namespace BoundaryCoordinates.ConformalSewing

open Set Metric Topology
open scoped Manifold ContDiff

section General

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] {n m : ℕ} (c : BoundaryCoordinates X n) (i : Fin n)
  (d : BoundaryCoordinates Y m) (j : Fin m)

/-- The rule `z z' = 1` on the parametrised boundary circles: the point `z = ζ` of the circle of
`X` is the point `z' = ζ⁻¹` of the circle of `Y`. -/
theorem inl_boundaryParam (ζ : Circle) :
    (inl ⟨_, c.boundaryParam_mem_discCompl i ζ⟩ : ConformalSewing c i d j) =
      inr ⟨_, d.boundaryParam_mem_discCompl j ζ⁻¹⟩ := by
  refine inl_eq_inr_iff.2 ⟨(ζ : ℂ)⁻¹, by rw [norm_inv, Circle.norm_coe, inv_one], rfl, ?_⟩
  show (d.coord j).symm (((ζ⁻¹ : Circle) : ℂ)⁻¹) = (d.coord j).symm (sewingRule (ζ : ℂ)⁻¹)
  rw [Circle.coe_inv, sewingRule, inv_inv]

variable {c i d j}

/-- Nothing else is glued: two glued points lie on the two boundary circles, and their stored
coordinates `w = 1 / z`, `w' = 1 / z'` have product `1`. -/
theorem coord_mul_coord_of_inl_eq_inr {x : c.discCompl i} {y : d.discCompl j}
    (h : (inl x : ConformalSewing c i d j) = inr y) :
    ‖c.coord i x.1‖ = 1 ∧ ‖d.coord j y.1‖ = 1 ∧ c.coord i x.1 * d.coord j y.1 = 1 := by
  obtain ⟨w, hw, hx, hy⟩ := inl_eq_inr_iff.1 h
  have hw' : ‖sewingRule w‖ = 1 := norm_sewingRule_of_norm_eq_one hw
  rw [hx, hy, (c.coord i).right_inv (c.mem_target_of_norm_le_one i hw.le),
    (d.coord j).right_inv (d.mem_target_of_norm_le_one j hw'.le)]
  refine ⟨hw, hw', ?_⟩
  rw [sewingRule]
  exact mul_inv_cancel₀ (norm_pos_iff.1 (hw ▸ one_pos))

/-- A point of `X` off the boundary circle is glued to no point of `Y`. -/
theorem inl_ne_inr_of_norm_ne_one {x : c.discCompl i} (hx : ‖c.coord i x.1‖ ≠ 1)
    (y : d.discCompl j) : (inl x : ConformalSewing c i d j) ≠ inr y := fun h =>
  hx (coord_mul_coord_of_inl_eq_inr h).1

variable (c i) in
/-- The puncture itself is removed with its disc. -/
theorem point_notMem_discCompl : c.point i ∉ c.discCompl i := fun h =>
  h ⟨0, mem_ball_self one_pos, by
    rw [← c.coord_point i]
    exact (c.coord i).left_inv (c.point_mem i)⟩

/-- The puncture of `X` is not a point of the sewn surface: the sewn surface read in `X` misses
it. -/
theorem point_notMem_toLeft_target [T2Space X] :
    c.point i ∉ (toLeft : OpenPartialHomeomorph (ConformalSewing c i d j) X).target := fun h =>
  h ⟨0, Or.inl rfl, by
    rw [← c.coord_point i]
    exact (c.coord i).left_inv (c.point_mem i)⟩

/-- Exchanging the two sides exchanges the two pieces. -/
theorem swap_inl (x : c.discCompl i) : swap (inl x : ConformalSewing c i d j) = inr x :=
  rfl

theorem swap_inr (y : d.discCompl j) : swap (inr y : ConformalSewing c i d j) = inl y :=
  rfl

/-- On the part of the sewn surface seen from both sides the two coordinates satisfy
`w w' = 1`, that is `z z' = 1`, not only on the seam. -/
theorem coord_toLeft_mul_coord_toRight [T2Space X] [T2Space Y] {z : ConformalSewing c i d j}
    (hl : z ∈ (toLeft : OpenPartialHomeomorph (ConformalSewing c i d j) X).source)
    (hr : z ∈ (toRight : OpenPartialHomeomorph (ConformalSewing c i d j) Y).source) :
    c.coord i (toLeft z) * d.coord j (toRight z) = 1 := by
  induction z using Quot.ind with | mk a => ?_
  rcases a with x | y
  · have hx : x.1 ∈ (c.coord i).source := inr_mem_toLeftSource_iff.1 hr.2
    have h1 : 1 ≤ ‖c.coord i x.1‖ := (c.mem_discCompl_iff_of_mem_source i hx).1 x.2
    change c.coord i (toLeft (inl x)) * d.coord j (toRight (inl x)) = 1
    rw [toLeft_apply_inl, toRight_apply_inl,
      (d.coord j).right_inv (d.mem_target_of_norm_le_one j (norm_sewingRule_le_one h1)),
      sewingRule]
    exact mul_inv_cancel₀ (norm_pos_iff.1 (one_pos.trans_le h1))
  · have hy : y.1 ∈ (d.coord j).source := inr_mem_toLeftSource_iff.1 hl
    have h1 : 1 ≤ ‖d.coord j y.1‖ := (d.mem_discCompl_iff_of_mem_source j hy).1 y.2
    change c.coord i (toLeft (inr y)) * d.coord j (toRight (inr y)) = 1
    rw [toLeft_apply_inr, toRight_apply_inr,
      (c.coord i).right_inv (c.mem_target_of_norm_le_one i (norm_sewingRule_le_one h1)),
      sewingRule]
    exact inv_mul_cancel₀ (norm_pos_iff.1 (one_pos.trans_le h1))

/-- The charts of `X`, read through `toLeft`, are charts of the sewn surface. -/
theorem toLeft_trans_mem_atlas [RiemannSurface X] [RiemannSurface Y]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ atlas ℂ X) :
    toLeft ≫ₕ e ∈ atlas ℂ (ConformalSewing c i d j) :=
  Or.inl ⟨e, he, rfl⟩

/-- The charts of `Y`, read through `toRight`, are charts of the sewn surface. -/
theorem toRight_trans_mem_atlas [RiemannSurface X] [RiemannSurface Y]
    {e : OpenPartialHomeomorph Y ℂ} (he : e ∈ atlas ℂ Y) :
    toRight ≫ₕ e ∈ atlas ℂ (ConformalSewing c i d j) :=
  Or.inr ⟨e, he, rfl⟩

/-- The charts of `X`, read through `toLeft`, and those of `Y`, read through `toRight`, are charts
of the Riemann surface `sewnSurface`. -/
theorem sewnSurface_trans_mem_atlas [RiemannSurface X] [RiemannSurface Y]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ atlas ℂ X) {e' : OpenPartialHomeomorph Y ℂ}
    (he' : e' ∈ atlas ℂ Y) :
    toLeft ≫ₕ e ∈ (sewnSurface c i d j).1.atlas ∧ toRight ≫ₕ e' ∈ (sewnSurface c i d j).1.atlas :=
  ⟨Or.inl ⟨e, he, rfl⟩, Or.inr ⟨e', he', rfl⟩⟩

/-- The Riemann surface `sewnSurface` is Hausdorff and its changes of charts are holomorphic. -/
theorem sewnSurface_t2Space_isManifold [RiemannSurface X] [RiemannSurface Y] :
    T2Space (ConformalSewing c i d j) ∧
      @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) ω (ConformalSewing c i d j) _ (sewnSurface c i d j).1 :=
  ⟨(sewnSurface c i d j).2.toT2Space, (sewnSurface c i d j).2.toIsManifold⟩

/-- The sewn surface of two compact surfaces is compact. -/
theorem compactSpace_of_compactSpace [CompactSpace X] [CompactSpace Y] :
    CompactSpace (ConformalSewing c i d j) :=
  compactSpace c i d j

/-- The piece of `X` keeps its complex structure: the sewn surface around it is mapped to `X`
holomorphically, with holomorphic inverse. -/
theorem contMDiffOn_toLeft_and_symm [RiemannSurface X] [RiemannSurface Y] :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (toLeft : OpenPartialHomeomorph (ConformalSewing c i d j) X)
        (toLeft : OpenPartialHomeomorph (ConformalSewing c i d j) X).source ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (toLeft : OpenPartialHomeomorph (ConformalSewing c i d j) X).symm
        (toLeft : OpenPartialHomeomorph (ConformalSewing c i d j) X).target :=
  ⟨contMDiffOn_toLeft, contMDiffOn_toLeft_symm⟩

/-- The piece of `Y` keeps its complex structure. -/
theorem contMDiffOn_toRight_and_symm [RiemannSurface X] [RiemannSurface Y] :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (toRight : OpenPartialHomeomorph (ConformalSewing c i d j) Y)
        (toRight : OpenPartialHomeomorph (ConformalSewing c i d j) Y).source ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (toRight : OpenPartialHomeomorph (ConformalSewing c i d j) Y).symm
        (toRight : OpenPartialHomeomorph (ConformalSewing c i d j) Y).target :=
  ⟨contMDiffOn_toRight, contMDiffOn_toRight_symm⟩

end General

section Plane

/-- The piece of the plane with the identity coordinate: the closed exterior of the unit disc. -/
theorem planePuncture_discCompl : planePuncture.discCompl 0 = {w : ℂ | 1 ≤ ‖w‖} := by
  ext w
  exact planePuncture.symm_mem_discCompl_iff 0 (mem_univ w)

/-- Two planes punctured at the origin: the point `z = ζ` of the first unit circle is the point
`z' = ζ⁻¹` of the second. -/
theorem planePuncture_inl_boundaryParam (ζ : Circle) :
    (inl ⟨_, planePuncture.boundaryParam_mem_discCompl 0 ζ⟩ :
      ConformalSewing planePuncture 0 planePuncture 0) =
      inr ⟨_, planePuncture.boundaryParam_mem_discCompl 0 ζ⁻¹⟩ :=
  inl_boundaryParam planePuncture 0 planePuncture 0 ζ

/-- Two planes punctured at the origin: a point `w` of the first is glued to a point `w'` of the
second exactly when `w` is on the unit circle and `w w' = 1`. -/
theorem planePuncture_inl_eq_inr_iff (x y : planePuncture.discCompl 0) :
    (inl x : ConformalSewing planePuncture 0 planePuncture 0) = inr y ↔
      ‖x.1‖ = 1 ∧ x.1 * y.1 = 1 := by
  constructor
  · intro h
    exact ⟨(coord_mul_coord_of_inl_eq_inr h).1, (coord_mul_coord_of_inl_eq_inr h).2.2⟩
  · rintro ⟨h1, h2⟩
    refine inl_eq_inr_iff.2 ⟨x.1, h1, rfl, ?_⟩
    show y.1 = sewingRule x.1
    rw [sewingRule]
    exact eq_inv_of_mul_eq_one_right h2

/-- The sewn surface of two punctured planes is seen whole from the first plane. -/
theorem planePuncture_toLeft_source :
    (toLeft : OpenPartialHomeomorph (ConformalSewing planePuncture 0 planePuncture 0) ℂ).source =
      univ := by
  refine eq_univ_of_forall fun z => Quot.inductionOn z ?_
  rintro (x | y)
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨y, mem_univ _, rfl⟩

/-- Its image in the first plane is the punctured plane. -/
theorem planePuncture_toLeft_target :
    (toLeft : OpenPartialHomeomorph (ConformalSewing planePuncture 0 planePuncture 0) ℂ).target =
      {0}ᶜ := by
  ext w
  show w ∉ (OpenPartialHomeomorph.refl ℂ).symm ''
    {w | w = 0 ∨ sewingRule w ∉ (OpenPartialHomeomorph.refl ℂ).target} ↔ w ∈ ({0}ᶜ : Set ℂ)
  simp

/-- The second plane is read in the first through `w = 1 / w'`. -/
theorem planePuncture_toLeft_apply_inr (y : planePuncture.discCompl 0) :
    (toLeft : OpenPartialHomeomorph (ConformalSewing planePuncture 0 planePuncture 0) ℂ)
      (inr y) = y.1⁻¹ :=
  rfl

/-- In the complex structure of the sewn surface of two punctured planes the chart at a point of
the first plane reads that point as its coordinate `w`. -/
theorem planePuncture_chartAt_inl (x : planePuncture.discCompl 0) :
    chartAt ℂ (inl x : ConformalSewing planePuncture 0 planePuncture 0) (inl x) = x.1 := by
  have h : (inl x : ConformalSewing planePuncture 0 planePuncture 0) ∈
      (toLeft : OpenPartialHomeomorph (ConformalSewing planePuncture 0 planePuncture 0) ℂ).source :=
    planePuncture_toLeft_source ▸ mem_univ _
  rw [show chartAt ℂ (inl x : ConformalSewing planePuncture 0 planePuncture 0) =
    toLeft ≫ₕ chartAt ℂ (toLeft (inl x : ConformalSewing planePuncture 0 planePuncture 0)) from
    if_pos h]
  rfl

/-- The chart at a point `w'` of the second plane reads it as `1 / w'`: the rule `z z' = 1` in
the complex structure. -/
theorem planePuncture_chartAt_inr (y : planePuncture.discCompl 0) :
    chartAt ℂ (inr y : ConformalSewing planePuncture 0 planePuncture 0) (inr y) = y.1⁻¹ := by
  have h : (inr y : ConformalSewing planePuncture 0 planePuncture 0) ∈
      (toLeft : OpenPartialHomeomorph (ConformalSewing planePuncture 0 planePuncture 0) ℂ).source :=
    planePuncture_toLeft_source ▸ mem_univ _
  rw [show chartAt ℂ (inr y : ConformalSewing planePuncture 0 planePuncture 0) =
    toLeft ≫ₕ chartAt ℂ (toLeft (inr y : ConformalSewing planePuncture 0 planePuncture 0)) from
    if_pos h]
  rfl

/-- Two planes punctured at the origin are sewn to the punctured plane: the first plane by
`w`, the second by `1 / w'`. -/
theorem planePuncture_exists_homeomorph :
    ∃ h : ConformalSewing planePuncture 0 planePuncture 0 ≃ₜ ({0}ᶜ : Set ℂ),
      (∀ x : planePuncture.discCompl 0, (h (inl x) : ℂ) = x.1) ∧
        ∀ y : planePuncture.discCompl 0, (h (inr y) : ℂ) = y.1⁻¹ :=
  ⟨(Homeomorph.Set.univ _).symm.trans ((Homeomorph.setCongr planePuncture_toLeft_source.symm).trans
    (toLeft.toHomeomorphSourceTarget.trans (Homeomorph.setCongr planePuncture_toLeft_target))),
    fun _ => rfl, fun _ => rfl⟩

/-- In the Riemann surface `sewnSurface` of two punctured planes the chart at a point `w'` of the
second plane reads it as `1 / w'`, and the chart at a point `w` of the first reads it as `w`. -/
theorem planePuncture_sewnSurface_chartAt (x y : planePuncture.discCompl 0) :
    (sewnSurface planePuncture 0 planePuncture 0).1.chartAt
        (inr y : ConformalSewing planePuncture 0 planePuncture 0) (inr y) = y.1⁻¹ ∧
      (sewnSurface planePuncture 0 planePuncture 0).1.chartAt
        (inl x : ConformalSewing planePuncture 0 planePuncture 0) (inl x) = x.1 :=
  ⟨planePuncture_chartAt_inr y, planePuncture_chartAt_inl x⟩

/-- Two planes punctured at the origin are sewn to a Riemann surface. -/
theorem planePuncture_isManifold :
    IsManifold 𝓘(ℂ) ω (ConformalSewing planePuncture 0 planePuncture 0) :=
  isManifold planePuncture 0 planePuncture 0

/-- The sewn surface of two punctured planes is mapped holomorphically onto the punctured
plane. -/
theorem planePuncture_contMDiffOn_toLeft :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω
      (toLeft : OpenPartialHomeomorph (ConformalSewing planePuncture 0 planePuncture 0) ℂ) univ :=
  planePuncture_toLeft_source ▸ contMDiffOn_toLeft

/-- The inverse map from the punctured plane is holomorphic too. -/
theorem planePuncture_contMDiffOn_toLeft_symm :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω
      (toLeft : OpenPartialHomeomorph (ConformalSewing planePuncture 0 planePuncture 0) ℂ).symm
      {0}ᶜ :=
  planePuncture_toLeft_target ▸ contMDiffOn_toLeft_symm

/-- The Riemann surface `sewnSurface` of two planes punctured at the origin is the punctured
plane: it is mapped onto the complex numbers other than `0` by a homeomorphism that is
holomorphic for `sewnSurface`, reads the first piece `1 ≤ |w|` by `w` and the second by `1 / w'`. -/
theorem planePuncture_sewnSurface_puncturedPlane :
    letI := (sewnSurface planePuncture 0 planePuncture 0).1
    ∃ e : ConformalSewing planePuncture 0 planePuncture 0 ≃ₜ ({0}ᶜ : Set ℂ),
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z => (e z : ℂ)) ∧
        (∀ w : ℂ, w ∈ planePuncture.discCompl 0 ↔ 1 ≤ ‖w‖) ∧
        (∀ x : planePuncture.discCompl 0, (e (inl x) : ℂ) = x.1) ∧
        ∀ y : planePuncture.discCompl 0, (e (inr y) : ℂ) = y.1⁻¹ := by
  refine ⟨(Homeomorph.Set.univ _).symm.trans
    ((Homeomorph.setCongr planePuncture_toLeft_source.symm).trans
      (toLeft.toHomeomorphSourceTarget.trans (Homeomorph.setCongr planePuncture_toLeft_target))),
    ?_, fun w => by rw [planePuncture_discCompl]; rfl, fun _ => rfl, fun _ => rfl⟩
  exact contMDiffOn_univ.1 planePuncture_contMDiffOn_toLeft

/-- The Riemann surface `sewnSurface` of two punctured planes is not compact: it keeps the points
of large modulus of both planes. -/
theorem planePuncture_sewnSurface_not_compactSpace :
    letI := (sewnSurface planePuncture 0 planePuncture 0).1
    ¬ CompactSpace (ConformalSewing planePuncture 0 planePuncture 0) := by
  intro h
  obtain ⟨e, -, -⟩ := planePuncture_exists_homeomorph
  have hc : IsCompact ({0}ᶜ : Set ℂ) := isCompact_iff_compactSpace.2 e.compactSpace
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall 0
  have hmem : ((|r| + 1 : ℝ) : ℂ) ∈ ({0}ᶜ : Set ℂ) := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
    positivity
  have := mem_closedBall_zero_iff.1 (hr hmem)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
  linarith [le_abs_self r]

end Plane

end BoundaryCoordinates.ConformalSewing
