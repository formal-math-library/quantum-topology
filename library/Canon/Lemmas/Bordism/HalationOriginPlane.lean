import Canon.Lemmas.Bordism.HalationInclusion
import Canon.Lemmas.Bordism.HalationOrigin

/-!
# The origin of the plane and the chain of germs `pt ⊆ (ℝ, 0) ⊆ (ℝ², 0)`

The embedding of the point into the plane at the origin has codimension `2`: its normal space is
the tangent plane at the origin, and the frames `((1, 0), (0, s))` with `s ≠ 0` coorient it, the
frames with `s = 1` and `s = -1` differently.

Two maps of pro-manifolds under the point go from the neighbourhoods of the origin in the line to
its neighbourhoods in the plane: the one induced by the `x`-axis `t ↦ (t, 0)`, and the collapsed
one, induced by the constant map `t ↦ (0, 0)`.
-/

open CategoryTheory Manifold Module TopologicalSpace Topology SmoothManifoldCat
open scoped ContDiff

noncomputable section

namespace HalationModels

/-- The plane `ℝ × ℝ`. -/
abbrev plane : SmoothManifoldCat where
  E := ℝ × ℝ
  H := ℝ × ℝ
  I := 𝓘(ℝ, ℝ × ℝ)
  M := ℝ × ℝ

/-- The origin of the plane, as an embedding of the point. -/
def originPlane : point.InteriorEmbedding plane where
  toFun _ := (0, 0)
  isSmoothEmbedding := by
    refine ⟨⟨ℝ × ℝ, inferInstance, inferInstance, fun x => ?_⟩, IsEmbedding.of_subsingleton _⟩
    refine IsImmersionAtOfComplement.mk_of_charts
      (LinearEquiv.ofFinrankEq (EuclideanSpace ℝ (Fin 0) × (ℝ × ℝ)) (ℝ × ℝ)
        (by simp)).toContinuousLinearEquiv
      (chartAt _ x) (chartAt (ℝ × ℝ) ((0 : ℝ), (0 : ℝ))) (mem_chart_source _ x)
      (mem_chart_source (ℝ × ℝ) ((0 : ℝ), (0 : ℝ)))
      (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas ((0 : ℝ), (0 : ℝ)))
      (by simp) ?_
    intro u _
    obtain rfl : u = 0 := Subsingleton.elim _ _
    simp [chartAt_self_eq, Prod.mk_zero_zero]
  range_subset_interior := by simp [ModelWithCorners.interior_eq_univ]

/-- The embedding of the point at the origin of the plane has dimension `2`, the dimension of the
plane. -/
theorem dim_originPlane : originPlane.dim = 2 := by
  simp [InteriorEmbedding.dim]

/-- The origin of the plane has codimension `2`. -/
theorem codim_originPlane : originPlane.codim = 2 := by
  simp [InteriorEmbedding.codim, InteriorEmbedding.dim]

/-- The derivative of the embedding of the point into the plane has no image but `0`. -/
theorem range_mfderiv_originPlane (x : point.M) :
    LinearMap.range (mfderiv point.I plane.I originPlane.toFun x :
      TangentSpace point.I x →ₗ[ℝ] TangentSpace plane.I (originPlane.toFun x)) = ⊥ := by
  have : Subsingleton (TangentSpace point.I x) :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  refine LinearMap.range_eq_bot.2 (LinearMap.ext fun v => ?_)
  rw [Subsingleton.elim v 0, map_zero]
  rfl

/-- The vectors `(1, 0)` and `(0, s)` of the plane at the origin: the first and the second vector
of a frame. -/
def originPlaneNormal (s : ℝ) (k : Fin originPlane.codim) (x : point.M) :
    TangentSpace plane.I (originPlane.toFun x) :=
  if (k : ℕ) = 0 then ((1, 0) : ℝ × ℝ) else ((0, s) : ℝ × ℝ)

/-- The linear isomorphism of the plane that multiplies the second coordinate by `s ≠ 0`. -/
def scaleSnd (s : ℝ) (hs : s ≠ 0) : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ where
  toFun p := (p.1, s * p.2)
  invFun p := (p.1, s⁻¹ * p.2)
  map_add' p q := by simp [mul_add]
  map_smul' c p := by simp [mul_left_comm]
  left_inv p := by simp [hs]
  right_inv p := by simp [hs]

/-- The plane as the tangent space of the plane at the origin. -/
def originPlaneTangent (x : point.M) :
    (ℝ × ℝ) ≃ₗ[ℝ] TangentSpace plane.I (originPlane.toFun x) :=
  LinearEquiv.refl ℝ (ℝ × ℝ)

/-- The frame `((1, 0), (0, s))` of the normal plane of the origin, for `s ≠ 0`. -/
def originPlaneBasis (s : ℝ) (hs : s ≠ 0) (x : point.M) :
    Basis (Fin originPlane.codim) ℝ (originPlane.normalSpace x) :=
  ((Basis.finTwoProd ℝ).map ((scaleSnd s hs).trans ((originPlaneTangent x).trans
    (Submodule.quotEquivOfEqBot _ (range_mfderiv_originPlane x)).symm))).reindex
      (finCongr codim_originPlane.symm)

/-- The vector of index `k` of the frame `originPlaneBasis s hs x` is the class of
`originPlaneNormal s k x`. -/
theorem originPlaneBasis_apply (s : ℝ) (hs : s ≠ 0) (x : point.M) (k : Fin originPlane.codim) :
    originPlaneBasis s hs x k = Submodule.Quotient.mk (originPlaneNormal s k x) := by
  have hk : (k : ℕ) = 0 ∨ (k : ℕ) = 1 := by
    have := lt_of_lt_of_eq k.2 codim_originPlane
    omega
  have key : originPlaneBasis s hs x k = Submodule.Quotient.mk (originPlaneTangent x
      (scaleSnd s hs (Basis.finTwoProd ℝ ((finCongr codim_originPlane.symm).symm k)))) := by
    unfold originPlaneBasis
    rw [Basis.reindex_apply, Basis.map_apply]
    rfl
  have hn : originPlaneNormal s k x = originPlaneTangent x
      (if (k : ℕ) = 0 then ((1, 0) : ℝ × ℝ) else ((0, s) : ℝ × ℝ)) := rfl
  rw [key, hn]
  congr 2
  rcases hk with hk | hk
  · have h0 : (finCongr codim_originPlane.symm).symm k = 0 := Fin.ext hk
    rw [h0, Basis.finTwoProd_zero, if_pos hk]
    simp [scaleSnd]
  · have h1 : (finCongr codim_originPlane.symm).symm k = 1 := Fin.ext hk
    rw [h1, Basis.finTwoProd_one, if_neg (by omega)]
    simp [scaleSnd]

/-- The coorientation of the origin in the plane by the frame `((1, 0), (0, s))`, for `s ≠ 0`. -/
def originPlaneCoorientation (s : ℝ) (hs : s ≠ 0) : originPlane.Coorientation where
  orientation x := (originPlaneBasis s hs x).orientation
  exists_frame _ := ⟨Set.univ, Filter.univ_mem,
    fun k x => ⟨originPlane.toFun x, originPlaneNormal s k x⟩,
    fun _ => continuous_of_discreteTopology, fun _ _ => rfl,
    fun x _ => ⟨originPlaneBasis s hs x, originPlaneBasis_apply s hs x, rfl⟩⟩

/-- The frames `((1, 0), (0, 1))` and `((1, 0), (0, -1))` coorient the origin of the plane
differently. -/
theorem originPlaneCoorientation_one_ne_neg_one :
    originPlaneCoorientation 1 one_ne_zero ≠ originPlaneCoorientation (-1) (by norm_num) := by
  intro h
  have h0 : (originPlaneBasis 1 one_ne_zero 0).orientation =
      (originPlaneBasis (-1) (by norm_num) 0).orientation :=
    congrFun (congrArg InteriorEmbedding.Coorientation.orientation h) (0 : point.M)
  have hb : originPlaneBasis (-1) (by norm_num) 0 = (originPlaneBasis 1 one_ne_zero 0).unitsSMul
      fun k => if (k : ℕ) = 0 then 1 else -1 := Basis.eq_of_apply_eq fun k => by
    rw [Basis.unitsSMul_apply, originPlaneBasis_apply, originPlaneBasis_apply, Units.smul_def,
      ← Submodule.Quotient.mk_smul]
    congr 1
    by_cases hk : (k : ℕ) = 0
    · change (if (k : ℕ) = 0 then ((1, 0) : ℝ × ℝ) else (0, -1)) =
        ((if (k : ℕ) = 0 then (1 : ℝˣ) else -1 : ℝˣ) : ℝ) •
          (if (k : ℕ) = 0 then ((1, 0) : ℝ × ℝ) else (0, 1))
      simp [hk]
    · change (if (k : ℕ) = 0 then ((1, 0) : ℝ × ℝ) else (0, -1)) =
        ((if (k : ℕ) = 0 then (1 : ℝˣ) else -1 : ℝˣ) : ℝ) •
          (if (k : ℕ) = 0 then ((1, 0) : ℝ × ℝ) else (0, 1))
      simp [hk]
  have hprod : ∏ k : Fin originPlane.codim, (if (k : ℕ) = 0 then (1 : ℝˣ) else -1) = -1 := by
    rw [← Fintype.prod_equiv (finCongr codim_originPlane.symm)
      (fun k : Fin 2 => if (k : ℕ) = 0 then (1 : ℝˣ) else -1) _ (fun k => rfl)]
    simp [Fin.prod_univ_two]
  rw [hb, Basis.orientation_unitsSMul, hprod, inv_neg, inv_one, Module.Ray.neg_units_smul,
    one_smul] at h0
  exact Module.Ray.ne_neg_self _ h0

/-- The `x`-axis `t ↦ (t, 0)`, on the largest neighbourhood of the origin of the line. -/
def xAxisGerm : line.ofOpens origin.interiorNbhd.1 ⟶ plane :=
  ⟨fun q => (q.1, 0),
    (contDiff_id.prodMk contDiff_const : ContDiff ℝ ∞ fun t : ℝ => (t, (0 : ℝ))).contMDiff.comp
      (contMDiff_subtype_val (I := line.I) :
        ContMDiff line.I line.I ∞ (Subtype.val : origin.interiorNbhd.1 → ℝ))⟩

/-- The constant map `t ↦ (0, 0)`, on the largest neighbourhood of the origin of the line. -/
def collapseGerm : line.ofOpens origin.interiorNbhd.1 ⟶ plane :=
  ⟨fun _ => (0, 0), contMDiff_const⟩

/-- The inclusion of the neighbourhoods of the origin in the line into its neighbourhoods in the
plane: the germ of the `x`-axis. -/
def pointToPlane : origin.nbhd ⟶ originPlane.nbhd :=
  (InteriorEmbedding.exists_hom_isInducedBy origin originPlane origin.interiorNbhd xAxisGerm
    fun _ => rfl).choose

/-- The germ of the `x`-axis is a map under the point. -/
theorem pointToPlane_spec : origin.toNbhd ≫ pointToPlane = originPlane.toNbhd :=
  (InteriorEmbedding.exists_hom_isInducedBy origin originPlane origin.interiorNbhd xAxisGerm
    fun _ => rfl).choose_spec.1

/-- The germ of the `x`-axis is induced by the `x`-axis. -/
theorem isInducedBy_pointToPlane :
    origin.IsInducedBy originPlane pointToPlane origin.interiorNbhd xAxisGerm :=
  (InteriorEmbedding.exists_hom_isInducedBy origin originPlane origin.interiorNbhd xAxisGerm
    fun _ => rfl).choose_spec.2

/-- The collapsed map from the neighbourhoods of the origin in the line to its neighbourhoods in
the plane: the germ of the constant map `t ↦ (0, 0)`. -/
def collapse : origin.nbhd ⟶ originPlane.nbhd :=
  (InteriorEmbedding.exists_hom_isInducedBy origin originPlane origin.interiorNbhd collapseGerm
    fun _ => rfl).choose

/-- The collapsed map is a map under the point. -/
theorem collapse_spec : origin.toNbhd ≫ collapse = originPlane.toNbhd :=
  (InteriorEmbedding.exists_hom_isInducedBy origin originPlane origin.interiorNbhd collapseGerm
    fun _ => rfl).choose_spec.1

/-- The collapsed map is induced by the constant map. -/
theorem isInducedBy_collapse :
    origin.IsInducedBy originPlane collapse origin.interiorNbhd collapseGerm :=
  (InteriorEmbedding.exists_hom_isInducedBy origin originPlane origin.interiorNbhd collapseGerm
    fun _ => rfl).choose_spec.2

/-- The derivative of the constant map is `0`. -/
theorem mfderiv_collapseGerm (q : origin.interiorNbhd.1) :
    (mfderiv line.I plane.I collapseGerm.1 q : ℝ →L[ℝ] ℝ × ℝ) = 0 :=
  mfderiv_const

end HalationModels

end
