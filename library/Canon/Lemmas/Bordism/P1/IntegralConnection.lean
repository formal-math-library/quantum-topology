/-
The connection between two complex frames of the tangent bundle of a four-manifold.
-/
import Canon.Lemmas.Bordism.P1.AdaptedConnection
import Canon.Lemmas.Bordism.P1.BlockEnd
import Canon.Lemmas.Bordism.P1.TwoFrameDensity

/-!
# The connection between two complex frames

Let `T` and `T'` be smooth complex coframes on a four-manifold and `l` a smooth function, such that
`T` is invertible on the support of `1 - l` and `T'` on the support of `l`.  The map `(T, T')` is an
injection of the tangent bundle with left inverse the real part of `(1 - l) T⁻¹ + l T'⁻¹`, and its
connection is the real part of the connection `(1 - l) T⁻¹ dT + l T'⁻¹ dT'`.

## Main definitions

* `BordismB.blendData`: the injection and its left inverse.
* `BordismB.blendField`: the imaginary part of the connection.

## Main results

* `BordismB.complexForm_blend`: the form of the connection in charts.
* `BordismB.isParallelP1_blend`: it makes a trivialisation parallel near the boundary.
-/

open Set Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

section Algebra

variable {X : BoundingModel →L[ℝ] (Fin 4 → ℂ)}

/-- A coframe on real vectors. -/
theorem coframeEnd_modelCoord (X : BoundingModel →L[ℝ] (Fin 4 → ℂ)) (v : BoundingModel) :
    coframeEnd X (modelCoord v) = X v := by
  have h : X v = ∑ k, boundingBasis.repr v k • X (boundingBasis k) := by
    refine (congrArg X (boundingBasis.sum_repr v).symm).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul X _ _
  funext i
  rw [coframeEnd_apply, matrixEnd_apply, h, Finset.sum_apply]
  show ∑ k, X (boundingBasis k) i * modelCoord v k = _
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.smul_apply, modelCoord_apply, Complex.real_smul, mul_comm]

/-- A coframe is complex linear. -/
theorem coframeEnd_smul_I (X : BoundingModel →L[ℝ] (Fin 4 → ℂ)) (c : Fin 4 → ℂ) :
    coframeEnd X (Complex.I • c) = Complex.I • coframeEnd X c := by
  have h : Commute (mulI 4) (coframeEnd X) := commute_mulI_matrixEnd _
  simpa only [mul_apply_eq_comp, mulI_apply] using (DFunLike.congr_fun h.eq c).symm

/-- The real part of the coordinates of a complex vector. -/
theorem partVec_re_add (u w : BoundingModel) :
    partVec Complex.reCLM (modelCoord u + Complex.I • modelCoord w) = u := by
  refine boundingBasis.repr.injective (Finsupp.ext fun i => ?_)
  have h := congrFun (boundingBasis.repr_sum_self fun i =>
    Complex.reCLM ((modelCoord u + Complex.I • modelCoord w) i)) i
  refine h.trans ?_
  simp [modelCoord_apply]

/-- The real part of the inverse of a coframe. -/
def coframeReal (X : BoundingModel →L[ℝ] (Fin 4 → ℂ)) : (Fin 4 → ℂ) →L[ℝ] BoundingModel :=
  (partVec Complex.reCLM).comp (Ring.inverse (coframeEnd X))

/-- The real part of the inverse of a coframe on the values of the coframe. -/
theorem coframeReal_add (hX : IsUnit (coframeEnd X)) (u w : BoundingModel) :
    coframeReal X (X u + Complex.I • X w) = u := by
  have h : X u + Complex.I • X w = coframeEnd X (modelCoord u + Complex.I • modelCoord w) := by
    rw [map_add, coframeEnd_smul_I, coframeEnd_modelCoord, coframeEnd_modelCoord]
  have h2 : Ring.inverse (coframeEnd X) (coframeEnd X (modelCoord u + Complex.I • modelCoord w)) =
      modelCoord u + Complex.I • modelCoord w :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ hX) _
  rw [h]
  exact (congrArg (partVec Complex.reCLM) h2).trans (partVec_re_add u w)

/-- The real part of the inverse of a coframe on its values. -/
theorem coframeReal_apply (hX : IsUnit (coframeEnd X)) (u : BoundingModel) :
    coframeReal X (X u) = u := by
  have h := coframeReal_add hX u 0
  rwa [map_zero, smul_zero, add_zero] at h

/-- The real part of the inverse of a coframe on the imaginary values. -/
theorem coframeReal_smul_I (hX : IsUnit (coframeEnd X)) (u : BoundingModel) :
    coframeReal X (Complex.I • X u) = 0 := by
  have h := coframeReal_add hX 0 u
  rwa [map_zero, zero_add] at h

/-- Every vector is a value of an invertible coframe on the complexified vectors. -/
theorem exists_coframe_add (hX : IsUnit (coframeEnd X)) (a : Fin 4 → ℂ) :
    ∃ u w : BoundingModel, X u + Complex.I • X w = a := by
  set c := Ring.inverse (coframeEnd X) a
  refine ⟨partVec Complex.reCLM c, partVec Complex.imCLM c, ?_⟩
  rw [← coframeEnd_modelCoord X, ← coframeEnd_modelCoord X, ← coframeEnd_smul_I, ← map_add,
    modelCoord_add_modelCoord]
  exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ hX) a

/-- The inverse of a coframe from its real part. -/
theorem ringInverse_coframeEnd (hX : IsUnit (coframeEnd X)) (a : Fin 4 → ℂ) :
    Ring.inverse (coframeEnd X) a =
      modelCoord (coframeReal X a) - Complex.I • modelCoord (coframeReal X (Complex.I • a)) := by
  obtain ⟨u, w, rfl⟩ := exists_coframe_add hX a
  have h : Complex.I • (X u + Complex.I • X w) = X (-w) + Complex.I • X u := by
    rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, add_comm]
  have h2 : X u + Complex.I • X w = coframeEnd X (modelCoord u + Complex.I • modelCoord w) := by
    rw [map_add, coframeEnd_smul_I, coframeEnd_modelCoord, coframeEnd_modelCoord]
  rw [h, coframeReal_add hX, coframeReal_add hX, h2, map_neg, smul_neg, sub_neg_eq_add]
  exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ hX) _

/-- The real part of the inverse after a change of coordinates. -/
theorem coframeReal_comp (hX : IsUnit (coframeEnd X)) (J : BoundingModel ≃L[ℝ] BoundingModel) :
    coframeReal (X.comp (J : BoundingModel →L[ℝ] BoundingModel)) =
      (J.symm : BoundingModel →L[ℝ] BoundingModel).comp (coframeReal X) := by
  have hJ : IsUnit (coframeEnd (X.comp (J : BoundingModel →L[ℝ] BoundingModel))) := by
    rw [coframeEnd_comp]
    exact hX.mul (isUnit_complexify ⟨ContinuousLinearEquiv.toUnit J, rfl⟩)
  refine ContinuousLinearMap.ext fun a => ?_
  obtain ⟨u, w, rfl⟩ := exists_coframe_add hX a
  have h := coframeReal_add hJ (J.symm u) (J.symm w)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at h
  rw [h, ContinuousLinearMap.comp_apply, coframeReal_add hX]
  rfl

end Algebra

section Blend

variable {W : Type} [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin 3))) W] [IsManifold boundingCorners ∞ W]
  {T T' : W → BoundingModel →L[ℝ] (Fin 4 → ℂ)} {l : W → ℝ} {x : W}

/-- The real part of the inverse of a smooth coframe is smooth. -/
theorem isSmoothFrameAt_coframeReal (hT : IsSmoothCoframeAt boundingCorners T x)
    (hu : IsUnit (coframeEnd (T x))) :
    IsSmoothFrameAt boundingCorners (fun q => coframeReal (T q)) x := by
  have hc : ContMDiffAt boundingCorners 𝓘(ℝ, ComplexEnd 4) ∞
      (fun q => coframeEnd ((T q).comp (tangentCoordChange boundingCorners x q q))) x :=
    coframeEnd.contDiff.comp_contMDiffAt hT
  have hx : IsUnit (coframeEnd ((T x).comp (tangentCoordChange boundingCorners x x x))) := by
    rwa [← chartCoframe_self T x, chartCoframe, (extChartAt boundingCorners x).left_inv
      (mem_extChartAt_source x)] at hu
  refine ((contMDiffAt_const (c := partVec Complex.reCLM)).clm_comp
    (contMDiffAt_ringInverse hc hx)).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := boundingCorners) x,
    hc.continuousAt.eventually (Units.isOpen.mem_nhds hx)] with q hq hqu
  obtain ⟨J, hJ, hJ'⟩ := exists_coordChange_equiv (I := boundingCorners) hq
  rw [← hJ] at hqu ⊢
  rw [← hJ']
  have h : ((T q).comp (J : BoundingModel →L[ℝ] BoundingModel)).comp
      (J.symm : BoundingModel →L[ℝ] BoundingModel) = T q :=
    ContinuousLinearMap.ext fun v => congrArg (T q) (J.apply_symm_apply v)
  have hTq : IsUnit (coframeEnd (T q)) := by
    rw [← h, coframeEnd_comp]
    exact hqu.mul (isUnit_complexify ⟨ContinuousLinearEquiv.toUnit J.symm, rfl⟩)
  exact (coframeReal_comp hTq J).symm

/-- **The data between two coframes**: the injection `(T, T')` with the real part of
`(1 - l) T⁻¹ + l T'⁻¹` as left inverse. -/
def blendData (hT : ∀ x, IsSmoothCoframeAt boundingCorners T x)
    (hT' : ∀ x, IsSmoothCoframeAt boundingCorners T' x) (hl : ContMDiff boundingCorners 𝓘(ℝ) ∞ l)
    (hu : ∀ x ∈ tsupport (fun x => 1 - l x), IsUnit (coframeEnd (T x)))
    (hu' : ∀ x ∈ tsupport l, IsUnit (coframeEnd (T' x))) :
    TangentData boundingCorners W ((Fin 4 → ℂ) × (Fin 4 → ℂ)) where
  incl x := (T x).prod (T' x)
  proj x := ((1 - l x) • coframeReal (T x)).coprod (l x • coframeReal (T' x))
  proj_incl x v := by
    have h1 : (1 - l x) • coframeReal (T x) (T x v) = (1 - l x) • v := by
      by_cases hx : x ∈ tsupport fun x => 1 - l x
      · rw [coframeReal_apply (hu x hx)]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul]
    have h2 : l x • coframeReal (T' x) (T' x v) = l x • v := by
      by_cases hx : x ∈ tsupport l
      · rw [coframeReal_apply (hu' x hx)]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul]
    refine (congrArg₂ (· + ·) h1 h2).trans ?_
    rw [← add_smul, sub_add_cancel, one_smul]
  smooth_incl x := by
    refine ((contMDiffAt_const (c := ContinuousLinearMap.inl ℝ (Fin 4 → ℂ) (Fin 4 → ℂ))).clm_comp
      (hT x)).add ((contMDiffAt_const (c := ContinuousLinearMap.inr ℝ (Fin 4 → ℂ)
        (Fin 4 → ℂ))).clm_comp (hT' x)) |>.congr_of_eventuallyEq (.of_forall fun q => ?_)
    ext v <;> simp
  smooth_proj x := by
    have h1 := contMDiffAt_smul_of_tsupport (f := fun x => 1 - l x)
      (g := fun q => (tangentCoordChange boundingCorners q x q).comp (coframeReal (T q)))
      ((contMDiffAt_const (c := (1 : ℝ))).sub (hl x))
      fun hx => isSmoothFrameAt_coframeReal (hT x) (hu x hx)
    have h2 := contMDiffAt_smul_of_tsupport (f := l)
      (g := fun q => (tangentCoordChange boundingCorners q x q).comp (coframeReal (T' q))) (hl x)
      fun hx => isSmoothFrameAt_coframeReal (hT' x) (hu' x hx)
    refine (h1.clm_comp (contMDiffAt_const (c := ContinuousLinearMap.fst ℝ (Fin 4 → ℂ)
      (Fin 4 → ℂ)))).add (h2.clm_comp (contMDiffAt_const (c := ContinuousLinearMap.snd ℝ
        (Fin 4 → ℂ) (Fin 4 → ℂ)))) |>.congr_of_eventuallyEq (.of_forall fun q => ?_)
    refine ContinuousLinearMap.ext fun a => ?_
    show tangentCoordChange boundingCorners q x q
      ((1 - l q) • coframeReal (T q) a.1 + l q • coframeReal (T' q) a.2) = _
    rw [map_add, map_smul, map_smul]
    rfl

end Blend

section Field

variable {W : Type} [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin 3))) W] [IsManifold boundingCorners ∞ W]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {D : TangentData boundingCorners W F} {j : F →L[ℝ] F}

/-- The imaginary part of the connection of tangent data in a space with a complex structure `j`:
the difference of the connections of the turned data and the data. -/
def turnField (D : TangentData boundingCorners W F) (j : F →L[ℝ] F) (x : W) :
    TangentSpace boundingCorners x →ₗ[ℝ]
      TangentSpace boundingCorners x →ₗ[ℝ] TangentSpace boundingCorners x :=
  differenceField (D.turn j).connection D.connection x

/-- The imaginary part of the connection of tangent data is smooth. -/
theorem isSmoothBilinear_turnField : IsSmoothBilinear (turnField D j) :=
  isSmoothBilinear_differenceField (D.turn j).contMDiffCovariantDerivative_connection
    D.contMDiffCovariantDerivative_connection

/-- The value of the imaginary part on a vector field. -/
theorem turnField_apply (hj : ∀ x u, D.proj x (j (D.incl x u)) = 0)
    {s : (x : W) → TangentSpace boundingCorners x} {x : W}
    (hs : MDifferentiableAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel))
      (fun q => Bundle.TotalSpace.mk' BoundingModel q (s q)) x)
    (v : TangentSpace boundingCorners x) :
    turnField D j x v (s x) = -D.proj x (j (mvfderiv boundingCorners (D.image s) x v)) := by
  set y := mvfderiv boundingCorners (D.image s) x v
  have h1 : turnField D j x v (s x) = (D.turn j).connection s x v - D.connection s x v :=
    DFunLike.congr_fun (IsCovariantDerivativeOn.difference_apply
      (D.turn j).connection.isCovariantDerivativeOnUniv D.connection.isCovariantDerivativeOnUniv
      (mem_univ x) hs) v
  have h2 : (D.turn j).connection s x v = D.proj x y - D.proj x (j (y - D.projector x y)) := rfl
  have h3 : D.proj x (j (D.projector x y)) = 0 := hj x (D.proj x y)
  have h4 : D.connection s x v = D.proj x y := rfl
  rw [h1, h2, h4, map_sub, map_sub, h3]
  exact (sub_sub_cancel_left _ _).trans (congrArg Neg.neg (sub_zero _))

/-- The form of the connection of tangent data in a chart, on real vectors. -/
theorem complexForm_turnField (hj : ∀ x u, D.proj x (j (D.incl x u)) = 0) {c p : W}
    (hp : p ∈ (extChartAt boundingCorners c).source)
    (hd : MDifferentiableAt boundingCorners 𝓘(ℝ, BoundingModel →L[ℝ] F) (D.inclIn c) p)
    (w v : BoundingModel) :
    complexForm D.connection (turnField D j) c (extChartAt boundingCorners c p) w (modelCoord v) =
      modelCoord (D.projIn c p (fderivWithin ℝ (D.inclIn c ∘ (extChartAt boundingCorners c).symm)
        (range boundingCorners) (extChartAt boundingCorners c p) w v)) -
      Complex.I • modelCoord (D.projIn c p (j (fderivWithin ℝ
        (D.inclIn c ∘ (extChartAt boundingCorners c).symm) (range boundingCorners)
          (extChartAt boundingCorners c p) w v))) := by
  set y := fderivWithin ℝ (D.inclIn c ∘ (extChartAt boundingCorners c).symm)
    (range boundingCorners) (extChartAt boundingCorners c p) w v with hy
  have h1 : complexForm D.connection (turnField D j) c (extChartAt boundingCorners c p) w =
      complexify (connectionForm D.connection c (extChartAt boundingCorners c p) w) +
        complexifyMul Complex.I (bilinearForm D.connection (turnField D j) c
          (extChartAt boundingCorners c p) w) := rfl
  have hu := boundingCorners.uniqueDiffOn _
    (extChartAt_target_subset_range c ((extChartAt boundingCorners c).map_source hp))
  have hz : DifferentiableWithinAt ℝ (D.inclIn c ∘ (extChartAt boundingCorners c).symm)
      (range boundingCorners) (extChartAt boundingCorners c p) := by
    refine (MDifferentiableAt.comp_mdifferentiableWithinAt (extChartAt boundingCorners c p) ?_
      (mdifferentiableWithinAt_extChartAt_symm
        ((extChartAt boundingCorners c).map_source hp))).differentiableWithinAt
    rwa [(extChartAt boundingCorners c).left_inv hp]
  have h2 : mvfderiv boundingCorners (D.image (coordField c v)) p
      (tangentCoordChange boundingCorners c p p w) = y := by
    have hf : D.image (coordField c v) = fun q => D.inclIn c q v := rfl
    rw [hf, mvfderiv_tangentCoordChange hp (hd.clm_apply mdifferentiableAt_const),
      show ((fun q => D.inclIn c q v) ∘ (extChartAt boundingCorners c).symm) =
        fun z => (D.inclIn c ∘ (extChartAt boundingCorners c).symm) z v from rfl,
      fderivWithin_clm_apply hu hz (differentiableWithinAt_const v), hy]
    simp
  have h3 : bilinearForm D.connection (turnField D j) c (extChartAt boundingCorners c p) w v =
      -D.projIn c p (j y) := by
    rw [bilinearForm_apply _ _ hp]
    refine (congrArg (tangentCoordChange boundingCorners p c p)
      (turnField_apply hj (mdifferentiableAt_coordField hp v)
        (tangentCoordChange boundingCorners c p p w))).trans ?_
    exact (congrArg (fun z => tangentCoordChange boundingCorners p c p (-D.proj p (j z))) h2).trans
      (map_neg (tangentCoordChange boundingCorners p c p) _)
  rw [h1, add_apply, complexify_modelCoord, complexify_modelCoord, one_smul, h3,
    D.connectionForm_connection hp hd, map_neg, smul_neg, ← sub_eq_add_neg]

end Field

section Blend

/-- Complex-linear endomorphisms of `ℂ⁴` which agree on real vectors are equal. -/
theorem complexEnd_ext {X Y : ComplexEnd 4} (hX : Commute (mulI 4) X) (hY : Commute (mulI 4) Y)
    (h : ∀ v, X (modelCoord v) = Y (modelCoord v)) : X = Y := by
  have hI : ∀ {Z : ComplexEnd 4}, Commute (mulI 4) Z → ∀ d, Z (Complex.I • d) = Complex.I • Z d :=
    fun hZ d => by
      simpa only [mul_apply_eq_comp, mulI_apply] using (DFunLike.congr_fun hZ.eq d).symm
  refine ContinuousLinearMap.ext fun c => ?_
  rw [← modelCoord_add_modelCoord c, map_add, map_add, hI hX, hI hY, h, h]

/-- A multiple of a commuting element commutes. -/
theorem commute_smul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {a b : R} (h : Commute a b)
    (r : ℝ) : Commute a (r • b) := h.smul_right r

/-- The inverse of a complex-linear endomorphism is complex linear. -/
theorem commute_ringInverse {X : ComplexEnd 4} (h : Commute (mulI 4) X) :
    Commute (mulI 4) (Ring.inverse X) := by
  by_cases hX : IsUnit X
  · obtain ⟨u, rfl⟩ := hX
    rw [Ring.inverse_unit]
    exact h.units_inv_right
  · rw [Ring.inverse_non_unit _ hX]
    exact Commute.zero_right _

/-- Multiplication by `i` on two copies of `ℂ⁴`. -/
def mulIBoth : (Fin 4 → ℂ) × (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) × (Fin 4 → ℂ) :=
  (mulI 4).prodMap (mulI 4)

/-- The value of the multiplication. -/
theorem mulIBoth_apply (a : (Fin 4 → ℂ) × (Fin 4 → ℂ)) :
    mulIBoth a = (Complex.I • a.1, Complex.I • a.2) :=
  Prod.ext (mulI_apply a.1) (mulI_apply a.2)

variable {W : Type} [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin 3))) W] [IsManifold boundingCorners ∞ W]
  {T T' : W → BoundingModel →L[ℝ] (Fin 4 → ℂ)} {l : W → ℝ}

/-- A coframe read in the chart at `c`. -/
def coframeIn (T : W → BoundingModel →L[ℝ] (Fin 4 → ℂ)) (c q : W) :
    BoundingModel →L[ℝ] (Fin 4 → ℂ) :=
  (T q).comp (tangentCoordChange boundingCorners c q q)

/-- The flat form of a coframe in a chart. -/
theorem frameForm_chartCoframe {x : W} {y : BoundingModel} (hy : y ∈ range boundingCorners)
    (hd : DifferentiableWithinAt ℝ (coframeIn T x ∘ (extChartAt boundingCorners x).symm)
      (range boundingCorners) y) (w : BoundingModel) :
    frameForm (chartCoframe T x) (range boundingCorners) y w =
      Ring.inverse (chartCoframe T x y) * coframeEnd (fderivWithin ℝ
        (coframeIn T x ∘ (extChartAt boundingCorners x).symm) (range boundingCorners) y w) := by
  rw [frameForm_apply]
  congr 1
  exact DFunLike.congr_fun ((coframeEnd.hasFDerivAt.comp_hasFDerivWithinAt y
    hd.hasFDerivWithinAt).fderivWithin (boundingCorners.uniqueDiffOn _ hy)) w

variable (hT : ∀ x, IsSmoothCoframeAt boundingCorners T x)
  (hT' : ∀ x, IsSmoothCoframeAt boundingCorners T' x) (hl : ContMDiff boundingCorners 𝓘(ℝ) ∞ l)
  (hu : ∀ x ∈ tsupport (fun x => 1 - l x), IsUnit (coframeEnd (T x)))
  (hu' : ∀ x ∈ tsupport l, IsUnit (coframeEnd (T' x)))

/-- The left inverse of the data between two coframes on imaginary vectors. -/
theorem blendData_proj_mulIBoth (x : W) (u : BoundingModel) :
    (blendData hT hT' hl hu hu').proj x
      (mulIBoth ((blendData hT hT' hl hu hu').incl x u)) = 0 := by
  have h1 : (1 - l x) • coframeReal (T x) (Complex.I • T x u) = 0 := by
    by_cases hx : x ∈ tsupport fun x => 1 - l x
    · rw [coframeReal_smul_I (hu x hx), smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have h2 : l x • coframeReal (T' x) (Complex.I • T' x u) = 0 := by
    by_cases hx : x ∈ tsupport l
    · rw [coframeReal_smul_I (hu' x hx), smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  rw [mulIBoth_apply]
  exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)

/-- A summand of the inverse of the pair of coframes in a chart. -/
theorem smul_ringInverse_coframeEnd (T : W → BoundingModel →L[ℝ] (Fin 4 → ℂ)) {x p : W}
    (hp : p ∈ (extChartAt boundingCorners x).source) {r : ℝ}
    (h : r ≠ 0 → IsUnit (coframeEnd (T p))) (a : Fin 4 → ℂ) :
    r • Ring.inverse (coframeEnd (coframeIn T x p)) a =
      modelCoord (tangentCoordChange boundingCorners p x p (r • coframeReal (T p) a)) -
        Complex.I • modelCoord (tangentCoordChange boundingCorners p x p
          (r • coframeReal (T p) (Complex.I • a))) := by
  by_cases hr : r = 0
  · simp [hr]
  obtain ⟨J, hJ, hJ'⟩ := exists_coordChange_equiv (I := boundingCorners) hp
  have hu : IsUnit (coframeEnd ((T p).comp (J : BoundingModel →L[ℝ] BoundingModel))) := by
    rw [coframeEnd_comp]
    exact (h hr).mul (isUnit_complexify ⟨ContinuousLinearEquiv.toUnit J, rfl⟩)
  have hs : ∀ b : BoundingModel, modelCoord ((J.symm : BoundingModel →L[ℝ] BoundingModel) (r • b)) =
      r • modelCoord ((J.symm : BoundingModel →L[ℝ] BoundingModel) b) := fun b => by
    rw [map_smul (J.symm : BoundingModel →L[ℝ] BoundingModel), map_smul modelCoord]
  rw [coframeIn, ← hJ, ← hJ', ringInverse_coframeEnd hu, coframeReal_comp (h hr), hs, hs, smul_sub,
    smul_comm r Complex.I]
  rfl

/-- **The form of the connection between two coframes** in charts. -/
theorem complexForm_blend (x : W) :
    ∀ᶠ y in 𝓝[range boundingCorners] (extChartAt boundingCorners x x), ∀ w,
      complexForm (blendData hT hT' hl hu hu').connection
          (turnField (blendData hT hT' hl hu hu') mulIBoth) x y w =
        (1 - l ((extChartAt boundingCorners x).symm y)) •
            frameForm (chartCoframe T x) (range boundingCorners) y w +
          l ((extChartAt boundingCorners x).symm y) •
            frameForm (chartCoframe T' x) (range boundingCorners) y w := by
  set D := blendData hT hT' hl hu hu'
  set e := extChartAt boundingCorners x
  have hxs : x ∈ e.source := mem_extChartAt_source x
  have ht : Tendsto e.symm (𝓝[range boundingCorners] (e x)) (𝓝 x) := by
    have h := continuousAt_extChartAt_symm (I := boundingCorners) x
    rw [ContinuousAt, extChartAt_to_inv x] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hnear : ∀ {T : W → BoundingModel →L[ℝ] (Fin 4 → ℂ)}, IsSmoothCoframeAt boundingCorners T x →
      ∀ᶠ q in 𝓝 x, MDifferentiableAt boundingCorners 𝓘(ℝ, BoundingModel →L[ℝ] (Fin 4 → ℂ))
        (coframeIn T x) q := fun h =>
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1
      (ContMDiffAt.of_le h (by simp))).mono fun q hq => hq.mdifferentiableAt (by simp)
  filter_upwards [ht.eventually (hnear (hT x)), ht.eventually (hnear (hT' x)),
    extChartAt_target_mem_nhdsWithin x] with y hy hy' hyt w
  set p := e.symm y
  have hps : p ∈ e.source := e.map_target hyt
  have hyp : e p = y := e.right_inv hyt
  have hyr : y ∈ range boundingCorners := extChartAt_target_subset_range x hyt
  have hdiff : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : W → V},
      MDifferentiableAt boundingCorners 𝓘(ℝ, V) f p →
        DifferentiableWithinAt ℝ (f ∘ e.symm) (range boundingCorners) y := fun {V} _ _ {f} h =>
    (MDifferentiableAt.comp_mdifferentiableWithinAt y h
      (mdifferentiableWithinAt_extChartAt_symm hyt)).differentiableWithinAt
  have hDd : MDifferentiableAt boundingCorners
      𝓘(ℝ, BoundingModel →L[ℝ] (Fin 4 → ℂ) × (Fin 4 → ℂ)) (D.inclIn x) p := by
    refine (((mdifferentiableAt_const (c := ContinuousLinearMap.inl ℝ (Fin 4 → ℂ)
      (Fin 4 → ℂ))).clm_comp hy).add ((mdifferentiableAt_const (c := ContinuousLinearMap.inr ℝ
        (Fin 4 → ℂ) (Fin 4 → ℂ))).clm_comp hy')).congr_of_eventuallyEq (.of_forall fun q => ?_)
    ext v <;> simp [TangentData.inclIn, coframeIn, D, blendData]
  set A := fderivWithin ℝ (coframeIn T x ∘ e.symm) (range boundingCorners) y w
  set A' := fderivWithin ℝ (coframeIn T' x ∘ e.symm) (range boundingCorners) y w
  have hcomm : ∀ (T : W → BoundingModel →L[ℝ] (Fin 4 → ℂ)) (r : ℝ)
      (A : BoundingModel →L[ℝ] (Fin 4 → ℂ)),
      Commute (mulI 4) (r • (Ring.inverse (chartCoframe T x y) * coframeEnd A)) := fun T r A =>
    commute_smul ((commute_ringInverse (commute_mulI_matrixEnd _)).mul_right
      (commute_mulI_matrixEnd _)) r
  rw [frameForm_chartCoframe hyr (hdiff hy), frameForm_chartCoframe hyr (hdiff hy')]
  refine complexEnd_ext ?_ ((hcomm T _ A).add_right (hcomm T' _ A')) fun v => ?_
  · rw [complexForm_apply]
    exact commute_mulI_matrixEnd _
  · have h1 := complexForm_turnField (blendData_proj_mulIBoth hT hT' hl hu hu') hps hDd w v
    rw [hyp] at h1
    have hcomp : ∀ {T : W → BoundingModel →L[ℝ] (Fin 4 → ℂ)}
        (L : (Fin 4 → ℂ) × (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ)), (∀ q, L.comp (D.incl q) = T q) →
        L (fderivWithin ℝ (D.inclIn x ∘ e.symm) (range boundingCorners) y w v) =
          fderivWithin ℝ (coframeIn T x ∘ e.symm) (range boundingCorners) y w v := by
      intro T L hL
      have h := ((ContinuousLinearMap.compL ℝ BoundingModel _ _
        L).hasFDerivAt.comp_hasFDerivWithinAt y (hdiff hDd).hasFDerivWithinAt).fderivWithin
          (boundingCorners.uniqueDiffOn _ hyr)
      have h2 : (ContinuousLinearMap.compL ℝ BoundingModel _ _ L) ∘ (D.inclIn x ∘ e.symm) =
          coframeIn T x ∘ e.symm := funext fun z =>
        congrArg (fun X : BoundingModel →L[ℝ] (Fin 4 → ℂ) =>
          X.comp (tangentCoordChange boundingCorners x (e.symm z) (e.symm z))) (hL (e.symm z))
      rw [← h2, h]
      rfl
    have hY : fderivWithin ℝ (D.inclIn x ∘ e.symm) (range boundingCorners) y w v = (A v, A' v) :=
      Prod.ext (hcomp (ContinuousLinearMap.fst ℝ _ _) fun q => rfl)
        (hcomp (ContinuousLinearMap.snd ℝ _ _) fun q => rfl)
    rw [h1, hY]
    have h2 := smul_ringInverse_coframeEnd T hps (r := 1 - l p)
      (fun h => hu p (subset_tsupport _ h)) (A v)
    have h3 := smul_ringInverse_coframeEnd T' hps (r := l p)
      (fun h => hu' p (subset_tsupport _ h)) (A' v)
    have h4 : ∀ a : (Fin 4 → ℂ) × (Fin 4 → ℂ), modelCoord (D.projIn x p a) =
        modelCoord (tangentCoordChange boundingCorners p x p ((1 - l p) • coframeReal (T p) a.1)) +
          modelCoord (tangentCoordChange boundingCorners p x p (l p • coframeReal (T' p) a.2)) :=
      fun a => by
        rw [← map_add, ← map_add]
        rfl
    rw [add_apply, smul_apply, smul_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      coframeEnd_modelCoord, coframeEnd_modelCoord]
    refine Eq.trans ?_ (congrArg₂ (· + ·) h2 h3).symm
    rw [h4, h4, mulIBoth_apply, smul_add]
    exact add_sub_add_comm _ _ _ _

end Blend

section Parallel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {W : Bounding (𝓡 3) M o}
  {T T' : W.carrier → BoundingModel →L[ℝ] (Fin 4 → ℂ)} {l : W.carrier → ℝ}
  (hT : ∀ x, IsSmoothCoframeAt boundingCorners T x)
  (hT' : ∀ x, IsSmoothCoframeAt boundingCorners T' x) (hl : ContMDiff boundingCorners 𝓘(ℝ) ∞ l)
  (hu : ∀ x ∈ tsupport (fun x => 1 - l x), IsUnit (coframeEnd (T x)))
  (hu' : ∀ x ∈ tsupport l, IsUnit (coframeEnd (T' x)))

/-- An invertible coframe on the two parts of its inverse. -/
theorem coframe_add_coframe {X : BoundingModel →L[ℝ] (Fin 4 → ℂ)} (hX : IsUnit (coframeEnd X))
    (a : Fin 4 → ℂ) :
    X (coframeReal X a) + Complex.I • X (-coframeReal X (Complex.I • a)) = a := by
  refine Eq.trans ?_ (DFunLike.congr_fun (Ring.mul_inverse_cancel _ hX) a)
  refine Eq.trans ?_ (congrArg (coframeEnd X) (ringInverse_coframeEnd hX a)).symm
  rw [map_sub, coframeEnd_smul_I, coframeEnd_modelCoord, coframeEnd_modelCoord, map_neg, smul_neg,
    ← sub_eq_add_neg]

/-- **The connection between two coframes makes the first one parallel** where the function is
zero. -/
theorem isParallelP1_blend {β : P1Lift o 0} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < ε →
      l (W.collar p) = 0 ∧ ∀ w, T (W.collar p) w = collarValue W β p w) :
    IsParallelP1 W β (blendData hT hT' hl hu hu').connection
      (turnField (blendData hT hT' hl hu hu') mulIBoth) := by
  refine ⟨ε, hε, fun s hs p u hp => ?_⟩
  set D := blendData hT hT' hl hu hu' with hD
  set q := W.collar p with hq
  set v := mfderiv boundingCorners boundingCorners W.collar p u
  set y := mvfderiv boundingCorners (D.image s) q v with hy
  have hs' := (hs q).mdifferentiableAt (n := ∞) (by simp)
  have hf : MDifferentiableAt boundingCorners 𝓘(ℝ, (Fin 4 → ℂ) × (Fin 4 → ℂ)) (D.image s) q :=
    D.mdifferentiableAt_image hs'
  have hnear : ∀ᶠ q : EuclideanHalfSpace 1 × M in 𝓝 p, q.1.1 0 < ε :=
    (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).mem_nhds hp
  refine (mfderiv_eq_clm_mvfderiv (ContinuousLinearMap.fst ℝ (Fin 4 → ℂ) (Fin 4 → ℂ)) hf
    (hnear.mono fun q hq => ((h q hq).2 _).symm) u).trans ?_
  have hX : IsUnit (coframeEnd (T q)) := hu q (subset_tsupport _ (by
    show 1 - l q ≠ 0
    rw [(h p hp).1, sub_zero]
    exact one_ne_zero))
  have hproj : ∀ a : (Fin 4 → ℂ) × (Fin 4 → ℂ), D.proj q a = coframeReal (T q) a.1 := fun a => by
    show (1 - l q) • coframeReal (T q) a.1 + l q • coframeReal (T' q) a.2 = _
    rw [(h p hp).1, sub_zero, one_smul, zero_smul, add_zero]
  have hA : D.connection s q v = coframeReal (T q) y.1 := hproj y
  have hB : turnField D mulIBoth q v (s q) = -coframeReal (T q) (Complex.I • y.1) := by
    rw [turnField_apply (blendData_proj_mulIBoth hT hT' hl hu hu') hs', hproj, mulIBoth_apply]
  exact (coframe_add_coframe hX y.1).symm.trans
    (congrArg₂ (fun a b : Fin 4 → ℂ => a + Complex.I • b)
      (((h p hp).2 _).symm.trans (congrArg (T q) hA))
      (((h p hp).2 _).symm.trans (congrArg (T q) hB))).symm

end Parallel

end BordismB

end
