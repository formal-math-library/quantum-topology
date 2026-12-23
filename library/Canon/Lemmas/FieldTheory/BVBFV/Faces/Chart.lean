/-
Charts of a polarised manifold along its boundary.
-/
import Canon.FieldTheory.BVBFV.Collapse
import Canon.FieldTheory.BVBFV.PolarisedManifold
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.PairBound
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.BoundaryShift
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Charts along the boundary

In the chart of `M` at a boundary point the boundary is the hyperplane of height zero; its
coordinates pulled back to the boundary manifold are local coordinates there.

## Main definitions

* `BVBFV.boundaryCoord P y₀`: the coordinates on the boundary near `y₀` from the chart of `M`.
* `BVBFV.boundaryParam P y₀`: the inverse of these coordinates.

## Main results

* `BVBFV.comp_mfderiv_eq`: a form at a moving point, read in a chart.
* `BVBFV.contMDiffAt_boundaryParam`: the inverse is smooth.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section Reading

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The differential of a moving point given in a chart. -/
theorem mfderiv_eq_of_eventuallyEq {f : W → M} {g : W → E} {z : W} {x₀ : M}
    (hg : DifferentiableAt ℝ g z) (hgt : ∀ᶠ z' in 𝓝 z, g z' ∈ (extChartAt I x₀).target)
    (hfg : f =ᶠ[𝓝 z] (extChartAt I x₀).symm ∘ g) :
    MDifferentiableAt 𝓘(ℝ, W) I f z ∧
      (show W →L[ℝ] E from mfderiv 𝓘(ℝ, W) I f z) =
        (tangentCoordChange I x₀ (f z) (f z)).comp (fderiv ℝ g z) := by
  have hz : g z ∈ (extChartAt I x₀).target := hgt.self_of_nhds
  have hfz : f z = (extChartAt I x₀).symm (g z) := hfg.self_of_nhds
  have h1 := (mdifferentiableWithinAt_extChartAt_symm hz).hasMFDerivWithinAt
  have h2 : HasMFDerivAt[g ⁻¹' range I] g z (fderiv ℝ g z) :=
    hg.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  have hs : g ⁻¹' range I ∈ 𝓝 z :=
    mem_of_superset hgt fun w hw => extChartAt_target_subset_range x₀ hw
  have h3 := ((h1.comp z h2 subset_rfl).hasMFDerivAt hs).congr_of_eventuallyEq hfg
  refine ⟨h3.mdifferentiableAt, h3.mfderiv.trans ?_⟩
  have hc : f z ∈ (chartAt H x₀).source := by
    rw [hfz, ← extChartAt_source (I := I)]
    exact (extChartAt I x₀).map_target hz
  have h4 := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) hc
  rw [show extChartAt I x₀ (f z) = g z by rw [hfz, (extChartAt I x₀).right_inv hz]] at h4
  rw [h4]
  rfl

/-- **A form at a moving point, read in a chart.** -/
theorem comp_mfderiv_eq {q : ℕ} (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) {f : W → M}
    {g : W → E} {z : W} {x₀ : M}
    (hg : DifferentiableAt ℝ g z) (hgt : ∀ᶠ z' in 𝓝 z, g z' ∈ (extChartAt I x₀).target)
    (hfg : f =ᶠ[𝓝 z] (extChartAt I x₀).symm ∘ g) :
    (show E [⋀^Fin q]→L[ℝ] ℝ from η (f z)).compContinuousLinearMap
        (show W →L[ℝ] E from mfderiv 𝓘(ℝ, W) I f z) =
      (Manifold.formInChartB I x₀ η (g z)).compContinuousLinearMap (fderiv ℝ g z) := by
  rw [(mfderiv_eq_of_eventuallyEq hg hgt hfg).2, Manifold.formInChartB,
    ← show f z = (extChartAt I x₀).symm (g z) from hfg.self_of_nhds]
  rfl

/-- A form on pairs at two moving points, read in the product of a chart with itself. -/
theorem comp_prod_mfderiv_eq {q : ℕ}
    (η : (x : M × M) → TangentSpace (I.prod I) x [⋀^Fin q]→L[ℝ] ℝ) {f f' : W → M}
    {g g' : W → E} {z : W} {x₀ : M}
    (hg : DifferentiableAt ℝ g z) (hgt : ∀ᶠ z' in 𝓝 z, g z' ∈ (extChartAt I x₀).target)
    (hfg : f =ᶠ[𝓝 z] (extChartAt I x₀).symm ∘ g)
    (hg' : DifferentiableAt ℝ g' z) (hgt' : ∀ᶠ z' in 𝓝 z, g' z' ∈ (extChartAt I x₀).target)
    (hfg' : f' =ᶠ[𝓝 z] (extChartAt I x₀).symm ∘ g') :
    (show (E × E) [⋀^Fin q]→L[ℝ] ℝ from η (f z, f' z)).compContinuousLinearMap
        ((show W →L[ℝ] E from mfderiv 𝓘(ℝ, W) I f z).prod
          (show W →L[ℝ] E from mfderiv 𝓘(ℝ, W) I f' z)) =
      (Manifold.formInChartB (I.prod I) (x₀, x₀) η (g z, g' z)).compContinuousLinearMap
        ((fderiv ℝ g z).prod (fderiv ℝ g' z)) := by
  have h := comp_mfderiv_eq (I := I.prod I) η (f := fun w => (f w, f' w))
    (g := fun w => (g w, g' w)) (x₀ := (x₀, x₀)) (hg.prodMk hg')
    (by filter_upwards [hgt, hgt'] with w h h'; rw [extChartAt_prod]; exact ⟨h, h'⟩)
    (by filter_upwards [hfg, hfg'] with w h h'; rw [h, h']; simp only [Function.comp_apply]; rw [extChartAt_prod]; rfl)
  rw [mfderiv_prodMk (mfderiv_eq_of_eventuallyEq hg hgt hfg).1
    (mfderiv_eq_of_eventuallyEq hg' hgt' hfg').1, DifferentiableAt.fderiv_prodMk hg hg'] at h
  exact h

end Reading

variable {n : ℕ}

attribute [simp] horizontalLift_apply_zero horizontalLift_apply_succ

@[simp] theorem horizontalProj_eq_horizontalPart (x : EuclideanSpace ℝ (Fin (n + 1))) :
    horizontalProj n x = horizontalPart x := by
  ext i; simp [horizontalProj_apply, horizontalPart]

@[simp] theorem horizontalPart_horizontalLift (p : EuclideanSpace ℝ (Fin n)) :
    horizontalPart (horizontalLift n p) = p := by
  ext i; simp [horizontalPart]

theorem horizontalLift_horizontalPart {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x 0 = 0) :
    horizontalLift n (horizontalPart x) = x := by
  ext l; refine Fin.cases ?_ (fun i => ?_) l <;> simp [horizontalPart, hx]

variable (P : PolarisedManifold n) (y₀ : P.N)

/-- The coordinates on the boundary from the chart of `M` at the point of `y₀`. -/
def boundaryCoord (y : P.N) : EuclideanSpace ℝ (Fin n) :=
  horizontalPart (extChartAt (𝓡∂ (n + 1)) (P.incl y₀) (P.incl y))

/-- The coordinates that are reached. -/
def boundaryCoordRange : Set (EuclideanSpace ℝ (Fin n)) :=
  horizontalLift n ⁻¹' (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).target

/-- The boundary point with given coordinates. -/
def boundaryParam (p : EuclideanSpace ℝ (Fin n)) : P.N :=
  haveI : Nonempty P.N := ⟨y₀⟩
  Function.invFun P.incl
    ((extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).symm (horizontalLift n p))

variable {P y₀}

theorem extChartAt_incl {y : P.N}
    (hy : P.incl y ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).source) :
    extChartAt (𝓡∂ (n + 1)) (P.incl y₀) (P.incl y) =
      horizontalLift n (boundaryCoord P y₀ y) :=
  (horizontalLift_horizontalPart ((Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
    (by rwa [extChartAt_source] at hy)).1 (isBoundaryPoint_incl P y))).symm

theorem boundaryCoord_mem_range {y : P.N}
    (hy : P.incl y ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).source) :
    boundaryCoord P y₀ y ∈ boundaryCoordRange P y₀ := by
  rw [boundaryCoordRange, mem_preimage, ← extChartAt_incl hy]
  exact (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).map_source hy

variable (P y₀) in
theorem isOpen_boundaryCoordRange : IsOpen (boundaryCoordRange P y₀) := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  have h : Tendsto (horizontalLift n) (𝓝 p)
      (𝓝[range (𝓡∂ (n + 1))] horizontalLift n p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(horizontalLift n).continuous.tendsto p,
      .of_forall fun q => ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (horizontalLift_apply_zero q).symm.le
  exact h (extChartAt_target_mem_nhdsWithin_of_mem hp)

theorem incl_boundaryParam {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ boundaryCoordRange P y₀) :
    P.incl (boundaryParam P y₀ p) =
      (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).symm (horizontalLift n p) := by
  have : Nonempty P.N := ⟨y₀⟩
  refine Function.invFun_eq (?_ : _ ∈ range P.incl)
  rw [P.isBoundary.2.2.1]
  refine (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
    (x := P.incl y₀) ?_).2 ?_
  · rw [← extChartAt_source (I := 𝓡∂ (n + 1))]
    exact (extChartAt _ _).map_target hp
  · rw [(extChartAt _ _).right_inv hp]
    exact horizontalLift_apply_zero p

theorem boundaryCoord_boundaryParam {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ boundaryCoordRange P y₀) : boundaryCoord P y₀ (boundaryParam P y₀ p) = p := by
  rw [boundaryCoord, incl_boundaryParam hp, (extChartAt _ _).right_inv hp,
    horizontalPart_horizontalLift]

theorem boundaryParam_boundaryCoord {y : P.N}
    (hy : P.incl y ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).source) :
    boundaryParam P y₀ (boundaryCoord P y₀ y) = y := by
  refine P.isBoundary.2.1.injective ?_
  rw [incl_boundaryParam (boundaryCoord_mem_range hy), ← extChartAt_incl hy,
    (extChartAt _ _).left_inv hy]

theorem contMDiffAt_boundaryCoord {y : P.N}
    (hy : P.incl y ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).source) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (boundaryCoord P y₀) y :=
  (horizontalProj n).contDiff.contMDiff.contMDiffAt.comp y
    ((contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hy)).comp y P.smooth_incl.contMDiffAt)

variable (P y₀) in
/-- The differential of the boundary coordinates at `y`, in the chart at `y`. -/
def boundaryFrame (y : P.N) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (boundaryCoord P y₀) y

theorem horizontalLift_boundaryFrame {y : P.N}
    (hy : P.incl y ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).source) (v : EuclideanSpace ℝ (Fin n)) :
    horizontalLift n (boundaryFrame P y₀ y v) =
      tangentCoordChange (𝓡∂ (n + 1)) (P.incl y) (P.incl y₀) (P.incl y)
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl y v) := by
  have hs := P.smooth_incl.continuous.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds' (I := 𝓡∂ (n + 1)) hy)
  have heq : (extChartAt (𝓡∂ (n + 1)) (P.incl y₀) ∘ P.incl) =ᶠ[𝓝 y]
      (horizontalLift n ∘ boundaryCoord P y₀) :=
    eventually_of_mem hs fun y' hy' => extChartAt_incl hy'
  have h1 : mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (horizontalLift n ∘ boundaryCoord P y₀) y =
      (horizontalLift n).comp (boundaryFrame P y₀ y) :=
    ((horizontalLift n).hasMFDerivAt.comp y
      ((contMDiffAt_boundaryCoord hy).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have h2 := mfderiv_comp y
    (mdifferentiableAt_extChartAt (I := 𝓡∂ (n + 1)) (by rwa [extChartAt_source] at hy))
    (P.smooth_incl.mdifferentiableAt (x := y) (by simp))
  rw [heq.mfderiv_eq, h1,
    Manifold.mfderiv_extChartAt_eq_tangentCoordChange (by rwa [extChartAt_source] at hy)] at h2
  exact DFunLike.congr_fun h2 v

theorem boundaryFrame_bijective {y : P.N}
    (hy : P.incl y ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).source) :
    Function.Bijective (boundaryFrame P y₀ y) := by
  have hinj : Function.Injective (boundaryFrame P y₀ y) := fun v w h => by
    have h' := congrArg (horizontalLift n) h
    rw [horizontalLift_boundaryFrame hy, horizontalLift_boundaryFrame hy] at h'
    have key : ∀ u, tangentCoordChange (𝓡∂ (n + 1)) (P.incl y₀) (P.incl y) (P.incl y)
        (tangentCoordChange (𝓡∂ (n + 1)) (P.incl y) (P.incl y₀) (P.incl y) u) = u := fun u =>
      (tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hy⟩, mem_extChartAt_source _⟩).trans
        (tangentCoordChange_self (mem_extChartAt_source _))
    exact P.isBoundary.2.2.2.1 y ((key _).symm.trans ((congrArg _ h').trans (key _)))
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (boundaryFrame P y₀ y).toLinearMap)).1
    hinj⟩

/-- **The boundary parametrisation is smooth.** -/
theorem contMDiffAt_boundaryParam {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ boundaryCoordRange P y₀) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ (boundaryParam P y₀) p := by
  have hopen := (isOpen_boundaryCoordRange P y₀).mem_nhds hp
  have hcont : ContinuousOn (boundaryParam P y₀) (boundaryCoordRange P y₀) := by
    rw [P.isBoundary.2.1.isInducing.continuousOn_iff]
    exact ((continuousOn_extChartAt_symm _).comp (horizontalLift n).continuous.continuousOn
      fun q hq => hq).congr fun q hq => incl_boundaryParam hq
  have hca : ContinuousAt (boundaryParam P y₀) p := hcont.continuousAt hopen
  set y := boundaryParam P y₀ p
  set e := extChartAt (𝓡 n) y
  have hy : P.incl y ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).source := by
    rw [incl_boundaryParam hp]
    exact (extChartAt _ _).map_target hp
  have hπ : ContDiffAt ℝ ∞ (boundaryCoord P y₀ ∘ e.symm) (e y) := by
    have h := (contMDiffAt_iff.1 (contMDiffAt_boundaryCoord (y := y) hy)).2
    simp only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, Function.id_comp] at h
    exact h
  have hd : fderiv ℝ (boundaryCoord P y₀ ∘ e.symm) (e y) = boundaryFrame P y₀ y := by
    rw [boundaryFrame, ((contMDiffAt_boundaryCoord hy).mdifferentiableAt (by simp)).mfderiv]
    simp [e, extChartAt, chartAt_self_eq]
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofBijective (boundaryFrame P y₀ y).toLinearMap
      (boundaryFrame_bijective hy)).toContinuousLinearEquiv
  have hA : HasFDerivAt (boundaryCoord P y₀ ∘ e.symm) (A : _ →L[ℝ] _) (e y) := by
    have := (hπ.differentiableAt (by simp)).hasFDerivAt
    rwa [hd] at this
  have hev : (e ∘ boundaryParam P y₀) =ᶠ[𝓝 p] hπ.localInverse hA (by simp) := by
    have hs : ∀ᶠ q in 𝓝 p, boundaryParam P y₀ q ∈ e.source :=
      hca.preimage_mem_nhds (extChartAt_source_mem_nhds y)
    have ht : Tendsto (e ∘ boundaryParam P y₀) (𝓝 p) (𝓝 (e y)) :=
      (continuousAt_extChartAt y).tendsto.comp hca
    filter_upwards [hopen, hs, ht.eventually
      (hπ.hasStrictFDerivAt' hA (by simp)).eventually_left_inverse] with q hq hqs hql
    have h1 : (boundaryCoord P y₀ ∘ e.symm) ((e ∘ boundaryParam P y₀) q) = q := by
      simp only [Function.comp_apply, e.left_inv hqs, boundaryCoord_boundaryParam hq]
    rw [h1] at hql
    exact hql.symm
  refine contMDiffAt_iff.2 ⟨hca, ?_⟩
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ, id_eq]
  have h1 := hπ.to_localInverse hA (by simp)
  have h2 : (boundaryCoord P y₀ ∘ e.symm) (e y) = p := by
    simp only [Function.comp_apply, e.left_inv (mem_extChartAt_source y)]
    exact boundaryCoord_boundaryParam hp
  rw [h2] at h1
  exact h1.congr_of_eventuallyEq hev

end BVBFV
