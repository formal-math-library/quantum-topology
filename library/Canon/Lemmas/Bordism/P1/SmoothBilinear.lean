/-
Connections changed by a smooth field of bilinear maps.
-/
import Canon.Bordism.HirzebruchDefect
import Canon.Lemmas.Manifold.Pontryagin.ChartForm

/-!
# Connections changed by a smooth field of bilinear maps

A field of endomorphisms of the tangent spaces which takes smooth vector fields to smooth ones is a
smooth section of the bundle of endomorphisms.  So the sum of a smooth connection and a smooth
field of bilinear maps is a smooth connection.

## Main definitions

* `BordismB.addBilinear`: the sum of a connection and a field of bilinear maps.

## Main results

* `BordismB.contMDiff_endomorphism`: smoothness is tested on vector fields.
* `BordismB.contMDiffCovariantDerivative_addBilinear`: the sum is smooth.
* `BordismB.connectionForm_addBilinear_apply`: its form in a chart.
-/

open Set Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

variable {W : Type} [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin 3))) W] [IsManifold boundingCorners ∞ W]

/-- Every vector at a point of a chart is the value of a smooth vector field which has constant
coordinates near a given point of the chart. -/
theorem exists_contMDiff_eq_coordField [T2Space W] {c x : W}
    (hx : x ∈ (extChartAt boundingCorners c).source) (v : BoundingModel) :
    ∃ X : (q : W) → TangentSpace boundingCorners q,
      ContMDiff boundingCorners boundingCorners.tangent ∞
        (fun q => (⟨q, X q⟩ : TangentBundle boundingCorners W)) ∧
      ∀ᶠ q in 𝓝 x, X q = coordField c v q := by
  obtain ⟨ψ, -, hψ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := boundingCorners) x).mem_iff.1
    (extChartAt_source_mem_nhds' hx)
  refine ⟨fun q => ψ q • coordField c v q, fun q => ?_, ?_⟩
  · by_cases hq : q ∈ tsupport (ψ : W → ℝ)
    · exact (ψ.contMDiff q).smul_section (contMDiffAt_coordinates (hψ hq) contMDiffAt_const)
    · refine (Bundle.contMDiff_zeroSection ℝ (TangentSpace boundingCorners (M := W))
        q).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hq] with y hy
      show Bundle.TotalSpace.mk' BoundingModel y (ψ y • coordField c v y) =
        Bundle.zeroSection _ _ y
      simp only [hy, Pi.zero_apply, zero_smul]
      rfl
  · filter_upwards [ψ.eventuallyEq_one] with q hq
    rw [show ψ q = 1 from hq, one_smul]

omit [IsManifold boundingCorners ∞ W] in
/-- A function with values in the endomorphisms of the model space is smooth when its values on the
basis are. -/
theorem contMDiffAt_of_basis {x : W} {f : W → BoundingModel →L[ℝ] BoundingModel}
    (h : ∀ j, ContMDiffAt boundingCorners 𝓘(ℝ, BoundingModel) ∞ (fun q => f q (boundingBasis j))
      x) :
    ContMDiffAt boundingCorners 𝓘(ℝ, BoundingModel →L[ℝ] BoundingModel) ∞ f x := by
  refine ((((boundingBasis.constr ℝ).trans
    LinearMap.toContinuousLinearMap).toContinuousLinearEquiv.contDiff).comp_contMDiffAt
      (contMDiffAt_pi_space.2 h)).congr_of_eventuallyEq
    (.of_forall fun q => ContinuousLinearMap.coe_injective (boundingBasis.ext fun j => ?_))
  exact (boundingBasis.constr_basis ℝ (fun j => f q (boundingBasis j)) j).symm

/-- **A field of endomorphisms is smooth when it takes smooth vector fields to smooth ones.** -/
theorem contMDiff_endomorphism [T2Space W]
    {L : (x : W) → TangentSpace boundingCorners x →L[ℝ] TangentSpace boundingCorners x}
    (h : ∀ X : (x : W) → TangentSpace boundingCorners x,
      ContMDiff boundingCorners boundingCorners.tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle boundingCorners W)) →
      ContMDiff boundingCorners boundingCorners.tangent ∞
        (fun x => (⟨x, L x (X x)⟩ : TangentBundle boundingCorners W))) :
    ContMDiff boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel →L[ℝ] BoundingModel)) ∞
      (fun x => (⟨x, L x⟩ : Bundle.TotalSpace (BoundingModel →L[ℝ] BoundingModel)
        fun x : W => TangentSpace boundingCorners x →L[ℝ] TangentSpace boundingCorners x)) := by
  intro x
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, contMDiffAt_of_basis fun j => ?_⟩
  obtain ⟨X, hX, hXx⟩ := exists_contMDiff_eq_coordField (mem_extChartAt_source x) (boundingBasis j)
  have h1 := (Bundle.contMDiffAt_section x).1 (h X hX x)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hXx, extChartAt_source_mem_nhds (I := boundingCorners) x] with q hq hqx
  have hqx' :
      q ∈ (chartAt (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3))) x).source :=
    by simpa [extChartAt_source] using hqx
  rw [show ContinuousLinearMap.inCoordinates BoundingModel (TangentSpace boundingCorners)
      BoundingModel (TangentSpace boundingCorners) x q x q (L q) = _ from
    ((tangentBundleCore boundingCorners W).inCoordinates_eq (tangentBundleCore boundingCorners W)
      (show BoundingModel →L[ℝ] BoundingModel from L q) hqx' hqx'), hq]
  rfl

variable (cov : CovariantDerivative boundingCorners BoundingModel
    (fun x : W => TangentSpace boundingCorners x))
  (B : (x : W) → TangentSpace boundingCorners x →ₗ[ℝ]
    TangentSpace boundingCorners x →ₗ[ℝ] TangentSpace boundingCorners x)

/-- The sum of a connection and a field of bilinear maps, `∇_v s + B (v, s)`. -/
def addBilinear : CovariantDerivative boundingCorners BoundingModel
    (fun x : W => TangentSpace boundingCorners x) :=
  cov.addOneForm fun x => show BoundingModel →L[ℝ] BoundingModel →L[ℝ] BoundingModel from
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (show BoundingModel →ₗ[ℝ] BoundingModel →ₗ[ℝ] BoundingModel from (B x).flip))

/-- The value of the sum. -/
theorem addBilinear_apply (s : (x : W) → TangentSpace boundingCorners x) (x : W)
    (v : TangentSpace boundingCorners x) :
    addBilinear cov B s x v = cov s x v + B x v (s x) := rfl

/-- The form of the sum in a chart, on the coordinate vectors. -/
theorem connectionForm_addBilinear_basis (c : W) (z w : BoundingModel) (j : Fin 4) :
    connectionForm (addBilinear cov B) c z w (boundingBasis j) =
      connectionForm cov c z w (boundingBasis j) + chartBilinear B c z w (boundingBasis j) := by
  rw [connectionForm_apply, connectionForm_apply, christoffelOneForm, christoffelOneForm,
    Basis.constr_basis, Basis.constr_basis]
  exact map_add (tangentCoordChange boundingCorners ((extChartAt boundingCorners c).symm z) c
    ((extChartAt boundingCorners c).symm z)) _ _

/-- The form of the sum in a chart, at a point of the chart and on any vectors of coordinates. -/
theorem connectionForm_addBilinear_apply {c p : W} (hp : p ∈ (extChartAt boundingCorners c).source)
    (w v : BoundingModel) :
    connectionForm (addBilinear cov B) c (extChartAt boundingCorners c p) w v =
      connectionForm cov c (extChartAt boundingCorners c p) w v +
        tangentCoordChange boundingCorners p c p
          (B p (tangentCoordChange boundingCorners c p p w) (coordField c v p)) := by
  rw [connectionForm_eq _ hp, connectionForm_eq _ hp]
  exact map_add (tangentCoordChange boundingCorners p c p) _ _

variable {cov B}

/-- **The sum of a smooth connection and a smooth field of bilinear maps is smooth.** -/
theorem contMDiffCovariantDerivative_addBilinear [T2Space W]
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (hB : IsSmoothBilinear B) :
    CovariantDerivative.ContMDiffCovariantDerivative (addBilinear cov B) ∞ := by
  refine ⟨⟨fun {s} hs => ?_⟩⟩
  have h1 := hcov.contMDiff.contMDiff hs
  have h2 := contMDiff_endomorphism (W := W)
    (L := fun x => show BoundingModel →L[ℝ] BoundingModel from LinearMap.toContinuousLinearMap
      (show BoundingModel →ₗ[ℝ] BoundingModel from (B x).flip (s x)))
    fun X hX => hB X s hX ((contMDiffOn_univ.1 hs).of_le (by simp))
  exact h1.add_section (contMDiffOn_univ.2 h2)

end BordismB

end
