/-
The index of a product of polygons that lie in coordinate charts of the surface.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.HeegaardFloer.ClassMaslov
import Canon.Lemmas.SymmetricProduct.ContinuouslyDifferentiable
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The turns of a product of small polygons

Let a map of the closed disc into the symmetric product be the product of `d` maps into the
surface with distinct points everywhere, with a chart `φ z k` about the `k`-th point at `z` that is
locally constant as a germ, as one chart for the `k`-th map is.  The product of the charts
trivialises the tangent bundle along the map, and in it the double argument of the
determinant of a torus along an edge is twice the sum of the directions of the curves in the
charts.  The corner angles are read off from the same directions.  For small triangles these
directions are single valued on each region, so that all terms of the index cancel.

## Main results

* `FloerAnalysis.isTrivialization_productFrame`: the trivialisation by the charts.
* `FloerAnalysis.isBoundaryAngle_product`: the turn of a torus along an arc in it.
* `FloerAnalysis.isCornerAngle_product`: the corner angle from the directions.
* `FloerAnalysis.exists_turns_product`: the sum in the index of a product of triangles is zero.
-/

noncomputable section

open Set Filter Topology Metric Complex HeegaardFloer HeegaardFloer.ClassMaslov
  HeegaardFloer.CurveFamily SymmetricProductSpace
open scoped Manifold ContDiff Real

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The direction of a closed curve at a parameter, in the chart `φ`. -/
def chartVelocity (φ : OpenPartialHomeomorph S ℂ) (c : Circle → S) (s : Circle) : ℂ :=
  deriv (fun θ : ℝ => φ (c (s * Circle.exp θ))) 0

variable [RiemannSurface S]

/-- The direction in a chart of the atlas is the velocity times a non-zero slope. -/
theorem chartVelocity_eq {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) {s : Circle}
    (hs : c s ∈ φ.source) :
    deriv (φ ∘ (chartAt ℂ (c s)).symm) (chartAt ℂ (c s) (c s)) ≠ 0 ∧
      chartVelocity φ c s =
        deriv (φ ∘ (chartAt ℂ (c s)).symm) (chartAt ℂ (c s) (c s)) * velocity c s := by
  obtain ⟨hd, hd0⟩ := differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (c s)) hφ
    (mem_chart_source ℂ (c s)) hs
  refine ⟨hd0, ?_⟩
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective s
  have hv : DifferentiableAt ℝ
      (fun θ : ℝ => chartAt ℂ (c (Circle.exp θ₀)) (c (Circle.exp θ₀ * Circle.exp θ))) 0 := by
    have h := (contDiffAt_chart (c := c) (θ := θ₀ + 0) hc (x := c (Circle.exp θ₀))
      (by rw [add_zero]; exact mem_chart_source ℂ _)).differentiableAt one_ne_zero
    have h' := h.comp (0 : ℝ) (f := fun θ : ℝ => θ₀ + θ) (by fun_prop)
    simpa [Function.comp_def, Circle.exp_add] using h'
  have h := hd.hasDerivAt.scomp_of_eq (0 : ℝ) hv.hasDerivAt (by simp)
  have hev : ∀ᶠ θ in 𝓝 (0 : ℝ), c (Circle.exp θ₀ * Circle.exp θ) ∈
      (chartAt ℂ (c (Circle.exp θ₀))).source := by
    have hcc : ContinuousAt (fun θ : ℝ => c (Circle.exp θ₀ * Circle.exp θ)) 0 := by
      have := (hc.continuous.comp (continuous_const_add θ₀)).continuousAt (x := (0 : ℝ))
      simpa [Function.comp_def, Circle.exp_add] using this
    exact hcc.eventually_mem
      ((chartAt ℂ _).open_source.mem_nhds (by simp [mem_chart_source ℂ (c (Circle.exp θ₀))]))
  rw [chartVelocity]
  refine ((h.congr_of_eventuallyEq ?_).deriv).trans (by rw [smul_eq_mul, mul_comm]; rfl)
  filter_upwards [hev] with θ hθ
  simp [(chartAt ℂ (c (Circle.exp θ₀))).left_inv hθ]

variable [Nonempty S] {d : ℕ}

/-- The quotient map in the coordinates of one chart for every factor. -/
def boxChartMap (φ : Fin d → OpenPartialHomeomorph S ℂ) (x₀ : SymmetricProductSpace S d) :
    (Fin d → ℂ) → Fin d → ℂ :=
  fun w => chartAt (Fin d → ℂ) x₀ (mk fun k => (φ k).symm (w k))

/-- The frame at a tuple given by a chart for every entry. -/
def productFrame (φ : Fin d → OpenPartialHomeomorph S ℂ) (p : Fin d → S) :
    (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  (fderiv ℂ (boxChartMap φ (mk p)) fun k => φ k (p k)).inverse

variable {φ : Fin d → OpenPartialHomeomorph S ℂ}
  (hφ : ∀ k, φ k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {p : Fin d → S}
  (hp : ∀ k, p k ∈ (φ k).source)

include hφ hp in
theorem contDiffAt_boxChartMap {x₀ : SymmetricProductSpace S d}
    (hx₀ : mk p ∈ (chartAt (Fin d → ℂ) x₀).source) :
    ContDiffAt ℂ 1 (boxChartMap φ x₀) fun k => φ k (p k) := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  have : IsManifold 𝓘(ℂ) 1 S := IsManifold.of_le (n := ω) le_top
  set w₀ : Fin d → ℂ := fun k => φ k (p k)
  have hcont : ∀ k, ContinuousAt (fun w : Fin d → ℂ => (φ k).symm (w k)) w₀ := fun k =>
    ((φ k).continuousAt_symm ((φ k).map_source (hp k))).comp (f := fun w : Fin d → ℂ => w k)
      (x := w₀) (continuous_apply k).continuousAt
  have hsymm : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 1
      (fun (w : Fin d → ℂ) k => (φ k).symm (w k)) w₀ := by
    refine contMDiffAt_iff.2 ⟨continuousAt_pi.2 hcont, ?_⟩
    rw [show range (𝓘(ℂ, Fin d → ℂ)) = univ from range_id, contDiffWithinAt_univ]
    refine contDiffAt_pi.2 fun k => ?_
    show ContDiffAt ℂ 1
      (fun w : Fin d → ℂ => chartAt ℂ ((φ k).symm (w₀ k)) ((φ k).symm (w k))) w₀
    have hψ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1
        (chartAt ℂ ((φ k).symm (w₀ k)) ∘ (φ k).symm) (w₀ k) :=
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
        (mem_chart_source ℂ _)).comp (w₀ k)
        ((contMDiffOn_symm_of_mem_maximalAtlas
          (IsManifold.maximalAtlas_subset_of_le (le_top : (1 : ℕ∞ω) ≤ ω) (hφ k))).contMDiffAt
            ((φ k).open_target.mem_nhds ((φ k).map_source (hp k))))
    exact (contMDiffAt_iff_contDiffAt.1 hψ).comp w₀ (f := fun w : Fin d → ℂ => w k)
      (contDiffAt_pi.1 contDiffAt_id k)
  have hpw : (fun k => (φ k).symm (w₀ k)) = p := funext fun k => (φ k).left_inv (hp k)
  exact contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas x₀) (by rw [hpw]; exact hx₀)).comp w₀
      (((contMDiff_mk (S := S)) _).comp w₀ hsymm))

include hφ hp in
/-- In the charts of its entries the derivative of the quotient map is the product of the
derivative in the given charts and the slopes. -/
theorem quotientDeriv_eq :
    quotientDeriv (mk : (Fin d → S) → SymmetricProductSpace S d) p =
      (fderiv ℂ (boxChartMap φ (mk p)) fun k => φ k (p k)).comp
        (ContinuousLinearMap.pi fun k => (deriv (φ k ∘ (chartAt ℂ (p k)).symm)
          (chartAt ℂ (p k) (p k))) • ContinuousLinearMap.proj k) := by
  set c : Fin d → ℂ := fun k => chartAt ℂ (p k) (p k) with hc
  set T : (Fin d → ℂ) → Fin d → ℂ := fun z k => φ k ((chartAt ℂ (p k)).symm (z k))
  have hT : HasFDerivAt T (ContinuousLinearMap.pi fun k => (deriv (φ k ∘ (chartAt ℂ (p k)).symm)
      (c k)) • ContinuousLinearMap.proj k) c :=
    hasFDerivAt_pi.2 fun k => by
      have hd := (differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (p k)) (hφ k)
        (mem_chart_source ℂ (p k)) (hp k)).1
      exact hd.hasDerivAt.comp_hasFDerivAt (f := fun z : Fin d → ℂ => z k) c
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) k).hasFDerivAt
  have hTc : T c = fun k => φ k (p k) :=
    funext fun k => by simp [T, hc, (chartAt ℂ (p k)).left_inv (mem_chart_source ℂ (p k))]
  have hW : HasFDerivAt (boxChartMap φ (mk p))
      (fderiv ℂ (boxChartMap φ (mk p)) fun k => φ k (p k)) (T c) := by
    rw [hTc]
    exact ((contDiffAt_boxChartMap hφ hp (mem_chart_source _ _)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hev : (fun z : Fin d → ℂ => chartAt (Fin d → ℂ) (mk p)
      (mk fun k => (chartAt ℂ (p k)).symm (z k))) =ᶠ[𝓝 c] boxChartMap φ (mk p) ∘ T := by
    filter_upwards [eventually_all.2 fun k => ((chartAt ℂ (p k)).continuousAt_symm
      ((chartAt ℂ (p k)).map_source (mem_chart_source ℂ (p k)))).comp
      (f := fun z : Fin d → ℂ => z k) (x := c) (continuous_apply k).continuousAt |>.eventually_mem
      ((φ k).open_source.mem_nhds (by
        simp [hc, (chartAt ℂ (p k)).left_inv (mem_chart_source ℂ (p k)), hp k]))] with z hz
    simp only [Function.comp_apply, boxChartMap, T]
    exact congrArg _ (congrArg _ (funext fun k => ((φ k).left_inv (hz k)).symm))
  have h := (mdifferentiable_mk (S := S) p).hasMFDerivAt.2
  rw [show range (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) = univ from
    eq_univ_of_forall fun y => ⟨y, rfl⟩] at h
  exact HasFDerivAt.unique (f := fun z : Fin d → ℂ => chartAt (Fin d → ℂ) (mk p)
    (mk fun k => (chartAt ℂ (p k)).symm (z k))) (h.hasFDerivAt univ_mem)
      ((hW.comp c hT).congr_of_eventuallyEq hev)

include hφ hp in
theorem bijective_fderiv_boxChartMap (hinj : Function.Injective p) :
    Function.Bijective (fderiv ℂ (boxChartMap φ (mk p)) fun k => φ k (p k)) := by
  have h := bijective_mfderiv_mk (S := S) hinj
  change Function.Bijective (quotientDeriv (mk : (Fin d → S) → SymmetricProductSpace S d) p) at h
  rw [quotientDeriv_eq hφ hp] at h
  exact ⟨LinearMap.injective_iff_surjective.2 (Function.Surjective.of_comp h.2),
    Function.Surjective.of_comp h.2⟩

omit hφ hp in
/-- The frame depends only on the coordinates of the tuple and the inverses of the charts there. -/
theorem productFrame_congr {φ' : Fin d → OpenPartialHomeomorph S ℂ}
    (he : ∀ k, φ k (p k) = φ' k (p k))
    (hs : ∀ k, (φ k).symm =ᶠ[𝓝 (φ k (p k))] (φ' k).symm) :
    productFrame φ p = productFrame φ' p := by
  have hev : boxChartMap φ (mk p) =ᶠ[𝓝 fun k => φ k (p k)] boxChartMap φ' (mk p) := by
    filter_upwards [eventually_all.2 fun k =>
      (continuous_apply k).continuousAt.eventually (hs k)] with w hw
    simp only [boxChartMap]
    exact congrArg _ (congrArg _ (funext hw))
  rw [productFrame, productFrame, hev.fderiv_eq, funext he]

omit hφ hp in
/-- **The trivialisation by the charts.** -/
theorem isTrivialization_productFrame {φ : ℂ → Fin d → OpenPartialHomeomorph S ℂ}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {P : ℂ → Fin d → S} (hPc : ∀ k, ContinuousOn (fun z => P z k) (closedBall 0 1))
    (hu : ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension u z = mk (P z))
    (hφ : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ k, φ z k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hP : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ k, P z k ∈ (φ z k).source)
    (hloc : ∀ z₀ ∈ closedBall (0 : ℂ) 1, ∀ᶠ z in 𝓝[closedBall (0 : ℂ) 1] z₀, ∀ k,
      P z k ∈ (φ z₀ k).source ∧ φ z k (P z k) = φ z₀ k (P z k) ∧
        (φ z k).symm =ᶠ[𝓝 (φ z k (P z k))] (φ z₀ k).symm)
    (hinj : ∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (P z)) :
    IsTrivialization u fun z => productFrame (φ z) (P z) := by
  intro z₀ hz₀
  set φ₀ := φ z₀ with hφ₀eq
  have hφ₀ : ∀ k, φ₀ k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := hφ z₀ hz₀
  have hP₀ : ∀ k, P z₀ k ∈ (φ₀ k).source := hP z₀ hz₀
  have hbij := bijective_fderiv_boxChartMap hφ₀ hP₀ (hinj z₀ hz₀)
  set w : ℂ → Fin d → ℂ := fun z k => φ₀ k (P z k) with hw
  set x₀ : SymmetricProductSpace S d := mk (P z₀) with hx₀
  have hM : ∀ z ∈ closedBall (0 : ℂ) 1, (∀ k, P z k ∈ (φ₀ k).source) →
      (mk (P z) : SymmetricProductSpace S d) ∈ (chartAt (Fin d → ℂ) x₀).source →
      (productFrame φ₀ (P z)).comp
        (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (chartAt (Fin d → ℂ) x₀).symm
          (chartAt (Fin d → ℂ) x₀ (mk (P z)))) =
        (fderiv ℂ (boxChartMap φ₀ x₀) (w z)).inverse := by
    intro z hz hPz hsrc
    set e := chartAt (Fin d → ℂ) x₀ (mk (P z)) with he
    set x := (mk (P z) : SymmetricProductSpace S d) with hx
    have hex : (chartAt (Fin d → ℂ) x₀).symm e = x := (chartAt (Fin d → ℂ) x₀).left_inv hsrc
    set Tm : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
      mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (chartAt (Fin d → ℂ) x₀).symm e with hTm
    have hmd := mdifferentiableAt_atlas_symm (I := 𝓘(ℂ, Fin d → ℂ))
      (chart_mem_atlas (Fin d → ℂ) x₀) ((chartAt (Fin d → ℂ) x₀).map_source hsrc)
    have hT : HasFDerivAt
        (chartAt (Fin d → ℂ) x ∘ (chartAt (Fin d → ℂ) x₀).symm) Tm e := by
      have h := hmd.hasMFDerivAt.2
      simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
        modelWithCornersSelf_coe, OpenPartialHomeomorph.extend_coe_symm,
        modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
        OpenPartialHomeomorph.refl_symm, Function.comp_id, Function.id_comp, Set.range_id] at h
      rw [← he, hex] at h
      exact hasFDerivWithinAt_univ.1 h
    have hW₀ : HasFDerivAt (boxChartMap φ₀ x₀) (fderiv ℂ (boxChartMap φ₀ x₀) (w z)) (w z) :=
      ((contDiffAt_boxChartMap hφ₀ hPz hsrc).differentiableAt one_ne_zero).hasFDerivAt
    have hWz : boxChartMap φ₀ x₀ (w z) = e := by
      simp only [boxChartMap, hw, he]
      exact congrArg _ (congrArg _ (funext fun k => (φ₀ k).left_inv (hPz k)))
    have hev : boxChartMap φ₀ x =ᶠ[𝓝 (w z)]
        (chartAt (Fin d → ℂ) x ∘ (chartAt (Fin d → ℂ) x₀).symm) ∘ boxChartMap φ₀ x₀ := by
      have hcont : ContinuousAt (fun v : Fin d → ℂ => mk fun k => (φ₀ k).symm (v k)) (w z) :=
        mk.continuous.continuousAt.comp (continuousAt_pi.2 fun k =>
          ((φ₀ k).continuousAt_symm ((φ₀ k).map_source (hPz k))).comp
            (f := fun v : Fin d → ℂ => v k) (x := w z) (continuous_apply k).continuousAt)
      filter_upwards [hcont.eventually_mem ((chartAt (Fin d → ℂ) x₀).open_source.mem_nhds (by
        rw [show (fun k => (φ₀ k).symm (w z k)) = P z from
          funext fun k => (φ₀ k).left_inv (hPz k)]
        exact hsrc))] with v hv
      simp [boxChartMap, (chartAt (Fin d → ℂ) x₀).left_inv hv]
    have hcomp : fderiv ℂ (boxChartMap φ₀ x) (w z) =
        Tm.comp (fderiv ℂ (boxChartMap φ₀ x₀) (w z)) :=
      (((hWz.symm ▸ hT).comp (w z) hW₀).congr_of_eventuallyEq hev).fderiv
    have hb := bijective_fderiv_boxChartMap hφ₀ hPz (hinj z hz)
    change Function.Bijective (fderiv ℂ (boxChartMap φ₀ x) (w z)) at hb
    rw [hcomp] at hb
    have hb0 : Function.Bijective (fderiv ℂ (boxChartMap φ₀ x₀) (w z)) :=
      ⟨Function.Injective.of_comp (f := Tm) hb.1,
        LinearMap.injective_iff_surjective.1 (Function.Injective.of_comp (f := Tm) hb.1)⟩
    have hTs : Function.Bijective Tm :=
      ⟨LinearMap.injective_iff_surjective.2 (Function.Surjective.of_comp hb.2),
        Function.Surjective.of_comp hb.2⟩
    set eT := (LinearEquiv.ofBijective Tm.toLinearMap hTs).toContinuousLinearEquiv
    set eW := (LinearEquiv.ofBijective (fderiv ℂ (boxChartMap φ₀ x₀) (w z)).toLinearMap
      hb0).toContinuousLinearEquiv
    show (productFrame φ₀ (P z)).comp Tm = _
    rw [productFrame, show (fderiv ℂ (boxChartMap φ₀ (mk (P z))) fun k => φ₀ k (P z k)) =
      ((eW.trans eT : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) from
        hcomp.trans (ContinuousLinearMap.ext fun v => rfl),
      ContinuousLinearMap.inverse_equiv,
      show fderiv ℂ (boxChartMap φ₀ x₀) (w z) = (eW : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) from
        ContinuousLinearMap.ext fun v => rfl, ContinuousLinearMap.inverse_equiv]
    ext1 v
    exact congrArg eW.symm (eT.symm_apply_apply v)
  set e₀ := (LinearEquiv.ofBijective
    (fderiv ℂ (boxChartMap φ₀ x₀) (w z₀)).toLinearMap hbij).toContinuousLinearEquiv
  have he₀ : fderiv ℂ (boxChartMap φ₀ x₀) (w z₀) = (e₀ : (Fin d → ℂ) →L[ℂ] Fin d → ℂ) :=
    ContinuousLinearMap.ext fun v => rfl
  refine ⟨⟨fderiv ℂ (boxChartMap φ₀ x₀) (w z₀), ?_⟩, ?_⟩
  · simp only [productFrame]
    rw [show (fderiv ℂ (boxChartMap φ₀ (mk (P z₀))) fun k => φ₀ k (P z₀ k)) =
      (e₀ : (Fin d → ℂ) →L[ℂ] Fin d → ℂ) from he₀, ContinuousLinearMap.inverse_equiv]
    exact ContinuousLinearMap.ext fun v => e₀.apply_symm_apply v
  · have hwc : ContinuousWithinAt w (closedBall 0 1) z₀ := continuousWithinAt_pi.2 fun k =>
      ((φ₀ k).continuousAt (hP₀ k)).comp_continuousWithinAt (f := fun z => P z k) (hPc k z₀ hz₀)
    have hfd : ContinuousAt (fderiv ℂ (boxChartMap φ₀ x₀)) (w z₀) :=
      (contDiffAt_boxChartMap hφ₀ hP₀ (mem_chart_source _ _)).fderiv_right
        (m := 0) (by simp) |>.continuousAt
    have hinvc : ContinuousAt ContinuousLinearMap.inverse
        (fderiv ℂ (boxChartMap φ₀ x₀) (w z₀)) := by
      rw [he₀]
      exact (contDiffAt_map_inverse (n := 0) e₀).continuousAt
    have hmain : ContinuousWithinAt (fun z => (fderiv ℂ (boxChartMap φ₀ x₀) (w z)).inverse)
        (closedBall 0 1) z₀ :=
      hinvc.comp_continuousWithinAt
        (f := fun z => fderiv ℂ (boxChartMap φ₀ x₀) (w z)) (hfd.comp_continuousWithinAt hwc)
    have hev : ∀ᶠ z in 𝓝[closedBall (0 : ℂ) 1] z₀,
        (mk (P z) : SymmetricProductSpace S d) ∈ (chartAt (Fin d → ℂ) x₀).source :=
      (mk.continuous.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_pi.2 fun k => hPc k z₀ hz₀)).eventually_mem
        ((chartAt (Fin d → ℂ) x₀).open_source.mem_nhds (mem_chart_source _ _))
    refine hmain.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hev, self_mem_nhdsWithin, hloc z₀ hz₀] with z hz hzm hzl
      rw [hu z₀ hz₀, hu z hzm, productFrame_congr (fun k => (hzl k).2.1) fun k => (hzl k).2.2]
      exact hM z hzm (fun k => (hzl k).1) hz
    · rw [hu z₀ hz₀]
      exact hM z₀ hz₀ hP₀ (mem_chart_source _ _)

omit hφ hp in
/-- **The turn of a torus along an arc of a product map.**  Along the arc the `k`-th point lies on
the curve `c (π k)`, with a continuous argument `L k` of its direction in the chart `φ k`; the
torus then turns by twice the increase of the sum of these arguments. -/
theorem isBoundaryAngle_product {φ : ℂ → Fin d → OpenPartialHomeomorph S ℂ}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {P : ℂ → Fin d → S} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension u z = mk (P z))
    (hφ : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ k, φ z k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hP : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ k, P z k ∈ (φ z k).source)
    (hinj : ∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (P z))
    {c : Fin d → Circle → S} (hc : IsCurveFamily c) (π' : Equiv.Perm (Fin d)) {t₀ t₁ : ℝ}
    {σ : ℝ → Fin d → Circle} {L : ℝ → Fin d → ℝ}
    (hσ : ∀ t ∈ Icc t₀ t₁, ∀ k, c (π' k) (σ t k) = P (exp (t * I)) k)
    (hLc : ∀ k, ContinuousOn (fun t => L t k) (Icc t₀ t₁))
    (hL : ∀ t ∈ Icc t₀ t₁, ∀ k,
      turn (chartVelocity (φ (exp (t * I)) k) (c (π' k)) (σ t k)) = exp ((2 * L t k : ℝ) * I)) :
    IsBoundaryAngle mk (fun k => range (c k)) u (fun z => productFrame (φ z) (P z)) t₀ t₁
      fun t => 2 * ∑ k, L t k := by
  refine ⟨continuousOn_const.mul (continuousOn_finsetSum _ fun k _ => hLc k),
    fun t j => c j (σ t (π'.symm j)), fun t j => velocity (c j) (σ t (π'.symm j)),
    fun t => frameDet mk c (fun j => σ t (π'.symm j)) 
      (productFrame (φ (exp (t * I))) (P (exp (t * I)))),
    fun t ht => ?_⟩
  set z := exp (t * I) with hz
  have hzm : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le
  set p := P z with hp
  set φ := φ z with hφz
  have hperm : (fun j => c j (σ t (π'.symm j))) = p ∘ π'.symm := funext fun j => by
    have := hσ t ht (π'.symm j)
    rw [Equiv.apply_symm_apply] at this
    exact this
  have hb := bijective_fderiv_boxChartMap (hφ z hzm) (hP z hzm) (hinj z hzm)
  set e := (LinearEquiv.ofBijective (fderiv ℂ (boxChartMap φ (mk p)) fun k =>
    φ k (p k)).toLinearMap hb).toContinuousLinearEquiv with he
  set s : Fin d → ℂ := fun k =>
    deriv (φ k ∘ (chartAt ℂ (p k)).symm) (chartAt ℂ (p k) (p k)) with hs
  have hfr : (productFrame φ p).comp (quotientDeriv mk p) =
      ContinuousLinearMap.pi fun k => s k • ContinuousLinearMap.proj k := by
    rw [quotientDeriv_eq (hφ z hzm) (hP z hzm), productFrame,
      show (fderiv ℂ (boxChartMap φ (mk p)) fun k => φ k (p k)) =
        (e : (Fin d → ℂ) →L[ℂ] Fin d → ℂ) from ContinuousLinearMap.ext fun v => rfl,
      ContinuousLinearMap.inverse_equiv]
    exact ContinuousLinearMap.ext fun v => e.symm_apply_apply _
  have hsd : (ContinuousLinearMap.pi fun k => s k • ContinuousLinearMap.proj k :
      (Fin d → ℂ) →L[ℂ] Fin d → ℂ).det = ∏ k, s k := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix',
      show LinearMap.toMatrix' (ContinuousLinearMap.pi fun k => s k •
        ContinuousLinearMap.proj k : (Fin d → ℂ) →L[ℂ] Fin d → ℂ).toLinearMap =
          Matrix.diagonal s from ?_, Matrix.det_diagonal]
    ext i j
    simp [LinearMap.toMatrix'_apply, Matrix.diagonal_apply, Pi.single_apply, mul_ite]
  -- the frame at the tuple listed along the curves and along the charts differ by a permutation
  have hq : turn ((productFrame φ p).det * (quotientDeriv mk (p ∘ π'.symm)).det) =
      turn (∏ k, s k) := by
    set Lπ : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
      ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (π'.symm k) with hLπ
    have hcomp : quotientDeriv mk p = (quotientDeriv mk (p ∘ π'.symm)).comp Lπ :=
      ContinuousLinearMap.ext fun v =>
        (quotientDeriv_comp_perm (fun q => mdifferentiable_mk (S := S) q) mk_eq_mk_iff
          p π'.symm v).symm
    have hdet : Lπ.det = (Equiv.Perm.sign π'.symm : ℂ) := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix',
        show LinearMap.toMatrix' Lπ.toLinearMap =
          (1 : Matrix (Fin d) (Fin d) ℂ).submatrix π'.symm id from ?_,
        Matrix.det_permute, Matrix.det_one, mul_one]
      ext i j
      simp [hLπ, LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]
    have h := congrArg (fun A : (Fin d → ℂ) →L[ℂ] Fin d → ℂ => A.det) hfr
    rw [hcomp] at h
    simp only [hsd] at h
    rw [show ((productFrame φ p).comp ((quotientDeriv mk (p ∘ π'.symm)).comp Lπ)).det =
      (productFrame φ p).det * ((quotientDeriv mk (p ∘ π'.symm)).det * Lπ.det) from
        (LinearMap.det_comp _ _).trans (congrArg _ (LinearMap.det_comp _ _)), hdet] at h
    rw [← h, ← mul_assoc, turn_mul ((productFrame φ p).det * _),
      show turn (Equiv.Perm.sign π'.symm : ℂ) = 1 from ?_, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π'.symm) with h' | h' <;> simp [h', turn]
  have hne : ∀ k, s k ≠ 0 := fun k => (differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (p k)) (hφ z hzm k)
    (mem_chart_source ℂ (p k)) (hP z hzm k)).2
  have hv : ∀ k, chartVelocity (φ k) (c (π' k)) (σ t k) =
      s k * velocity (c (π' k)) (σ t k) := fun k => by
    have h := (chartVelocity_eq (hφ z hzm k) (hc.contMDiff (π' k)) (s := σ t k)
      (by rw [hσ t ht k]; exact hP z hzm k)).2
    rw [hσ t ht k] at h
    exact h
  have hturn : turn (frameDet mk c (fun j => σ t (π'.symm j)) (productFrame φ p)) =
      exp ((2 * ∑ k, L t k : ℝ) * I) := by
    rw [frameDet_eq, hperm, ← mul_assoc, turn_mul, hq, ← turn_mul,
      ← Equiv.prod_comp π' fun j => velocity (c j) (σ t (π'.symm j))]
    simp only [Equiv.symm_apply_apply]
    rw [← Finset.prod_mul_distrib, turn_prod, Finset.prod_congr rfl fun k _ => by
      rw [← hv k, hL t ht k], ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  have hD : frameDet mk c (fun j => σ t (π'.symm j)) (productFrame φ p) ≠ 0 := fun h => by
    rw [h, turn] at hturn
    simp at hturn
    exact exp_ne_zero _ hturn.symm
  refine ⟨?_, fun j => ⟨⟨_, rfl⟩, ?_⟩, ?_, hD, ?_⟩
  · show mk (fun j => c j (σ t (π'.symm j))) = _
    rw [hu z hzm, hperm]
    exact ((mk_eq_mk_iff p (p ∘ π'.symm)).2 ⟨π'.symm, rfl⟩).symm
  · simpa using isTangentVector_range_real_mul (hc.contMDiff j) (σ t (π'.symm j)) 1
  · rfl
  · rw [sq_eq_norm_mul_turn hD, hturn]

/-- A continuous argument of a line that is nowhere perpendicular to the direction `θ`. -/
theorem exists_argument_of_re_ne_zero {X : Type*} [TopologicalSpace X] {s : Set X} {v : X → ℂ}
    (hv : ContinuousOn v s) (θ : ℝ) (h : ∀ x ∈ s, (v x * exp (-(θ * I))).re ≠ 0) :
    ∃ L : X → ℝ, ContinuousOn L s ∧ ∀ x ∈ s, L x ∈ Ioo (θ - π / 2) (θ + π / 2) ∧
      turn (v x) = exp ((2 * L x : ℝ) * I) := by
  set w : X → ℂ := fun x => v x * exp (-(θ * I)) with hw
  refine ⟨fun x => θ + Real.arctan ((w x).im / (w x).re), ?_, fun x hx => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · have hwc : ContinuousOn w s := hv.mul continuousOn_const
    exact continuousOn_const.add (Real.continuous_arctan.comp_continuousOn
      ((continuous_im.comp_continuousOn hwc).div (continuous_re.comp_continuousOn hwc) h))
  · show θ - π / 2 < θ + Real.arctan _
    linarith [Real.neg_pi_div_two_lt_arctan ((w x).im / (w x).re)]
  · show θ + Real.arctan _ < θ + π / 2
    linarith [Real.arctan_lt_pi_div_two ((w x).im / (w x).re)]
  · set r : ℝ := Real.arctan ((w x).im / (w x).re) with hr
    have hc : Real.cos r ≠ 0 := (Real.cos_arctan_pos _).ne'
    have ht : Real.sin r / Real.cos r = (w x).im / (w x).re := by
      rw [← Real.tan_eq_sin_div_cos, hr, Real.tan_arctan]
    set l : ℝ := (w x).re / Real.cos r with hl
    have hl0 : l ≠ 0 := div_ne_zero (h x hx) hc
    have hwl : w x = (l : ℂ) * exp (r * I) := by
      apply Complex.ext
      · rw [re_ofReal_mul, exp_ofReal_mul_I_re, hl]
        field_simp
      · rw [im_ofReal_mul, exp_ofReal_mul_I_im, hl, div_mul_eq_mul_div, mul_div_assoc, ht,
          mul_div_cancel₀ _ (h x hx)]
    have hvx : v x = (l : ℂ) * exp ((θ + r : ℝ) * I) := by
      have : v x = w x * exp (θ * I) := by
        rw [hw]; simp only; rw [mul_assoc, ← exp_add]; simp
      rw [this, hwl, mul_assoc, ← exp_add]
      push_cast; ring_nf
    rw [hvx, turn_mul, show turn (l : ℂ) = 1 from ?_, one_mul, turn, norm_exp_ofReal_mul_I,
      ofReal_one, div_one, ← exp_nat_mul]
    · show _ = exp ((2 * (θ + r) : ℝ) * I)
      push_cast; ring_nf
    · rw [turn, norm_real, Real.norm_eq_abs, ← ofReal_div, ← ofReal_pow, div_pow, sq_abs,
        div_self (pow_ne_zero _ hl0), ofReal_one]

/-- An angle between two lines in `(0, π)` is the line angle. -/
theorem lineAngle_eq_of_turn {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {Δ : ℝ} (h0 : 0 < Δ) (hπ : Δ < π)
    (h : turn (b / a) = exp ((2 * Δ : ℝ) * I)) : lineAngle a b = Δ := by
  have h1 := exp_two_mul_lineAngle ha hb
  rw [h] at h1
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1
  have h2 := congrArg Complex.im hn
  simp at h2
  have hb' : 0 ≤ lineAngle a b ∧ lineAngle a b ≤ π := by
    rw [lineAngle]
    split_ifs with him
    · exact ⟨arg_nonneg_iff.2 him.le, arg_le_pi _⟩
    · refine ⟨arg_nonneg_iff.2 ?_, arg_le_pi _⟩
      rw [neg_im]
      linarith [not_lt.1 him]
  have hn0 : n = 0 := by
    have hp := Real.pi_pos
    rcases lt_trichotomy n 0 with hn' | hn' | hn'
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      nlinarith
    · exact hn'
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn'
      nlinarith
  subst hn0
  simp at h2
  linarith

include hφ in
omit [Nonempty S] in
/-- **The corner angle of a product map.**  At the tuple `p` the `k`-th point lies on `a (π k)`
and `b (π' k)`, with direction arguments `A k`, `B k`, and `m k * π` brings the difference of
the arguments into `(0, π)`. -/
theorem isCornerAngle_product (hp : ∀ k, p k ∈ (φ k).source) {a b : Fin d → Circle → S}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (π' π'' : Equiv.Perm (Fin d))
    {σ τ : Fin d → Circle} (hσ : ∀ k, a (π' k) (σ k) = p k) (hτ : ∀ k, b (π'' k) (τ k) = p k)
    {A B : Fin d → ℝ} {m : Fin d → ℤ}
    (hA : ∀ k, turn (chartVelocity (φ k) (a (π' k)) (σ k)) = exp ((2 * A k : ℝ) * I))
    (hB : ∀ k, turn (chartVelocity (φ k) (b (π'' k)) (τ k)) = exp ((2 * B k : ℝ) * I))
    (hAB : ∀ k, B k - A k + m k * π ∈ Ioo 0 π) :
    IsCornerAngle mk (fun k => range (a k)) (fun k => range (b k)) (mk p)
      (∑ k, (B k - A k + m k * π)) := by
  set va : Fin d → ℂ := fun j => velocity (a j) (σ (π'.symm j)) with hva
  set vb : Fin d → ℂ := fun k => velocity (b (π'' k)) (τ k) with hvb
  refine ⟨p ∘ π'.symm, va, fun j => vb (π'.symm j),
    ((mk_eq_mk_iff p _).2 ⟨π'.symm, rfl⟩).symm, fun j => ?_, ?_⟩
  · have hj : a j (σ (π'.symm j)) = p (π'.symm j) := by simpa using hσ (π'.symm j)
    refine ⟨⟨_, hj⟩, ?_, ha.velocity_ne_zero _ _, ?_, hb.velocity_ne_zero _ _⟩
    · simpa [hva, hj] using isTangentVector_range_real_mul (ha.contMDiff j) (σ (π'.symm j)) 1
    · refine MaslovUnique.isTangentVector_of_subset
        (subset_iUnion (fun k => range (b k)) (π'' (π'.symm j))) ?_
      simpa [hvb, hτ] using isTangentVector_range_real_mul (hb.contMDiff (π'' (π'.symm j)))
        (τ (π'.symm j)) 1
  · rw [← Equiv.sum_comp π' fun j => lineAngle (va j) (vb (π'.symm j))]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hva, hvb, Equiv.symm_apply_apply]
    refine (lineAngle_eq_of_turn (ha.velocity_ne_zero _ _) (hb.velocity_ne_zero _ _)
      (hAB k).1 (hAB k).2 ?_).symm
    obtain ⟨hs, hva'⟩ := chartVelocity_eq (hφ k) (ha.contMDiff (π' k)) (s := σ k)
      (by rw [hσ]; exact hp k)
    obtain ⟨-, hvb'⟩ := chartVelocity_eq (hφ k) (hb.contMDiff (π'' k)) (s := τ k)
      (by rw [hτ]; exact hp k)
    rw [hσ] at hs hva'
    rw [hτ] at hvb'
    rw [← mul_div_mul_left _ _ hs, ← hva', ← hvb']
    have hne : chartVelocity (φ k) (a (π' k)) (σ k) ≠ 0 := by
      rw [hva']; exact mul_ne_zero hs (ha.velocity_ne_zero _ _)
    have key : turn (chartVelocity (φ k) (b (π'' k)) (τ k) /
        chartVelocity (φ k) (a (π' k)) (σ k)) * exp ((2 * A k : ℝ) * I) =
          exp ((2 * B k : ℝ) * I) := by
      rw [← hA, ← hB, ← turn_mul, div_mul_cancel₀ _ hne]
    rw [← mul_left_inj' (exp_ne_zero ((2 * A k : ℝ) * I)), key, ← exp_add]
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨-m k, by push_cast; ring⟩

omit hφ hp in
/-- **The sum in the index of a product of triangles.**  The product `P` of maps into the charts
`φ k` has its `k`-th point on `a (πa k)`, `b (πb k)`, `c (πc k)` along the three edges, with
continuous arguments `La`, `Lb`, `Lc` of their directions in the chart.  If `mx k`, `my k`, `mv k`
half turns bring the differences of the arguments at the three vertices into `(0, π)`, then the
sum in the index is `∑ k, (mv k - mx k - my k)` turns; it is zero when every factor has
`mv k = mx k + my k`, as a triangle with straight sides does. -/
theorem exists_turns_product {φ : ℂ → Fin d → OpenPartialHomeomorph S ℂ}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {P : ℂ → Fin d → S} (hPc : ∀ k, ContinuousOn (fun z => P z k) (closedBall 0 1))
    (hu : ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension u z = mk (P z))
    (hφ : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ k, φ z k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hP : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ k, P z k ∈ (φ z k).source)
    (hloc : ∀ z₀ ∈ closedBall (0 : ℂ) 1, ∀ᶠ z in 𝓝[closedBall (0 : ℂ) 1] z₀, ∀ k,
      P z k ∈ (φ z₀ k).source ∧ φ z k (P z k) = φ z₀ k (P z k) ∧
        (φ z k).symm =ᶠ[𝓝 (φ z k (P z k))] (φ z₀ k).symm)
    (hinj : ∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (P z))
    {a b c : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (πa πb πc : Equiv.Perm (Fin d))
    {σa σb σc : ℝ → Fin d → Circle} {La Lb Lc : ℝ → Fin d → ℝ}
    (hσa : ∀ t ∈ Icc (-(π / 2)) (π / 2), ∀ k, a (πa k) (σa t k) = P (exp (t * I)) k)
    (hσc : ∀ t ∈ Icc (π / 2) π, ∀ k, c (πc k) (σc t k) = P (exp (t * I)) k)
    (hσb : ∀ t ∈ Icc π (3 * π / 2), ∀ k, b (πb k) (σb t k) = P (exp (t * I)) k)
    (hLac : ∀ k, ContinuousOn (fun t => La t k) (Icc (-(π / 2)) (π / 2)))
    (hLcc : ∀ k, ContinuousOn (fun t => Lc t k) (Icc (π / 2) π))
    (hLbc : ∀ k, ContinuousOn (fun t => Lb t k) (Icc π (3 * π / 2)))
    (hLa : ∀ t ∈ Icc (-(π / 2)) (π / 2), ∀ k,
      turn (chartVelocity (φ (exp (t * I)) k) (a (πa k)) (σa t k)) = exp ((2 * La t k : ℝ) * I))
    (hLc : ∀ t ∈ Icc (π / 2) π, ∀ k,
      turn (chartVelocity (φ (exp (t * I)) k) (c (πc k)) (σc t k)) = exp ((2 * Lc t k : ℝ) * I))
    (hLb : ∀ t ∈ Icc π (3 * π / 2), ∀ k,
      turn (chartVelocity (φ (exp (t * I)) k) (b (πb k)) (σb t k)) = exp ((2 * Lb t k : ℝ) * I))
    {mx my mv : Fin d → ℤ}
    (hx : ∀ k, Lb (3 * π / 2) k - La (-(π / 2)) k + mx k * π ∈ Ioo 0 π)
    (hy : ∀ k, Lc π k - Lb π k + my k * π ∈ Ioo 0 π)
    (hv : ∀ k, Lc (π / 2) k - La (π / 2) k + mv k * π ∈ Ioo 0 π) :
    ∃ (Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (ϑa ϑb ϑc : ℝ → ℝ) (Θx Θy Θv : ℝ),
      IsTrivialization u Ψ ∧
      IsBoundaryAngle mk (fun k => range (a k)) u Ψ (-(π / 2)) (π / 2) ϑa ∧
      IsBoundaryAngle mk (fun k => range (c k)) u Ψ (π / 2) π ϑc ∧
      IsBoundaryAngle mk (fun k => range (b k)) u Ψ π (3 * π / 2) ϑb ∧
      IsCornerAngle mk (fun k => range (a k)) (fun k => range (b k))
        (diskExtension u (-I)) Θx ∧
      IsCornerAngle mk (fun k => range (b k)) (fun k => range (c k))
        (diskExtension u (-1)) Θy ∧
      IsCornerAngle mk (fun k => range (a k)) (fun k => range (c k))
        (diskExtension u I) Θv ∧
      2 * π * ((∑ k, (mv k - mx k - my k) : ℤ) : ℝ) =
        (ϑa (π / 2) - ϑa (-(π / 2))) + (ϑc π - ϑc (π / 2)) +
          (ϑb (3 * π / 2) - ϑb π) + 2 * (Θv - Θx - Θy) := by
  have hpi := Real.pi_pos
  have hexp₁ : exp ((-(π / 2) : ℝ) * I) = -I := by
    rw [ofReal_neg, neg_mul, exp_neg]; push_cast; rw [exp_pi_div_two_mul_I, inv_I]
  have hexp₂ : exp ((3 * π / 2 : ℝ) * I) = -I := by
    rw [show ((3 * π / 2 : ℝ) : ℂ) * I = π * I + (π / 2) * I by push_cast; ring, exp_add,
      exp_pi_mul_I, exp_pi_div_two_mul_I, neg_one_mul]
  have hexp₃ : exp ((π / 2 : ℝ) * I) = I := by push_cast; exact exp_pi_div_two_mul_I
  have hmem : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 hz.le
  have hI : -I ∈ closedBall (0 : ℂ) 1 := hmem _ (by simp)
  have h1 : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 := hmem _ (by simp)
  have hI' : I ∈ closedBall (0 : ℂ) 1 := hmem _ (by simp)
  have hta : -(π / 2) ∈ Icc (-(π / 2)) (π / 2) := left_mem_Icc.2 (by linarith)
  have hta' : π / 2 ∈ Icc (-(π / 2)) (π / 2) := right_mem_Icc.2 (by linarith)
  have htc : π / 2 ∈ Icc (π / 2) π := left_mem_Icc.2 (by linarith)
  have htc' : π ∈ Icc (π / 2) π := right_mem_Icc.2 (by linarith)
  have htb : π ∈ Icc π (3 * π / 2) := left_mem_Icc.2 (by linarith)
  have htb' : 3 * π / 2 ∈ Icc π (3 * π / 2) := right_mem_Icc.2 (by linarith)
  refine ⟨_, _, _, _, ∑ k, (Lb (3 * π / 2) k - La (-(π / 2)) k + mx k * π),
    ∑ k, (Lc π k - Lb π k + my k * π), ∑ k, (Lc (π / 2) k - La (π / 2) k + mv k * π),
    isTrivialization_productFrame hPc hu hφ hP hloc hinj,
    isBoundaryAngle_product hu hφ hP hinj ha πa hσa hLac hLa,
    isBoundaryAngle_product hu hφ hP hinj hc πc hσc hLcc hLc,
    isBoundaryAngle_product hu hφ hP hinj hb πb hσb hLbc hLb, ?_, ?_, ?_, ?_⟩
  · rw [hu _ hI]
    exact isCornerAngle_product (hφ _ hI) (hP _ hI) ha hb πa πb
      (fun k => by rw [hσa _ hta k, hexp₁]) (fun k => by rw [hσb _ htb' k, hexp₂])
      (by simpa only [hexp₁] using hLa _ hta) (by simpa only [hexp₂] using hLb _ htb') hx
  · rw [hu _ h1]
    exact isCornerAngle_product (hφ _ h1) (hP _ h1) hb hc πb πc
      (fun k => by rw [hσb _ htb k, exp_pi_mul_I]) (fun k => by rw [hσc _ htc' k, exp_pi_mul_I])
      (by simpa only [exp_pi_mul_I] using hLb _ htb)
      (by simpa only [exp_pi_mul_I] using hLc _ htc') hy
  · rw [hu _ hI']
    exact isCornerAngle_product (hφ _ hI') (hP _ hI') ha hc πa πc
      (fun k => by rw [hσa _ hta' k, hexp₃]) (fun k => by rw [hσc _ htc k, hexp₃])
      (by simpa only [hexp₃] using hLa _ hta') (by simpa only [hexp₃] using hLc _ htc) hv
  · push_cast
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring

end FloerAnalysis
