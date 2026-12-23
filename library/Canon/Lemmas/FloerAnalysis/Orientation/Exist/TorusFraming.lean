/-
Frames of the two tori of crossing families of circles that differ by rotations at the crossings.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeBasic
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.RealFrames
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Setting
import Canon.Lemmas.FloerAnalysis.TR.IndexBridge.EndAngles
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.CircleStraightening
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram

/-!
# Framed tori

The images of the velocities of the circles, corrected by real matrices, frame the torus of a
family of smooth circles complex linearly and smoothly along smooth curves in it.  At a common
point of the tori of two crossing families the two frames can be made to differ by a rotation,
the signs being fixed by adding half turns to some of the angles.

## Main results

* `FloerAnalysis.Orientation.tangentVectors_torus`: the tangent space of the torus.
* `FloerAnalysis.Orientation.contMDiffOn_torusFrame`: the frame is smooth along smooth curves.
* `FloerAnalysis.Orientation.extendsLocallyAlong_torusFrame`: the frame extends smoothly.
* `FloerAnalysis.Orientation.exists_framedTori`: framed tori exist for crossing families.
* `FloerAnalysis.Orientation.exists_framedTori_of_analyticDiagram`: they exist for a diagram.
-/

open Set Filter Function HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily
open FloerAnalysis.IndexBridge
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Orientation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The point of the torus with given angles. -/
def torusPoint (c : Fin d → Circle → S) (φ : Fin d → ℝ) : SymmetricProductSpace S d :=
  SymmetricProductSpace.mk fun k => c k (Circle.exp (φ k))

/-- The parameters of a point of the torus. -/
def torusParam (c : Fin d → Circle → S) : SymmetricProductSpace S d → Fin d → Circle :=
  invFun fun σ : Fin d → Circle => SymmetricProductSpace.mk fun k => c k (σ k)

/-- The complex linear map that sends the standard vectors to the images of the combinations,
with the coefficients `A`, of the velocities of the circles. -/
def torusFrame (c : Fin d → Circle → S) (σ : Fin d → Circle) (A : Matrix (Fin d) (Fin d) ℝ) :
    (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  (quotientDeriv SymmetricProductSpace.mk fun k => c k (σ k)).comp (LinearMap.toContinuousLinearMap
    (Matrix.toLin' (Matrix.diagonal (fun k => velocity (c k) (σ k)) *
      A.map (fun r : ℝ => (r : ℂ)))))

/-- The frame is the map of the velocities after the matrix. -/
theorem torusFrame_apply (c : Fin d → Circle → S) (σ : Fin d → Circle)
    (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℂ) :
    torusFrame c σ A v =
      torusVector SymmetricProductSpace.mk c σ (Matrix.mulVec (A.map fun r : ℝ => (r : ℂ)) v) := by
  rw [torusFrame, torusVector, ContinuousLinearMap.comp_apply]
  congr 1
  funext k
  rw [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal, mul_comm]

/-- A real matrix carries real vectors to their images under it. -/
theorem mulVec_ofReal (A : Matrix (Fin d) (Fin d) ℝ) (r : Fin d → ℝ) :
    (Matrix.mulVec (A.map fun x : ℝ => (x : ℂ)) fun k => (r k : ℂ)) =
      fun k => ((A.mulVec r k : ℝ) : ℂ) := by
  funext i
  simp [Matrix.mulVec, dotProduct]

section Torus

variable {c : Fin d → Circle → S} (hc : IsCurveFamily c)
  (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))

include hc in
/-- The parametrisation of the torus is a closed embedding. -/
theorem isClosedEmbedding_torusParam :
    Topology.IsClosedEmbedding fun σ : Fin d → Circle =>
      SymmetricProductSpace.mk fun k => c k (σ k) := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  exact isClosedEmbedding_torus SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff hc

include hc in
/-- The parameters of a point of the torus. -/
theorem torusParam_apply (σ : Fin d → Circle) :
    torusParam c (SymmetricProductSpace.mk fun k => c k (σ k)) = σ :=
  leftInverse_invFun (isClosedEmbedding_torusParam hc).injective σ

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A point of the torus has parameters. -/
theorem exists_param_of_mem_torus {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ c)) :
    ∃ σ : Fin d → Circle, SymmetricProductSpace.mk (fun k => c k (σ k)) = x := by
  obtain ⟨p, hp, rfl⟩ := hx
  choose σ hσ using hp
  exact ⟨σ, by rw [funext hσ]⟩

include hc in
/-- The parametrisation by angles is continuous. -/
theorem continuous_torusPoint : Continuous (torusPoint c) :=
  (SymmetricProductSpace.contMDiff_mk (S := S) (d := d)).continuous.comp (continuous_pi fun k =>
    (hc.continuous k).comp (Circle.exp.continuous.comp (continuous_apply k)))

include hc hcs in
/-- The parametrisation by angles is smooth in every chart. -/
theorem contDiffOn_chartAt_torusPoint (x₀ : SymmetricProductSpace S d) :
    ContDiffOn ℝ ∞ (fun φ => chartAt (Fin d → ℂ) x₀ (torusPoint c φ))
      (torusPoint c ⁻¹' (chartAt (Fin d → ℂ) x₀).source) := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨hφ, hsrc⟩ := Classical.choose_spec
    (SymmetricProductSpace.exists_mem_maximalAtlas_forall_mem_source x₀)
  set χ := Classical.choose (SymmetricProductSpace.exists_mem_maximalAtlas_forall_mem_source x₀)
  intro φ hφmem
  refine ContDiffAt.contDiffWithinAt ?_
  have hin : ∀ k, c k (Circle.exp (φ k)) ∈ χ.source := fun k =>
    hφmem _ (SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩)
  have hval : ∀ k, ContDiffAt ℝ ∞ (fun θ : ℝ => χ (c k (Circle.exp θ))) (φ k) := fun k => by
    set p := c k (Circle.exp (φ k))
    have h1 : ContDiffAt ℝ ∞ (fun θ : ℝ => chartAt ℂ p (c k (Circle.exp θ))) (φ k) :=
      contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ))
        (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source ℂ p)).comp (φ k) (hcs k (φ k)))
    have hcomp := (contDiffGroupoid ω 𝓘(ℂ)).compatible_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p) hφ
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hcomp
    have h2 : ContDiffOn ℂ ω (χ ∘ (chartAt ℂ p).symm) ((chartAt ℂ p).symm ≫ₕ χ).source := by
      simpa [contDiffPregroupoid, Function.comp_def] using hcomp.1
    have h3 : ContDiffAt ℝ ∞ (χ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) :=
      (((h2.contDiffAt (((chartAt ℂ p).symm ≫ₕ χ).open_source.mem_nhds
        ⟨(chartAt ℂ p).map_source (mem_chart_source ℂ p), by
          show (chartAt ℂ p).symm (chartAt ℂ p p) ∈ χ.source
          rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
          exact hin k⟩)).restrict_scalars ℝ).of_le le_top)
    refine (h3.comp (φ k) h1).congr_of_eventuallyEq ?_
    filter_upwards [((hc.continuous k).comp Circle.exp.continuous).continuousAt.preimage_mem_nhds
      ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))] with θ hθ
    exact congrArg χ ((chartAt ℂ p).left_inv hθ).symm
  refine contDiffAt_pi.2 fun i => ?_
  show ContDiffAt ℝ ∞ (fun φ : Fin d → ℝ => SymmetricProductSpace.coefficients χ
    (SymmetricProductSpace.mk fun k => c k (Circle.exp (φ k))) i) φ
  simp only [SymmetricProductSpace.coefficients_mk]
  refine ContDiffAt.comp
    (g := fun w : Fin d → ℂ => (∏ k, (Polynomial.X - Polynomial.C (w k))).coeff (i : ℕ))
    (f := fun ψ k => χ (c k (Circle.exp (ψ k)))) φ
    (((Polynomial.contDiffAt_coeff_prod (𝕜 := ℂ) (n := ω) _ _ (fun k _ m => ?_) _).restrict_scalars
      ℝ).of_le le_top)
    (contDiffAt_pi.2 fun k => ContDiffAt.comp (g := fun θ : ℝ => χ (c k (Circle.exp θ)))
      (f := fun ψ : Fin d → ℝ => ψ k) φ (hval k) (contDiff_apply ℝ ℝ k).contDiffAt)
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  refine contDiffAt_const.sub ?_
  by_cases hm : m = 0
  · simp only [hm, if_true]
    exact contDiffAt_apply (𝕜 := ℂ) (E := ℂ) k _
  · simp only [hm, if_false]
    exact contDiffAt_const

include hc in
/-- In the chart at its point the parametrisation has the velocities as derivative. -/
theorem exists_hasFDerivAt_torusPoint (φ : Fin d → ℝ) :
    ∃ A : (Fin d → ℝ) →L[ℝ] (Fin d → ℂ),
      HasFDerivAt (fun ψ => chartAt (Fin d → ℂ) (torusPoint c φ) (torusPoint c ψ)) A φ ∧
      ∀ r, A r =
        torusVector SymmetricProductSpace.mk c (fun k => Circle.exp (φ k)) fun k => (r k : ℂ) := by
  set σ : Fin d → Circle := fun k => Circle.exp (φ k) with hσ
  set P : Fin d → S := fun j => c j (σ j) with hP
  refine ⟨((quotientDeriv SymmetricProductSpace.mk P).restrictScalars ℝ).comp
    (ContinuousLinearMap.pi fun k =>
      (ContinuousLinearMap.proj k : (Fin d → ℝ) →L[ℝ] ℝ).smulRight (velocity (c k) (σ k))), ?_,
    fun r => by simp [hP, torusVector, Complex.real_smul]⟩
  have hrange : Set.range (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨y, rfl⟩
  have hW : HasFDerivWithinAt
      (fun z : Fin d → ℂ => chartAt (Fin d → ℂ) (SymmetricProductSpace.mk P)
        (SymmetricProductSpace.mk fun k => (chartAt ℂ (P k)).symm (z k)))
      (quotientDeriv SymmetricProductSpace.mk P)
      (Set.range (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)))
      (fun k => chartAt ℂ (P k) (P k)) :=
    (((SymmetricProductSpace.contMDiff_mk (S := S) (d := d)) P).mdifferentiableAt
      one_ne_zero).hasMFDerivAt.2
  rw [hrange, hasFDerivWithinAt_univ] at hW
  have hin : HasFDerivAt (fun ψ : Fin d → ℝ => fun k => chartAt ℂ (P k) (c k (Circle.exp (ψ k))))
      (ContinuousLinearMap.pi fun k =>
        (ContinuousLinearMap.proj k : (Fin d → ℝ) →L[ℝ] ℝ).smulRight (velocity (c k) (σ k))) φ := by
    refine hasFDerivAt_pi.2 fun k => ?_
    refine ((hasDerivAt_velocity (hc.contMDiff k) (φ k)).hasFDerivAt.comp φ
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin d => ℝ) k φ)).congr_fderiv ?_
    ext x
    simp [hσ]
  refine ((hW.restrictScalars ℝ).comp φ hin).congr_of_eventuallyEq ?_
  have hev : ∀ᶠ ψ in 𝓝 φ, ∀ k, c k (Circle.exp (ψ k)) ∈ (chartAt ℂ (P k)).source :=
    eventually_all.2 fun k => ((hc.continuous k).comp (Circle.exp.continuous.comp
      (continuous_apply k))).continuousAt.preimage_mem_nhds
        ((chartAt ℂ (P k)).open_source.mem_nhds (mem_chart_source ℂ _))
  filter_upwards [hev] with ψ hψ
  simp only [Function.comp_apply, torusPoint]
  refine congrArg _ (congrArg _ (funext fun k => ?_))
  exact ((chartAt ℂ (P k)).left_inv (hψ k)).symm

/-- The map of the velocities is linear over the complex numbers. -/
theorem torusVector_add_smul (σ : Fin d → Circle) (z : ℂ) (v w : Fin d → ℂ) :
    torusVector SymmetricProductSpace.mk c σ (z • v + w) =
      z • torusVector SymmetricProductSpace.mk c σ v +
        torusVector SymmetricProductSpace.mk c σ w := by
  simp only [torusVector, ← map_smul, ← map_add]
  congr 1
  funext k
  simp [add_mul, mul_assoc]

include hc in
/-- Read in a chart, the map of the velocities is the complexified derivative of the
parametrisation. -/
theorem trivializationAt_torusVector {x₀ : SymmetricProductSpace S d} {φ : Fin d → ℝ}
    (hx : torusPoint c φ ∈ (chartAt (Fin d → ℂ) x₀).source) (w : Fin d → ℂ) :
    (trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) x₀
      (⟨torusPoint c φ, torusVector SymmetricProductSpace.mk c (fun k => Circle.exp (φ k)) w⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))).2 =
      fderiv ℝ (fun ψ => chartAt (Fin d → ℂ) x₀ (torusPoint c ψ)) φ (fun k => (w k).re) +
        Complex.I • fderiv ℝ (fun ψ => chartAt (Fin d → ℂ) x₀ (torusPoint c ψ)) φ
          (fun k => (w k).im) := by
  have hd := ComplexStructurePath.differentiableAt_chartAt_comp_symm (E := Fin d → ℂ) hx
  set x := torusPoint c φ
  have hL : ∀ v, (trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) x₀
      (⟨x, v⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))).2 =
      fderiv ℂ (chartAt (Fin d → ℂ) x₀ ∘ (chartAt (Fin d → ℂ) x).symm)
        (chartAt (Fin d → ℂ) x x) v := fun v => by
    rw [TangentBundle.trivializationAt_apply]
    simp only [OpenPartialHomeomorph.extend, modelWithCornersSelf_coe, Set.range_id,
      fderivWithin_univ]
    change fderiv ℝ (chartAt (Fin d → ℂ) x₀ ∘ (chartAt (Fin d → ℂ) x).symm)
      (chartAt (Fin d → ℂ) x x) v = _
    rw [hd.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars']
  obtain ⟨A, hA, hAv⟩ := exists_hasFDerivAt_torusPoint hc φ
  have hG : HasFDerivAt (fun ψ => chartAt (Fin d → ℂ) x₀ (torusPoint c ψ))
      (((fderiv ℂ (chartAt (Fin d → ℂ) x₀ ∘ (chartAt (Fin d → ℂ) x).symm)
        (chartAt (Fin d → ℂ) x x)).restrictScalars ℝ).comp A) φ := by
    refine ((hd.hasFDerivAt.restrictScalars ℝ).comp φ hA).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_torusPoint hc).continuousAt.preimage_mem_nhds
      ((chartAt (Fin d → ℂ) x).open_source.mem_nhds (mem_chart_source _ x))] with ψ hψ
    exact congrArg _ ((chartAt (Fin d → ℂ) x).left_inv hψ).symm
  rw [hG.fderiv]
  refine (hL _).trans ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', hAv,
    ← map_smul, ← map_add]
  congr 1
  have hw : w = Complex.I • (fun k => ((w k).im : ℂ)) + fun k => ((w k).re : ℂ) := by
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [← Complex.re_add_im (w k)]
    ring
  conv_lhs => rw [hw]
  rw [torusVector_add_smul, add_comm]

include hc hcs in
/-- **The tangent space of the torus.** It is the real span of the images of the velocities. -/
theorem tangentVectors_torus (σ : Fin d → Circle) :
    tangentVectors (torus (range ∘ c)) (SymmetricProductSpace.mk fun k => c k (σ k)) =
      range fun r : Fin d → ℝ => torusVector SymmetricProductSpace.mk c σ fun k => (r k : ℂ) := by
  have := SmoothEmbedding.isManifold_real S
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  ext v
  constructor
  · rintro ⟨γ, hγ, hmem, h0, rfl⟩
    set L : ℝ →L[ℝ] (Fin d → ℂ) := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) γ 0 with hL
    have h1 : HasFDerivWithinAt (fun t => chartAt (Fin d → ℂ) (γ 0) (γ t))
        L
        (range (𝓘(ℝ, ℝ) : ℝ → ℝ)) 0 :=
      ((hγ 0).mdifferentiableAt (by simp)).hasMFDerivAt.2
    rw [modelWithCornersSelf_coe, range_id] at h1
    replace h1 := hasFDerivWithinAt_univ.1 h1
    obtain ⟨r, hr⟩ := exists_torusVector_eq (w := L 1)
      SymmetricProductSpace.contMDiff_mk SymmetricProductSpace.mk_eq_mk_iff
      (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp) hc h0.symm
      hγ.continuous.continuousAt (Eventually.of_forall fun t => hmem (mem_range_self t))
      h1.hasDerivAt
    exact ⟨r, hr⟩
  · rintro ⟨r, rfl⟩
    choose φ hφ using fun k => Circle.exp_surjective (σ k)
    obtain ⟨A, hA, hAv⟩ := exists_hasFDerivAt_torusPoint hc φ
    have hσ : (fun k => Circle.exp (φ k)) = σ := funext hφ
    have hline : ContDiff ℝ ∞ fun t : ℝ => φ + t • r :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    refine ⟨fun t => torusPoint c (φ + t • r), fun t => ?_, ?_, ?_, ?_⟩
    · rw [contMDiffAt_iff]
      refine ⟨((continuous_torusPoint hc).comp hline.continuous).continuousAt, ?_⟩
      refine ContDiffAt.contDiffWithinAt ?_
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
        Function.comp_id, id_eq]
      show ContDiffAt ℝ ∞ (fun u : ℝ =>
        chartAt (Fin d → ℂ) (torusPoint c (φ + t • r)) (torusPoint c (φ + u • r))) t
      exact ContDiffAt.comp (f := fun u : ℝ => φ + u • r)
        (g := fun ψ => chartAt (Fin d → ℂ) (torusPoint c (φ + t • r)) (torusPoint c ψ)) t
        ((contDiffOn_chartAt_torusPoint hc hcs (torusPoint c (φ + t • r))).contDiffAt
        (((chartAt (Fin d → ℂ) (torusPoint c (φ + t • r))).open_source.preimage
          (continuous_torusPoint hc)).mem_nhds
            (mem_chart_source (Fin d → ℂ) (torusPoint c (φ + t • r))))) hline.contDiffAt
    · rintro _ ⟨t, rfl⟩
      exact ⟨_, fun k => ⟨_, rfl⟩, rfl⟩
    · simp only [zero_smul, add_zero, torusPoint, hφ]
    · have hl : HasDerivAt (fun t : ℝ => φ + t • r) r 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const r).const_add φ
      have h2 := hA.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
      have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) (fun t : ℝ => torusPoint c (φ + t • r)) 0
          (ContinuousLinearMap.toSpanSingleton ℝ (A r)) := by
        refine ⟨((continuous_torusPoint hc).comp hline.continuous).continuousAt, ?_⟩
        simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
          PartialEquiv.refl_coe, Function.comp_id, id_eq, zero_smul, add_zero]
        exact h2.hasFDerivAt.hasFDerivWithinAt
      rw [h3.mfderiv]
      exact (one_smul ℝ (A r)).trans ((hAv r).trans (by rw [hσ]))

include hc hcs in
/-- Near a point of the torus its angles extend to smooth functions of the chart at the point. -/
theorem exists_smooth_angles {x₀ : SymmetricProductSpace S d} (hmem : x₀ ∈ torus (range ∘ c)) :
    ∃ (V : Set (Fin d → ℂ)) (θ : (Fin d → ℂ) → Fin d → ℝ), IsOpen V ∧
      chartAt (Fin d → ℂ) x₀ x₀ ∈ V ∧ ContDiffOn ℝ ∞ θ V ∧
      ∀ z ∈ torus (range ∘ c), z ∈ (chartAt (Fin d → ℂ) x₀).source →
        chartAt (Fin d → ℂ) x₀ z ∈ V → torusPoint c (θ (chartAt (Fin d → ℂ) x₀ z)) = z := by
  obtain ⟨σ₀, hσ₀⟩ := exists_param_of_mem_torus hmem
  choose φ₀ hφ₀ using fun k => Circle.exp_surjective (σ₀ k)
  have hx₀ : torusPoint c φ₀ = x₀ := by
    simp only [torusPoint, hφ₀]
    exact hσ₀
  obtain ⟨A, hA, hAv⟩ := exists_hasFDerivAt_torusPoint hc φ₀
  rw [hx₀] at hA
  set χ := chartAt (Fin d → ℂ) x₀ with hχ
  -- complex coordinates in which the torus is real
  set G : (Fin d → ℝ) → Fin d → ℂ := fun ψ => χ (torusPoint c ψ) with hG
  let re : (Fin d → ℂ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun k => Complex.reCLM.comp (ContinuousLinearMap.proj k)
  let im : (Fin d → ℂ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun k => Complex.imCLM.comp (ContinuousLinearMap.proj k)
  set U := re ⁻¹' (torusPoint c ⁻¹' χ.source) with hU
  have hUo : IsOpen U :=
    (χ.open_source.preimage (continuous_torusPoint hc)).preimage re.continuous
  let z₀ : Fin d → ℂ := fun k => (φ₀ k : ℂ)
  have hre : ∀ ψ : Fin d → ℝ, re (fun k => (ψ k : ℂ)) = ψ := fun ψ => by
    funext k
    simp [re]
  have hz₀ : z₀ ∈ U := by
    show torusPoint c (re z₀) ∈ χ.source
    rw [hre, hx₀]
    exact mem_chart_source (Fin d → ℂ) x₀
  set B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := Complex.I • A.comp im with hB
  set F : (Fin d → ℂ) → Fin d → ℂ := fun z => G (re z) + B z with hF
  have hFs : ContDiffOn ℝ ∞ F U :=
    ((contDiffOn_chartAt_torusPoint hc hcs x₀).comp re.contDiff.contDiffOn fun z hz => hz).add
      B.contDiff.contDiffOn
  have hFd : fderiv ℝ F z₀ = A.comp re + B :=
    ((((hre φ₀).symm ▸ hA : HasFDerivAt G A (re z₀)).comp z₀ re.hasFDerivAt).add
      B.hasFDerivAt).fderiv
  have hinj : Function.Injective (fderiv ℝ F z₀) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [hFd] at hv
    simp only [add_apply, ContinuousLinearMap.comp_apply, hB,
      FunLike.coe_smul, Pi.smul_apply, hAv] at hv
    have key : torusVector SymmetricProductSpace.mk c (fun k => Circle.exp (φ₀ k)) v = 0 := by
      rw [← hv, add_comm, ← torusVector_add_smul]
      congr 1
      funext k
      simp only [re, im, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.reCLM_apply,
        Complex.imCLM_apply]
      conv_lhs => rw [← Complex.re_add_im (v k)]
      ring
    exact torusVector_injective (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp) hc _
      (key.trans (by simp [torusVector, ← Pi.zero_def]))
  obtain ⟨H, hH₀, -, hHF, -, hHs⟩ := TorusChart.exists_localDiffeo hUo hz₀ hFs hinj
  -- continuous angles on the torus, near the point
  have hemb := isClosedEmbedding_torusParam hc
  have hσc : ContinuousWithinAt (torusParam c) (torus (range ∘ c)) x₀ := by
    rw [hemb.isInducing.continuousWithinAt_iff]
    refine continuousWithinAt_id.congr (fun z hz => ?_) ?_
    · obtain ⟨σ, hσ⟩ := exists_param_of_mem_torus hz
      simp only [Function.comp_apply, ← hσ, torusParam_apply hc, id_eq]
    · simp only [Function.comp_apply, ← hσ₀, torusParam_apply hc, id_eq]
  set θ₁ : SymmetricProductSpace S d → Fin d → ℝ := fun z k =>
    φ₀ k + Complex.arg ((torusParam c z k / Circle.exp (φ₀ k) : Circle) : ℂ) with hθ₁
  have hσ₀' : torusParam c x₀ = σ₀ := hσ₀ ▸ torusParam_apply hc σ₀
  have hθ₁c : ContinuousWithinAt (fun z k => (θ₁ z k : ℂ)) (torus (range ∘ c)) x₀ := by
    refine continuousWithinAt_pi.2 fun k =>
      Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_const.add ?_)
    refine ContinuousAt.comp_continuousWithinAt (g := fun z : Circle => Complex.arg (z : ℂ))
      (f := fun z => torusParam c z k / Circle.exp (φ₀ k)) ?_ ?_
    · rw [hσ₀', hφ₀, div_self']
      exact ContinuousAt.comp (g := Complex.arg) (f := fun z : Circle => (z : ℂ))
        (Complex.continuousAt_arg (by simp [Complex.one_mem_slitPlane]))
        continuous_subtype_val.continuousAt
    · exact (continuous_id.div' continuous_const).continuousAt.comp_continuousWithinAt
        ((continuous_apply k).continuousAt.comp_continuousWithinAt hσc)
  obtain ⟨O, hO, hx₀O, hOH⟩ := mem_nhdsWithin.1 (hθ₁c.preimage_mem_nhdsWithin
    (H.open_source.mem_nhds (show (fun k => (θ₁ x₀ k : ℂ)) ∈ H.source by
      have : θ₁ x₀ = φ₀ := by
        funext k
        simp [hθ₁, hσ₀', hφ₀]
      rw [this]
      exact hH₀)))
  refine ⟨χ '' (χ.source ∩ O) ∩ H.target, fun y => re (H.symm y),
    (χ.isOpen_image_of_subset_source (χ.open_source.inter hO) inter_subset_left).inter
      H.open_target, ⟨⟨x₀, ⟨mem_chart_source _ x₀, hx₀O⟩, rfl⟩, ?_⟩,
    re.contDiff.comp_contDiffOn (hHs.mono inter_subset_right), fun z hzt hzs hzV => ?_⟩
  · have : H z₀ = χ x₀ := by
      rw [hHF, hF]
      have h2 : im z₀ = 0 := by
        funext k
        simp [im, z₀]
      simp [hre φ₀, z₀, hG, hx₀, hB, h2]
    rw [← this]
    exact H.map_source hH₀
  · obtain ⟨⟨z', ⟨hz's, hz'O⟩, hzz'⟩, -⟩ := hzV
    obtain rfl : z' = z := χ.injOn hz's hzs hzz'
    have hθH : (fun k => (θ₁ z' k : ℂ)) ∈ H.source := hOH ⟨hz'O, hzt⟩
    have hp : torusPoint c (θ₁ z') = z' := by
      obtain ⟨σ, hσ⟩ := exists_param_of_mem_torus hzt
      rw [torusPoint]
      simp only [hθ₁, Circle.exp_add, Circle.exp_arg, mul_div_cancel]
      rw [← hσ, torusParam_apply hc]
    have hval : H (fun k => (θ₁ z' k : ℂ)) = χ z' := by
      rw [hHF, hF]
      have h2 : im (fun k => (θ₁ z' k : ℂ)) = 0 := by
        funext k
        simp [im]
      simp [hre (θ₁ z'), hG, hp, hB, h2]
    show torusPoint c (re (H.symm (χ z'))) = z'
    rw [← hval, H.left_inv hθH, hre, hp]

include hc hcs in
/-- **The frame extends smoothly.** With smooth coefficients it is, in the chart at a point of the
torus, the restriction of a smooth field of real linear maps. -/
theorem extendsLocallyAlong_torusFrame {M : (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ fun φ : Fin d → ℝ => M (fun k => Circle.exp (φ k)) i j) :
    ExtendsLocallyAlong (d := d) (torus (range ∘ c))
      (fun x => torusFrame c (torusParam c x) (M (torusParam c x))) := by
  intro x₀ hx₀
  obtain ⟨V, θ, hV, hx₀V, hθ, hθp⟩ := exists_smooth_angles hc hcs hx₀
  set χ := chartAt (Fin d → ℂ) x₀
  set P := torusPoint c ⁻¹' χ.source with hP
  have hPo : IsOpen P := χ.open_source.preimage (continuous_torusPoint hc)
  set G : (Fin d → ℝ) → Fin d → ℂ := fun ψ => χ (torusPoint c ψ)
  have hGs : ContDiffOn ℝ ∞ (fderiv ℝ G) P :=
    (contDiffOn_chartAt_torusPoint hc hcs x₀).fderiv_of_isOpen hPo (by simp)
  set W := V ∩ θ ⁻¹' P
  have hW : IsOpen W := hθ.continuousOn.isOpen_inter_preimage hV hPo
  let part : (ℂ →L[ℝ] ℝ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℝ) := fun L =>
    ContinuousLinearMap.pi fun k => L.comp (ContinuousLinearMap.proj k)
  let N : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun y =>
    (LinearMap.toContinuousLinearMap (Matrix.toLin'
      ((M fun k => Circle.exp (θ y k)).map fun r : ℝ => (r : ℂ)))).restrictScalars ℝ
  refine ⟨χ.source ∩ χ ⁻¹' W, χ.continuousOn.isOpen_inter_preimage χ.open_source hW,
    ⟨mem_chart_source _ x₀, hx₀V, ?_⟩, by rw [extChartAt_source]; exact inter_subset_left,
    fun y => (fderiv ℝ G (θ y)).comp ((part Complex.reCLM).comp (N y)) +
      Complex.I • (fderiv ℝ G (θ y)).comp ((part Complex.imCLM).comp (N y)), ?_, fun z hz => ?_⟩
  · show torusPoint c (θ (χ x₀)) ∈ χ.source
    rw [hθp x₀ hx₀ (mem_chart_source _ x₀) hx₀V]
    exact mem_chart_source _ x₀
  · refine ContDiffOn.mono (t := extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ ''
      (χ.source ∩ χ ⁻¹' W)) ?_ Subset.rfl
    refine ContDiffOn.mono (s := W) (contDiffOn_clm_apply.2 fun v => ?_) ?_
    · have hG' : ContDiffOn ℝ ∞ (fun y => fderiv ℝ G (θ y)) W :=
        hGs.comp (hθ.mono inter_subset_left) fun y hy => hy.2
      have hN : ContDiffOn ℝ ∞ (fun y => N y v) W := contDiffOn_pi.2 fun i => by
        simp only [N, ContinuousLinearMap.coe_restrictScalars',
          LinearMap.coe_toContinuousLinearMap',
          Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
        exact ContDiffOn.sum fun j _ => (Complex.ofRealCLM.contDiff.comp_contDiffOn
          ((hM i j).comp_contDiffOn (hθ.mono inter_subset_left))).mul contDiffOn_const
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply]
      exact (hG'.clm_apply ((part Complex.reCLM).contDiff.comp_contDiffOn hN)).add
        ((hG'.clm_apply ((part Complex.imCLM).contDiff.comp_contDiffOn hN)).const_smul Complex.I)
    · rintro _ ⟨y, hy, rfl⟩
      exact hy.2
  · obtain ⟨hzt, hzs, hzV, -⟩ := hz
    have htp := hθp z hzt hzs hzV
    have hpar : torusParam c z = fun k => Circle.exp (θ (χ z) k) := by
      conv_lhs => rw [← htp]
      exact torusParam_apply hc _
    refine ContinuousLinearMap.ext fun v => ?_
    have := trivializationAt_torusVector hc (x₀ := x₀) (φ := θ (χ z)) (by rw [htp]; exact hzs)
      (N (χ z) v)
    rw [htp] at this
    refine Eq.trans ?_ this
    show mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀) z
      (torusFrame c (torusParam c z) (M (torusParam c z)) v) = _
    rw [torusFrame_apply, hpar]
    exact (trivializationAt_snd_eq (by rwa [extChartAt_source]) _).symm

include hc hcs in
/-- **The frame is smooth.** With smooth coefficients it is smooth along smooth curves. -/
theorem contMDiffOn_torusFrame {M : (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ fun φ : Fin d → ℝ => M (fun k => Circle.exp (φ k)) i j)
    {γ : ℝ → SymmetricProductSpace S d} {s : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ γ s) (hmem : MapsTo γ s (torus (range ∘ c)))
    (v : Fin d → ℂ) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun t => (⟨γ t, torusFrame c (torusParam c (γ t)) (M (torusParam c (γ t))) v⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) s := by
  intro t₀ ht₀
  obtain ⟨O, hO, hx₀O, hOs, f, hf, hfz⟩ :=
    extendsLocallyAlong_torusFrame hc hcs hM _ (hmem ht₀)
  have hOs' : O ⊆ (chartAt (Fin d → ℂ) (γ t₀)).source := by rwa [extChartAt_source] at hOs
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨hγ t₀ ht₀, contMDiffWithinAt_iff_contDiffWithinAt.2 ?_⟩
  set χ := chartAt (Fin d → ℂ) (γ t₀)
  have hopen : IsOpen (χ '' O) := χ.isOpen_image_of_subset_source hO hOs'
  have h1 : ContDiffWithinAt ℝ ∞ (fun t => χ (γ t)) s t₀ :=
    contMDiffWithinAt_iff_contDiffWithinAt.1
      ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, Fin d → ℂ))
        (IsManifold.chart_mem_maximalAtlas (γ t₀))
        (mem_chart_source (Fin d → ℂ) (γ t₀))).comp_contMDiffWithinAt t₀ (hγ t₀ ht₀))
  refine ((((show ContDiffOn ℝ ∞ f (χ '' O) from hf).contDiffAt
    (hopen.mem_nhds ⟨γ t₀, hx₀O, rfl⟩)).comp_contDiffWithinAt t₀ h1).clm_apply
      (contDiffWithinAt_const (c := v))).congr_of_eventuallyEq_of_mem ?_ ht₀
  filter_upwards [(hγ.continuousOn t₀ ht₀).preimage_mem_nhdsWithin (hO.mem_nhds hx₀O),
    self_mem_nhdsWithin] with t htO hts
  show (trivializationAt _ _ _ _).2 = _
  rw [trivializationAt_snd_eq (hOs htO)]
  exact congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L v) (hfz _ ⟨hmem hts, htO⟩)

include hc in
/-- With invertible coefficients the frame is bijective. -/
theorem bijective_torusFrame (σ : Fin d → Circle) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.det ≠ 0) : Function.Bijective (torusFrame c σ A) := by
  have hinj : Function.Injective (torusFrame c σ A) := fun v w h => by
    rw [torusFrame_apply, torusFrame_apply] at h
    refine Matrix.mulVec_injective_of_isUnit ?_
      (torusVector_injective (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp) hc _ h)
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      show (A.map fun r : ℝ => (r : ℂ)).det = (A.det : ℂ) from
        (Complex.ofRealHom.map_det A).symm]
    exact_mod_cast hA
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (torusFrame c σ A).toLinearMap) hinj⟩

include hc hcs in
/-- With invertible coefficients the real vectors go onto the tangent space of the torus. -/
theorem image_torusFrame {M : (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ σ, (M σ).det ≠ 0) {x : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ c)) :
    torusFrame c (torusParam c x) (M (torusParam c x)) '' realVectors d =
      tangentVectors (torus (range ∘ c)) x := by
  obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hx
  rw [torusParam_apply hc, tangentVectors_torus hc hcs]
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(M σ).mulVec fun k => (v k).re, ?_⟩
    dsimp only
    rw [torusFrame_apply, ← mulVec_ofReal]
    congr 2
    funext k
    exact Complex.ext (by simp) (by simp [hv k])
  · rintro ⟨r, rfl⟩
    refine ⟨fun k => ((((M σ)⁻¹).mulVec r k : ℝ) : ℂ), fun k => by simp, ?_⟩
    rw [torusFrame_apply, mulVec_ofReal, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hM σ)), Matrix.one_mulVec]

end Torus

/-- At a common point of two crossing tori, matrices of positive determinant make the two frames
differ by a rotation with no angle a multiple of `π`. -/
theorem exists_crossing_matrices {a b : Fin d → Circle → S}
    (hab : Crosses a b) {σa σb : Fin d → Circle}
    (he : SymmetricProductSpace.mk (fun k => a k (σa k)) =
      SymmetricProductSpace.mk fun k => b k (σb k)) :
    ∃ (φ : Fin d → ℝ) (A B : Matrix (Fin d) (Fin d) ℝ), IsGeneric φ ∧ 0 < A.det ∧ 0 < B.det ∧
      ∀ v, torusFrame a σa A v = torusFrame b σb B (TR.endRotation φ 1 v) := by
  classical
  set P : Fin d → S := fun j => a j (σa j) with hP
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff P fun j => b j (σb j)).1 he
  set va : Fin d → ℂ := fun k => velocity (a k) (σa k) with hva
  set vb : Fin d → ℂ := fun k => velocity (b (π.symm k)) (σb (π.symm k)) with hvb
  have hcross : ∀ k, a k (σa k) = b (π.symm k) (σb (π.symm k)) := fun k => by
    simpa using (congrFun hπ (π.symm k)).symm
  have him : ∀ k, (va k / vb k).im ≠ 0 := fun k =>
    (Index.im_div_ne_zero (hab k _ _ _ (hcross k))).1
  choose r hr0 hr using fun k => exists_exp_lineAngle_mul (him k)
  -- signs that make the permutation even
  obtain ⟨ε, hε1, hε⟩ : ∃ ε : Fin d → ℝ, (∀ k, ε k = 1 ∨ ε k = -1) ∧
      0 < ((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ k, ε k := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
    · exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp [h]⟩
    · have : Nonempty (Fin d) := by
        by_contra hd
        rw [not_nonempty_iff] at hd
        rw [Subsingleton.elim π 1, Equiv.Perm.sign_one] at h
        exact absurd h (by decide)
      obtain ⟨k₀⟩ := this
      refine ⟨Function.update (fun _ => 1) k₀ (-1), fun k => ?_, ?_⟩
      · by_cases hk : k = k₀ <;> simp [Function.update, hk]
      · rw [Finset.prod_update_of_mem (Finset.mem_univ _)]
        simp [h]
  set m : Fin d → ℝ := fun k => |ε k * r k| with hm
  set φ : Fin d → ℝ := fun k =>
    lineAngle (vb k) (va k) + if 0 < ε k * r k then 0 else Real.pi with hφ
  have hne : ∀ k, ε k * r k ≠ 0 := fun k =>
    mul_ne_zero (by rcases hε1 k with h | h <;> rw [h] <;> norm_num) (hr0 k)
  refine ⟨φ, Matrix.diagonal m,
    ((Matrix.diagonal ε).submatrix π id), fun k n h => ?_, ?_, ?_, fun v => ?_⟩
  · obtain ⟨h0, h1⟩ := Index.lineAngle_mem_Ioo (him k)
    have hpi := Real.pi_pos
    simp only [hφ] at h
    rcases lt_trichotomy n 1 with hn | hn | hn
    · have : (n : ℝ) ≤ 0 := by exact_mod_cast Int.le_sub_one_of_lt hn
      split_ifs at h <;> nlinarith
    · subst hn
      split_ifs at h <;> push_cast at h <;> linarith
    · have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      split_ifs at h <;> nlinarith
  · rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun k _ => abs_pos.2 (hne k)
  · rw [show (Matrix.diagonal ε).submatrix π id =
        ((Matrix.diagonal ε).submatrix π id : Matrix (Fin d) (Fin d) ℝ) from rfl,
      Matrix.det_permute, Matrix.det_diagonal]
    exact hε
  · rw [torusFrame_apply, torusFrame_apply, torusVector, torusVector, hπ,
      ← quotientDeriv_comp_perm (SymmetricProductSpace.contMDiff_mk.mdifferentiable one_ne_zero)
        SymmetricProductSpace.mk_eq_mk_iff P π]
    congr 1
    funext j
    simp only [Function.comp_apply, Matrix.map_apply, Matrix.mulVec, dotProduct,
      TR.endRotation_apply, Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (π j) (fun k _ hk => by simp [Ne.symm hk]) (by simp),
      Finset.sum_eq_single (π j) (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
    simp only [if_true]
    have hj : velocity (b j) (σb j) = vb (π j) := by simp [hvb]
    rw [hj, show velocity (a (π j)) (σa (π j)) = va (π j) from rfl]
    have hexp := hr (π j)
    set k := π j
    simp only [hm, hφ, Complex.ofReal_one, mul_one]
    by_cases hpos : 0 < ε k * r k
    · rw [if_pos hpos, add_zero, abs_of_pos hpos]
      push_cast
      linear_combination (-(v k) * (ε k : ℂ)) * hexp
    · rw [if_neg hpos, abs_of_nonpos (not_lt.1 hpos)]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      linear_combination ((v k) * (ε k : ℂ)) * hexp

/-- **Framed tori.** The tori of two crossing families of smooth circles have frames that are
standard at their common points. -/
theorem exists_framedTori {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ)) :
    ∃ F : FramedTori (d := d) (torus (range ∘ a)) (torus (range ∘ b)), F.ExtendsLocally := by
  classical
  set I := torus (range ∘ a) ∩ torus (range ∘ b) with hI
  have hfin : I.Finite := finite_generators ha hb hab
  have hcr : ∀ x ∈ I, ∃ (φ : Fin d → ℝ) (A B : Matrix (Fin d) (Fin d) ℝ),
      IsGeneric φ ∧ 0 < A.det ∧ 0 < B.det ∧
      ∀ v, torusFrame a (torusParam a x) A v =
        torusFrame b (torusParam b x) B (TR.endRotation φ 1 v) := fun x hx => by
    obtain ⟨σa, hσa⟩ := exists_param_of_mem_torus hx.1
    obtain ⟨σb, hσb⟩ := exists_param_of_mem_torus hx.2
    rw [← hσa, torusParam_apply ha, hσa, ← hσb, torusParam_apply hb]
    exact exists_crossing_matrices hab (hσa.trans hσb.symm)
  choose φ A B hgen hA hB hrot using hcr
  have hfield : ∀ (c : Fin d → Circle → S), IsCurveFamily c → I ⊆ torus (range ∘ c) →
      ∀ (C : ∀ x ∈ I, Matrix (Fin d) (Fin d) ℝ), (∀ x hx, 0 < (C x hx).det) →
      ∃ M : (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ,
        (∀ i j, ContDiff ℝ ∞ fun φ : Fin d → ℝ => M (fun k => Circle.exp (φ k)) i j) ∧
        (∀ σ, (M σ).det ≠ 0) ∧ ∀ x hx, M (torusParam c x) = C x hx := by
    intro c hc hsub C hC
    obtain ⟨M, hMs, hMd, hM⟩ := exists_matrixField (hfin.image (torusParam c))
      (fun σ => if h : SymmetricProductSpace.mk (fun k => c k (σ k)) ∈ I then C _ h else 1)
      (fun σ _ => by
        split_ifs with h
        · exact hC _ h
        · simp)
    refine ⟨M, hMs, hMd, fun x hx => ?_⟩
    obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus (hsub hx)
    rw [torusParam_apply hc]
    exact (hM σ ⟨_, hx, torusParam_apply hc σ⟩).trans (dif_pos hx)
  obtain ⟨Ma, hMas, hMad, hMa⟩ := hfield a ha inter_subset_left A hA
  obtain ⟨Mb, hMbs, hMbd, hMb⟩ := hfield b hb inter_subset_right B hB
  refine ⟨{
    frameα := fun x => torusFrame a (torusParam a x) (Ma (torusParam a x))
    frameβ := fun x => torusFrame b (torusParam b x) (Mb (torusParam b x))
    angle := fun x => if h : x ∈ I then φ x h else 0
    bijective_α := fun _ _ => bijective_torusFrame ha _ (hMad _)
    bijective_β := fun _ _ => bijective_torusFrame hb _ (hMbd _)
    image_α := fun _ hx => image_torusFrame ha has hMad hx
    image_β := fun _ hx => image_torusFrame hb hbs hMbd hx
    smooth_α := fun _ _ hγ hm v => contMDiffOn_torusFrame ha has hMas hγ hm v
    smooth_β := fun _ _ hγ hm v => contMDiffOn_torusFrame hb hbs hMbs hγ hm v
    isGeneric := fun x hx => by
      rw [dif_pos hx]
      exact hgen x hx
    rotation := fun x hx v => by
      rw [dif_pos hx, hMa x hx, hMb x hx]
      exact hrot x hx v },
    extendsLocallyAlong_torusFrame ha has hMas, extendsLocallyAlong_torusFrame hb hbs hMbs⟩

/-- The tori of a diagram with analytic data can be framed. -/
theorem exists_framedTori_of_analyticDiagram {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) :
    ∃ F : FramedTori (d := D.genus + 1 - 1) (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
      F.ExtendsLocally := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have := SmoothEmbedding.isManifold_real D.Surface
  exact exists_framedTori ha hb hab
    (fun k => (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
      D.isDiagram.complexStructure.isEmbedding D.isDiagram.complexStructure.contMDiff
      D.isDiagram.complexStructure.injective_mfderiv (fun _ => rfl)
      (D.isDiagram.lower_isSmoothEmbedding k)).1)
    fun k => (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
      D.isDiagram.complexStructure.isEmbedding D.isDiagram.complexStructure.contMDiff
      D.isDiagram.complexStructure.injective_mfderiv (fun _ => rfl)
      (D.isDiagram.upper_isSmoothEmbedding k)).1

end FloerAnalysis.Orientation
