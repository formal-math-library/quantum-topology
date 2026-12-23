/-
The derivative of the equation of a structure at the section of a curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.ModelPiece
import Canon.Lemmas.BorderedFloer.Strips.Index.ModelHomotopy
import Canon.Lemmas.FloerAnalysis.TRI.RegularIndex

/-!
# The equation of a structure at the section of a curve

For the path of a model at its reference, the derivative of the equation on parameters and sections
at a small decaying section is, in the sections, the linearised operator of the model.  With the
values glued along that section it is Fredholm of the index at the centre, so the whole derivative
has finite-dimensional kernel and closed range for finitely many parameters, and where it is onto
the kernel has the dimension of that index plus the number of parameters.

## Main results

* `BorderedFloer.Strips.CurveModel.structureDeriv_comp_inr`: the operator in the sections.
* `BorderedFloer.Strips.CurveModel.exists_isFredholm_structureDeriv`: Fredholm, with its index.
* `BorderedFloer.Strips.ker_range_of_comp_inr`: kernel and range of the whole derivative.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover Function
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace BorderedFloer.Strips

/-- A map on a product with a finite-dimensional factor whose part in the other factor is
Fredholm has finite-dimensional kernel and closed range, and where it is onto its kernel has the
dimension of the index plus that of the factor. -/
theorem ker_range_of_comp_inr {Q W L : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ Q] {A : Q × W →L[ℝ] L}
    {T : W →L[ℝ] L} (h : A.comp (ContinuousLinearMap.inr ℝ Q W) = T) (hT : IsFredholm T) :
    FiniteDimensional ℝ A.ker ∧ IsClosed (range A) ∧
      (Surjective A →
        (Module.finrank ℝ A.ker : ℤ) = T.toLinearMap.index + Module.finrank ℝ Q) := by
  subst h
  have := hT.finite_ker
  have : FiniteDimensional ℝ (L ⧸ (A.comp (ContinuousLinearMap.inr ℝ Q W)).range) :=
    hT.finite_coker
  exact ⟨finiteDimensional_ker_of_comp_inr A,
    Submodule.isClosed_mono_of_finiteDimensional_quotient (t := A.range) hT.isClosed_range
      (LinearMap.range_comp_le_range _ _),
    fun hs => (finrank_ker_of_surjective A hs hT).2⟩

namespace CurveModel

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [BorderedRiemannSurface X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  (ℓ : Q →L[ℝ] M.data.Parameter)

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- At the reference the glued equation of the model is that of the path of structures there. -/
theorem gluedMap_reference (r G : Fin M.cover.size → Fin M.cover.size → Transfer 1)
    (z : M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)) :
    gluedMap r G M.lead M.zero ((p₀, z.1), z.2) =
      gluedMap r G (M.pathLead (J p₀)) (M.pathZero (J p₀)) z := by
  simp only [gluedMap, readAt_apply]
  refine congrArg _ (funext fun j => ?_)
  rw [M.lead_eq_pathLead j, M.zero_eq_pathZero j]
  rfl

/-- Fixing a factor of the parameters does not change the derivative in the other directions. -/
private theorem fderiv_fix_left {A B C F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (A × B) × C → F} {g : B × C → F} {a : A} {b : B}
    {c : C} (hg : ∀ z : B × C, f ((a, z.1), z.2) = g z) (hf : DifferentiableAt ℝ f ((a, b), c))
    (θ : C) : fderiv ℝ g (b, c) (0, θ) = fderiv ℝ f ((a, b), c) (0, θ) := by
  have hφ : HasFDerivAt (fun z : B × C => ((a, z.1), z.2))
      (((0 : B × C →L[ℝ] A).prod (ContinuousLinearMap.fst ℝ B C)).prod
        (ContinuousLinearMap.snd ℝ B C)) (b, c) :=
    ((hasFDerivAt_const a (b, c)).prodMk hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hcomp := hf.hasFDerivAt.comp (b, c) hφ
  rw [← funext hg]
  exact (congrArg (fun T : B × C →L[ℝ] F => T (0, θ)) hcomp.fderiv).trans rfl

/-- **The operator in the sections.**  For the path at the reference the derivative of the
equation in the sections at a small decaying section is the linearised operator of the model. -/
theorem structureDeriv_comp_inr [FiniteDimensional ℝ P] (hp : 2 < p) (hp' : p ≠ ⊤)
    {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hL' : M.cover.IsFrame L') (ξ : (M.cover.system hv (M.isFrame hbd hv)).sections p)
    (hξ : ∀ i, IsSmoothDecaying
      (CR.rep ((ξ : Fin M.cover.size → TR.StripSections 1 p) i)))
    (hsmall : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q‖ < M.radius)
    (hz : (M.base, ξ.1) ∈
      gluedDomain (M.cover.reading hv (M.isFrame hbd hv)) M.domain fun _ => M.radius) :
    ((0 : Q), ξ) ∈ M.structureDomain hv (M.isFrame hbd hv) ℓ ∧
      (M.structureDeriv hv (M.isFrame hbd hv) hL' hp' ℓ ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩
        ((0 : Q), ξ)).comp
          (ContinuousLinearMap.inr ℝ Q ((M.cover.system hv (M.isFrame hbd hv)).sections p)) =
      (M.cover.system hv (M.isFrame hbd hv)).operator (M.cover.system hv hL') p
        (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.cutoff hv hL') (M.operatorLead ξ.1)
        (M.operatorZero hv hbd ξ.1) := by
  have h0 : sectionIncl (M.cover.system hv (M.isFrame hbd hv)) p ℓ ((0 : Q), ξ) =
      ((0 : M.data.Parameter), ξ.1) := by
    rw [sectionIncl_apply, map_zero]
  have hdom : ((0 : Q), ξ) ∈ M.structureDomain hv (M.isFrame hbd hv) ℓ := by
    rw [structureDomain, mem_preimage, h0]
    exact ⟨hz.1.2, fun j => ⟨hz.1.2, (hz.2 j).2⟩⟩
  refine ⟨hdom, ContinuousLinearMap.ext fun θ => Subtype.ext ?_⟩
  have h1 : sectionIncl (M.cover.system hv (M.isFrame hbd hv)) p ℓ ((0 : Q), θ) =
      ((0 : M.data.Parameter), θ.1) := by
    rw [sectionIncl_apply, map_zero]
  refine (M.coe_structureDeriv (hp' := hp') hp _ hdom ((0 : Q), θ)).trans ?_
  refine (congrArg₂ (fun a b => fderiv ℝ (gluedMap (p := p)
    (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.gluing hv hL') (M.pathLead (J p₀))
    (M.pathZero (J p₀))) a b) h0 h1).trans ?_
  refine Eq.trans ?_ (M.fderiv_gluedMap_eq_modelOperator hv hbd hξ hp hp' hsmall hz hL' θ)
  exact fderiv_fix_left (fun z => M.gluedMap_reference _ _ z)
    (((contDiffOn_gluedMap hp hp' fun j => M.isSmoothStripCoeff j).contDiffAt
      ((isOpen_gluedDomain hp hp' _ M.isOpen_domain.1 _).mem_nhds hz)).differentiableAt (by simp)) _

/-- **Fredholm of the index at the centre.**  At a small decaying section, with the values glued
along it, the derivative of the equation of the reference path is in the sections a Fredholm
operator of the index at the centre (`ker_range_of_comp_inr` gives kernel and range of the whole
derivative). -/
theorem exists_isFredholm_structureDeriv [FiniteDimensional ℝ P] (hp : 2 < p) (hp' : p ≠ ⊤)
    {δ : ℝ} (hδ : M.IsChangeRadius δ)
    (ξ : (M.cover.system hv (M.isFrame hbd hv)).sections p)
    (hξ : ∀ i, IsSmoothDecaying
      (CR.rep ((ξ : Fin M.cover.size → TR.StripSections 1 p) i)))
    {c : ℝ} (hc : c < δ) (hsmall : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q‖ ≤ c)
    (hz : (M.base, ξ.1) ∈
      gluedDomain (M.cover.reading hv (M.isFrame hbd hv)) M.domain fun _ => M.radius)
    (hL₀ : M.cover.IsFrame (M.cover.valueFrame (M.cover.frameChange M.centre)
      (M.valueStructure (0 : Fin M.cover.size → TR.StripSections 1 p)))) :
    ∃ hL' : M.cover.IsFrame
        (M.cover.valueFrame (M.cover.frameChange M.centre) (M.valueStructure ξ.1)),
      ((0 : Q), ξ) ∈ M.structureDomain hv (M.isFrame hbd hv) ℓ ∧
      (M.structureDeriv hv (M.isFrame hbd hv) hL' hp' ℓ
        ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩ ((0 : Q), ξ)).comp
          (ContinuousLinearMap.inr ℝ Q _) =
        (M.cover.system hv (M.isFrame hbd hv)).operator (M.cover.system hv hL') p
          (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.cutoff hv hL') (M.operatorLead ξ.1)
          (M.operatorZero hv hbd ξ.1) ∧
      IsFredholm ((M.cover.system hv (M.isFrame hbd hv)).operator (M.cover.system hv hL') p
        (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.cutoff hv hL') (M.operatorLead ξ.1)
        (M.operatorZero hv hbd ξ.1)) ∧
      ((M.cover.system hv (M.isFrame hbd hv)).operator (M.cover.system hv hL') p
          (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.cutoff hv hL') (M.operatorLead ξ.1)
          (M.operatorZero hv hbd ξ.1)).toLinearMap.index =
        ((M.cover.system hv (M.isFrame hbd hv)).operator (M.cover.system hv hL₀) p
          (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.cutoff hv hL₀)
          (M.operatorLead (0 : Fin M.cover.size → TR.StripSections 1 p))
          (M.operatorZero hv hbd
            (0 : Fin M.cover.size → TR.StripSections 1 p))).toLinearMap.index := by
  have hlt : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q‖ < δ :=
    fun i q hq => (hsmall i q hq).trans_lt hc
  refine (M.exists_isFredholm_operator hv hbd hp hp' hδ hξ hlt hz).elim fun hL' hF => ?_
  have h3 := M.structureDeriv_comp_inr hv hbd ℓ hp hp' hL' ξ hξ
    (fun i q hq => (hlt i q hq).trans_le hδ.le_radius) hz
  exact ⟨hL', h3.1, h3.2, hF,
    M.index_operator_eq_centre hv hbd hp hp' hδ hξ hc hsmall hz hL' hL₀⟩

end CurveModel

end BorderedFloer.Strips
