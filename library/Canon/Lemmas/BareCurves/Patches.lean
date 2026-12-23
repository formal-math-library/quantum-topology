/-
Compact spaces with holomorphic patches are the domains of bare maps.
-/
import Canon.Lemmas.Analysis.Complex.RealLineReflection
import Canon.Lemmas.BareCurves.Double
import Canon.Lemmas.BareCurves.EquationCharts
import Canon.Lemmas.BareCurves.Linear.Turn
import Canon.Lemmas.BareCurves.Patch
import Canon.Lemmas.FurtherTheory.VectorBundleCharts
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.RiemannSurface.HalfPlaneCharts

/-!
# Curves from patches

Let a compact space be covered by open parts of the closed upper half plane on which a map to an
almost complex manifold is holomorphic and, above the real line, immersed.  A change of two such
patches is holomorphic above the real line and real on it, so by the reflection principle it is
smooth up to the boundary.  Hence the space is a Riemann surface with boundary.

## Main result

* `BareCurves.exists_bareMap_of_isPatch`: the bare map.
-/

open EuclideanHalfSpace Filter Manifold Metric Set SkeinCount SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

open Double

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- The inverse of a chart is smooth and complex linear. -/
private theorem contMDiffOn_and_mfderiv {c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
    (hc : c ∈ atlas (EuclideanHalfSpace 2) S) {κ : ℂ → S} {V : Set ℂ}
    (h : ∀ ζ ∈ V, 0 ≤ ζ.im ∧ ofComplex ζ ∈ c.target ∧ κ ζ = c.symm (ofComplex ζ)) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ κ V ∧ ∀ ζ ∈ V, V ∈ 𝓝 ζ → 0 < ζ.im →
      let d : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) κ ζ
      d 1 ≠ 0 ∧ d Complex.I = turn (d 1) := by
  let q : ℂ →L[ℝ] ℝ × ℝ := Complex.imCLM.prod (-Complex.reCLM)
  have hq (ζ : ℂ) : (⟨-(q ζ).2, (q ζ).1⟩ : ℂ) = ζ := by
    apply Complex.ext <;> simp [q]
  have h1 : EqOn κ (edgePoint c ∘ q) V := fun ζ hζ => by
    rw [(h ζ hζ).2.2, Function.comp_apply, edgePoint, hq]
  have h2 : MapsTo q V (edgeDomain c) := fun ζ hζ => ⟨(h ζ hζ).1, by
    rw [hq]
    exact (h ζ hζ).2.1⟩
  have h3 := contMDiffOn_edgePoint (IsManifold.subset_maximalAtlas (I := 𝓡∂ 2) (n := ∞) hc)
  refine ⟨(h3.comp q.contMDiff.contMDiffOn h2).congr h1, fun ζ hζ hV h0 => ?_⟩
  have h4 := edgeDomain_mem_nhds (h2 hζ) h0
  obtain ⟨x, y, hxy, h5⟩ := exists_mfderiv_edgePoint hc (h2 hζ) h0
  have h6 := (((h3.contMDiffAt h4).mdifferentiableAt (by simp)).hasMFDerivAt.comp ζ
    q.hasMFDerivAt).congr_of_eventuallyEq (h1.eventuallyEq_of_mem hV)
  have h7 (w : ℂ) : mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) κ ζ w =
      edgeVector (x * w.im + y * w.re, y * w.im - x * w.re) := by
    rw [h6.mfderiv]
    refine (h5 (q w)).trans (congrArg edgeVector ?_)
    simp [q, sub_eq_add_neg]
  simp only [edgeVector_apply] at h7
  refine ⟨fun h8 => hxy ?_, ?_⟩
  · have h9 := (h7 1).symm.trans h8
    have h10 : y = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h9
    have h11 : x = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h9
    rw [h10, h11]
    simp
  · refine (h7 _).trans ((?_ : _ = turn _).trans (congrArg turn (h7 1).symm))
    ext k
    fin_cases k <;> simp [turn]

/-- The equation at interior points gives the equation on the boundary. -/
private theorem turn_of_interior [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X] {J : EndoField E X}
    (hJ : IsAlmostComplexStructure J) {u : S → X} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (h : ∀ p ∈ (𝓡∂ 2).interior S, ∀ v,
      curveDeriv (E := E) u p (turn v) = structureAt J (u p) (curveDeriv u p v)) (p : S)
    (v : EuclideanSpace ℝ (Fin 2)) :
    curveDeriv (E := E) u p (turn v) = structureAt J (u p) (curveDeriv u p v) := by
  have := FurtherTheory.VectorBundleCharts.t2Space_totalSpace E
    (TangentSpace 𝓘(ℝ, E) : X → Type _)
  have h1 : ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent 0 (tangentMap (𝓡∂ 2) 𝓘(ℝ, E) u) :=
    hu.contMDiff_tangentMap (by simp)
  have h2 : ContMDiff (𝓡∂ 2).tangent (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) 0
      fun v : TangentBundle (𝓡∂ 2) S => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) (u v.1)
        (J (u v.1)) :=
    (hJ.contMDiff.of_le (by simp)).comp ((hu.of_le (by simp)).comp (Bundle.contMDiff_proj _))
  have h3 : Dense (Bundle.TotalSpace.proj ⁻¹' (𝓡∂ 2).interior S : Set (TangentBundle (𝓡∂ 2) S)) :=
    ((𝓡∂ 2).dense_interior (M := S)).preimage (FiberBundle.isOpenMap_proj _ _)
  have h4 := (h1.continuous.comp contMDiff_turn.continuous).ext_on h3
    (h2.clm_bundle_apply (b := fun v => u v.1)
      (v := fun v => mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u v.1 v.2) h1).continuous fun v hv =>
    congrArg (Bundle.TotalSpace.mk (u v.1)) (h v.1 hv v.2)
  exact Bundle.TotalSpace.mk_injective _ (congrFun h4 ⟨p, v⟩)

end Surface

/-- Above the real line the half plane near `a` is open. -/
theorem halfBall_mem_nhds {a ζ : ℂ} {ε : ℝ} (h : ζ ∈ halfBall a ε) (h0 : 0 < ζ.im) :
    halfBall a ε ∈ 𝓝 ζ :=
  mem_of_superset (((isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)).mem_nhds ⟨h0, h.2⟩)
      fun _ hw => ⟨le_of_lt hw.1, hw.2⟩

/-- A change of parameter between holomorphic immersions is holomorphic. -/
theorem differentiableAt_parameterChange [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X]
    {J : EndoField E X} (hJ : IsAlmostComplexStructure J) {g g' : ℂ → X} {τ : ℂ → ℂ} {z : ℂ}
    (hτ : ContinuousAt τ z) (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g z)
    (hg' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g' (τ z))
    (h : g' ∘ τ =ᶠ[𝓝 z] g) (hi : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g' (τ z)))
    (h1 : (show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g z Complex.I) =
      structureAt J (g z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g z (1 : ℂ)))
    (h2 : (show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g' (τ z) Complex.I) =
      structureAt J (g' (τ z)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g' (τ z) (1 : ℂ))) :
    DifferentiableAt ℂ τ z := by
  have e0 : g' (τ z) = g z := h.self_of_nhds
  let D : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g z
  let D' : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g' (τ z)
  obtain ⟨ρ, hρ⟩ := D'.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  let ρc : E →L[ℝ] ℂ := LinearMap.toContinuousLinearMap ρ
  let φ := extChartAt 𝓘(ℝ, E) (g z)
  have h3 : HasFDerivAt (φ ∘ g) D z := by
    have h := hg.hasMFDerivAt.2
    simp only [writtenInExtChartAt, mfld_simps] at h
    exact h.hasFDerivAt univ_mem
  have h4 : HasFDerivAt (φ ∘ g') D' (τ z) := by
    have h := hg'.hasMFDerivAt.2
    simp only [writtenInExtChartAt, mfld_simps] at h
    simp only [φ, ← e0]
    exact h.hasFDerivAt univ_mem
  have h5 : HasFDerivAt (ρc ∘ φ ∘ g') ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ)) (τ z) :=
    (ρc.hasFDerivAt.comp (τ z) h4).congr_fderiv (ContinuousLinearMap.ext fun v =>
      LinearMap.congr_fun hρ v)
  have h6 : HasFDerivAt ((ρc ∘ φ ∘ g') ∘ τ) (ρc.comp D) z :=
    (ρc.hasFDerivAt.comp z h3).congr_of_eventuallyEq (h.mono fun w hw =>
      congrArg (ρc ∘ φ) hw)
  have h7 : HasFDerivAt τ (ρc.comp D) z := by
    have h := hasFDerivWithinAt_of_comp_left (s := univ) (s' := univ) (h := τ) (u₀ := z)
      (by simpa using hτ.tendsto) h5.hasFDerivWithinAt h6.hasFDerivWithinAt
    exact (h.hasFDerivAt univ_mem).congr_fderiv (ContinuousLinearMap.ext fun v => rfl)
  have h8 (v : ℂ) : D' (ρc (D v)) = D v := by
    have h := (h4.comp z h7).unique (h3.congr_of_eventuallyEq (h.mono fun w hw => congrArg φ hw))
    exact DFunLike.congr_fun h v
  set j : E →L[ℝ] E := structureAt J (g z)
  have hj (v : E) : j (j v) = -v := DFunLike.congr_fun (hJ.comp_self (g z)) v
  have h1' : D Complex.I = j (D 1) := h1
  have h2' : D' Complex.I = j (D' 1) := by
    have h : D' Complex.I = structureAt J (g' (τ z)) (D' 1) := h2
    rw [h, e0]
  have h9 (w : ℂ) : D' (Complex.I * w) = j (D' w) := by
    have e1 : Complex.I * w = w.re • Complex.I - w.im • (1 : ℂ) := by
      apply Complex.ext <;> simp
    have e2 : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      apply Complex.ext <;> simp
    rw [e1, map_sub, map_smul, map_smul, h2']
    conv_rhs => rw [e2, map_add, map_smul, map_smul, h2', map_add, map_smul, map_smul, hj]
    rw [smul_neg, sub_eq_add_neg]
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h7.differentiableAt, ?_⟩
  rw [h7.fderiv, smul_eq_mul]
  refine hi ?_
  show D' (ρc (D Complex.I)) = D' (Complex.I * ρc (D 1))
  rw [h8, h9, h8, h1']

namespace IsPatch

variable {J : EndoField E X} {Z : Type} [TopologicalSpace Z] {f : Z → X} {B : Set Z} {a a' : ℂ}
  {ε ε' : ℝ} {κ κ' : ℂ → Z}

/-- The model half plane near `a`. -/
private def modelBall (a : ℂ) (ε : ℝ) : Set (EuclideanHalfSpace 2) :=
  {v | ‖toComplex v - a‖ < ε}

private theorem isOpen_modelBall : IsOpen (modelBall a ε) :=
  isOpen_lt (continuous_toComplex.sub continuous_const).norm continuous_const

/-- The model half plane near `a`, in the complex coordinate. -/
private def modelHomeomorph (a : ℂ) (ε : ℝ) : modelBall a ε ≃ₜ halfBall a ε where
  toFun v := ⟨toComplex v, v.1.2, v.2⟩
  invFun ζ := ⟨ofComplex ζ, by
    rw [modelBall, mem_ofPred_eq, toComplex_ofComplex ζ.2.1]
    exact ζ.2.2⟩
  left_inv _ := Subtype.ext (ofComplex_toComplex _)
  right_inv ζ := Subtype.ext (toComplex_ofComplex ζ.2.1)
  continuous_toFun := (continuous_toComplex.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_ofComplex.comp continuous_subtype_val).subtype_mk _

private theorem isOpenEmbedding_model (h : IsPatch J f B a ε κ) :
    IsOpenEmbedding fun v : modelBall a ε => κ (toComplex v) :=
  h.isOpenEmbedding.comp (modelHomeomorph a ε).isOpenEmbedding

/-- The chart of a patch. -/
def chart (h : IsPatch J f B a ε κ) : OpenPartialHomeomorph Z (EuclideanHalfSpace 2) :=
  (OpenPartialHomeomorph.ofContinuousOpenRestrict
    (InjOn.toPartialEquiv (fun v => κ (toComplex v)) (modelBall a ε)
      (injOn_iff_injective.2 h.isOpenEmbedding_model.injective))
    (continuousOn_iff_continuous_domRestrict.2 h.isOpenEmbedding_model.continuous)
    h.isOpenEmbedding_model.isOpenMap isOpen_modelBall).symm

/-- The chart is the inverse of the patch. -/
theorem chart_apply (h : IsPatch J f B a ε κ) {ζ : ℂ} (hζ : ζ ∈ halfBall a ε) :
    κ ζ ∈ h.chart.source ∧ h.chart (κ ζ) = ofComplex ζ := by
  have h1 : ofComplex ζ ∈ h.chart.target := by
    show ‖toComplex (ofComplex ζ) - a‖ < ε
    rw [toComplex_ofComplex hζ.1]
    exact hζ.2
  have h2 : h.chart.symm (ofComplex ζ) = κ ζ := congrArg κ (toComplex_ofComplex hζ.1)
  rw [← h2]
  exact ⟨h.chart.map_target h1, h.chart.right_inv h1⟩

/-- The centre of a patch lies in its chart. -/
theorem mem_source (h : IsPatch J f B a ε κ) {z : Z} (hz : κ a = z) : z ∈ h.chart.source :=
  hz ▸ (h.chart_apply ⟨h.im_nonneg, by simpa using h.pos⟩).1

/-- The points of a change of patches. -/
private theorem mem_change (h : IsPatch J f B a ε κ) (h' : IsPatch J f B a' ε' κ')
    {v : EuclideanHalfSpace 2} (hv : v ∈ (h.chart.symm ≫ₕ h'.chart).source) :
    toComplex v ∈ halfBall a ε ∧ toComplex (h'.chart (κ (toComplex v))) ∈ halfBall a' ε' ∧
      κ' (toComplex (h'.chart (κ (toComplex v)))) = κ (toComplex v) :=
  ⟨⟨v.2, hv.1⟩, ⟨(h'.chart (κ (toComplex v))).2, h'.chart.map_source hv.2⟩, h'.chart.left_inv hv.2⟩

/-- The changes of patches respect the real line. -/
private theorem im_change (h : IsPatch J f B a ε κ) (h' : IsPatch J f B a' ε' κ')
    {v : EuclideanHalfSpace 2} (hv : v ∈ (h.chart.symm ≫ₕ h'.chart).source) :
    (toComplex (h'.chart (κ (toComplex v)))).im = 0 ↔ (toComplex v).im = 0 := by
  obtain ⟨h1, h2, h3⟩ := h.mem_change h' hv
  rw [← h.mem_iff _ h1, ← h'.mem_iff _ h2, h3]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The changes of patches are holomorphic inside. -/
private theorem differentiableAt_change (hJ : IsAlmostComplexStructure J)
    (h : IsPatch J f B a ε κ) (h' : IsPatch J f B a' ε' κ') {z : ℂ} (hz : 0 < z.im)
    (hs : ofComplex z ∈ (h.chart.symm ≫ₕ h'.chart).source) :
    DifferentiableAt ℂ (toComplex ∘ (h'.chart ∘ h.chart.symm) ∘ ofComplex) z := by
  set τ : ℂ → ℂ := toComplex ∘ (h'.chart ∘ h.chart.symm) ∘ ofComplex
  obtain ⟨h1, h2, h3⟩ := h.mem_change h' hs
  have h4 := (h.im_change h' hs).not
  rw [toComplex_ofComplex hz.le] at h1 h2 h3 h4
  have hτz : τ z = toComplex (h'.chart (κ z)) := by
    show toComplex (h'.chart (κ (toComplex (ofComplex z)))) = _
    rw [toComplex_ofComplex hz.le]
  rw [← hτz] at h2 h3 h4
  have h5 : 0 < (τ z).im := lt_of_le_of_ne h2.1 (Ne.symm (h4.2 hz.ne'))
  have h6 := halfBall_mem_nhds h1 hz
  have h7 := halfBall_mem_nhds h2 h5
  refine differentiableAt_parameterChange hJ (g := fun ζ => f (κ ζ)) (g' := fun ζ => f (κ' ζ)) ?_
    ((h.contMDiffOn.contMDiffAt h6).mdifferentiableAt (by simp))
    ((h'.contMDiffOn.contMDiffAt h7).mdifferentiableAt (by simp)) ?_ (h'.injective _ h2 h5)
    (h.mfderiv_eq _ h1 hz) (h'.mfderiv_eq _ h2 h5)
  · exact continuous_toComplex.continuousAt.comp
      (((h.chart.symm ≫ₕ h'.chart).continuousAt hs).comp continuous_ofComplex.continuousAt)
  · filter_upwards [continuous_ofComplex.continuousAt.eventually_mem
      ((h.chart.symm ≫ₕ h'.chart).open_source.mem_nhds hs),
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with w hw hw0
    have h8 := (h.mem_change h' hw).2.2
    exact congrArg f (h8.trans (congrArg κ (toComplex_ofComplex (le_of_lt hw0))))

/-- The changes of patches extend across the real line. -/
private theorem exists_contDiffOn_change (hJ : IsAlmostComplexStructure J)
    (h : IsPatch J f B a ε κ) (h' : IsPatch J f B a' ε' κ') :
    ∃ (F : ℂ → ℂ) (U : Set ℂ), ContDiffOn ℝ ∞ F U ∧ (∀ z ∈ U, 0 ≤ z.im → 0 ≤ (F z).im) ∧
      ∀ v ∈ (h.chart.symm ≫ₕ h'.chart).source,
        toComplex v ∈ U ∧ h'.chart (κ (toComplex v)) = ofComplex (F (toComplex v)) := by
  set τ : ℂ → ℂ := toComplex ∘ (h'.chart ∘ h.chart.symm) ∘ ofComplex
  set U : Set ℂ := up ⁻¹' (h.chart.symm ≫ₕ h'.chart).source
  have hU : IsOpen U := (h.chart.symm ≫ₕ h'.chart).open_source.preimage continuous_up
  have hUv {z : ℂ} (hz : z ∈ U) (h0 : 0 ≤ z.im) :
      ofComplex z ∈ (h.chart.symm ≫ₕ h'.chart).source := up_of_nonneg h0 ▸ hz
  obtain ⟨F, h1, h2, -⟩ := RealLineReflection.exists_symmetric_extension (f := τ) hU
    (fun z hz => by rwa [mem_preimage, up_conj])
    (continuous_toComplex.comp_continuousOn ((h.chart.symm ≫ₕ h'.chart).continuousOn.comp
      continuous_ofComplex.continuousOn fun z hz => hUv hz.1 hz.2))
    (fun z hz h0 => h.differentiableAt_change hJ h' h0 (hUv hz h0.le)) fun z hz h0 => by
      have h1 := (h.im_change h' (hUv hz h0.ge)).2
      rw [toComplex_ofComplex h0.ge] at h1
      refine (congrArg (fun ζ => (toComplex (h'.chart (κ ζ))).im) ?_).trans (h1 h0)
      exact toComplex_ofComplex h0.ge
  refine ⟨F, U, (h1.contDiffOn hU).restrict_scalars ℝ, fun z hz h0 => ?_, fun v hv => ?_⟩
  · rw [h2 ⟨hz, h0⟩]
    exact ((h'.chart ∘ h.chart.symm) (ofComplex z)).2
  · have hv' : toComplex v ∈ U := by rwa [mem_preimage, up_toComplex]
    refine ⟨hv', ?_⟩
    rw [h2 ⟨hv', v.2⟩]
    show _ = ofComplex (toComplex (h'.chart (κ (toComplex (ofComplex (toComplex v))))))
    rw [ofComplex_toComplex, ofComplex_toComplex]

variable (h : ∀ z, ∃ a ε κ, IsPatch J f B a ε κ ∧ κ a = z)

/-- The atlas of the patches. -/
@[reducible]
def chartedSpace : ChartedSpace (EuclideanHalfSpace 2) Z where
  atlas := {e | ∃ (a : ℂ) (ε : ℝ) (κ : ℂ → Z) (h : IsPatch J f B a ε κ), e = h.chart}
  chartAt z := (h z).choose_spec.choose_spec.choose_spec.1.chart
  mem_chart_source z :=
    let h1 := (h z).choose_spec.choose_spec.choose_spec
    h1.1.mem_source h1.2
  chart_mem_atlas _ := ⟨_, _, _, _, rfl⟩

/-- A space with holomorphic patches is a Riemann surface with boundary. -/
theorem borderedRiemannSurface [T2Space Z] (hJ : IsAlmostComplexStructure J) :
    letI := chartedSpace h
    BorderedRiemannSurface Z := by
  let _ := chartedSpace h
  have : IsManifold (𝓡∂ 2) ∞ Z := isManifold_of_contDiffOn (𝓡∂ 2) ∞ Z <| by
    rintro e e' ⟨a, ε, κ, h, rfl⟩ ⟨a', ε', κ', h', rfl⟩
    obtain ⟨F, U, hF, h1, h2⟩ := h.exists_contDiffOn_change hJ h'
    exact ((contDiffOn_ofComplex_comp hF h1).mono fun v hv => ⟨(h2 _ hv.1).1, hv.2⟩).congr
      fun v hv => congrArg (𝓡∂ 2) (h2 _ hv.1).2
  refine ⟨?_⟩
  rintro e ⟨a, ε, κ, h, rfl⟩ e' ⟨a', ε', κ', h', rfl⟩ z hz
  exact (h.differentiableAt_change hJ h' hz.1 hz.2).differentiableWithinAt

end IsPatch

variable [FiniteDimensional ℝ E] [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **A compact space with holomorphic patches is the domain of a bare map.** -/
theorem exists_bareMap_of_isPatch {J : EndoField E X} (hJ : IsAlmostComplexStructure J) {L : Set X}
    {Z : Type} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] {f : Z → X} {B : Set Z}
    (hB : MapsTo f B L) (h : ∀ z, ∃ a ε κ, IsPatch J f B a ε κ ∧ κ a = z) :
    ∃ (v : BareMap L) (e : Z ≃ₜ v.carrier), v.toFun ∘ e = f ∧ v.IsHolomorphic (fun _ => J) ∧
      (∀ z, e z ∈ (𝓡∂ 2).boundary v.carrier ↔ z ∈ B) ∧
      ∀ a ε κ, IsPatch J f B a ε κ →
        ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (fun ζ => e (κ ζ)) (halfBall a ε) ∧
        ∀ ζ ∈ halfBall a ε, 0 < ζ.im →
          let d : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
            mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) (fun ζ => e (κ ζ)) ζ
          d 1 ≠ 0 ∧ d Complex.I = turn (d 1) := by
  let _ := IsPatch.chartedSpace h
  have hZ : BorderedRiemannSurface Z := IsPatch.borderedRiemannSurface h hJ
  have hat {a ε κ} (h' : IsPatch J f B a ε κ) : h'.chart ∈ atlas (EuclideanHalfSpace 2) Z :=
    ⟨a, ε, κ, h', rfl⟩
  -- the patches are smooth, and complex linear inside
  have hκ {a ε κ} (h' : IsPatch J f B a ε κ) := contMDiffOn_and_mfderiv (hat h') (κ := κ)
    (V := halfBall a ε) fun ζ hζ => by
      have h1 := h'.chart_apply hζ
      refine ⟨hζ.1, ?_, ?_⟩
      · rw [← h1.2]
        exact h'.chart.map_source h1.1
      · rw [← h1.2, h'.chart.left_inv h1.1]
  -- the boundary
  have hbd (z : Z) : z ∈ (𝓡∂ 2).boundary Z ↔ z ∈ B := by
    obtain ⟨a, ε, κ, h', rfl⟩ := h z
    have ha : a ∈ halfBall a ε := ⟨h'.im_nonneg, by simpa using h'.pos⟩
    have h1 := h'.chart_apply ha
    rw [← im_toComplex_eq_zero (hat h') h1.1, h1.2, toComplex_ofComplex ha.1, h'.mem_iff a ha]
  -- the map is smooth
  have hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ f := fun z => by
    obtain ⟨a, ε, κ, h', rfl⟩ := h z
    have h1 := planeEquiv.contDiff.contMDiff.comp_contMDiffOn (h'.chart.contMDiffOn_extend
      (IsManifold.subset_maximalAtlas (I := 𝓡∂ 2) (n := ∞) (hat h')))
    exact ((h'.contMDiffOn.comp h1 fun w hw => ⟨(h'.chart w).2, h'.chart.map_source hw⟩).congr
      fun w hw => congrArg f (h'.chart.left_inv hw).symm).contMDiffAt
        (h'.chart.open_source.mem_nhds (h'.mem_source rfl))
  -- the equation
  have heq := turn_of_interior hJ hf fun p hp v => by
    obtain ⟨a, ε, κ, h', rfl⟩ := h p
    have ha : a ∈ halfBall a ε := ⟨h'.im_nonneg, by simpa using h'.pos⟩
    have h0 : 0 < a.im := lt_of_le_of_ne ha.1 fun h0 => by
      have h1 := (hbd _).2 ((h'.mem_iff a ha).2 h0.symm)
      rw [← (𝓡∂ 2).compl_interior] at h1
      exact h1 hp
    have hn := halfBall_mem_nhds ha h0
    obtain ⟨h1, h2⟩ := (hκ h').2 a ha hn h0
    set d : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) κ a
    have h3 (w : ℂ) : (show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => f (κ ζ)) a w) =
        curveDeriv f (κ a) (d w) :=
      DFunLike.congr_fun (mfderiv_comp a ((hf (κ a)).mdifferentiableAt (by simp))
        (((hκ h').1.contMDiffAt hn).mdifferentiableAt (by simp))) w
    have h4 : curveDeriv f (κ a) (turn (d 1)) =
        structureAt J (f (κ a)) (curveDeriv f (κ a) (d 1)) := by
      rw [← h2]
      exact (h3 Complex.I).symm.trans ((h'.mfderiv_eq a ha h0).trans
        (congrArg (structureAt J (f (κ a))) (h3 1)))
    have h5 (w : E) : structureAt J (f (κ a)) (structureAt J (f (κ a)) w) = -w :=
      DFunLike.congr_fun (hJ.comp_self (f (κ a))) w
    obtain ⟨c, hc⟩ : ∃ c : ℂ, v = c.re • d 1 + c.im • turn (d 1) := by
      have h6 : planeEquiv (d 1) ≠ 0 := by simpa using h1
      refine ⟨planeEquiv v / planeEquiv (d 1), planeEquiv.injective ?_⟩
      rw [map_add, map_smul, map_smul, planeEquiv_turn]
      set c := planeEquiv v / planeEquiv (d 1) with hc
      rw [show planeEquiv v = c * planeEquiv (d 1) by rw [hc, div_mul_cancel₀ _ h6]]
      conv_lhs => rw [← Complex.re_add_im c]
      simp only [Complex.real_smul]
      ring
    rw [hc]
    simp only [map_add, map_smul, turn_turn, h4, h5, map_neg, smul_neg]
  -- the map is constant on no component
  have hbare (p : Z) : ∃ q ∈ connectedComponent p, f q ≠ f p := by
    obtain ⟨a, ε, κ, h', rfl⟩ := h p
    have ha : a ∈ halfBall a ε := ⟨h'.im_nonneg, by simpa using h'.pos⟩
    have h1 : IsPreconnected (halfBall a ε) := by
      have h2 : halfBall a ε = {ζ | 0 ≤ ζ.im} ∩ ball a ε :=
        Set.ext fun ζ => and_congr_right fun _ => mem_ball_iff_norm.symm
      rw [h2]
      exact ((convex_halfSpace_im_ge 0).inter (convex_ball a ε)).isPreconnected
    have h2 := (h1.image κ (hκ h').1.continuousOn).subset_connectedComponent ⟨a, ha, rfl⟩
    by_contra! hne
    have hε := h'.pos
    have hb : a + (ε / 2 : ℝ) * Complex.I ∈ halfBall a ε ∧
        0 < (a + (ε / 2 : ℝ) * Complex.I).im := by
      have h3 := h'.im_nonneg
      have h4 : (a + (ε / 2 : ℝ) * Complex.I).im = a.im + ε / 2 := by simp
      refine ⟨⟨by rw [h4]; positivity, ?_⟩, by rw [h4]; positivity⟩
      rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact half_lt_self hε
    have h3 : (fun ζ => f (κ ζ)) =ᶠ[𝓝 (a + (ε / 2 : ℝ) * Complex.I)] fun _ => f (κ a) :=
      eventually_of_mem (halfBall_mem_nhds hb.1 hb.2) fun ζ hζ => hne _ (h2 ⟨ζ, hζ, rfl⟩)
    have h4 := h'.injective _ hb.1 hb.2
    rw [h3.mfderiv_eq, mfderiv_const] at h4
    exact one_ne_zero (α := ℂ) (h4 (a₁ := (1 : ℂ)) (a₂ := (0 : ℂ)) rfl)
  have hturn : turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 (1 : ℝ) := by
    ext k
    fin_cases k <;> simp [turn]
  exact ⟨{carrier := Z
          toFun := f
          continuous_toFun := hf.continuous
          mapsTo_boundary := fun p hp => hB ((hbd p).1 hp)
          isBare := hbare}, .refl Z, rfl, ⟨hf, fun p => hturn ▸ heq p (EuclideanSpace.single 1 1)⟩,
    hbd, fun a ε κ h' => ⟨(hκ h').1, fun ζ hζ h0 =>
      (hκ h').2 ζ hζ (halfBall_mem_nhds hζ h0) h0⟩⟩

end BareCurves
