/-
Existence of gradient-like vector fields of adapted Morse functions on two-dimensional bordisms.
-/
import Canon.Lemmas.Bordism.GradientLike
import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.Bordism.MorseValues
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# Existence of gradient-like vector fields

An adapted Morse function `f` on a two-dimensional bordism `W` has a gradient-like vector field
(`BordismB.IsGradientLike`) which, around every critical point, is the standard field of the
quadratic form in a Morse chart (`BordismB.IsMorseChart`).

## Method

Local fields along which the derivative of `f` is one are available everywhere off the critical
points:

* on the collars, the image of the coordinate field of the half line (`Manifold.pushField`,
  `Manifold.mfderiv_apply_mfderiv_unitField`), with the opposite sign on the out-collar;
* on the domain of a Morse chart, off its centre, the field carried by the chart to
  `BordismB.stdField` (`BordismB.chartField`, `BordismB.mfderiv_apply_chartField`);
* near any other point, a multiple of a local extension of a vector on which the differential of
  `f` does not vanish (`Manifold.exists_contMDiffOn_mfderiv_apply_eq_one`).

The conditions "the derivative of `f` is one", "equal to the collar field on a closed collar
zone" and "equal to the chart field on a closed annulus around a critical point" are convex in
each tangent space, so a partition of unity glues the local fields to a global smooth field
which satisfies them (Mathlib's `exists_contMDiffSection_forall_mem_convex_of_local`); on the
discs inside the annuli, where nothing was required of it, the glued field is then replaced by
the chart fields.  The Morse charts are taken with pairwise disjoint domains inside a level
region away from the collar zones.

## Main definitions

* `Manifold.pushField I I' c Y`: the image of a vector field under an injective map.
* `BordismB.chartField W χ ε₁ ε₂`: the field which a chart carries to `BordismB.stdField ε₁ ε₂`.
* `BordismB.restrBall χ r`: a chart restricted to the points with coordinate of norm less
  than `r`.

## Main results

* `Manifold.contMDiffOn_pushField`: the image of a smooth field under an injective local
  diffeomorphism is smooth.
* `Manifold.exists_contMDiffOn_mfderiv_apply_eq_one`: local fields with derivative one near a
  regular point of a function.
* `BordismB.IsMorseChart.restrBall`: a Morse chart restricted to a smaller disc is a Morse chart.
* `BordismB.IsMorseOn.exists_isGradientLike`: existence of a gradient-like field which is
  standard in a Morse chart around every critical point.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace Manifold

section Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

open Classical in
/-- The image of the vector field `Y` under the map `c`: at a point `c q` of the range of `c`
its value is the image of `Y q` under the differential of `c` at `q`, for a chosen `q`; off the
range of `c` it is zero.  It is meant for injective maps `c`. -/
def pushField (c : M → M') (Y : (q : M) → TangentSpace I q) (w : M') : TangentSpace I' w :=
  if h : ∃ q, c q = w then mfderiv I I' c h.choose (Y h.choose) else 0

variable {I I'}

/-- The image of a vector field under an injective map, at a point of the range. -/
theorem pushField_apply {c : M → M'} (hc : Function.Injective c)
    (Y : (q : M) → TangentSpace I q) (q : M) :
    pushField I I' c Y (c q) = mfderiv I I' c q (Y q) := by
  have h : ∃ q', c q' = c q := ⟨q, rfl⟩
  have hq : h.choose = q := hc h.choose_spec
  have h1 : pushField I I' c Y (c q) = mfderiv I I' c h.choose (Y h.choose) := dif_pos h
  rw [h1, hq]

/-- The image of a smooth vector field under an injective local diffeomorphism is a smooth
vector field on the image. -/
theorem contMDiffOn_pushField [IsManifold I ∞ M] [IsManifold I' ∞ M'] {c : M → M'}
    (hc : Function.Injective c) (hcd : IsLocalDiffeomorph I I' ∞ c)
    {Y : (q : M) → TangentSpace I q} {S : Set M} (hS : IsOpen S)
    (hY : ContMDiffOn I I.tangent ∞ (fun q => (⟨q, Y q⟩ : TangentBundle I M)) S) :
    ContMDiffOn I' I'.tangent ∞
      (fun w => (⟨w, pushField I I' c Y w⟩ : TangentBundle I' M')) (c '' S) := by
  rintro _ ⟨q₀, hq₀, rfl⟩
  obtain ⟨Φ, hΦ, hEq⟩ := hcd q₀
  set e := Φ.toOpenPartialHomeomorph with he
  have hΦ' : q₀ ∈ e.source := hΦ
  have hEq' : EqOn c e e.source := hEq
  have hT : IsOpen (e.target ∩ e.symm ⁻¹' S) := e.symm.isOpen_inter_preimage hS
  have hmem : c q₀ ∈ e.target ∩ e.symm ⁻¹' S := by
    rw [hEq' hΦ']
    exact ⟨e.map_source hΦ', by rw [mem_preimage, e.left_inv hΦ']; exact hq₀⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hinv : ContMDiffOn I' I ∞ e.symm e.target := Φ.contMDiffOn_invFun
  have hsm : ContMDiffOn I' I'.tangent ∞ (fun w => tangentMap I I' c
      (⟨e.symm w, Y (e.symm w)⟩ : TangentBundle I M)) (e.target ∩ e.symm ⁻¹' S) :=
    (hcd.contMDiff.contMDiff_tangentMap le_rfl).comp_contMDiffOn
      (hY.comp (hinv.mono inter_subset_left) fun w hw => hw.2)
  refine (hsm.contMDiffAt (hT.mem_nhds hmem)).congr_of_eventuallyEq ?_
  filter_upwards [hT.mem_nhds hmem] with w hw
  have h1 : c (e.symm w) = w := by
    rw [hEq' (e.map_target hw.1)]
    exact e.right_inv hw.1
  have h2 : ∀ q : M, (⟨c q, pushField I I' c Y (c q)⟩ : TangentBundle I' M') =
      tangentMap I I' c (⟨q, Y q⟩ : TangentBundle I M) := fun q => by
    rw [pushField_apply hc]
    rfl
  have h3 := h2 (e.symm w)
  rw [h1] at h3
  exact h3

end Push

section Regular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Near a point where the differential of a smooth real function `f` does not vanish there is
a smooth vector field along which the derivative of `f` is one. -/
theorem exists_contMDiffOn_mfderiv_apply_eq_one {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {x₀ : M} (hx₀ : mfderiv I 𝓘(ℝ, ℝ) f x₀ ≠ 0) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ Y : (x : M) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M)) U ∧
      ∀ y ∈ U, mfderiv I 𝓘(ℝ, ℝ) f y (Y y) = 1 := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : TangentSpace I x₀, mfderiv I 𝓘(ℝ, ℝ) f x₀ v₀ ≠ 0 := by
    by_contra hcon
    exact hx₀ (ContinuousLinearMap.ext fun v => not_not.1 fun hv => hcon ⟨v, hv⟩)
  set V : (x : M) → TangentSpace I x := FiberBundle.extend E v₀ with hV
  obtain ⟨s, hs, hVs⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I E v₀
  set g : M → ℝ := fun y => mfderiv I 𝓘(ℝ, ℝ) f y (V y) with hg
  have hgs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ g s :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp_contMDiffOn
      ((hf.contMDiff_tangentMap le_rfl).comp_contMDiffOn hVs)
  have hg0 : g x₀ ≠ 0 := by
    simp only [hg, hV, FiberBundle.extend_apply_self]
    exact hv₀
  have hgc : ContinuousOn g (interior s) := hgs.continuousOn.mono interior_subset
  have hU : IsOpen (interior s ∩ g ⁻¹' {0}ᶜ) :=
    hgc.isOpen_inter_preimage isOpen_interior isOpen_compl_singleton
  refine ⟨interior s ∩ g ⁻¹' {0}ᶜ, hU, ⟨mem_interior_iff_mem_nhds.2 hs, hg0⟩,
    fun y => (g y)⁻¹ • V y, ?_, ?_⟩
  · have h1 : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => (g y)⁻¹) (interior s ∩ g ⁻¹' {0}ᶜ) :=
      (hgs.mono (inter_subset_left.trans interior_subset)).inv₀ fun y hy => hy.2
    exact h1.smul_section (hVs.mono (inter_subset_left.trans interior_subset))
  · rintro y ⟨-, hy⟩
    have h1 : mfderiv I 𝓘(ℝ, ℝ) f y ((g y)⁻¹ • V y) = (g y)⁻¹ • g y := map_smul _ _ _
    rw [h1, smul_eq_mul]
    exact inv_mul_cancel₀ hy

end Regular

section Collar

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- The coordinate vector field of the half line on the product `[0, ∞) × N` is smooth. -/
theorem contMDiff_halfLine_unitField [IsManifold J ∞ N] :
    ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J).tangent ∞
      (fun q : EuclideanHalfSpace 1 × N =>
        (⟨q, ((EuclideanSpace.single 0 1, 0) : TangentSpace ((𝓡∂ 1).prod J) q)⟩ :
          TangentBundle ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × N))) := by
  have h1 : ContMDiff ((𝓡∂ 1).prod J) (𝓡∂ 1).tangent ∞
      (fun q : EuclideanHalfSpace 1 × N => (tangentBundleModelSpaceHomeomorph (𝓡∂ 1)).symm
        (q.1, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))) := by
    refine contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp ?_
    convert! (contMDiff_fst.prodMk contMDiff_const :
      ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) ∞
        (fun q : EuclideanHalfSpace 1 × N =>
          (q.1, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))))
    rw [chartedSpaceSelf_prod]
    rfl
  have h2 : ContMDiff ((𝓡∂ 1).prod J) J.tangent ∞
      (fun q : EuclideanHalfSpace 1 × N => Bundle.zeroSection F (TangentSpace J) q.2) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace J)).comp contMDiff_snd
  exact contMDiff_equivTangentBundleProd_symm.comp (h1.prodMk h2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- If a real function `f`, read through a differentiable map `c` of a product with the half
line, is the affine function `a + σ t` of the coordinate `t` of the half line, then the
derivative of `f` along the image under `c` of the coordinate field of the half line is `σ`. -/
theorem mfderiv_apply_mfderiv_unitField {c : EuclideanHalfSpace 1 × N → M} {f : M → ℝ}
    {a σ : ℝ} {q : EuclideanHalfSpace 1 × N} (hc : MDifferentiableAt ((𝓡∂ 1).prod J) I c q)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (c q))
    (hfc : f ∘ c =ᶠ[𝓝 q] fun q' => a + σ * halfLineCoord q'.1) :
    mfderiv I 𝓘(ℝ, ℝ) f (c q) (mfderiv ((𝓡∂ 1).prod J) I c q
      ((EuclideanSpace.single 0 1, 0) : TangentSpace ((𝓡∂ 1).prod J) q)) = σ := by
  have h1 : HasMFDerivAt ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) (f ∘ c) q
      ((mfderiv I 𝓘(ℝ, ℝ) f (c q)).comp (mfderiv ((𝓡∂ 1).prod J) I c q)) :=
    hf.hasMFDerivAt.comp q hc.hasMFDerivAt
  have h2 : HasMFDerivAt ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ)
      (fun q' : EuclideanHalfSpace 1 × N => a + σ * halfLineCoord q'.1) q
      ((σ • ContinuousLinearMap.id ℝ ℝ).comp
        ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) F))) := by
    have h3 : HasFDerivAt (fun t : ℝ => a + σ * t) (σ • ContinuousLinearMap.id ℝ ℝ)
        (halfLineCoord q.1) := ((hasFDerivAt_id _).const_smul σ).const_add a
    have h3' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => a + σ * t) (halfLineCoord q.1)
        (σ • ContinuousLinearMap.id ℝ ℝ) := h3.hasMFDerivAt
    have h6 : HasMFDerivAt ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ)
        (fun q' : EuclideanHalfSpace 1 × N => halfLineCoord q'.1) q
        ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) F)) :=
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasMFDerivAt.comp q.1
        (𝓡∂ 1).hasMFDerivAt).comp q (hasMFDerivAt_fst (x := q))
    have h8 := h3'.comp q h6
    exact h8
  have h4 := (h1.congr_of_eventuallyEq hfc.symm).mfderiv.symm.trans h2.mfderiv
  have h5 := DFunLike.congr_fun h4 ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (0 : F)))
  have h7 : ((σ • ContinuousLinearMap.id ℝ ℝ).comp
        ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) F)))
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (0 : F)) = σ := by
    simp
  rw [← h7]
  exact h5

end Collar

end Manifold

namespace BordismB

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}

/-- The standard field of the quadratic form `ε₁ x² + ε₂ y²` is smooth off the origin. -/
theorem contDiffOn_stdField (ε₁ ε₂ : ℝ) : ContDiffOn ℝ ∞ (stdField ε₁ ε₂) {0}ᶜ := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => ‖z‖ ^ 2 := by
    have h : (fun z : ℂ => ‖z‖ ^ 2) = fun z : ℂ => z.re ^ 2 + z.im ^ 2 := by
      funext z
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [h]
    exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  have h2 : ContDiff ℝ ∞ fun z : ℂ => ((ε₁ * z.re : ℝ) : ℂ) + ((ε₂ * z.im : ℝ) : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Complex.reCLM.contDiff)).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Complex.imCLM.contDiff)).mul
        contDiff_const)
  have h3 : ContDiffOn ℝ ∞ (fun z : ℂ => 1 / (2 * ‖z‖ ^ 2)) {0}ᶜ :=
    contDiffOn_const.div (contDiffOn_const.mul h1.contDiffOn) fun z hz => by
      have hz' : z ≠ 0 := hz
      positivity
  exact h3.smul h2.contDiffOn

/-- Along the standard field the quadratic form `ε₁ x² + ε₂ y²` with signs `ε₁, ε₂ = ± 1`
increases at unit speed. -/
theorem two_mul_re_stdField_add {ε₁ ε₂ : ℝ} (h₁ : ε₁ = 1 ∨ ε₁ = -1) (h₂ : ε₂ = 1 ∨ ε₂ = -1)
    {z : ℂ} (hz : z ≠ 0) :
    2 * ε₁ * z.re * (stdField ε₁ ε₂ z).re + 2 * ε₂ * z.im * (stdField ε₁ ε₂ z).im = 1 := by
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hpos : (0 : ℝ) < z.re ^ 2 + z.im ^ 2 := by
    rw [← hn]
    positivity
  have e₁ : ε₁ ^ 2 = 1 := by rcases h₁ with h | h <;> rw [h] <;> norm_num
  have e₂ : ε₂ ^ 2 = 1 := by rcases h₂ with h | h <;> rw [h] <;> norm_num
  simp only [stdField, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, hn]
  field_simp
  nlinarith [e₁, e₂]

/-- The vector field which the chart `χ` carries to the standard field of the quadratic form
`ε₁ x² + ε₂ y²`: at `x` it is the image of `BordismB.stdField ε₁ ε₂ (χ x)` under the differential
of the inverse of `χ` at `χ x`.  It is meant for the points of the source of `χ`. -/
def chartField (W : BordismB M N) (χ : OpenPartialHomeomorph W.carrier ℂ) (ε₁ ε₂ : ℝ)
    (x : W.carrier) : TangentSpace (𝓡∂ 2) x :=
  mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) χ.symm (χ x) (stdField ε₁ ε₂ (χ x) : TangentSpace 𝓘(ℝ, ℂ) (χ x))

/-- The chart field at the point with coordinate `z`. -/
theorem chartField_symm_apply (χ : OpenPartialHomeomorph W.carrier ℂ) (ε₁ ε₂ : ℝ) {z : ℂ}
    (hz : z ∈ χ.target) :
    chartField W χ ε₁ ε₂ (χ.symm z) = mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) χ.symm z
      (stdField ε₁ ε₂ z : TangentSpace 𝓘(ℝ, ℂ) z) := by
  rw [chartField, χ.right_inv hz]

/-- The chart field of a smooth chart is smooth on the source of the chart, off the point sent
to the origin. -/
theorem contMDiffOn_chartField {χ : OpenPartialHomeomorph W.carrier ℂ} (ε₁ ε₂ : ℝ)
    (hχ : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ χ χ.source)
    (hχ' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ χ.symm χ.target) :
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      (fun x => (⟨x, chartField W χ ε₁ ε₂ x⟩ : TangentBundle (𝓡∂ 2) W.carrier))
      (χ.source ∩ χ ⁻¹' {0}ᶜ) := by
  have hT : ContMDiffOn 𝓘(ℝ, ℂ).tangent (𝓡∂ 2).tangent ∞
      (tangentMapWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) χ.symm χ.target)
      (Bundle.TotalSpace.proj ⁻¹' χ.target) :=
    hχ'.contMDiffOn_tangentMapWithin le_rfl χ.open_target.uniqueMDiffOn
  have hstd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      (fun z => (⟨z, stdField ε₁ ε₂ z⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) {0}ᶜ := fun z hz =>
    contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt.2 (contDiffOn_stdField ε₁ ε₂ z hz)
  have hcomp : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      (fun x => tangentMapWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) χ.symm χ.target
        (⟨χ x, stdField ε₁ ε₂ (χ x)⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) (χ.source ∩ χ ⁻¹' {0}ᶜ) :=
    hT.comp (hstd.comp (hχ.mono inter_subset_left) fun x hx => hx.2)
      fun x hx => χ.map_source hx.1
  refine hcomp.congr fun x hx => ?_
  have h1 : χ.symm (χ x) = x := χ.left_inv hx.1
  have h2 : mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) χ.symm χ.target (χ x) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) χ.symm (χ x) :=
    mfderivWithin_of_isOpen χ.open_target (χ.map_source hx.1)
  have h3 : ∀ (y : W.carrier) (v : EuclideanSpace ℝ (Fin 2)), y = x →
      (⟨x, v⟩ : TangentBundle (𝓡∂ 2) W.carrier) = ⟨y, v⟩ := by
    rintro y v rfl
    rfl
  rw [tangentMapWithin, h2]
  exact h3 _ _ h1

/-- If the function `f` is the quadratic form `c + ε₁ x² + ε₂ y²` in the chart `χ`, with signs
`ε₁, ε₂ = ± 1`, then its derivative along the chart field is one, off the point sent to the
origin. -/
theorem mfderiv_apply_chartField {χ : OpenPartialHomeomorph W.carrier ℂ} {ε₁ ε₂ c : ℝ}
    (h₁ : ε₁ = 1 ∨ ε₁ = -1) (h₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (hχ' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ χ.symm χ.target)
    (hnormal : ∀ z ∈ χ.target, f (χ.symm z) = c + ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2)
    {x : W.carrier} (hx : x ∈ χ.source) (hx0 : χ x ≠ 0) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f x (chartField W χ ε₁ ε₂ x) = 1 := by
  obtain ⟨z, hzt, hxz, hz0⟩ : ∃ z, z ∈ χ.target ∧ χ.symm z = x ∧ z ≠ 0 :=
    ⟨χ x, χ.map_source hx, χ.left_inv hx, hx0⟩
  subst hxz
  rw [chartField_symm_apply χ ε₁ ε₂ hzt]
  have hre : HasFDerivAt (fun w : ℂ => w.re ^ 2) ((2 * z.re) • Complex.reCLM) z := by
    have h := (Complex.reCLM.hasFDerivAt (x := z)).pow 2
    simpa using h
  have him : HasFDerivAt (fun w : ℂ => w.im ^ 2) ((2 * z.im) • Complex.imCLM) z := by
    have h := (Complex.imCLM.hasFDerivAt (x := z)).pow 2
    simpa using h
  have hQ : HasFDerivAt (fun w : ℂ => c + ε₁ * w.re ^ 2 + ε₂ * w.im ^ 2)
      (ε₁ • ((2 * z.re) • Complex.reCLM) + ε₂ • ((2 * z.im) • Complex.imCLM)) z :=
    ((hre.const_mul ε₁).const_add c).add (him.const_mul ε₂)
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (f ∘ χ.symm) z
      ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f (χ.symm z)).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) χ.symm z)) :=
    (hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      ((hχ'.contMDiffAt (χ.open_target.mem_nhds hzt)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : f ∘ χ.symm =ᶠ[𝓝 z] fun w => c + ε₁ * w.re ^ 2 + ε₂ * w.im ^ 2 := by
    filter_upwards [χ.open_target.mem_nhds hzt] with w hw using hnormal w hw
  have h3 := (h1.congr_of_eventuallyEq h2.symm).mfderiv.symm.trans hQ.hasMFDerivAt.mfderiv
  have h4 := DFunLike.congr_fun h3 (stdField ε₁ ε₂ z)
  have h5 : (ε₁ • ((2 * z.re) • Complex.reCLM) + ε₂ • ((2 * z.im) • Complex.imCLM))
      (stdField ε₁ ε₂ z) = 1 := by
    have h6 := two_mul_re_stdField_add h₁ h₂ hz0
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    linarith
  exact h4.trans h5

/-- The restriction of a chart to the points whose coordinate has norm less than `r`. -/
def restrBall (χ : OpenPartialHomeomorph W.carrier ℂ) (r : ℝ) :
    OpenPartialHomeomorph W.carrier ℂ :=
  χ.restrOpen (χ.source ∩ χ ⁻¹' Metric.ball 0 r) (χ.isOpen_inter_preimage Metric.isOpen_ball)

/-- The points of the domain of a restricted chart. -/
theorem mem_restrBall_source {χ : OpenPartialHomeomorph W.carrier ℂ} {r : ℝ} {x : W.carrier} :
    x ∈ (restrBall χ r).source ↔ x ∈ χ.source ∧ ‖χ x‖ < r := by
  rw [restrBall, OpenPartialHomeomorph.restrOpen_source]
  simp only [mem_inter_iff, mem_preimage, mem_ball_zero_iff]
  tauto

/-- The image of a restricted chart. -/
theorem mem_restrBall_target {χ : OpenPartialHomeomorph W.carrier ℂ} {r : ℝ} {z : ℂ} :
    z ∈ (restrBall χ r).target ↔ z ∈ χ.target ∧ ‖z‖ < r := by
  rw [restrBall, OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target]
  simp only [mem_inter_iff, mem_preimage, mem_ball_zero_iff]
  constructor
  · rintro ⟨hz, -, hzr⟩
    have h : χ (χ.symm z) = z := χ.right_inv hz
    exact ⟨hz, lt_of_eq_of_lt (congrArg norm h).symm hzr⟩
  · rintro ⟨hz, hzr⟩
    have h : χ (χ.symm z) = z := χ.right_inv hz
    exact ⟨hz, χ.map_target hz, lt_of_eq_of_lt (congrArg norm h) hzr⟩

variable {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x}

/-- A Morse chart restricted to a smaller disc is a Morse chart. -/
theorem IsMorseChart.restrBall {χ : OpenPartialHomeomorph W.carrier ℂ} {p : W.carrier}
    {r ε₁ ε₂ : ℝ} (hχ : IsMorseChart W f X χ p r ε₁ ε₂) {r' : ℝ} (hr' : 0 < r') (hle : r' ≤ r) :
    IsMorseChart W f X (BordismB.restrBall χ r') p r' ε₁ ε₂ where
  mem_source := mem_restrBall_source.2 ⟨hχ.mem_source, by rw [hχ.apply_eq, norm_zero]; exact hr'⟩
  apply_eq := hχ.apply_eq
  pos := hr'
  target_eq := by
    ext z
    rw [mem_restrBall_target, hχ.target_eq, mem_ball_zero_iff, mem_ball_zero_iff]
    exact ⟨fun hz => hz.2, fun hz => ⟨hz.trans_le hle, hz⟩⟩
  not_mem_boundary := fun x hx => hχ.not_mem_boundary x (mem_restrBall_source.1 hx).1
  contMDiffOn := hχ.contMDiffOn.mono fun x hx => (mem_restrBall_source.1 hx).1
  contMDiffOn_symm := hχ.contMDiffOn_symm.mono fun z hz => (mem_restrBall_target.1 hz).1
  sign₁ := hχ.sign₁
  sign₂ := hχ.sign₂
  le := hχ.le
  apply_symm := fun z hz => hχ.apply_symm z (mem_restrBall_target.1 hz).1
  preservesAt := fun x hx => hχ.preservesAt x (mem_restrBall_source.1 hx).1
  field_eq := fun z hz hz0 => hχ.field_eq z (mem_restrBall_target.1 hz).1 hz0

/-- A Morse chart for a field is a Morse chart for every field which agrees with it on the
domain of the chart. -/
theorem IsMorseChart.congr_field {χ : OpenPartialHomeomorph W.carrier ℂ} {p : W.carrier}
    {r ε₁ ε₂ : ℝ} (hχ : IsMorseChart W f X χ p r ε₁ ε₂)
    {X' : (x : W.carrier) → TangentSpace (𝓡∂ 2) x} (hX : ∀ x ∈ χ.source, X' x = X x) :
    IsMorseChart W f X' χ p r ε₁ ε₂ :=
  { hχ with field_eq := fun z hz hz0 => (hX _ (χ.map_target hz)).trans (hχ.field_eq z hz hz0) }

/-- Around every critical point of an adapted Morse function there is a Morse chart, for its
chart field, whose domain lies in a given neighbourhood of the critical point. -/
theorem IsMorseOn.exists_isMorseChart_chartField (h : IsMorseOn W f a b) {p : W.carrier}
    (hp : p ∈ criticalSet W f) {O : Set W.carrier} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ (χ : OpenPartialHomeomorph W.carrier ℂ) (r ε₁ ε₂ : ℝ),
      IsMorseChart W f (chartField W χ ε₁ ε₂) χ p r ε₁ ε₂ ∧ χ.source ⊆ O := by
  obtain ⟨χ, ε₁, ε₂, r, hpχ, hχp, hr, htgt, hint, hsm, hsm', hε₁, hε₂, hle, hnormal, hor⟩ :=
    h.exists_morseChart hp
  have hχ : IsMorseChart W f (chartField W χ ε₁ ε₂) χ p r ε₁ ε₂ :=
    { mem_source := hpχ
      apply_eq := hχp
      pos := hr
      target_eq := htgt
      not_mem_boundary := hint
      contMDiffOn := hsm
      contMDiffOn_symm := hsm'
      sign₁ := hε₁
      sign₂ := hε₂
      le := hle
      apply_symm := hnormal
      preservesAt := hor
      field_eq := fun z hz _ => chartField_symm_apply χ ε₁ ε₂ hz }
  -- shrink the chart into `O`
  have hopen : IsOpen (χ.target ∩ χ.symm ⁻¹' O) := χ.symm.isOpen_inter_preimage hO
  have h0 : (0 : ℂ) ∈ χ.target ∩ χ.symm ⁻¹' O := by
    rw [← hχp]
    exact ⟨χ.map_source hpχ, by rw [mem_preimage, χ.left_inv hpχ]; exact hpO⟩
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 hopen 0 h0
  refine ⟨BordismB.restrBall χ (min ρ r), min ρ r, ε₁, ε₂,
    (hχ.restrBall (lt_min hρ hr) (min_le_right _ _)).congr_field fun x _ => rfl, ?_⟩
  intro x hx
  obtain ⟨hxs, hxr⟩ := mem_restrBall_source.1 hx
  have h1 : χ x ∈ χ.target ∩ χ.symm ⁻¹' O :=
    hρsub (mem_ball_zero_iff.2 (hxr.trans_le (min_le_left _ _)))
  have h2 := h1.2
  rwa [mem_preimage, χ.left_inv hxs] at h2

/-- Finitely many values in an open interval keep a common distance from its ends. -/
theorem exists_pos_forall_add_lt {ι : Type*} {C : Set ι} (hC : C.Finite) {g : ι → ℝ} {a b : ℝ}
    (hg : ∀ p ∈ C, g p ∈ Ioo a b) : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ C, a + δ < g p ∧ g p < b - δ := by
  induction C, hC using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, fun p hp => (notMem_empty p hp).elim⟩
  | @insert x C hx hC ih =>
    obtain ⟨δ, hδ, hδC⟩ := ih fun p hp => hg p (mem_insert_of_mem x hp)
    obtain ⟨h1, h2⟩ := hg x (mem_insert x C)
    refine ⟨min δ (min ((g x - a) / 2) ((b - g x) / 2)),
      lt_min hδ (lt_min (by linarith) (by linarith)), ?_⟩
    rintro p (rfl | hp)
    · have h3 := min_le_right δ (min ((g p - a) / 2) ((b - g p) / 2))
      have h4 := min_le_left ((g p - a) / 2) ((b - g p) / 2)
      have h5 := min_le_right ((g p - a) / 2) ((b - g p) / 2)
      constructor <;> linarith
    · have h3 := min_le_left δ (min ((g x - a) / 2) ((b - g x) / 2))
      have h4 := hδC p hp
      constructor <;> linarith

/-- The points of the domain of a chart whose coordinates lie in a compact subset of the image
of the chart form a closed set. -/
theorem isClosed_source_inter_preimage (χ : OpenPartialHomeomorph W.carrier ℂ) {K : Set ℂ}
    (hK : IsCompact K) (hKt : K ⊆ χ.target) : IsClosed (χ.source ∩ χ ⁻¹' K) := by
  rw [← χ.symm_image_eq_source_inter_preimage hKt]
  exact (hK.image_of_continuousOn (χ.continuousOn_symm.mono hKt)).isClosed

/-- **Gradient-like fields.**  An adapted Morse function on a two-dimensional bordism has a
gradient-like vector field which is the standard field of the quadratic form in a Morse chart
around every critical point. -/
theorem IsMorseOn.exists_isGradientLike (h : IsMorseOn W f a b) :
    ∃ X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x, IsGradientLike W f X ∧
      ∀ p ∈ criticalSet W f, ∃ (χ : OpenPartialHomeomorph W.carrier ℂ) (r ε₁ ε₂ : ℝ),
        IsMorseChart W f X χ p r ε₁ ε₂ := by
  classical
  have hfin : (criticalSet W f).Finite := h.finite_criticalSet
  have hfd : ∀ x, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) f x := fun x =>
    h.contMDiff.mdifferentiableAt (by simp)
  obtain ⟨εi, hεi, hfi⟩ := h.inCollar
  obtain ⟨εo, hεo, hfo⟩ := h.outCollar
  obtain ⟨δ₀, hδ₀, hδ₀C⟩ := exists_pos_forall_add_lt hfin (g := f) (a := a) (b := b)
    fun p hp => h.mem_Ioo p (h.not_mem_boundary_of_mem_criticalSet hp)
  obtain ⟨δ, hδ, hδi, hδo, hδC⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ εi ∧ δ ≤ εo ∧
      ∀ p ∈ criticalSet W f, a + δ < f p ∧ f p < b - δ := by
    refine ⟨min δ₀ (min εi εo), lt_min hδ₀ (lt_min hεi hεo),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      fun p hp => ?_⟩
    have h1 := hδ₀C p hp
    have h2 := min_le_left δ₀ (min εi εo)
    constructor <;> linarith
  -- the levels of the collar zones
  have hlin : ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < δ →
      f (W.inCollar q) < a + δ := fun q hq => by
    rw [hfi q (hq.trans_le hδi)]
    linarith
  have hlout : ∀ q : EuclideanHalfSpace 1 × N.carrier, q.1.1 0 < δ →
      b - δ < f (W.outCollar q) := fun q hq => by
    rw [hfo q (hq.trans_le hδo)]
    linarith
  -- Morse charts with pairwise disjoint domains in the middle region
  have hVo : IsOpen (f ⁻¹' Ioo (a + δ) (b - δ)) :=
    h.contMDiff.continuous.isOpen_preimage _ isOpen_Ioo
  obtain ⟨S, hS, hSd⟩ := hfin.t2_separation
  have hch : ∀ i : criticalSet W f, ∃ (χ : OpenPartialHomeomorph W.carrier ℂ) (r ε₁ ε₂ : ℝ),
      IsMorseChart W f (chartField W χ ε₁ ε₂) χ i.1 r ε₁ ε₂ ∧
        χ.source ⊆ S i.1 ∩ f ⁻¹' Ioo (a + δ) (b - δ) := fun i =>
    h.exists_isMorseChart_chartField i.2 ((hS i.1).2.inter hVo) ⟨(hS i.1).1, hδC i.1 i.2⟩
  choose χ r e₁ e₂ hχ hsrc using hch
  have hdisj : ∀ {i j : criticalSet W f} {x : W.carrier}, x ∈ (χ i).source →
      x ∈ (χ j).source → i = j := by
    intro i j x hi hj
    by_contra hne
    exact (Set.disjoint_left.1 (hSd i.2 j.2 fun h => hne (Subtype.ext h)))
      (hsrc i hi).1 (hsrc j hj).1
  have hlev : ∀ {i : criticalSet W f} {x : W.carrier}, x ∈ (χ i).source →
      a + δ < f x ∧ f x < b - δ := fun hx => (hsrc _ hx).2
  have hr : ∀ i, 0 < r i := fun i => (hχ i).pos
  have hzero : ∀ {i : criticalSet W f} {x : W.carrier}, x ∈ (χ i).source → χ i x = 0 →
      x = i.1 := fun {i x} hx h0 =>
    (χ i).injOn hx (hχ i).mem_source (h0.trans (hχ i).apply_eq.symm)
  -- the collar fields
  set Xin : (x : W.carrier) → TangentSpace (𝓡∂ 2) x :=
    pushField ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) W.inCollar
      (fun q => ((EuclideanSpace.single 0 1, 0) : TangentSpace ((𝓡∂ 1).prod (𝓡 1)) q))
    with hXin
  set Xout : (x : W.carrier) → TangentSpace (𝓡∂ 2) x := fun x =>
    (-1 : ℝ) • pushField ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) W.outCollar
      (fun q => ((EuclideanSpace.single 0 1, 0) : TangentSpace ((𝓡∂ 1).prod (𝓡 1)) q)) x
    with hXout
  have hXin_apply : ∀ q, Xin (W.inCollar q) = mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) W.inCollar q
      ((EuclideanSpace.single 0 1, 0) : TangentSpace ((𝓡∂ 1).prod (𝓡 1)) q) := fun q =>
    pushField_apply W.injective_inCollar _ q
  have hXout_apply : ∀ q, Xout (W.outCollar q) =
      -mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) W.outCollar q
        ((EuclideanSpace.single 0 1, 0) : TangentSpace ((𝓡∂ 1).prod (𝓡 1)) q) := fun q => by
    have h1 : Xout (W.outCollar q) = (-1 : ℝ) • pushField ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) W.outCollar
      (fun q => ((EuclideanSpace.single 0 1, 0) : TangentSpace ((𝓡∂ 1).prod (𝓡 1)) q))
      (W.outCollar q) := rfl
    have h2 := pushField_apply (I := (𝓡∂ 1).prod (𝓡 1)) (I' := 𝓡∂ 2) W.injective_outCollar
      (fun q => ((EuclideanSpace.single 0 1, 0) : TangentSpace ((𝓡∂ 1).prod (𝓡 1)) q)) q
    exact h1.trans ((congrArg (fun v => (-1 : ℝ) • v) h2).trans (neg_one_smul ℝ _))
  have hXin_smooth : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      (fun x => (⟨x, Xin x⟩ : TangentBundle (𝓡∂ 2) W.carrier)) (range W.inCollar) := by
    have h1 := contMDiffOn_pushField W.injective_inCollar W.isLocalDiffeomorph_inCollar
      isOpen_univ (contMDiff_halfLine_unitField (J := 𝓡 1) (N := M.carrier)).contMDiffOn
    rwa [image_univ] at h1
  have hXout_smooth : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      (fun x => (⟨x, Xout x⟩ : TangentBundle (𝓡∂ 2) W.carrier)) (range W.outCollar) := by
    have h1 := contMDiffOn_pushField W.injective_outCollar W.isLocalDiffeomorph_outCollar
      isOpen_univ (contMDiff_halfLine_unitField (J := 𝓡 1) (N := N.carrier)).contMDiffOn
    rw [image_univ] at h1
    exact contMDiffOn_const.smul_section h1
  have hXin_df : ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < δ →
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f (W.inCollar q) (Xin (W.inCollar q)) = 1 := by
    intro q hq
    rw [hXin_apply]
    have hfc : f ∘ W.inCollar =ᶠ[𝓝 q] fun q' => a + 1 * Manifold.halfLineCoord q'.1 := by
      have hopen : IsOpen {q' : EuclideanHalfSpace 1 × M.carrier |
          Manifold.halfLineCoord q'.1 < εi} :=
        isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
      filter_upwards [hopen.mem_nhds (hq.trans_le hδi)] with q' hq'
      rw [Function.comp_apply, hfi q' hq', one_mul]
      rfl
    exact mfderiv_apply_mfderiv_unitField
      ((W.isLocalDiffeomorph_inCollar q).contMDiffAt.mdifferentiableAt (by simp)) (hfd _) hfc
  have hXout_df : ∀ q : EuclideanHalfSpace 1 × N.carrier, q.1.1 0 < δ →
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f (W.outCollar q) (Xout (W.outCollar q)) = 1 := by
    intro q hq
    have hfc : f ∘ W.outCollar =ᶠ[𝓝 q] fun q' => b + (-1) * Manifold.halfLineCoord q'.1 := by
      have hopen : IsOpen {q' : EuclideanHalfSpace 1 × N.carrier |
          Manifold.halfLineCoord q'.1 < εo} :=
        isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
      filter_upwards [hopen.mem_nhds (hq.trans_le hδo)] with q' hq'
      rw [Function.comp_apply, hfo q' hq', neg_one_mul, ← sub_eq_add_neg]
      rfl
    have h1 := mfderiv_apply_mfderiv_unitField
      ((W.isLocalDiffeomorph_outCollar q).contMDiffAt.mdifferentiableAt (by simp)) (hfd _) hfc
    rw [hXout_apply, map_neg, h1]
    exact neg_neg (1 : ℝ)
  -- the collar zones
  set Uin : Set W.carrier := W.inCollar '' {q | Manifold.halfLineCoord q.1 < δ} with hUin
  set Zin : Set W.carrier := W.inCollar '' {q | q.1.1 0 ≤ δ / 2} with hZin
  set Uout : Set W.carrier := W.outCollar '' {q | Manifold.halfLineCoord q.1 < δ} with hUout
  set Zout : Set W.carrier := W.outCollar '' {q | q.1.1 0 ≤ δ / 2} with hZout
  have hUin_open : IsOpen Uin := W.isLocalDiffeomorph_inCollar.isOpenMap _
    (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hUout_open : IsOpen Uout := W.isLocalDiffeomorph_outCollar.isOpenMap _
    (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hZin_closed : IsClosed Zin := ((isCompact_setOf_coord_le M.carrier (δ / 2)).image
    W.isLocalDiffeomorph_inCollar.contMDiff.continuous).isClosed
  have hZout_closed : IsClosed Zout := ((isCompact_setOf_coord_le N.carrier (δ / 2)).image
    W.isLocalDiffeomorph_outCollar.contMDiff.continuous).isClosed
  have hZin_lev : ∀ x ∈ Zin, f x < a + δ := by
    rintro _ ⟨q, hq, rfl⟩
    exact hlin q (lt_of_le_of_lt hq (half_lt_self hδ))
  have hZout_lev : ∀ x ∈ Zout, b - δ < f x := by
    rintro _ ⟨q, hq, rfl⟩
    exact hlout q (lt_of_le_of_lt hq (half_lt_self hδ))
  -- discs and annuli around the critical points
  set D : criticalSet W f → Set W.carrier := fun i =>
    (χ i).source ∩ χ i ⁻¹' Metric.closedBall 0 (r i / 2) with hD
  set D₀ : criticalSet W f → Set W.carrier := fun i =>
    (χ i).source ∩ χ i ⁻¹' Metric.ball 0 (r i / 4) with hD₀
  set A : criticalSet W f → Set W.carrier := fun i =>
    (χ i).source ∩ χ i ⁻¹' (Metric.closedBall 0 (3 * r i / 4) ∩ {z | r i / 4 ≤ ‖z‖}) with hA
  have hD_closed : ∀ i, IsClosed (D i) := fun i =>
    isClosed_source_inter_preimage (χ i) (isCompact_closedBall 0 _) (by
      rw [(hχ i).target_eq]
      exact Metric.closedBall_subset_ball (by linarith [hr i]))
  have hA_closed : ∀ i, IsClosed (A i) := fun i =>
    isClosed_source_inter_preimage (χ i)
      ((isCompact_closedBall 0 _).inter_right (isClosed_le continuous_const continuous_norm))
      (by
        rw [(hχ i).target_eq]
        exact inter_subset_left.trans (Metric.closedBall_subset_ball (by linarith [hr i])))
  have : Finite (criticalSet W f) := hfin.to_subtype
  have hDU_closed : IsClosed (⋃ i, D i) := isClosed_iUnion_of_finite hD_closed
  have hAU_closed : IsClosed (⋃ i, A i) := isClosed_iUnion_of_finite hA_closed
  -- the convex conditions
  set t : ∀ x : W.carrier, Set (TangentSpace (𝓡∂ 2) x) := fun x =>
    {v | (x ∉ ⋃ i, D₀ i → mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f x v = 1) ∧ (x ∈ Zin → v = Xin x) ∧
      (x ∈ Zout → v = Xout x) ∧ ∀ i, x ∈ A i → v = chartField W (χ i) (e₁ i) (e₂ i) x} with ht
  have ht_conv : ∀ x, Convex ℝ (t x) := by
    intro x v hv w hw α β hα hβ hαβ
    refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_, fun i hx => ?_⟩
    · rw [map_add, map_smul, map_smul, hv.1 hx, hw.1 hx]
      change α * 1 + β * 1 = 1
      linarith
    · rw [hv.2.1 hx, hw.2.1 hx, ← add_smul, hαβ, one_smul]
    · rw [hv.2.2.1 hx, hw.2.2.1 hx, ← add_smul, hαβ, one_smul]
    · rw [hv.2.2.2 i hx, hw.2.2.2 i hx, ← add_smul, hαβ, one_smul]
  have hUin_lev : ∀ x ∈ Uin, f x < a + δ := by
    rintro _ ⟨q, hq, rfl⟩
    exact hlin q hq
  have hUout_lev : ∀ x ∈ Uout, b - δ < f x := by
    rintro _ ⟨q, hq, rfl⟩
    exact hlout q hq
  have hZin_sub : Zin ⊆ Uin := image_mono fun q hq => lt_of_le_of_lt hq (half_lt_self hδ)
  have hZout_sub : Zout ⊆ Uout := image_mono fun q hq => lt_of_le_of_lt hq (half_lt_self hδ)
  have hD₀D : ∀ i, D₀ i ⊆ D i := fun i x hx =>
    ⟨hx.1, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hr i]) hx.2)⟩
  -- local fields
  have Hloc : ∀ x₀ : W.carrier, ∃ U ∈ 𝓝 x₀, ∃ s_loc : (x : W.carrier) → TangentSpace (𝓡∂ 2) x,
      ContMDiffOn (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x (s_loc x)) U ∧
      ∀ y ∈ U, s_loc y ∈ t y := by
    intro x₀
    by_cases h1 : x₀ ∈ Uin
    · refine ⟨Uin, hUin_open.mem_nhds h1, Xin, hXin_smooth.mono (image_subset_range _ _), ?_⟩
      intro y hy
      refine ⟨fun _ => ?_, fun _ => rfl, fun hy' => ?_, fun i hy' => ?_⟩
      · obtain ⟨q, hq, rfl⟩ := hy
        exact hXin_df q hq
      · exact absurd (image_subset_range _ _ hy') (Set.disjoint_left.1 W.disjoint_range
          (image_subset_range _ _ hy))
      · exact absurd (hlev hy'.1).1 (not_lt.2 (hUin_lev y hy).le)
    by_cases h2 : x₀ ∈ Uout
    · refine ⟨Uout, hUout_open.mem_nhds h2, Xout, hXout_smooth.mono (image_subset_range _ _), ?_⟩
      intro y hy
      refine ⟨fun _ => ?_, fun hy' => ?_, fun _ => rfl, fun i hy' => ?_⟩
      · obtain ⟨q, hq, rfl⟩ := hy
        exact hXout_df q hq
      · exact absurd (image_subset_range _ _ hy) (Set.disjoint_left.1 W.disjoint_range
          (image_subset_range _ _ hy'))
      · exact absurd (hlev hy'.1).2 (not_lt.2 (hUout_lev y hy).le)
    by_cases h3 : ∃ i, x₀ ∈ (χ i).source
    · obtain ⟨i, hi⟩ := h3
      by_cases h4 : χ i x₀ = 0
      · refine ⟨D₀ i, ((χ i).isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
          ⟨hi, by rw [mem_preimage, h4]; exact Metric.mem_ball_self (by linarith [hr i])⟩,
          fun _ => 0, (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ 2))).contMDiffOn, ?_⟩
        intro y hy
        refine ⟨fun hy' => absurd (mem_iUnion.2 ⟨i, hy⟩) hy', fun hy' => ?_, fun hy' => ?_,
          fun j hy' => ?_⟩
        · exact absurd (hlev hy.1).1 (not_lt.2 (hZin_lev y hy').le)
        · exact absurd (hlev hy.1).2 (not_lt.2 (hZout_lev y hy').le)
        · obtain rfl := hdisj hy.1 hy'.1
          exfalso
          have h5 : ‖χ i y‖ < r i / 4 := mem_ball_zero_iff.1 hy.2
          have h6 : r i / 4 ≤ ‖χ i y‖ := hy'.2.2
          linarith
      · refine ⟨(χ i).source ∩ χ i ⁻¹' {0}ᶜ,
          ((χ i).isOpen_inter_preimage isOpen_compl_singleton).mem_nhds ⟨hi, h4⟩,
          chartField W (χ i) (e₁ i) (e₂ i),
          contMDiffOn_chartField _ _ (hχ i).contMDiffOn (hχ i).contMDiffOn_symm, ?_⟩
        rintro y ⟨hys, hy0⟩
        refine ⟨fun _ => mfderiv_apply_chartField (hχ i).sign₁ (hχ i).sign₂ h.contMDiff
          (hχ i).contMDiffOn_symm (hχ i).apply_symm hys hy0, fun hy' => ?_, fun hy' => ?_,
          fun j hy' => ?_⟩
        · exact absurd (hlev hys).1 (not_lt.2 (hZin_lev y hy').le)
        · exact absurd (hlev hys).2 (not_lt.2 (hZout_lev y hy').le)
        · obtain rfl := hdisj hys hy'.1
          rfl
    · have hx₀C : x₀ ∉ criticalSet W f := fun hc =>
        h3 ⟨⟨x₀, hc⟩, (hχ ⟨x₀, hc⟩).mem_source⟩
      have hne : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f x₀ ≠ 0 := fun h0 => hx₀C ⟨hfd x₀, h0⟩
      obtain ⟨U₀, hU₀, hx₀U, Y, hYs, hY1⟩ :=
        exists_contMDiffOn_mfderiv_apply_eq_one h.contMDiff hne
      refine ⟨U₀ ∩ (Zin ∪ Zout ∪ ⋃ i, A i)ᶜ, (hU₀.inter
        ((hZin_closed.union hZout_closed).union hAU_closed).isOpen_compl).mem_nhds
        ⟨hx₀U, ?_⟩, Y, hYs.mono inter_subset_left, ?_⟩
      · rintro ((hz | hz) | hz)
        · exact h1 (hZin_sub hz)
        · exact h2 (hZout_sub hz)
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
          exact h3 ⟨i, hi.1⟩
      · rintro y ⟨hyU, hyc⟩
        exact ⟨fun _ => hY1 y hyU, fun hy' => absurd (Or.inl (Or.inl hy')) hyc,
          fun hy' => absurd (Or.inl (Or.inr hy')) hyc,
          fun i hy' => absurd (Or.inr (mem_iUnion.2 ⟨i, hy'⟩)) hyc⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡∂ 2) (n := ⊤)
    (TangentSpace (𝓡∂ 2) (M := W.carrier)) t ht_conv Hloc
  have hs_smooth : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      (fun x => (⟨x, s x⟩ : TangentBundle (𝓡∂ 2) W.carrier)) := s.contMDiff
  -- the field: the chart fields on the discs, the glued field elsewhere
  set X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x := fun x =>
    if hx : ∃ i, x ∈ D i then chartField W (χ hx.choose) (e₁ hx.choose) (e₂ hx.choose) x
    else s x with hX
  have hX_D : ∀ i, ∀ x ∈ D i, X x = chartField W (χ i) (e₁ i) (e₂ i) x := by
    intro i x hx
    have hex : ∃ j, x ∈ D j := ⟨i, hx⟩
    have hj : hex.choose = i := hdisj hex.choose_spec.1 hx.1
    have h1 : X x = chartField W (χ hex.choose) (e₁ hex.choose) (e₂ hex.choose) x :=
      dif_pos hex
    rw [h1, hj]
  have hX_not : ∀ x, x ∉ ⋃ i, D i → X x = s x := fun x hx =>
    dif_neg fun ⟨i, hi⟩ => hx (mem_iUnion.2 ⟨i, hi⟩)
  have hX_E : ∀ i, ∀ x ∈ (χ i).source, ‖χ i x‖ < 3 * r i / 4 →
      X x = chartField W (χ i) (e₁ i) (e₂ i) x := by
    intro i x hxs hxr
    by_cases hxD : ‖χ i x‖ ≤ r i / 2
    · exact hX_D i x ⟨hxs, mem_closedBall_zero_iff.2 hxD⟩
    · have hnot : x ∉ ⋃ j, D j := by
        intro hx
        obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        obtain rfl := hdisj hxs hj.1
        exact hxD (mem_closedBall_zero_iff.1 hj.2)
      rw [hX_not x hnot]
      have h5 : r i / 4 ≤ ‖χ i x‖ := by linarith [hr i]
      exact (hs x).2.2.2 i ⟨hxs, mem_closedBall_zero_iff.2 hxr.le, h5⟩
  have hGL : IsGradientLike W f X := by
    refine ⟨?_, ?_, ⟨δ / 2, half_pos hδ, ?_⟩, ⟨δ / 2, half_pos hδ, ?_⟩⟩
    · intro x hx
      refine ContMDiffAt.contMDiffWithinAt ?_
      by_cases hxD : x ∈ ⋃ i, D i
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hxD
        have hx0 : χ i x ≠ 0 := fun h0 => hx (by rw [hzero hi.1 h0]; exact i.2)
        have hE : IsOpen ((χ i).source ∩ χ i ⁻¹' (Metric.ball 0 (3 * r i / 4) ∩ {0}ᶜ)) :=
          (χ i).isOpen_inter_preimage (Metric.isOpen_ball.inter isOpen_compl_singleton)
        have hxE : x ∈ (χ i).source ∩ χ i ⁻¹' (Metric.ball 0 (3 * r i / 4) ∩ {0}ᶜ) :=
          ⟨hi.1, mem_ball_zero_iff.2 (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hi.2)
            (by linarith [hr i])), hx0⟩
        have hsm := (contMDiffOn_chartField (e₁ i) (e₂ i) (hχ i).contMDiffOn
          (hχ i).contMDiffOn_symm).contMDiffAt
          (((χ i).isOpen_inter_preimage isOpen_compl_singleton).mem_nhds ⟨hi.1, hx0⟩)
        refine hsm.congr_of_eventuallyEq ?_
        filter_upwards [hE.mem_nhds hxE] with y hy
        rw [hX_E i y hy.1 (mem_ball_zero_iff.1 hy.2.1)]
      · refine (hs_smooth x).congr_of_eventuallyEq ?_
        filter_upwards [hDU_closed.isOpen_compl.mem_nhds hxD] with y hy
        rw [hX_not y hy]
    · intro x hx
      by_cases hxD : x ∈ ⋃ i, D i
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hxD
        have hx0 : χ i x ≠ 0 := fun h0 => hx (by rw [hzero hi.1 h0]; exact i.2)
        rw [hX_D i x hi]
        exact mfderiv_apply_chartField (hχ i).sign₁ (hχ i).sign₂ h.contMDiff
          (hχ i).contMDiffOn_symm (hχ i).apply_symm hi.1 hx0
      · rw [hX_not x hxD]
        refine (hs x).1 fun hx' => hxD ?_
        obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
        exact mem_iUnion.2 ⟨i, hD₀D i hi⟩
    · intro q hq
      have hxZ : W.inCollar q ∈ Zin := ⟨q, hq.le, rfl⟩
      have hnot : W.inCollar q ∉ ⋃ i, D i := by
        intro hx
        obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact absurd (hlev hi.1).1 (not_lt.2 (hZin_lev _ hxZ).le)
      rw [hX_not _ hnot, (hs _).2.1 hxZ, hXin_apply]
    · intro q hq
      have hxZ : W.outCollar q ∈ Zout := ⟨q, hq.le, rfl⟩
      have hnot : W.outCollar q ∉ ⋃ i, D i := by
        intro hx
        obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact absurd (hlev hi.1).2 (not_lt.2 (hZout_lev _ hxZ).le)
      rw [hX_not _ hnot, (hs _).2.2.1 hxZ, hXout_apply]
  refine ⟨X, hGL, fun p hp => ?_⟩
  refine ⟨BordismB.restrBall (χ ⟨p, hp⟩) (r ⟨p, hp⟩ / 2), r ⟨p, hp⟩ / 2, e₁ ⟨p, hp⟩, e₂ ⟨p, hp⟩,
    ((hχ ⟨p, hp⟩).restrBall (half_pos (hr _)) (half_le_self (hr _).le)).congr_field
      fun x hx => ?_⟩
  obtain ⟨hxs, hxr⟩ := mem_restrBall_source.1 hx
  exact hX_D ⟨p, hp⟩ x ⟨hxs, mem_closedBall_zero_iff.2 hxr.le⟩

end BordismB
