/-
The Pontryagin form of a connection between two frames, over relative cycles.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.BlockTransition
import Canon.Lemmas.ComparisonTheorems.FramingNumber.FundamentalValue
import Canon.Lemmas.ComparisonTheorems.FramingNumber.OverlapChain
import Canon.Lemmas.ComparisonTheorems.FramingNumber.SphereDegree
import Canon.Lemmas.OpenCochains.QuotientTransfer

/-!
# The Pontryagin form between two frames

Two complex coframes of a four-manifold with the same determinants have their last two forms in
common; the first is invertible on an open set `O` and the second on an open set `O'`, and these two
sets cover the manifold.  The connection `(1 - l) T⁻¹ dT + l T'⁻¹ dT'` of a function `l` which goes
from zero to one between the sets has a Pontryagin form with support in the intersection, and its
integral over a chain with boundary in `O` is minus the value of every class of `W` relative to `O`
whose restriction to `O'` is the pull-back of the complex orientation of `ℂ²` by the coefficients of
the second form of the first coframe at the first two forms of the other.

## Main results

* `ComparisonTheorems.FramingNumber.chainIntegral_sphereDirection_eq_evalChain`: periods of the volume
  form of the sphere as values of a relative class.
* `ComparisonTheorems.FramingNumber.exists_complexPontryaginForm_eq_extDeriv`: the form is exact on the
  intersection.
* `ComparisonTheorems.FramingNumber.chainIntegral_complexPontryaginForm_eq`: its integrals.
-/

open Set Filter Module Manifold TopologicalSpace AlgebraicTopology
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator Real
open BordismB Manifold3.KKT SingularSubdivision

set_option maxSynthPendingDepth 3

noncomputable section

namespace ComparisonTheorems.FramingNumber

/-- **Periods of the volume form of the sphere as values of a relative class.**  Let `f` be a map to
`ℂ²` which is smooth on `O'` and has no zeros on the intersection `U` with `O`, and `e` a class
relative to `O` whose restriction to `O'` is the pull-back of the complex orientation of `ℂ²`.  The
integral over the boundary of a chain of `O'` of the volume form of the three-sphere, pulled back
along the direction of `f`, is `2π²` times the value of `e` on every relative cycle homologous to
the chain. -/
theorem chainIntegral_sphereDirection_eq_evalChain {E H : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {O O' U : Opens M}
    (hU : ∀ x ∈ U, x ∈ O ∧ x ∈ O') {f : M → Fin 2 → ℂ}
    (hf : ∀ x ∈ O', ContMDiffAt I 𝓘(ℝ, Fin 2 → ℂ) ∞ f x) {F : C(O', Fin 2 → ℂ)}
    (hF : ∀ x, F x = f x) (hFO : MapsTo F (opensIncl O' ⁻¹' O) {0}ᶜ)
    {e : relativeCohomology ℤ M ℤ (O : Set M) 4}
    (he : relativeCohomology.map ℤ ℤ 4 (opensIncl O') (mapsTo_preimage (opensIncl O') O) e =
      relativeCohomology.map ℤ ℤ 4 F hFO (relativeCohomology.complexGenerator 2))
    {b : SmoothSimplex I O' 4 →₀ ℤ} {z : SmoothSimplex I U 3 →₀ ℤ}
    (hzb : pushChain (contMDiff_subtype_val (I := I) (n := ∞) (U := U)) 3 z =
      pushChain (contMDiff_subtype_val (I := I) (n := ∞) (U := O')) 3 (chainBoundary 3 b))
    {c : singularChain M 4} (hc : singularChainBoundary M 4 c ∈ singularChainsIn M O 3)
    (hbc : HomologousRel (O : Set M) (singularChainPush 4 (opensIncl O') (toSingularChain 4 b)) c) :
    chainIntegral I (pullback I 𝓘(ℝ, Fin 4 → ℝ) (fun x : U => sphereDirection (f x))
        (coordForm RadialCone.sphereForm)) z =
      2 * π ^ 2 * (relativeCohomology.evalChain ℤ ℤ c hc e : ℤ) := by
  let Ω := pullback I 𝓘(ℝ, Fin 2 → ℂ) f
    (pullback 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 4 → ℝ) sphereDirection (coordForm RadialCone.sphereForm))
  have hsV : ∀ V : Opens M, (∀ x ∈ V, x ∈ O') →
      ContMDiff I 𝓘(ℝ, Fin 2 → ℂ) ∞ fun x : V => f x := fun V hV x =>
    (hf x (hV x x.2)).comp x contMDiff_subtype_val.contMDiffAt
  have hΩ : ∀ V : Opens M, (∀ x ∈ V, x ∈ O') →
      pullback I I (Subtype.val : V → M) Ω =
        pullback I 𝓘(ℝ, Fin 4 → ℝ) (fun x : V => sphereDirection (f x))
          (coordForm RadialCone.sphereForm) := fun V hV =>
    Eq.trans (funext fun x => pullback_pullback_apply
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((hf x (hV x x.2)).mdifferentiableAt (by simp)) _) (pullback_sphereDirection_comp (hsV V hV))
  have hbO : singularChainBoundary O' 4 (toSingularChain 4 b) ∈
      singularChainsIn O' (opensIncl O' ⁻¹' O) 3 := by
    refine mem_singularChainsIn_of_singularChainPush_mem (f := opensIncl O')
      Subtype.val_injective ?_
    have h1 := congrArg (toSingularChain 3) hzb
    rw [toSingularChain_pushChain, toSingularChain_pushChain] at h1
    rw [singularChainBoundary_toSingularChain]
    refine Eq.subst (motive := (· ∈ singularChainsIn M _ 3)) h1 ?_
    refine singularChainPush_mem_singularChainsIn_of_forall 3 _ (fun x => ?_) _
    exact ⟨⟨x, (hU x x.2).2⟩, (hU x x.2).1, rfl⟩
  have hF' : (⟨_, (hsV O' fun _ h => h).continuous⟩ : C(O', Fin 2 → ℂ)) = F :=
    ContinuousMap.ext fun x => (hF x).symm
  have hbf : singularChainBoundary O' 4 (toSingularChain 4 b) ∈
      singularChainsIn O' ((fun x : O' => f x) ⁻¹' {0}ᶜ) 3 :=
    singularChainsIn_mono (fun x hx => by
      rw [mem_preimage, ← hF]
      exact hFO hx) 3 hbO
  have hdeg := chainIntegral_sphereDirection_comp (hsV O' fun _ h => h) b hbf
  rw [OpenCochains.evalChain_map_eq] at hdeg
  have hpush := OpenCochains.singularChainBoundary_push_mem (k := 4)
    (mapsTo_preimage (opensIncl O') O) hbO
  have hval := OpenCochains.evalChain_map_eq (k := 4) (mapsTo_preimage (opensIncl O') O) e hbO
  rw [he, OpenCochains.evalChain_map_eq (k := 4),
    evalChain_eq_of_homologousRel (n := 4) hpush hc hbc] at hval
  simp only [hF'] at hdeg
  rw [← hΩ U fun x hx => (hU x hx).2, ← chainIntegral_pushChain
    (contMDiff_subtype_val (I := I) (n := ∞) (U := U)), hzb, chainIntegral_pushChain,
    hΩ O' fun _ h => h]
  exact hdeg.trans (congrArg (fun m : ℤ => 2 * π ^ 2 * (m : ℝ)) hval)

variable {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin 3))) W] [IsManifold boundingCorners ∞ W]
  {cov : CovariantDerivative boundingCorners BoundingModel
    (fun x : W => TangentSpace boundingCorners x)}
  {B : (x : W) → TangentSpace boundingCorners x →ₗ[ℝ]
    TangentSpace boundingCorners x →ₗ[ℝ] TangentSpace boundingCorners x}

/-- **The Pontryagin form of the connection between two frames.**  Let `T` and `T'` be coframes,
invertible on the open sets `O` and `O'` and of equal determinants on their intersection `U`, and
let `l` be a function with support in `O'`, equal to one off a closed subset of `O`.  The Pontryagin
form of the connection `(1 - l) T⁻¹ dT + l T'⁻¹ dT'` is zero off `U`, and on `U` it is
`d (Φ(l) Re trace (g⁻¹ dg)³)` for the change `g` of frame. -/
theorem exists_complexPontryaginForm_eq_extDeriv
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (hB : IsSmoothBilinear B)
    {T T' : W → BoundingModel →L[ℝ] (Fin 4 → ℂ)}
    (hT : ∀ x, IsSmoothCoframeAt boundingCorners T x)
    (hT' : ∀ x, IsSmoothCoframeAt boundingCorners T' x)
    {l : W → ℝ} (hl : ContMDiff boundingCorners 𝓘(ℝ, ℝ) ∞ l) {O O' U : Opens W}
    (hU : O ⊓ O' = U) (hlO : tsupport (fun x => 1 - l x) ⊆ O) (hlO' : tsupport l ⊆ O')
    (h0 : ∀ x ∈ O, (Matrix.of fun i j => T x (boundingBasis j) i).det ≠ 0)
    (h0' : ∀ x ∈ O', (Matrix.of fun i j => T' x (boundingBasis j) i).det ≠ 0)
    (hd : ∀ x ∈ U, (Matrix.of fun i j => T' x (boundingBasis j) i).det =
      (Matrix.of fun i j => T x (boundingBasis j) i).det)
    (hform : ∀ x, ∀ᶠ y in 𝓝[range boundingCorners] (extChartAt boundingCorners x x), ∀ w,
      complexForm cov B x y w =
        (1 - l ((extChartAt boundingCorners x).symm y)) •
            frameForm (chartCoframe T x) (range boundingCorners) y w +
          l ((extChartAt boundingCorners x).symm y) •
            frameForm (chartCoframe T' x) (range boundingCorners) y w) :
    ∃ g : Gauge.GaugeTransformation boundingCorners U (Gauge.specialLinearMker 4),
      (∀ (x : U) (v : TangentSpace boundingCorners x),
        matrixEnd 4 (g.maurerCartan x ![v]) = changeForm T T' x.1 v) ∧
      IsSmoothForm boundingCorners (complexPontryaginForm cov B) ∧
      (∀ x : U, pullback boundingCorners boundingCorners (Subtype.val : U → W)
          (complexPontryaginForm cov B) x = extDeriv boundingCorners
        (fun y : U => transitionFunction (l y) • Gauge.realCubicForm Complex.reCLM g y) x) ∧
      ∀ x ∉ U, complexPontryaginForm cov B x = 0 := by
  set η := complexPontryaginForm cov B
  have hmem : ∀ x, x ∈ O → x ∈ O' → x ∈ U := fun x h1 h2 => hU ▸ ⟨h1, h2⟩
  have hUO : ∀ x ∈ U, x ∈ O ∧ x ∈ O' := fun x hx => by rwa [← hU] at hx
  have hl0 : ∀ x ∉ O', ∀ᶠ y in 𝓝 x, l y = 0 := fun x hx =>
    notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hlO' h)
  have hl1 : ∀ x ∉ O, ∀ᶠ y in 𝓝 x, l y = 1 := fun x hx =>
    (notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hlO h)).mono fun _ hy =>
      (sub_eq_zero.1 hy).symm
  have hcover : ∀ x, x ∈ O ∨ x ∈ O' := fun x => by
    by_contra! h
    have h0 := (hl0 x h.2).self_of_nhds
    rw [(hl1 x h.1).self_of_nhds] at h0
    exact one_ne_zero h0
  have hu : ∀ x ∈ O, IsUnit (coframeEnd (T x)) := fun x hx => (inverse_matrixEnd (h0 x hx)).1
  have hu' : ∀ x ∈ O', IsUnit (coframeEnd (T' x)) := fun x hx => (inverse_matrixEnd (h0' x hx)).1
  -- the Pontryagin form vanishes where the connection is the one of a single frame
  have hc : ∀ (x : W) (r : ℝ), (∀ᶠ y in 𝓝 x, l y = r) →
      ∀ᶠ y in 𝓝[range boundingCorners] (extChartAt boundingCorners x x),
        l ((extChartAt boundingCorners x).symm y) = r := fun x r h => by
    have h1 := continuousAt_extChartAt_symm (I := boundingCorners) x
    rw [ContinuousAt, (extChartAt boundingCorners x).left_inv (mem_extChartAt_source x)] at h1
    exact nhdsWithin_le_nhds (h1.eventually h)
  have hT0 : ∀ x ∈ O, (∀ᶠ y in 𝓝 x, l y = 0) → η x = 0 := fun x hx hlx => by
    refine complexPontryaginForm_one_frame hcov hB (hT x) (hu x hx) ?_
    filter_upwards [hform x, hc x 0 hlx] with y hy h0 w
    rw [hy w, h0]
    simp
  have hT1 : ∀ x ∈ O', (∀ᶠ y in 𝓝 x, l y = 1) → η x = 0 := fun x hx hlx => by
    refine complexPontryaginForm_one_frame hcov hB (hT' x) (hu' x hx) ?_
    filter_upwards [hform x, hc x 1 hlx] with y hy h0 w
    rw [hy w, h0]
    simp
  have hη0 : ∀ x ∉ U, ∀ᶠ y in 𝓝 x, η y = 0 := fun x hx => by
    by_cases hxO : x ∈ O
    · filter_upwards [O.isOpen.mem_nhds hxO, (hl0 x fun h => hx (hmem x hxO h)).eventually_nhds]
        with y hy hly
      exact hT0 y hy hly
    · filter_upwards [O'.isOpen.mem_nhds ((hcover x).resolve_left hxO), (hl1 x hxO).eventually_nhds]
        with y hy hly
      exact hT1 y hy hly
  obtain ⟨g, hg⟩ := exists_frameTransition (T := T) (T' := T') (U := U) (fun x _ => hT x)
    (fun x _ => hT' x) (fun x hx => h0 x (hUO x hx).1) hd
  have h : ∀ x : U, pullback boundingCorners boundingCorners (Subtype.val : U → W) η x =
      extDeriv boundingCorners
        (fun y : U => transitionFunction (l y) • Gauge.realCubicForm Complex.reCLM g y) x :=
    fun x => pullback_eq_extDeriv_realCubicForm hg hl fun v =>
      complexPontryaginForm_two_frames hcov hB (hT x) (hu x (hUO x x.2).1) (hT' x)
        (hu' x (hUO x x.2).2) ((hl x.1).mdifferentiableAt (by simp)) (hform x) v
  refine ⟨g, hg, isSmoothForm_iff_forall_restrict.2 fun x => ?_, h,
    fun x hx => (hη0 x hx).self_of_nhds⟩
  have hΦ : ContDiff ℝ ∞ transitionFunction := by
    unfold transitionFunction
    fun_prop
  by_cases hx : x ∈ U
  · refine ⟨U, hx, ?_⟩
    rw [funext h]
    exact ((Gauge.isSmoothForm_realCubicForm _ g).real_fun_smul
      ⟨fun y : U => transitionFunction (l y),
        hΦ.contMDiff.comp (hl.comp contMDiff_subtype_val)⟩).extDeriv
  · obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (hη0 x hx)
    refine ⟨⟨V, hVo⟩, hxV, ?_⟩
    have h0 : pullback boundingCorners boundingCorners
        (Subtype.val : (⟨V, hVo⟩ : Opens W) → W) η = 0 :=
      funext fun y => (pullback_subtypeVal_apply _ η y).trans (hV y y.2)
    rw [h0]
    exact isSmoothForm_zero

omit [T2Space W] in
/-- The coefficients of the second form are smooth where both coframes are and the other one is
invertible. -/
theorem contMDiff_secondRow {T T' : W → BoundingModel →L[ℝ] (Fin 4 → ℂ)}
    (hT : ∀ x, IsSmoothCoframeAt boundingCorners T x)
    (hT' : ∀ x, IsSmoothCoframeAt boundingCorners T' x) {O' : Opens W}
    (h0' : ∀ x ∈ O', (Matrix.of fun i j => T' x (boundingBasis j) i).det ≠ 0) (x : W)
    (hx : x ∈ O') : ContMDiffAt boundingCorners 𝓘(ℝ, Fin 2 → ℂ) ∞ (secondRow T T') x := by
  have h := contMDiffAt_frameChange (hT' x) (inverse_matrixEnd (h0' x hx)).1 (hT x)
  let L : ComplexEnd 4 →L[ℝ] (Fin 2 → ℂ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) 1).comp upperBlock
  exact L.contDiff.comp_contMDiffAt h

variable [SigmaCompactSpace W]

/-- **The integrals of the Pontryagin form between two frames.**  For coframes with the last two
forms in common, the integral over a smooth chain with boundary in a subset of `O` near which the
function is zero is minus the value of a class relative to `O` which on `O'` is the pull-back of the
complex orientation of `ℂ²` by the coefficients of the second form. -/
theorem chainIntegral_complexPontryaginForm_eq
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (hB : IsSmoothBilinear B)
    {T T' : W → BoundingModel →L[ℝ] (Fin 4 → ℂ)}
    (hT : ∀ x, IsSmoothCoframeAt boundingCorners T x)
    (hT' : ∀ x, IsSmoothCoframeAt boundingCorners T' x)
    {l : W → ℝ} (hl : ContMDiff boundingCorners 𝓘(ℝ, ℝ) ∞ l) {O O' U : Opens W}
    (hU : O ⊓ O' = U) (hlO : tsupport (fun x => 1 - l x) ⊆ O) (hlO' : tsupport l ⊆ O')
    (h0 : ∀ x ∈ O, (Matrix.of fun i j => T x (boundingBasis j) i).det ≠ 0)
    (h0' : ∀ x ∈ O', (Matrix.of fun i j => T' x (boundingBasis j) i).det ≠ 0)
    (hd : ∀ x ∈ U, (Matrix.of fun i j => T' x (boundingBasis j) i).det =
      (Matrix.of fun i j => T x (boundingBasis j) i).det)
    (h2 : ∀ x v, T' x v 2 = T x v 2) (h3 : ∀ x v, T' x v 3 = T x v 3)
    (hform : ∀ x, ∀ᶠ y in 𝓝[range boundingCorners] (extChartAt boundingCorners x x), ∀ w,
      complexForm cov B x y w =
        (1 - l ((extChartAt boundingCorners x).symm y)) •
            frameForm (chartCoframe T x) (range boundingCorners) y w +
          l ((extChartAt boundingCorners x).symm y) •
            frameForm (chartCoframe T' x) (range boundingCorners) y w)
    {S : Set W} (hlS : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, l y = 0)
    {c : SmoothSimplex boundingCorners W 4 →₀ ℤ}
    (hcS : singularChainBoundary W 4 (toSingularChain 4 c) ∈ singularChainsIn W S 3)
    (hcO : singularChainBoundary W 4 (toSingularChain 4 c) ∈ singularChainsIn W O 3)
    {e : relativeCohomology ℤ W ℤ (O : Set W) 4} {f : C(O', Fin 2 → ℂ)}
    (hf : ∀ x, f x = secondRow T T' x) (hfO : MapsTo f (opensIncl O' ⁻¹' O) {0}ᶜ)
    (he : relativeCohomology.map ℤ ℤ 4 (opensIncl O') (mapsTo_preimage (opensIncl O') O) e =
      relativeCohomology.map ℤ ℤ 4 f hfO (relativeCohomology.complexGenerator 2)) :
    chainIntegral boundingCorners (complexPontryaginForm cov B) c =
      -(relativeCohomology.evalChain ℤ ℤ (toSingularChain 4 c) hcO e : ℤ) := by
  have hmem : ∀ x, x ∈ O → x ∈ O' → x ∈ U := fun x h1 h2 => hU ▸ ⟨h1, h2⟩
  have hUO : ∀ x ∈ U, x ∈ O ∧ x ∈ O' := fun x hx => by rwa [← hU] at hx
  have hl0 : ∀ x ∉ O', ∀ᶠ y in 𝓝 x, l y = 0 := fun x hx =>
    notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hlO' h)
  have hl1 : ∀ x ∉ O, ∀ᶠ y in 𝓝 x, l y = 1 := fun x hx =>
    (notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hlO h)).mono fun _ hy =>
      (sub_eq_zero.1 hy).symm
  have hcover : (O : Set W) ∪ O' = univ := eq_univ_of_forall fun x => by
    by_contra! h
    have h0 := (hl0 x fun hx => h (Or.inr hx)).self_of_nhds
    rw [(hl1 x fun hx => h (Or.inl hx)).self_of_nhds] at h0
    exact one_ne_zero h0
  have hSO : S ⊆ O := fun x hx => by
    by_contra h
    have h0 := (hlS x hx).self_of_nhds
    rw [(hl1 x h).self_of_nhds] at h0
    exact one_ne_zero h0
  have hΦ : ContDiff ℝ ∞ transitionFunction := by
    unfold transitionFunction
    fun_prop
  obtain ⟨g, hg, hη, h, hη0⟩ := exists_complexPontryaginForm_eq_extDeriv hcov hB hT hT' hl hU hlO
    hlO' h0 h0' hd hform
  have hcS' : sbdry W 3 (toSChain 4 c) ∈ DeRhamPeriods.chainsIn S 3 := by
    rw [← schainEquiv_toSingularChain]
    exact DeRhamPeriods.smallSupp_iff_mem_chainsIn.1
      (schainEquiv_boundary (toSingularChain 4 c) ▸ smallSupp_schainEquiv_iff.2 hcS)
  have hrank : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) < 5 := by
    simp
  obtain ⟨b, z, hzb, hz, hbc, hint⟩ := exists_chain_chainIntegral_eq (I := boundingCorners)
    hcover hU (Gauge.isSmoothForm_realCubicForm _ g) (Gauge.extDeriv_realCubicForm _ g) hSO hcS' hl
    hl0 hl1 hlS hΦ hη (Manifold.eq_zero_of_finrank_lt hrank _) h hη0
  rw [hint, chainIntegral_realCubicForm_eq (fun x _ => hT x) (fun x _ => hT' x)
    (fun x hx => h0 x (hUO x hx).1) hd (fun x _ => h2 x) (fun x _ => h3 x) hg hz,
    chainIntegral_sphereDirection_eq_evalChain hUO (contMDiff_secondRow hT hT' h0') hf hfO he hzb
      hcO hbc]
  have hpi := Real.pi_ne_zero
  rw [transitionFunction, transitionFunction]
  field_simp
  ring

end ComparisonTheorems.FramingNumber
