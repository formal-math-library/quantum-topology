/-
The kernel of a model and translations.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.KernelMotion
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsValues
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelFibre

/-!
# Families of translates in a model

Let families of sections of a model, with parameters, give maps that are translates of its curve,
and be differentiable at the zero of the curve.  Then so is the translation, and if its derivative
is zero so are those of the parameters and of the values: the curve is not moved to first order.
So the kernel of a model of a curve of index one is seen by every quantity that translation moves.

## Main results

* `BorderedFloer.Strips.CurveModel.hasDerivAt_curve`: the velocity in a reading chart.
* `BorderedFloer.Strips.CurveModel.exists_speed`: **the speed**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric Asymptotics HeegaardFloer FloerAnalysis StripCover

noncomputable section

set_option maxSynthPendingDepth 3

namespace BorderedFloer.Strips

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace SourceCover

variable {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {r : ℝ} {d : ℕ}

/-- The patched value at a point is continuous and linear in the family. -/
theorem exists_patchEval (C : SourceCover H u v Pm Pp E r)
    (L : Fin C.size → Fin C.size → X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (hp : 2 < p) (hp' : p ≠ ⊤)
    {i : Fin C.size} {q : X} (hq : q ∈ (C.chart i).source) :
    ∃ T : (Fin C.size → TR.StripSections d p) →L[ℝ] (Fin d → ℂ),
      ∀ η, T η = C.patch L η i q := by
  refine ⟨∑ j, C.plateau j q • (L i j q).comp (((BoundedContinuousFunction.evalCLM ℝ
    (Complex.equivRealProdCLM ((C.chart j).toFun q))).comp (TR.stripEval hp hp')).comp
      (ContinuousLinearMap.proj j)), fun η => ?_⟩
  rw [SourceCover.patch, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases eq_or_ne (C.plateau j q) 0 with h | h
  · simp [h]
  · simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      BoundedContinuousFunction.evalCLM_apply, TR.stripEval_apply]
    rw [TR.stripClamp_of_mem]
    simpa [strip, closedStrip] using ((C.chart j).mem_region
      (C.mem_source hq (C.plateau_subset j (subset_tsupport _ h)))).2

end SourceCover

namespace CurveModel

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {Jp : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V Jp U₀ p₀ u v Pm Pp E ι κ)
  {η : ℝ → Fin M.cover.size → TR.StripSections 1 p}
  {η' : Fin M.cover.size → TR.StripSections 1 p}

variable (hp : 2 < p) (hp' : p ≠ ⊤) (hη : HasDerivAt η η' 0)
  (hcurve : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, ∀ q ∈ (M.cover.chart i).source,
    M.curve (η s) q = M.point i q (M.cover.patch (M.cover.frameChange M.centre) (η s) i q))
  (hsmall : ∀ i, ∀ q ∈ (M.cover.chart i).source,
    ‖M.cover.patch (M.cover.frameChange M.centre) (η 0) i q‖ < M.radius)
include hp hp' hη hcurve hsmall

/-- **The velocity in a reading chart**, inside off east infinity. -/
theorem hasDerivAt_curve {i : Fin M.cover.size} {x : ℝ × ℝ} (hx : x ∈ M.offEast i) :
    let q := chartPoint (M.cover.chart i) x
    let w := M.cover.patch (M.cover.frameChange M.centre) (η 0) i q
    HasDerivAt (fun s => M.cover.readingChart i (M.curve (η s) q))
      (scalarEquiv (fderiv ℝ (M.fibre i x) w
        (M.cover.patch (M.cover.frameChange M.centre) η' i q))) 0 := by
  intro q w
  obtain ⟨hxs, hq, hqE⟩ := M.of_mem_offEast hx
  obtain ⟨T, hT⟩ := M.cover.exists_patchEval (M.cover.frameChange M.centre) hp hp' (i := i) hq
  have hd : DifferentiableAt ℝ (M.fibre i x) w := by
    obtain ⟨⟨L, hL⟩, -⟩ := (M.fibre_facts i).2 x hx w (mem_ball_zero_iff.2 (hsmall i q hq))
    by_contra hnd
    have h0 : (L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) = 0 := hL.trans
      (fderiv_zero_of_not_differentiableAt hnd)
    have := DFunLike.congr_fun h0 (fun _ => 1)
    exact one_ne_zero (congrFun ((map_eq_zero_iff L L.injective).1 this) 0)
  have h1 : HasDerivAt (fun s => M.cover.patch (M.cover.frameChange M.centre) (η s) i q)
      (M.cover.patch (M.cover.frameChange M.centre) η' i q) 0 := by
    simpa only [Function.comp_def, hT] using T.hasFDerivAt.comp_hasDerivAt 0 hη
  refine (scalarEquiv.hasFDerivAt.comp_hasDerivAt 0
    (hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1)).congr_of_eventuallyEq ?_
  filter_upwards [hcurve] with s hs
  rw [Function.comp_apply, Function.comp_apply, M.scalarEquiv_fibre, hs i q hq]

/-- A velocity that is zero has zero value. -/
theorem patch_eq_zero_of_velocity {i : Fin M.cover.size} {x : ℝ × ℝ} (hx : x ∈ M.offEast i)
    (h0 : deriv (fun s => M.cover.readingChart i
      (M.curve (η s) (chartPoint (M.cover.chart i) x))) 0 = 0) :
    M.cover.patch (M.cover.frameChange M.centre) η' i (chartPoint (M.cover.chart i) x) = 0 := by
  obtain ⟨hxs, hq, hqE⟩ := M.of_mem_offEast hx
  obtain ⟨⟨L, hL⟩, -⟩ := (M.fibre_facts i).2 x hx _ (mem_ball_zero_iff.2
    (hsmall i _ hq))
  have h := (M.hasDerivAt_curve hp hp' hη hcurve hsmall hx).deriv
  rw [h0, ← hL, eq_comm, map_eq_zero_iff _ scalarEquiv.injective] at h
  exact (map_eq_zero_iff L L.injective).1 h

variable [BorderedRiemannSurface X] {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
  (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {b : ℝ → M.data.Parameter} {b' : M.data.Parameter}
  (hb : HasDerivAt b b' 0) (hb0 : b 0 = 0) (hu : M.curve (η 0) = u)
  {τ : ℝ → ℝ} (hτ0 : τ 0 = 0)
  (hmove : ∀ c : StripChart v, Disjoint c.source (Pm ∪ Pp) → EqOn c.toFun v c.source →
    ∀ r ∈ c.source, r ∉ (𝓡∂ 2).boundary X →
      ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface, u r ∈ φ.source →
        (fun s => φ (M.curve (η s) r) -
          φ (u (c.invFun (M.data.deform (b s) r + τ s * Complex.I)))) =o[𝓝 0] fun s : ℝ => s)
  (hlevel : ∀ l, ∃ q ∈ E, v q = M.data.centre l)
  (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
    (closedBall (M.data.centre l') (M.data.bump l').rOut))
  (himm : ∀ i, 2 ≤ M.data.order i →
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ (M.data.disc i).symm) 0))
include hJ h hb hb0 hu hτ0 hmove hlevel hsep himm

omit hu hlevel hsep in
/-- At rest the parameters of the unfoldings stand still. -/
theorem unfolding_eq_zero (hθ : HasDerivAt τ 0 0) (l : ι) : b'.1 l = 0 := by
  rcases Nat.lt_or_ge 1 (M.data.order l) with hl | hl
  swap
  · exact funext fun j => absurd j.2 (by omega)
  set i := M.disc l
  set T := M.data.disc l
  obtain ⟨hcore, hnb, hs, hci⟩ := M.disc_chart l
  have h0T : (0 : ℂ) ∈ T.target :=
    M.data.closedBall_subset l (mem_closedBall_self (M.data.cut l).rOut_pos.le)
  have hq0 : T.symm 0 ∈ (M.cover.chart i).source :=
    hcore ⟨0, mem_closedBall_self (M.data.cut l).rOut_pos.le, rfl⟩
  have hψ : M.cover.readingChart i ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface :=
    have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
    (M.cover.readingChart i).mem_maximalAtlas_of_contMDiffOn (M.cover.contMDiffOn_readingChart i).1
      (M.cover.contMDiffOn_readingChart i).2
  set g : ℂ → ℝ × ℝ := fun φ => Complex.equivRealProdCLM (1 / 2 + φ / (4 * M.scale l))
  have hgcoord : ∀ᶠ φ in 𝓝 (0 : ℂ), φ ∈ T.target ∧ T.symm φ ∈ (M.cover.chart i).source ∧
      g φ ∈ M.offEast i ∧ chartPoint (M.cover.chart i) (g φ) = T.symm φ := by
    filter_upwards [T.open_target.mem_nhds h0T,
      (T.continuousAt_symm h0T).eventually_mem ((M.cover.chart i).open_source.mem_nhds hq0)]
      with φ hφ hφs
    have hco : (M.cover.chart i).toFun (T.symm φ) = 1 / 2 + φ / (4 * M.scale l) := by
      rw [hci hφs]
      show 1 / 2 + T (T.symm φ) / _ = _
      rw [T.right_inv hφ]
    have hcp : chartPoint (M.cover.chart i) (g φ) = T.symm φ := by
      rw [chartPoint, ContinuousLinearEquiv.symm_apply_apply, ← hco]
      exact (M.cover.chart i).left_inv' hφs
    have hb' : T.symm φ ∉ (𝓡∂ 2).boundary X := M.data.inside l _ (T.map_target hφ)
    have hre : (1 / 2 + φ / (4 * M.scale l) : ℂ).re ∈ Ioo (0 : ℝ) 1 :=
      hco ▸ not_not.1 fun h' => hb' (((M.cover.chart i).mem_boundary_iff _ hφs).2 h')
    refine ⟨hφ, hφs, ⟨⟨?_, ?_⟩, ?_⟩, hcp⟩
    · rw [mem_interior_iff_mem_nhds]
      exact mem_of_superset (((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage
        continuous_fst).mem_nhds hre) fun a ha => ⟨Ioo_subset_Icc_self ha, mem_univ _⟩
    · show toC (g φ) ∈ (M.cover.chart i).region
      rw [ContinuousLinearEquiv.symm_apply_apply, ← hco]
      exact ((M.cover.chart i).mem_region hφs).1
    · show chartPoint (M.cover.chart i) (g φ) ∉ E
      rw [hcp]
      exact fun hE => hb' (h.punctures.2.1 (Or.inr hE))
  obtain ⟨-, hsrc0, hoff0, hcp0⟩ := hgcoord.self_of_nhds
  set W := fun φ => M.cover.patch (M.cover.frameChange M.centre) (η 0) i (T.symm φ)
  set K := fun φ => M.cover.patch (M.cover.frameChange M.centre) η' i (T.symm φ)
  have hpatch : ∀ f : Fin M.cover.size → TR.StripSections 1 p, ContinuousAt
      (fun φ => M.cover.patch (M.cover.frameChange M.centre) f i (T.symm φ)) 0 := fun f => by
    have h1 := ((M.cover.continuousOn_patch (M.isFrame h.boundary h.isStripMap) hp hp' i).comp
      (continuousOn_const.prodMk continuousOn_id) (fun q hq => ⟨mem_univ f, hq⟩))
    exact (h1.continuousAt ((M.cover.chart i).open_source.mem_nhds hsrc0)).comp
      (T.continuousAt_symm h0T)
  obtain ⟨hsmooth, -⟩ := M.fibre_facts i
  have hO : IsOpen (M.offEast i ×ˢ ball (0 : Fin 1 → ℂ) M.radius) :=
    (M.isOpen_offEast i).prod isOpen_ball
  set G := fun φ => scalarEquiv
    (fderiv ℝ (fun q : (ℝ × ℝ) × (Fin 1 → ℂ) => M.fibre i q.1 q.2) (g φ, W φ) (0, K φ))
  have hpair : ContinuousAt (fun φ => (g φ, W φ)) 0 :=
    (show Continuous g by fun_prop).continuousAt.prodMk (hpatch (η 0))
  have hmem0 : (g 0, W 0) ∈ M.offEast i ×ˢ ball (0 : Fin 1 → ℂ) M.radius :=
    ⟨hoff0, mem_ball_zero_iff.2 (hsmall i _ hsrc0)⟩
  have hG : ContinuousAt G 0 := by
    have hder : ContinuousAt (fun φ =>
        fderiv ℝ (fun q : (ℝ × ℝ) × (Fin 1 → ℂ) => M.fibre i q.1 q.2) (g φ, W φ)) 0 :=
      ContinuousAt.comp (x := (0 : ℂ)) (f := fun φ => (g φ, W φ))
        ((hsmooth.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt (hO.mem_nhds hmem0))
        hpair
    exact scalarEquiv.continuous.continuousAt.comp
      (hder.clm_apply (continuousAt_const.prodMk (hpatch η')))
  refine unfolding_eq_zero_of_still (ψ := M.cover.readingChart i) (C := ‖G 0‖ + 1) M.data hJ h hb
    hb0 hτ0 hmove hθ (himm l hl) hψ (M.cover.mapsTo_readingChart i (M.cover.mem_nbhd hq0)) ?_
  filter_upwards [hgcoord.filter_mono nhdsWithin_le_nhds,
    (hG.norm.eventually_lt continuousAt_const (lt_add_one ‖G 0‖)).filter_mono nhdsWithin_le_nhds,
    (hpair.eventually_mem (hO.mem_nhds hmem0)).filter_mono nhdsWithin_le_nhds]
    with φ ⟨_, hφs, hoff, hcp⟩ hlt hmem
  refine ⟨G φ, hlt.le, ?_⟩
  have hd := M.hasDerivAt_curve hp hp' hη hcurve hsmall hoff
  simp only [hcp] at hd
  convert hd using 2
  have hfull := ((hsmooth.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
  have hpart := hfull.comp (W φ) (hasFDerivAt_prodMk_right (g φ) (W φ))
  exact congrArg (fun L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) => L (K φ)) hpart.fderiv.symm

omit himm in
/-- The heights of the levels move against the translation. -/
theorem shift_add_eq_zero {θ : ℝ} (hθ : HasDerivAt τ θ 0) (l : κ) : b'.2 l + θ = 0 := by
  obtain ⟨q₀, hq₀, hvq⟩ := hlevel l
  have hq₀P : q₀ ∉ Pm ∪ Pp := fun h' => disjoint_left.1 h.punctures.2.2.2 h' hq₀
  obtain ⟨i, hi⟩ : ∃ i, M.cover.psi i q₀ ≠ 0 := by
    by_contra h'
    push Not at h'
    have h1 := M.cover.psi.sum_eq_one (mem_univ q₀)
    rw [finsum_eq_sum_of_fintype, Finset.sum_eq_zero fun l _ => h' l] at h1
    exact zero_ne_one h1
  have hqi : q₀ ∈ (M.cover.chart i).source :=
    (M.cover.source_eq i).symm.subset ⟨M.cover.psi_subset i (subset_tsupport _ hi), hq₀P⟩
  have hiE : ¬ Disjoint (M.cover.nbhd i) E := not_disjoint_iff.2 ⟨q₀, M.cover.mem_nbhd hqi, hq₀⟩
  set K := fun r => M.cover.patch (M.cover.frameChange M.centre) η' i r
  have hKc : ContinuousAt K q₀ := by
    have h1 := ((M.cover.continuousOn_patch (M.isFrame h.boundary h.isStripMap) hp hp' i).comp
      (continuousOn_const.prodMk continuousOn_id) (fun q hq => ⟨mem_univ η', hq⟩))
    exact h1.continuousAt ((M.cover.chart i).open_source.mem_nhds hqi)
  refine Strips.shift_add_eq_zero (l := l) (C := ‖K q₀‖ + 1)
    (N := (M.cover.chart i).source ∩ {r | ‖K r‖ < ‖K q₀‖ + 1}) M.data hJ h hb hb0 hτ0 hmove hθ
    hq₀ hvq (fun l' hl' => ?_) (inter_mem ((M.cover.chart i).open_source.mem_nhds hqi)
      (hKc.norm.eventually_lt continuousAt_const (lt_add_one _))) fun r ⟨hr, hrK⟩ hrb => ?_
  · have := disjoint_left.1 (hsep hl'.symm) (mem_closedBall_self (M.data.bump l).rOut_pos.le)
    rw [mem_closedBall, not_le] at this
    rwa [hvq]
  have hrE : r ∉ E := fun hE => hrb (h.punctures.2.1 (Or.inr hE))
  obtain ⟨T, hT⟩ := M.cover.exists_patchEval (M.cover.frameChange M.centre) hp hp' (i := i) hr
  have hTd : HasDerivAt (fun s => scalarEquiv (T (η s))) (scalarEquiv (T η')) 0 :=
    scalarEquiv.hasFDerivAt.comp_hasDerivAt 0 (T.hasFDerivAt.comp_hasDerivAt 0 hη)
  have hd := (hTd.cexp.const_mul (H.endChart (M.centre r)))
  have hev : (fun s => H.endChart (M.curve (η s) r)) =ᶠ[𝓝 0]
      fun s => H.endChart (M.centre r) * Complex.exp (scalarEquiv (T (η s))) := by
    have hsm : ∀ᶠ s in 𝓝 (0 : ℝ), ‖T (η s)‖ < M.radius :=
      (T.continuous.continuousAt.comp hη.continuousAt).norm.eventually_lt continuousAt_const
        (by simpa [hT] using hsmall i r hr)
    filter_upwards [hcurve, hsm] with s hs hs'
    rw [hs i r hr, ← hT, point, if_neg hiE,
      H.endChart.right_inv (M.east_value hiE (M.cover.mem_nbhd hr) hs').1]
  refine ⟨_, ?_, hd.congr_of_eventuallyEq hev⟩
  have hu0 : H.endChart (u r) = H.endChart (M.centre r) * Complex.exp (scalarEquiv (T (η 0))) := by
    exact (congrArg H.endChart (congrFun hu r)).symm.trans hev.self_of_nhds
  rw [← mul_assoc, ← hu0, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine le_trans ?_ hrK.le
  rw [hT]
  exact norm_le_pi_norm _ 0

/-- **The speed of translates.**  Families of translates of the curve through it move at a speed,
and at speed zero neither the parameters nor the values move. -/
theorem exists_speed (hτ : ContinuousAt τ 0) {c : StripChart v}
    (hc : Disjoint c.source (Pm ∪ Pp)) (hcv : EqOn c.toFun v c.source) {r : X}
    (hr : r ∈ c.source) (hrb : r ∉ (𝓡∂ 2).boundary X) {i : Fin M.cover.size}
    (hri : r ∈ (M.cover.chart i).source)
    (hI : fderiv ℝ (fun z => M.cover.readingChart i (u (c.invFun z))) (v r) Complex.I ≠ 0) :
    ∃ θ, HasDerivAt τ θ 0 ∧ (θ = 0 → b' = 0 ∧ ∀ i, ∀ q ∈ (M.cover.chart i).source,
      M.cover.patch (M.cover.frameChange M.centre) η' i q = 0) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have hψ : ∀ i, M.cover.readingChart i ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface := fun i =>
    (M.cover.readingChart i).mem_maximalAtlas_of_contMDiffOn (M.cover.contMDiffOn_readingChart i).1
      (M.cover.contMDiffOn_readingChart i).2
  have hoff : ∀ {i : Fin M.cover.size} {r : X}, r ∈ (M.cover.chart i).source →
      r ∉ (𝓡∂ 2).boundary X →
      Complex.equivRealProdCLM ((M.cover.chart i).toFun r) ∈ M.offEast i ∧
        chartPoint (M.cover.chart i) (Complex.equivRealProdCLM
          ((M.cover.chart i).toFun r)) = r := by
    intro i r hr hrb
    have hcp : chartPoint (M.cover.chart i)
        (Complex.equivRealProdCLM ((M.cover.chart i).toFun r)) = r := by
      rw [chartPoint, ContinuousLinearEquiv.symm_apply_apply]
      exact (M.cover.chart i).left_inv' hr
    have hre : ((M.cover.chart i).toFun r).re ∈ Ioo (0 : ℝ) 1 :=
      not_not.1 fun h' => hrb (((M.cover.chart i).mem_boundary_iff r hr).2 h')
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hcp⟩
    · rw [mem_interior_iff_mem_nhds]
      exact mem_of_superset (((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage
        continuous_fst).mem_nhds hre) fun a ha => ⟨Ioo_subset_Icc_self ha, mem_univ _⟩
    · show toC _ ∈ (M.cover.chart i).region
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact ((M.cover.chart i).mem_region hr).1
    · show chartPoint (M.cover.chart i) _ ∉ E
      rw [hcp]
      exact fun hE => hrb (h.punctures.2.1 (Or.inr hE))
  have hvel : ∀ {i : Fin M.cover.size} {r : X}, r ∈ (M.cover.chart i).source →
      r ∉ (𝓡∂ 2).boundary X → ∃ a, HasDerivAt
        (fun s => M.cover.readingChart i (M.curve (η s) r)) a 0 := by
    intro i r hr hrb
    obtain ⟨hx, hcp⟩ := hoff hr hrb
    have hd := M.hasDerivAt_curve hp hp' hη hcurve hsmall hx
    simp only [hcp] at hd
    exact ⟨_, hd⟩
  obtain ⟨a, ha⟩ := hvel hri hrb
  obtain ⟨θ, hθ⟩ := exists_shift_speed M.data hJ h hb hb0 hτ0 hmove hc hcv hr hrb (hψ i)
    (M.cover.mapsTo_readingChart i (M.cover.mem_nbhd hri)) ha hτ hI
  refine ⟨θ, hθ, ?_⟩
  rintro rfl
  have hb' : b' = 0 := Prod.ext
    (funext fun l => M.unfolding_eq_zero hp hp' hη hcurve hsmall hJ h hb hb0 hτ0 hmove himm
      hθ l)
    (funext fun l => by
      simpa using M.shift_add_eq_zero hp hp' hη hcurve hsmall hJ h hb hb0 hu hτ0 hmove hlevel hsep
        hθ l)
  refine ⟨hb', fun j q hq => ?_⟩
  -- off the centres the values stand still, so they do everywhere
  have hgood : ∀ q ∈ (M.cover.chart j).source, q ∉ (𝓡∂ 2).boundary X →
      (∀ l, q ∈ (M.data.disc l).source → M.data.disc l q ≠ 0) →
      M.cover.patch (M.cover.frameChange M.centre) η' j q = 0 := by
    intro q hq hqb hne
    obtain ⟨hx, hcp⟩ := hoff hq hqb
    obtain ⟨c', hqc, hc', hcv'⟩ := exists_chart_of_ne_centre (ρs := ρs) M.data (h := h) hqb hne
    obtain ⟨a, ha⟩ := hvel hq hqb
    have h1 := velocity_eq M.data hJ h hb hb0 hτ0 hmove hc' hcv' hqc hqb (hψ j)
      (M.cover.mapsTo_readingChart j (M.cover.mem_nbhd hq)) ha hθ
    rw [hb', M.data.deform_zero, sub_self, zero_add, Complex.ofReal_zero, zero_mul, map_zero] at h1
    have h2 := M.patch_eq_zero_of_velocity hp hp' hη hcurve hsmall hx (by
      rw [hcp]
      exact ha.deriv.trans h1)
    rwa [hcp] at h2
  set cj := M.cover.chart j
  set z := cj.toFun q
  have hz : z ∈ cj.region ∩ closedStrip := cj.target_eq.subset (cj.map_source' hq)
  set d : ℝ := if z.re ≤ 1 / 2 then 1 else -1
  have hpath : Tendsto (fun ε : ℝ => z + (ε * d : ℝ)) (𝓝[>] 0) (𝓝 z) := by
    have hc' : Continuous fun ε : ℝ => z + ((ε * d : ℝ) : ℂ) := by fun_prop
    simpa using (hc'.tendsto 0).mono_left nhdsWithin_le_nhds
  set F := cj.toFun '' ((fun l => (M.data.disc l).symm 0) '' univ)
  have hFfin : F.Finite := (finite_univ.image _).image _
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z + (ε * d : ℝ) ∈ cj.region ∩ openStrip ∧
      z + (ε * d : ℝ) ∉ F := by
    have hd : d = 1 ∨ d = -1 := by simp only [d]; split_ifs <;> simp
    filter_upwards [hpath.eventually (cj.open_region.mem_nhds hz.1),
      hpath.eventually ((hFfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
        (fun h' : z ∈ F \ {z} => h'.2 rfl)),
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε h1 h2 h3
    have hne : z + (ε * d : ℝ) ≠ z := by
      have : ε * d ≠ 0 := mul_ne_zero h3.1.ne' (by rcases hd with e | e <;> simp [e])
      simpa using this
    refine ⟨⟨h1, ?_⟩, fun hF => h2 ⟨hF, hne⟩⟩
    have h4 : z.re ∈ Icc (0 : ℝ) 1 := hz.2
    show (z + (ε * d : ℝ)).re ∈ Ioo (0 : ℝ) 1
    simp only [Complex.add_re, Complex.ofReal_re, d]
    split_ifs with h5 <;> constructor <;> nlinarith [h3.1, h3.2, h4.1, h4.2]
  have hcont : ContinuousWithinAt
      (fun z' => M.cover.patch (M.cover.frameChange M.centre) η' j (cj.invFun z')) cj.target z := by
    have h1 := ((M.cover.continuousOn_patch (M.isFrame h.boundary h.isStripMap) hp hp' j).comp
      (continuousOn_const.prodMk continuousOn_id) (fun q hq => ⟨mem_univ η', hq⟩))
    exact (h1.comp cj.continuousOn_invFun fun z' hz' => cj.map_target' hz') z (cj.map_source' hq)
  have hlim := hcont.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hpath, hev.mono fun ε hε => by
    rw [cj.target_eq]
    exact ⟨hε.1.1, openStrip_subset_closedStrip hε.1.2⟩⟩)
  rw [show cj.invFun z = q from cj.left_inv' hq] at hlim
  refine tendsto_nhds_unique hlim (tendsto_nhds_of_eventually_eq (hev.mono fun ε hε => ?_))
  have hzt : z + (ε * d : ℝ) ∈ cj.target := by
    rw [cj.target_eq]
    exact ⟨hε.1.1, openStrip_subset_closedStrip hε.1.2⟩
  refine hgood _ (cj.map_target' hzt) (fun hb'' => ?_) fun l hl hl0 => hε.2 ?_
  · exact ((cj.mem_boundary_iff _ (cj.map_target' hzt)).1 hb'')
      (by rw [cj.right_inv' hzt]; exact hε.1.2)
  · refine ⟨_, ⟨l, trivial, rfl⟩, ?_⟩
    show cj.toFun ((M.data.disc l).symm 0) = _
    rw [← hl0, (M.data.disc l).left_inv hl]
    exact cj.right_inv' hzt

end CurveModel

end BorderedFloer.Strips
