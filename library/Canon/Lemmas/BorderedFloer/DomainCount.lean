/-
The fibres of the first projection of a curve of a bordered diagram.
-/
import Canon.Lemmas.BorderedFloer.BetaCollar
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Fibres of curves in the surface

A compact piece of a curve has as many points over each value in a connected set of values that
are taken only at simple inner points.  Inside, over a point that is no point of the incoming
generator, the curve is nowhere constant, so the points there that are not simple are countably
many.  On a collar, a point with non-zero velocity is one of positive orientation.

## Main results

* `BorderedFloer.DomainCount.ncard_preimage_eq`: fibres over a connected set.
* `BorderedFloer.DomainCount.eventually_isSimple`: the points near a point inside.
* `BorderedFloer.DomainCount.countable_not_isSimple`: the bad points inside are countable.
* `BorderedFloer.DomainCount.orientation_pos`: positivity on a collar.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.DomainCount

/-- The map is injective near the point and takes its neighbourhoods to those of the value. -/
def IsSimple {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] (u : X → S) (q : X) : Prop :=
  (∃ N ∈ 𝓝 q, InjOn u N) ∧ map u (𝓝 q) = 𝓝 (u q)

/-- A set of isolated points of a second countable space is countable. -/
theorem countable_of_isolated {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {s : Set X} (h : ∀ q ∈ s, ∀ᶠ r in 𝓝[≠] q, r ∉ s) : s.Countable := by
  have : DiscreteTopology s := by
    refine discreteTopology_subtype_iff.2 fun q hq => ?_
    rw [← disjoint_iff, disjoint_principal_right]
    exact h q hq
  exact countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)

/-- A point of a compact set which is isolated in a fibre is one of finitely many. -/
theorem finite_fibre {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] [T2Space X]
    [T1Space S] {K : Set X} (hK : IsCompact K) {u : X → S} (hu : Continuous u) {z : S}
    (h : ∀ q ∈ K, u q = z → ∀ᶠ r in 𝓝[≠] q, u r ≠ z) : (K ∩ u ⁻¹' {z}).Finite := by
  refine (hK.inter_right (isClosed_singleton.preimage hu)).finite ?_
  refine isDiscrete_iff_discreteTopology.2 (discreteTopology_subtype_iff.2 fun q hq => ?_)
  rw [← disjoint_iff, disjoint_principal_right]
  exact (h q hq.1 hq.2).mono fun r hr hr' => hr hr'.2

/-- **Fibres over a connected set.**  A compact set has as many points over each point of a
preconnected set which it takes only at simple inner points. -/
theorem ncard_preimage_eq {X S : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace S]
    [T2Space S] {K : Set X} (hK : IsCompact K) {u : X → S} (hu : Continuous u) {V : Set S}
    (hV : IsPreconnected V) (hsimple : ∀ q ∈ K, u q ∈ V → K ∈ 𝓝 q ∧ IsSimple u q) {z z' : S}
    (hz : z ∈ V) (hz' : z' ∈ V) : (K ∩ u ⁻¹' {z}).ncard = (K ∩ u ⁻¹' {z'}).ncard := by
  refine hV.constant (f := fun a => (K ∩ u ⁻¹' {a}).ncard) ?_ hz hz'
  intro a ha
  refine (continuousWithinAt_const (b := (K ∩ u ⁻¹' {a}).ncard)).congr_of_eventuallyEq ?_ rfl
  set F := K ∩ u ⁻¹' {a}
  have hFs : ∀ q ∈ F, K ∈ 𝓝 q ∧ IsSimple u q := fun q hq =>
    hsimple q hq.1 (by rw [show u q = a from hq.2]; exact ha)
  have hF : F.Finite := finite_fibre hK hu fun q hq hqa => by
    obtain ⟨-, ⟨N, hN, hinj⟩, -⟩ := hFs q ⟨hq, hqa⟩
    filter_upwards [nhdsWithin_le_nhds hN, self_mem_nhdsWithin] with r hr hne hra
    exact hne (hinj hr (mem_of_mem_nhds hN) (hra.trans hqa.symm))
  obtain ⟨O, hO, hdisj⟩ := hF.t2_separation
  choose! hKq N hN hmap using fun q (hq : q ∈ F) =>
    (⟨(hFs q hq).1, (hFs q hq).2.1.choose, (hFs q hq).2.1.choose_spec, (hFs q hq).2.2⟩ :
      K ∈ 𝓝 q ∧ ∃ N, (N ∈ 𝓝 q ∧ InjOn u N) ∧ map u (𝓝 q) = 𝓝 (u q))
  set W : X → Set X := fun q => interior (O q ∩ N q ∩ K)
  have hW : ∀ q ∈ F, W q ∈ 𝓝 q := fun q hq => interior_mem_nhds.2
    (inter_mem (inter_mem ((hO q).2.mem_nhds (hO q).1) (hN q hq).1) (hKq q hq))
  have hWo : IsOpen (⋃ q ∈ F, W q) := isOpen_biUnion fun q _ => isOpen_interior
  have hout : (u '' (K \ ⋃ q ∈ F, W q))ᶜ ∈ 𝓝 a :=
    (((hK.diff hWo).image hu).isClosed.isOpen_compl.mem_nhds (by
      rintro ⟨q, ⟨hq, hq'⟩, hqa⟩
      exact hq' (mem_biUnion (show q ∈ F from ⟨hq, hqa⟩) (mem_of_mem_nhds (hW q ⟨hq, hqa⟩)))))
  have himg : (⋂ q ∈ F, u '' W q) ∈ 𝓝 a := (biInter_mem hF).2 fun q hq => by
    rw [← show u q = a from hq.2, ← hmap q hq]
    exact image_mem_map (hW q hq)
  filter_upwards [nhdsWithin_le_nhds (inter_mem hout himg)] with b hb
  symm
  have hbW : ∀ q ∈ F, ∃ r ∈ W q, u r = b := fun q hq => mem_iInter₂.1 hb.2 q hq
  choose! r hrW hrb using hbW
  refine ncard_congr (fun q _ => r q) (fun q hq => ⟨?_, hrb q hq⟩) (fun q q' hq hq' he => ?_) ?_
  · exact (interior_subset (hrW q hq)).2
  · by_contra hne
    exact disjoint_left.1 (hdisj hq hq' hne) (interior_subset (hrW q hq)).1.1
      (he ▸ (interior_subset (hrW q' hq')).1.1)
  · rintro s ⟨hsK, hsb⟩
    have hsW : s ∈ ⋃ q ∈ F, W q := by
      by_contra h
      exact hb.1 ⟨s, ⟨hsK, h⟩, hsb⟩
    obtain ⟨q, hq, hsq⟩ := mem_iUnion₂.1 hsW
    exact ⟨q, hq, (hN q hq).2 (interior_subset (hrW q hq)).1.2 (interior_subset hsq).1.2
      ((hrb q hq).trans (show b = u s from hsb.symm))⟩

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {X : Type}
  [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {J : H.StructureFamily}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}

/-- The structures induce the orientation. -/
def IsPositive (J : H.StructureFamily) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ (a : H.Surface) (w : ℂ), w ≠ 0 →
    let w' : ℂ := J t a w
    0 < ((starRingEnd ℂ) w * w').im

variable (h : Strips.IsSimpleCurve H J x y ρs Pm Pp E u v) (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J)
  (hpos : IsPositive J)
include h hJ hpos

open BorderedRiemannSurface in
/-- In a chart of the source the curve is a curve into the surface. -/
theorem isSurfaceCurveOn_chart {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) :
    CauchyTransform.IsSurfaceCurveOn J (u ∘ insideParam e) (v ∘ insideParam e)
      (insideTarget e) := by
  have := h.source.2
  exact ⟨hJ, hpos, isOpen_insideTarget e, (h.holomorphic e he).1, (h.holomorphic e he).2.1,
    fun z hz => h.isStripMap.re_mem_Ioo fun hb => disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
      (insideParam_mem_interior he hz) hb,
    (h.holomorphic e he).2.2⟩

open BorderedRiemannSurface in
/-- Near no point is the curve constant at a point that is no point of the incoming generator. -/
theorem not_eventually_eq {q : X} {a : H.Surface} (ha : a ∉ x.1) :
    ¬ ∀ᶠ r in 𝓝 q, r ∈ (𝓡∂ 2).interior X → u r = a := by
  have := h.source.2
  intro hq
  have hclopen : IsClopen {q : X | ∀ᶠ r in 𝓝 q, r ∈ (𝓡∂ 2).interior X → u r = a} := by
    refine ⟨isClosed_iff_nhds.2 fun p hp => ?_, isOpen_setOfPred_eventually_nhds⟩
    obtain ⟨U, -, hUo, hpU, -, e, he, -, A, hA, hAo, hconv, -, hAU, hcl⟩ :=
      exists_halfDisc (q := p) univ_mem
    obtain ⟨s, hsU, hs⟩ := hp U (hUo.mem_nhds hpU)
    obtain ⟨O, hO, hOo, hsO⟩ := mem_nhds_iff.1 hs
    obtain ⟨_, hO', a₀, ha₀, rfl⟩ := mem_closure_iff.1 (hcl hsU) O hOo hsO
    set g := u ∘ insideParam e
    have hall : ∀ w ∈ A, g w = a := by
      have hsub : A ⊆ {w | ∀ᶠ z in 𝓝 w, g z = a} := by
        refine hconv.isPreconnected.subset_of_closure_inter_subset
          isOpen_setOfPred_eventually_nhds ⟨a₀, ha₀, ?_⟩ fun w hw => ?_
        · filter_upwards [(continuousAt_insideParam (hA ha₀).2).preimage_mem_nhds
            (hOo.mem_nhds hO'), hAo.mem_nhds ha₀] with z hz hzA
          exact hO hz (insideParam_mem_interior he (hA hzA))
        · obtain ⟨hwc, hwA⟩ := hw
          have hgw : g w = a := by
            have hc : ContinuousAt g w := h.continuous.1.continuousAt.comp
              (continuousAt_insideParam (hA hwA).2)
            refine (isClosed_singleton (x := a)).closure_subset
              (hc.continuousWithinAt.mem_closure hwc fun z hz => ?_)
            exact hz.self_of_nhds
          rcases CauchyTransform.surface_trichotomy (isSurfaceCurveOn_chart h hJ hpos he)
            (hA hwA) with hc | ⟨hne, -, -⟩
          · exact hc.mono fun z hz => hz.trans hgw
          · exfalso
            obtain ⟨M, hM, hMo, hwM⟩ :=
              _root_.mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 hne)
            obtain ⟨z, hzM, hz⟩ := mem_closure_iff.1 hwc M hMo hwM
            by_cases hzw : z = w
            · subst hzw
              obtain ⟨r, hr, hr'⟩ :=
                ((hne.and (hz.filter_mono nhdsWithin_le_nhds))).exists
              exact hr (hr'.trans hgw.symm)
            · exact hM hzM hzw (hz.self_of_nhds.trans hgw.symm)
      exact fun w hw => (hsub hw).self_of_nhds
    filter_upwards [hUo.mem_nhds hpU] with r hr hi
    obtain ⟨w, hw, rfl⟩ : r ∈ insideParam e '' A := hAU ▸ ⟨hr, hi⟩
    exact hall w hw
  obtain ⟨p, hpc, hp⟩ := h.branchedCover.1 q
  have hp' : ∀ᶠ r in 𝓝 p, r ∈ (𝓡∂ 2).interior X → u r = a :=
    hclopen.connectedComponent_subset hq hpc
  refine ha (h.asymptotic.1.2 ▸ ⟨p, hp, ?_⟩)
  obtain ⟨s, hs, hso, hps⟩ := _root_.mem_nhds_iff.1 hp'
  by_contra hne
  obtain ⟨r, hri, hrs, hrn⟩ := ((frequently_mem_interior p).and_eventually
    (((hso.eventually_mem hps).and (h.continuous.1.continuousAt.eventually_ne hne)).filter_mono
      nhdsWithin_le_nhds)).exists
  exact hrn (hs hrs hri)

open BorderedRiemannSurface in
/-- Around an inner point over a point that is no point of the incoming generator the value is
taken at no other point and the other points are simple. -/
theorem eventually_isSimple {q : X} (hq : q ∈ (𝓡∂ 2).interior X) (hx : u q ∉ x.1) :
    ∀ᶠ r in 𝓝[≠] q, u r ≠ u q ∧ IsSimple u r := by
  have := h.source.2
  set e := chartAt (EuclideanHalfSpace 2) q
  have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ q
  have hqs : q ∈ e.source := mem_chart_source _ q
  set z₀ := EuclideanHalfSpace.toComplex (e q)
  have hz₀ : z₀ ∈ insideTarget e := toComplex_mem_insideTarget he hqs hq
  have hzq : insideParam e z₀ = q := insideParam_toComplex hqs
  rcases CauchyTransform.surface_trichotomy (isSurfaceCurveOn_chart h hJ hpos he) hz₀
    with hc | ⟨hne, -, hreg⟩
  · refine absurd ?_ (not_eventually_eq h hJ hpos (q := q) hx)
    rw [← hzq, ← map_insideParam_nhds hz₀, eventually_map]
    exact hc.mono fun z hz _ => hz
  · have hev : ∀ᶠ z in 𝓝 z₀, z ≠ z₀ → u (insideParam e z) ≠ u q ∧
        IsSimple u (insideParam e z) := by
      filter_upwards [eventually_nhdsWithin_iff.1 (hne.and hreg),
        (isOpen_insideTarget e).mem_nhds hz₀] with z hz hzt hzz
      obtain ⟨h1, ⟨N, hN, hinj⟩, hmap⟩ := hz hzz
      refine ⟨by simpa [Function.comp, hzq] using h1,
        ⟨insideParam e '' (N ∩ insideTarget e), ?_, ?_⟩, ?_⟩
      · rw [← map_insideParam_nhds hzt]
        exact image_mem_map (inter_mem hN ((isOpen_insideTarget e).mem_nhds hzt))
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        rw [hinj ha.1 hb.1 hab]
      · rw [← map_insideParam_nhds hzt, map_map]
        exact hmap
    rw [eventually_nhdsWithin_iff]
    have : ∀ᶠ r in 𝓝 q, r ≠ q → u r ≠ u q ∧ IsSimple u r := by
      rw [← hzq, ← map_insideParam_nhds hz₀, eventually_map, hzq]
      filter_upwards [hev] with z hz hne'
      exact hz fun e' => hne' (by rw [e', hzq])
    exact this

omit hJ hpos in
/-- The source is second countable. -/
theorem secondCountable : SecondCountableTopology X := by
  have := h.source.1
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  exact ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) X

/-- The inner points over one point that is no point of the incoming generator are countable. -/
theorem countable_fibre {a : H.Surface} (ha : a ∉ x.1) :
    {q | q ∈ (𝓡∂ 2).interior X ∧ u q = a}.Countable := by
  have := secondCountable h
  refine countable_of_isolated fun q hq => ?_
  exact (eventually_isSimple h hJ hpos hq.1 (hq.2 ▸ ha)).mono fun r hr hr' =>
    hr.1 (hr'.2.trans hq.2.symm)

/-- **The points inside that are not simple are countable.** -/
theorem countable_not_isSimple :
    {q | q ∈ (𝓡∂ 2).interior X ∧ u q ∉ x.1 ∧ ¬ IsSimple u q}.Countable := by
  have := secondCountable h
  refine countable_of_isolated fun q hq => ?_
  exact (eventually_isSimple h hJ hpos hq.1 hq.2.1).mono fun r hr hr' => hr'.2.2 hr.2

omit h hJ hpos

/-- The determinant of a linear map of the plane. -/
theorem det_eq_im (L : ℂ →L[ℝ] ℂ) :
    L.det = ((starRingEnd ℂ) (L 1) * L Complex.I).im := by
  show LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  ring

variable {g : ℂ → H.Surface} {s : Set ℂ}

/-- **Positivity on a collar.**  Where the velocity of a curve into the surface is not zero, it
is in every chart of the surface orientation preserving. -/
theorem orientation_pos (hg : CauchyTransform.IsSurfaceCurveOn J g id s) {z : ℂ} (hz : z ∈ s)
    (hne : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z (1 : ℂ) : ℂ) ≠ 0) {p : H.Surface}
    (hp : g z ∈ (chartAt ℂ p).source) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (chartAt ℂ p ∘ g) L z ∧
      0 < ((starRingEnd ℂ) (L 1) * L Complex.I).im := by
  have hgz : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z :=
    ((hg.smooth z hz).contMDiffAt (hg.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)
  have hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p) (g z) :=
    mdifferentiableAt_atlas (chart_mem_atlas ℂ p) hp
  refine ⟨fderiv ℝ (chartAt ℂ p ∘ g) z,
    ((hφ.comp z hgz).differentiableAt).hasFDerivAt, ?_⟩
  rw [← det_eq_im, ← mfderiv_eq_fderiv]
  show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p ∘ g) z : ℂ →L[ℝ] ℂ).det
  rw [FloerAnalysis.det_mfderiv_comp hφ hgz]
  refine mul_pos (FloerAnalysis.det_mfderiv_chartAt_pos hp) ?_
  refine lt_of_lt_of_eq ?_ (det_eq_im _).symm
  have he := hg.equation z hz
  have hp' := hg.positive z.re (Ioo_subset_Icc_self (hg.strip z hz)) (g z)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z (1 : ℂ)) hne
  simp only [id] at he
  exact lt_of_lt_of_eq hp' (congrArg
    (fun w : ℂ => ((starRingEnd ℂ) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z (1 : ℂ) : ℂ) * w).im) he.symm)

/-- Near a point where a curve into the surface is not constant, its velocity has no other
zero. -/
theorem eventually_velocity_ne_zero (hg : CauchyTransform.IsSurfaceCurveOn J g id s) {z : ℂ}
    (hz : z ∈ s) (hne : ¬ ∀ᶠ w in 𝓝 z, g w = g z) :
    ∀ᶠ w in 𝓝[≠] z, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g w (1 : ℂ) : ℂ) ≠ 0 := by
  set φ := chartAt ℂ (g z)
  have hev : ∀ᶠ w in 𝓝 z, g w ∈ φ.source ∧ w ∈ s :=
    (((hg.smooth.continuousOn).continuousAt (hg.isOpen.mem_nhds hz)).eventually
      (φ.open_source.mem_nhds (mem_chart_source ℂ _))).and
        (eventually_mem_set.2 (hg.isOpen.mem_nhds hz))
  have hne' : ¬ ∀ᶠ w in 𝓝 z, (φ ∘ g) w = (φ ∘ g) z := fun hc => hne <| by
    filter_upwards [hc, hev] with w hw hw' using φ.injOn hw'.1 (mem_chart_source ℂ _) hw
  filter_upwards [CauchyTransform.eventually_regular (CauchyTransform.isCurveAt_chart hg hz) hne',
    nhdsWithin_le_nhds hev] with w hw hw' h0
  have hd : fderiv ℝ (φ ∘ g) w (1 : ℂ) = fderiv ℝ (φ ∘ g) w 0 := by
    rw [map_zero, ← mfderiv_eq_fderiv, mfderiv_comp w
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ (g z)) hw'.1)
      (((hg.smooth w hw'.2).contMDiffAt (hg.isOpen.mem_nhds hw'.2)).mdifferentiableAt (by simp))]
    exact (congrArg (fun a => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (g z)) (g w) a) h0).trans
      (map_zero (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (g z)) (g w)))
  exact one_ne_zero (hw.1 hd)

end BorderedFloer.DomainCount
