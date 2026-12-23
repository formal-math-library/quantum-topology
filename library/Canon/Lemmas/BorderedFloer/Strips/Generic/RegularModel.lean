/-
A regular model at a curve of index one of a generic structure.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.StoryModel
import Canon.Lemmas.BorderedFloer.Strips.Generic.StratumModel
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.CurveBelowRadius
import Canon.Lemmas.BorderedFloer.Strips.Transversality.ModelSurjectivity

/-!
# A regular model at a curve of index one

Where the kernels at the map of an embedded curve of index one move by translation, the model at
the curve in a given flat system has the curve as a zero below a change radius at which the
derivative is onto with a line as kernel and Fredholm in the sections, the values near those of
the curve have small differences from the centre, and the vectors of the line move by translation.
The change radius is as small as wanted for one radius of the models.  These are the data of a
story of a broken curve and of a degenerate curve at east infinity.

## Main results

* `BorderedFloer.Strips.exists_regularModel`: the model.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory Asymptotics HeegaardFloer FloerAnalysis StripCover Function

noncomputable section

set_option maxSynthPendingDepth 3

namespace BorderedFloer.Strips

open Linear CurveModel

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {x y : H.Generator} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- **The regular model.** -/
theorem exists_regularModel (K : H.structuresSplitOver V) (hV : V ∈ 𝓝 H.puncture)
    (hVc : closure V ⊆ H.endChart.source) (e : FlatSystem H) {Va : H.Surface → ℂ}
    (hVa : IsAngularField H Va) (hg : 0 < H.genus)
    (hc : H.IsEmbeddedCurve (K.1 : H.StructureFamily) x y ρs Pm Pp E u v) (hn : H.IsDomain u n)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H Pm Pp u v w) (hindex : H.embeddedIndex x y n ρs = 1)
    (hne : ∃ q, u q ∉ x.1) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hmv : MovesByTranslation (fun K : H.structuresSplitOver V =>
      tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs) p K w) :
    let hv := (isSimpleCurve_of_isCurve hc).isStripMap
    ∃ ρ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ (ι : Type) (_ : Fintype ι)
      (M : CurveModel H V (fun _ : ℝ => K.1) univ 0 u v Pm Pp E ι (Fin ρs.length))
      (t : Fin ρs.length → ℝ) (δ : ℝ)
      (ξ : (M.cover.system hv (M.isFrame hc.boundary hv)).sections p)
      (hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) (M.valueStructure ξ.1)),
      M.radius = ρ ∧ δ ≤ ε ∧ StrictMono t ∧ (∀ l, M.data.centre l = 1 + t l * Complex.I) ∧
      (Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
        (closedBall (M.data.centre l') (M.data.bump l').rOut)) ∧
      (∀ q ∈ E, ∃ l, M.data.centre l = v q) ∧ (∀ i, 2 ≤ M.data.order i) ∧ M.system = e ∧
      (∀ i, ∀ q ∈ (Pm ∪ Pp) ∩ M.cover.nbhd i, M.cover.readingChart i = flatChartAt H (u q)) ∧
      M.IsChangeRadius δ ∧ M.curve ξ.1 = u ∧
      (∀ i, IsSmoothDecaying (CR.rep ((ξ : Fin M.cover.size → TR.StripSections 1 p) i))) ∧
      (∀ i, ∀ q ∈ (M.cover.chart i).source,
        ‖M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q‖ ≤ δ / 2) ∧
      (∀ i a, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hc.boundary hv)) p ξ.1 i) a‖ ≤
        δ / 2) ∧
      (∀ i, ∀ q ∈ (M.cover.chart i).source, q ∈ tsupport (M.cover.psi i) → q ∉ E →
        M.lead i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))
          (M.base, M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q) =
            M.valueStructure ξ.1 i q) ∧
      ((0 : M.data.Parameter), ξ) ∈ M.structureDomain hv (M.isFrame hc.boundary hv)
        (ContinuousLinearMap.id ℝ M.data.Parameter) ∧
      M.structureEquation hv (M.isFrame hc.boundary hv)
        (SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) hK) hp'
        (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ) = 0 ∧
      Surjective (M.structureDeriv hv (M.isFrame hc.boundary hv)
        (SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) hK) hp'
        (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ)) ∧
      Module.finrank ℝ (M.structureDeriv hv (M.isFrame hc.boundary hv)
        (SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) hK) hp'
        (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ)).ker = 1 ∧
      (∃ η₀ > 0, ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ closure (M.cover.nbhd i),
        let c := M.cover.readingChart i
        u q ∈ c.source ∧ (M.centre q, u q) ∈ M.system.domain ∧ ∀ z : ℂ, ‖z - c (u q)‖ < η₀ →
          z ∈ c.target ∧ (M.centre q, c.symm z) ∈ M.system.domain ∧
            ‖flatDifference M.system c (M.centre q) (c.symm z)‖ < δ / 2 ∧
            M.expMap i (c (M.centre q))
              (flatDifference M.system c (M.centre q) (c.symm z)) = z) ∧
      (∀ i, ∀ q ∈ (M.cover.chart i).source,
        M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q =
          M.cover.fibreReading M.system M.centre i q (u q)) ∧
      ((M.structureDeriv hv (M.isFrame hc.boundary hv)
        (SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) hK) hp'
        (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ)).comp
          (ContinuousLinearMap.inr ℝ M.data.Parameter _)).IsFredholm ∧
      ∀ a, M.structureDeriv hv (M.isFrame hc.boundary hv)
          (SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) hK) hp'
          (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ) a = 0 →
        ∃ (b : ℝ → M.data.Parameter) (η : ℝ → Fin M.cover.size → TR.StripSections 1 p)
          (τ : ℝ → ℝ),
          b 0 = 0 ∧ η 0 = ξ.1 ∧ τ 0 = 0 ∧ ContinuousAt τ 0 ∧ HasDerivAt b a.1 0 ∧
          HasDerivAt η a.2.1 0 ∧
          (∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, ∀ q ∈ (M.cover.chart i).source, M.curve (η s) q =
            M.point i q (M.cover.patch (M.cover.frameChange M.centre) (η s) i q)) ∧
          ∀ c : StripChart v, Disjoint c.source (Pm ∪ Pp) → EqOn c.toFun v c.source →
            ∀ r ∈ c.source, r ∉ (𝓡∂ 2).boundary X →
              ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface, u r ∈ φ.source →
                (fun s => φ (M.curve (η s) r) -
                  φ (u (c.invFun (M.data.deform (b s) r + τ s * Complex.I)))) =o[𝓝 0]
                    fun s : ℝ => s := by
  intro hv
  have hs := isSimpleCurve_of_isCurve hc
  refine (hs.exists_branchModel_system K hV hVa e).imp fun ρ hρ => hρ.imp_right fun hρ ε hε => ?_
  refine (hρ ε hε).elim fun ι hι => hι.elim fun iι hι =>
    hι.elim fun M hM => hM.elim fun t hM => ?_
  have ⟨hrad, ht, hcen, hsep, hE, hord, _, hsys, hread₀, hcentre, hM'⟩ := hM
  refine hM'.elim fun δ hM' => hM'.elim fun η₀ hM' => ?_
  have ⟨hδε, hδ, hη₀, hclose⟩ := hM'
  refine (M.exists_section_below_radius hs K.2 hδ hη₀ hclose hp hp').elim fun ξ hξ' => ?_
  have hcurve := hξ'.1
  have hsm := hξ'.2.1
  have hξ := hξ'.2.2.1
  have hread := hξ'.2.2.2.1
  have hdom₀ := hξ'.2.2.2.2.1
  have hdom' := hξ'.2.2.2.2.2
  have hδ2 : δ / 2 < δ := half_lt_self hδ.pos
  have hpatch := fun i q hq => (hξ i q hq).2
  have hK := M.isFibreStructure_valueStructure hv hc.boundary hδ (fun i => (hsm i).smooth)
    fun i q hq => (hpatch i q hq).trans_lt hδ2
  have hL' := SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) hK
  refine (M.exists_branchedSystem hv hc.boundary hord (g := Pm.ncard) rfl hp hp').elim
    fun hL₀ _ => ?_
  refine (M.exists_isFredholm_structureDeriv hv hc.boundary
    (ContinuousLinearMap.id ℝ M.data.Parameter) hp hp' hδ ξ hsm hδ2 hpatch hdom' hL₀).elim
    fun _ hFr => ?_
  have hdom := hFr.1
  refine (M.exists_directions_surjective
    (ContinuousLinearMap.id ℝ M.data.Parameter) hs rfl hVc hp hp' hδ ξ hcurve hsm hpatch hread
    hdom' hL').elim fun m hY => hY.elim fun Y hdir => ?_
  have hzero : M.structureEquation hv (M.isFrame hc.boundary hv) hL' hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ) = 0 := by
    refine Subtype.ext ((M.coe_structureEquation (hv := hv) (hL := M.isFrame hc.boundary hv)
      (hL' := hL') (hp' := hp') (ℓ := ContinuousLinearMap.id ℝ M.data.Parameter) K
      ((0 : M.data.Parameter), ξ)).trans ?_)
    have h0 := M.gluedMap_curveSection_eq_zero hs K.2 (fun i hi q hq => by
      obtain ⟨hsrc, -, hz⟩ := hclose i hi q (subset_closure hq)
      have h4 := (hz _ (by rw [sub_self, norm_zero]; exact hη₀)).2.2.2
      rwa [(M.cover.readingChart i).left_inv hsrc] at h4) hp hp' hL' ξ.1
      (fun i q hq _ => (hξ i q hq).1) hdom₀
    simp only [sectionIncl_apply, map_zero]
    exact h0
  have hreg := M.surjective_and_finrank_ker_at_curve hc hn hw hV hp hp' hδ ξ hcurve hsm
    hpatch hread hdom' hL' hmv hindex hg hVa hord hcentre hsep hE hdom hzero hL₀ hne Y hdir
  have hT := hFr.2.1
  have hF := hFr.2.2.1
  refine ⟨ι, iι, M, t, δ, ξ, hK, hrad, hδε, ht, hcen, hsep, hE, hord, hsys, hread₀, hδ,
    hcurve, hsm, hpatch,
    hread, fun i q hq hψ hqE => M.lead_eq_valueStructure hv hq hqE
      (M.cutoff_one i q hq (subset_tsupport _ (by
        rw [Function.mem_support,
          (eventually_nhdsSet_iff_forall.1 (M.cover.plateau_one i) q hψ).self_of_nhds]
        exact one_ne_zero)))
      ((hpatch i q hq).trans_lt (hδ2.trans_le hδ.le_radius)), hdom, hzero, hreg.1, hreg.2,
    ⟨η₀, hη₀, hclose⟩, fun i q hq => (hξ i q hq).1,
    (iff_of_eq (congrArg (fun T => T.IsFredholm) hT)).2 hF, fun a ha => ?_⟩
  exact hmv M hc hv hp' hL' hδ (half_pos hδ.pos).le hδ2 hread hcurve hw hdom hzero
    ((iff_of_eq (congrArg (fun T => T.IsFredholm) hT)).2 hF) Y hdir
    (fun U hU => M.eventually_exists_mem_tautMaps hc hn hw hV hp hp' hδ ξ hcurve hsm hpatch hread
      hL' hU) a ha

end BorderedFloer.Strips
