/-
The tautological map of a family of sections of a model.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.CurveContinuity
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedMap

/-!
# The tautological map of a small family is continuous

Near the reference the pair of the map of a family and the deformed projection of a parameter has
a tautological map, and it depends continuously on the parameter and the family: at every nearby
point, not only at the reference.

## Main results

* `BorderedFloer.Strips.CurveModel.exists_continuousOn_tautological`: the continuous map.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips.CurveModel

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)
  [BorderedRiemannSurface X] [CompactSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- **The tautological map is continuous** on a neighbourhood of the reference parameter and a
small family. -/
theorem exists_continuousOn_tautological (hPm : Pm.ncard = H.genus) (hp : 2 < p) (hp' : p ≠ ⊤)
    {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c) :
      ∃ W ∈ 𝓝 ((0 : M.data.Parameter), η₀),
        ∃ T : M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p) →
          C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus),
          ContinuousOn T W ∧ ∀ z ∈ W,
            IsTautological H Pm Pp (M.curve z.2) (M.data.deform z.1) (T z) := by
  obtain ⟨c', hc', hc'δ⟩ := exists_between (max_lt hc hδ.pos)
  let good := fun z : M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p) =>
    (let w := M.data.deform z.1
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        BorderedRiemannSurface.IsAdapted C (cy := cs) w ∧ @IsStripMap X _ C w Pm Pp) ∧
      ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p z.2 i) x‖ ≤ c'
  have hrep := M.eventually_rep_le hv hbd hp hp' (le_max_right c 0) hc'
    fun i x => (hη₀ i x).trans (le_max_left c 0)
  have hW : ∀ᶠ z in 𝓝 ((0 : M.data.Parameter), η₀), good z := by
    rw [nhds_prod_eq]
    filter_upwards [(M.data.eventually_exists_adapted hv).prod_mk hrep] with z hz
    exact ⟨hz.1, hz.2⟩
  have hcts : ∀ z, good z → Continuous (M.curve z.2) := fun z hz =>
    continuous_iff_continuousAt.2 fun q => ContinuousAt.comp (x := q) (f := fun r => (z.2, r))
      (M.continuousAt_curve hv hbd hp hp' hδ hc'δ hz.2 q)
      (continuous_const.prodMk continuous_id).continuousAt
  have hex : ∀ z, good z → ∃ w, IsTautological H Pm Pp (M.curve z.2) (M.data.deform z.1) w :=
    fun z hz => by
      obtain ⟨-, -, G, -, -, h⟩ := M.data.exists_deformTuple (H := H) hPm hz.1
      exact (h _ (hcts z hz)).imp fun _ h => h.1
  have : Nonempty C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) :=
    ⟨(hex _ hW.self_of_nhds).choose⟩
  choose! T hT using hex
  refine ⟨{z | good z}, hW, T, fun z hz => ?_, hT⟩
  refine M.data.tendsto_tautological_deform (l := 𝓝[{z | good z}] z) (β := Prod.fst)
    (U := fun a => M.curve a.2) (u₁ := M.curve z.2) hv hPm hz.1
    (continuous_fst.continuousWithinAt.tendsto) ?_ (hcts z hz) ?_ (fun r => ?_) (hT z hz) ?_
  · exact eventually_mem_nhdsWithin.mono fun a ha => ha.1
  · exact eventually_mem_nhdsWithin.mono fun a ha => hcts a ha
  · exact (M.continuousAt_curve hv hbd hp hp' hδ hc'δ hz.2 r).tendsto.comp
      ((((continuous_snd.tendsto z).comp
      (tendsto_fst.mono_right nhdsWithin_le_nhds))).prodMk_nhds tendsto_snd)
  · exact eventually_mem_nhdsWithin.mono fun a ha => hT a ha

end BorderedFloer.Strips.CurveModel
