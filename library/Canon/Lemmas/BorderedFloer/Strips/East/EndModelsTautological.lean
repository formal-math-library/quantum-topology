/-
The tautological maps of the maps through a collision.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsValues
import Canon.Lemmas.BorderedFloer.Strips.Generic.ZeroTautological

/-!
# Tautological maps through a collision

The map with small offsets of a small family of sections has, over a deformed source, a
tautological map, continuous in the offsets, the parameter and the family up to no offset.

## Main results

* `BorderedFloer.Strips.East.LevelSplit.exists_continuousOn_tautological`: the continuous map.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips.East.LevelSplit

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (S : LevelSplit M t₀)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable [BorderedRiemannSurface X] [CompactSpace X] (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

include hv hbd in
/-- **The tautological map is continuous** near no offset, the reference parameter and a small
family, up to no offset. -/
theorem exists_continuousOn_tautological (hfin : E.Finite) (hPm : Pm.ncard = H.genus) (hp : 2 < p)
    (hp' : p ≠ ⊤) {r c : ℝ} (hr : M.IsChangeRadius r) (hc : c < r)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c) :
      ∃ W ∈ 𝓝 (((0 : Fin 2 → ℝ), (0 : M.data.Parameter)), η₀),
        ∃ T : ((Fin 2 → ℝ) × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p) →
          C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus),
          ContinuousOn T W ∧ ∀ z ∈ W,
            IsTautological H Pm Pp (S.splitCurve z.1.1 z.2) (M.data.deform z.1.2) (T z) := by
  have : T2Space X := BorderedRiemannSurface.toT2Space
  obtain ⟨c', hc', hc'r⟩ := exists_between (max_lt hc hr.pos)
  let good := fun z : ((Fin 2 → ℝ) × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p) =>
    (let w := M.data.deform z.1.2
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        BorderedRiemannSurface.IsAdapted C (cy := cs) w ∧ @IsStripMap X _ C w Pm Pp) ∧
      (∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p z.2 i) x‖ ≤ c') ∧
      S.IsSmallOffset z.1.1
  have hrep := M.eventually_rep_le hv hbd hp hp' (le_max_right c 0) hc'
    fun i x => (hη₀ i x).trans (le_max_left c 0)
  have hW : ∀ᶠ z in 𝓝 (((0 : Fin 2 → ℝ), (0 : M.data.Parameter)), η₀), good z := by
    rw [nhds_prod_eq, nhds_prod_eq]
    filter_upwards [((S.eventually_isSmallOffset hfin).prod_mk
      (M.data.eventually_exists_adapted hv)).prod_mk hrep] with z hz
    exact ⟨hz.1.2, hz.2, hz.1.1⟩
  have hat : ∀ z, good z → ∀ q, ContinuousAt (fun a : (Fin 2 → ℝ) ×
      (Fin M.cover.size → TR.StripSections 1 p) × X => S.splitCurve a.1 a.2.1 a.2.2)
      (z.1.1, z.2, q) := fun z hz q =>
    continuousAt_splitCurve hz.2.2 hp hp' (M.isFrame hbd hv)
      (M.continuousAt_curve hv hbd hp hp' hr hc'r hz.2.1 q) hfin fun q' hq' hq => by
      have hψ : q ∈ tsupport (M.cover.psi (S.chart q')) :=
        subset_tsupport _ (show M.cover.psi (S.chart q') q ≠ 0 from
          (S.psi_ne_zero_iff hq' hq _).2 rfl)
      rw [← M.patch_eq_rep hv hp' (M.isFrame hbd hv) z.2 hq.1 hψ]
      exact (hz.2.1 _ _).trans_lt (hc'r.trans_le hr.le_radius)
  have hcts : ∀ z, good z → Continuous (S.splitCurve z.1.1 z.2) := fun z hz =>
    continuous_iff_continuousAt.2 fun q => ContinuousAt.comp (x := q)
      (f := fun r => (z.1.1, z.2, r)) (hat z hz q)
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
  have hex : ∀ z, good z →
      ∃ w, IsTautological H Pm Pp (S.splitCurve z.1.1 z.2) (M.data.deform z.1.2) w := fun z hz => by
    obtain ⟨-, -, G, -, -, h⟩ := M.data.exists_deformTuple (H := H) hPm hz.1
    exact (h _ (hcts z hz)).imp fun _ h => h.1
  have : Nonempty C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) :=
    ⟨(hex _ hW.self_of_nhds).choose⟩
  choose! T hT using hex
  refine ⟨{z | good z}, hW, T, fun z hz => ?_, hT⟩
  refine M.data.tendsto_tautological_deform (l := 𝓝[{z | good z}] z) (β := fun a => a.1.2)
    (U := fun a => S.splitCurve a.1.1 a.2) (u₁ := S.splitCurve z.1.1 z.2) hv hPm hz.1
    ((continuous_snd.comp continuous_fst).continuousWithinAt.tendsto) ?_ (hcts z hz) ?_
    (fun r => ?_) (hT z hz) ?_
  · exact eventually_mem_nhdsWithin.mono fun a ha => ha.1
  · exact eventually_mem_nhdsWithin.mono fun a ha => hcts a ha
  · have hf : Tendsto (fun a : (((Fin 2 → ℝ) × M.data.Parameter) ×
        (Fin M.cover.size → TR.StripSections 1 p)) × X => (a.1.1.1, a.1.2, a.2))
        (𝓝[{z | good z}] z ×ˢ 𝓝 r) (𝓝 (z.1.1, z.2, r)) := by
      refine Tendsto.mono_left ?_ (Filter.prod_mono nhdsWithin_le_nhds le_rfl)
      rw [← nhds_prod_eq]
      exact ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).tendsto (z, r)
    exact (hat z hz r).tendsto.comp hf
  · exact eventually_mem_nhdsWithin.mono fun a ha => hT a ha

end BorderedFloer.Strips.East.LevelSplit
