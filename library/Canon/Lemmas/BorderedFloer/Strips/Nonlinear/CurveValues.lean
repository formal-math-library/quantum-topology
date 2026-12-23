/-
The values of maps near a curve as points of the sections of a model.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.CurveSection
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelCurve

/-!
# Values of maps as sections of a model

A family of sections whose field is the reading of a map along the centre stands for that map,
where the exponential maps invert the readings.  So the curve is the map of its section.

## Main results

* `BorderedFloer.Strips.CurveModel.curve_eq_of_patch`: a family with the readings of a map.
* `BorderedFloer.Strips.CurveModel.exists_curve_section`: the section of the curve.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips.CurveModel

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)

/-- Where the exponential map inverts the difference of a value, the value is the point of its
reading. -/
theorem point_of_expMap {i : Fin M.cover.size} (hi : Disjoint (M.cover.nbhd i) E) {q : X}
    (hq : q ∈ (M.cover.chart i).source) (hqE : q ∉ E) {z : H.Surface}
    (hz : z ∈ (M.cover.readingChart i).source)
    (hexp : M.expMap i (M.cover.readingChart i (M.centre q))
      (flatDifference M.system (M.cover.readingChart i) (M.centre q) z) =
        M.cover.readingChart i z) :
    M.point i q (M.cover.fibreReading M.system M.centre i q z) = z := by
  have hne := SourceCover.readingFactor_ne_zero (u₀ := M.centre)
    (M.mapsTo_centre i (M.cover.mem_nbhd hq)) (M.centre_ne_puncture hqE)
  rw [point, if_pos hi, SourceCover.fibreReading, ContinuousLinearEquiv.apply_symm_apply,
    ← mul_assoc, mul_inv_cancel₀ hne, one_mul, hexp, (M.cover.readingChart i).left_inv hz]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **A family with the readings of a map stands for it**: where the values are the punctures at
east infinity exactly, lie in the reading charts and are inverted by the exponential maps. -/
theorem curve_eq_of_patch (η : Fin M.cover.size → TR.StripSections 1 p) {f : X → H.Surface}
    (hends : ∀ q ∈ Pm ∪ Pp, f q = u q) (hpunct : ∀ q, f q = H.puncture ↔ q ∈ E)
    (hread : ∀ i, ∀ q ∈ (M.cover.chart i).source, q ∉ E →
      M.cover.patch (M.cover.frameChange M.centre) η i q =
        M.cover.fibreReading M.system M.centre i q (f q))
    (hmem : ∀ i, ∀ q ∈ (M.cover.chart i).source, f q ∈ (M.cover.readingChart i).source)
    (hexp : ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ (M.cover.chart i).source,
      M.expMap i (M.cover.readingChart i (M.centre q))
        (flatDifference M.system (M.cover.readingChart i) (M.centre q) (f q)) =
          M.cover.readingChart i (f q)) :
    M.curve η = f := by
  funext q
  by_cases hqP : q ∈ Pm ∪ Pp
  · rw [M.curve_of_puncture η hqP, hends q hqP]
  have hex : ∃ l, q ∈ (M.cover.chart l).source ∧ M.cover.psi l q ≠ 0 := by
    obtain ⟨l, hl⟩ : ∃ l, M.cover.psi l q ≠ 0 := by
      by_contra h
      push Not at h
      have h1 := M.cover.psi.sum_eq_one (mem_univ q)
      rw [finsum_eq_sum_of_fintype, Finset.sum_eq_zero fun l _ => h l] at h1
      exact zero_ne_one h1
    exact ⟨l, (M.cover.source_eq l).symm.subset
      ⟨M.cover.psi_subset l (subset_tsupport _ hl), hqP⟩, hl⟩
  rw [curve, dif_pos hex]
  obtain ⟨hl, -⟩ := hex.choose_spec
  by_cases hqE : q ∈ E
  · rw [M.point_of_east hl hqE, (hpunct q).2 hqE]
  rw [hread _ q hl hqE]
  by_cases hi : Disjoint (M.cover.nbhd hex.choose) E
  · exact M.point_of_expMap hi hl hqE (hmem _ q hl) (hexp _ hi q hl)
  · obtain ⟨η', -, h'⟩ := M.point_fibreReading hex.choose
    exact h' q hl hqE _ (hmem _ q hl) (fun he => hqE ((hpunct q).1 he)) fun hd => absurd hd hi

variable [BorderedRiemannSurface X] [CompactSpace X]

/-- **The curve is the map of its section** in a model in whose charts it is inverted by the
exponential maps, with readings smaller than `δ`. -/
theorem exists_curve_section {Js : H.StructureFamily} {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (h : IsSimpleCurve H Js x y ρs Pm Pp E u v)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
    {δ η₀ : ℝ} (hδ : 0 < δ) (hη₀ : 0 < η₀)
    (hclose : ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ M.cover.nbhd i,
      let c := M.cover.readingChart i
      u q ∈ c.source ∧ (M.centre q, u q) ∈ M.system.domain ∧ ∀ z : ℂ, ‖z - c (u q)‖ < η₀ →
        z ∈ c.target ∧ (M.centre q, c.symm z) ∈ M.system.domain ∧
          ‖flatDifference M.system c (M.centre q) (c.symm z)‖ < δ ∧
          M.expMap i (c (M.centre q))
            (flatDifference M.system c (M.centre q) (c.symm z)) = z)
    (hp2 : 2 < p) (hp : p ≠ ⊤) :
    ∃ η : (M.cover.system h.isStripMap (M.isFrame hbd h.isStripMap)).sections p,
      M.curve η.1 = u ∧ ∀ i, ∀ q ∈ (M.cover.chart i).source,
        CR.rep (η.1 i) (Complex.equivRealProdCLM ((M.cover.chart i).toFun q)) =
            M.cover.psi i q • M.cover.fibreReading M.system M.centre i q (u q) ∧
          M.cover.patch (M.cover.frameChange M.centre) η.1 i q =
            M.cover.fibreReading M.system M.centre i q (u q) ∧
          ‖M.cover.fibreReading M.system M.centre i q (u q)‖ < δ := by
  obtain ⟨η, hη⟩ := M.isCentre.exists_curveSection (e := M.system) h hJ
    (fun i hi q hq => ⟨M.mapsTo_centre i hq, (hclose i hi q hq).2.1⟩) h.isStripMap
    (M.isFrame hbd h.isStripMap) hp2 hp
  have hval : ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ (M.cover.chart i).source,
      u q ∈ (M.cover.readingChart i).source ∧
        ‖flatDifference M.system (M.cover.readingChart i) (M.centre q) (u q)‖ < δ ∧
        M.expMap i (M.cover.readingChart i (M.centre q))
          (flatDifference M.system (M.cover.readingChart i) (M.centre q) (u q)) =
            M.cover.readingChart i (u q) := fun i hi q hq => by
    obtain ⟨hs, -, hz⟩ := hclose i hi q (M.cover.mem_nbhd hq)
    obtain ⟨-, -, h3, h4⟩ := hz (M.cover.readingChart i (u q))
      (by rw [sub_self, norm_zero]; exact hη₀)
    rw [(M.cover.readingChart i).left_inv hs] at h3 h4
    exact ⟨hs, h3, h4⟩
  refine ⟨η, M.curve_eq_of_patch η.1 (fun q _ => rfl) (fun q => h.eq_puncture_iff q)
    (fun i q hq _ => (hη i q hq).2) (fun i q hq => M.cover.mapsTo_readingChart i
      (M.cover.mem_nbhd hq)) (fun i hi q hq => (hval i hi q hq).2.2),
    fun i q hq => ⟨(hη i q hq).1, (hη i q hq).2, ?_⟩⟩
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · rw [SourceCover.fibreReading, norm_scalarEquiv_symm, SourceCover.readingFactor, if_pos hi,
      norm_mul, norm_inv, norm_frame, inv_one, one_mul]
    exact (hval i hi q hq).2.1
  · rw [M.isCentre.reading_east hi (M.cover.mem_nbhd hq), norm_zero]
    exact hδ

end BorderedFloer.Strips.CurveModel
