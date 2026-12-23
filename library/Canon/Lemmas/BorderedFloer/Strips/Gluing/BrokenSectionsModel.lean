/-
What gluing reads off a section that stands for a late curve on a part.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.GluedCurve
import Canon.Lemmas.BorderedFloer.Strips.Gluing.ModelNeck
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.LiftEquation

/-!
# Sections that stand for late curves on parts

A section of a model with small readings that stands for a map stands in every chart for the point
of its value.  Close to the section of the curve it is a small increment of it, where it stands for
a late curve on an open part it solves the equations of the model there, and far out in the chart
of a crossing its component is the difference of the value from the crossing, in the frame of the
strip, so two levels that read one late curve there have equal components.

## Main results

* `BorderedFloer.Strips.CurveModel.curve_eq_point`: the map in every chart.
* `BorderedFloer.Strips.CurveModel.isSmallIncrement_sub`: **small increments**.
* `BorderedFloer.Strips.CurveModel.ae_jetExpr_eq_zero_on_part`: **the equations on a part**.
* `BorderedFloer.Strips.CurveModel.exists_rep_eq_flatDifference`: **components far out**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips.CurveModel

open Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The map in every chart**, where off east infinity its value is known to be the point of the
value of the family. -/
theorem curve_eq_point {η : Fin M.cover.size → TR.StripSections 1 p} {i : Fin M.cover.size}
    {q : X} (hq : q ∈ (M.cover.chart i).source)
    (hpt : q ∉ E → M.point i q (M.cover.patch (M.cover.frameChange M.centre) η i q) =
      M.curve η q) :
    M.curve η q = M.point i q (M.cover.patch (M.cover.frameChange M.centre) η i q) := by
  by_cases hqE : q ∈ E
  swap
  · exact (hpt hqE).symm
  have hex : ∃ l, q ∈ (M.cover.chart l).source ∧ M.cover.psi l q ≠ 0 := by
    obtain ⟨l, hl⟩ : ∃ l, M.cover.psi l q ≠ 0 := by
      by_contra h
      push Not at h
      have h1 := M.cover.psi.sum_eq_one (mem_univ q)
      rw [finsum_eq_sum_of_fintype, Finset.sum_eq_zero fun l _ => h l] at h1
      exact zero_ne_one h1
    exact ⟨l, (M.cover.source_eq l).symm.subset ⟨M.cover.psi_subset l (subset_tsupport _ hl),
      fun hP => disjoint_left.1 (M.cover.disjoint_source i) hq hP⟩, hl⟩
  rw [curve, dif_pos hex, M.point_of_east hex.choose_spec.1 hqE, M.point_of_east hq hqE]

variable [CompactSpace X] [BorderedRiemannSurface X]

/-- **Small increments.**  Readings close to those of a section give a small increment of it. -/
theorem isSmallIncrement_sub (hp : 2 < p) (hp' : p ≠ ⊤) (hv : IsStripMap v Pm Pp)
    (hL : M.cover.IsFrame (M.cover.frameChange M.centre))
    (η ξ : (M.cover.system hv hL).sections p) {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ i, ∀ z ∈ strip,
      ‖CR.rep (combine (M.cover.reading hv hL) p (η.1 - ξ.1) i) z‖ ≤ m)
    {γ : Type*} (ch : γ ↪ Fin M.cover.size) {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {q : Q} (hq : ‖q‖ ≤ m) :
    Gluing.IsSmallIncrement ch (M.cover.reading hv hL) m (q, η - ξ) := by
  have hall : ∀ i z, ‖CR.rep (combine (M.cover.reading hv hL) p (η - ξ).1 i) z‖ ≤ m := fun i z => by
    by_cases hz : z ∈ strip
    · exact h i z hz
    · rw [CR.rep_of_notMem _ hz, norm_zero]
      exact hm
  exact ⟨hq, hall, fun k z =>
    M.cover.norm_rep_le_of_reading hv hL hp hp' (η - ξ) (hall (ch k)) z⟩

variable {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
  {K : H.StructureFamily} {x' y' : H.Generator}
  {ρ' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm' Pp' E' : Set X'} {u' : X' → H.Surface}
  {v' : X' → ℂ} {Φ : X → X'}

/-- **The equations on a part.**  Where a section with small readings stands for a curve moved to
an open part over a deformed projection, the equations of the model for the path of the curve
vanish almost everywhere where the cut-off functions do not. -/
theorem ae_jetExpr_eq_zero_on_part (hp : p ≠ ⊤) (hv : IsStripMap v Pm Pp)
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
    (hE : E.Finite)
    (hK : (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h' : IsSimpleCurve H K x' y' ρ' Pm' Pp' E' u' v') {b : M.data.Parameter}
    (hreg : M.data.IsRegular b) (hb : b ∈ M.params)
    (hadapt : let w := M.data.deform b
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        BorderedRiemannSurface.IsAdapted C (cy := cs) w)
    {G : Set X} (hG : IsOpen G) (hΦ : ContinuousOn Φ G) (hinj : InjOn Φ G)
    (hends : ∀ r ∈ G, (Φ r ∈ Pm' ↔ r ∈ Pm) ∧ (Φ r ∈ Pp' ↔ r ∈ Pp))
    (hside : ∀ r ∈ G, Φ r ∈ (𝓡∂ 2).boundary X' ↔ r ∈ (𝓡∂ 2).boundary X)
    (hvΦ : ∀ r ∈ G, r ∉ Pm ∪ Pp → v' (Φ r) = M.data.deform b r)
    (η : Fin M.cover.size → TR.StripSections 1 p)
    (hG' : ∀ r ∈ G, M.curve η r = u' (Φ r))
    (hval : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < M.radius ∧
        M.curve η q = M.point i q (M.cover.patch (M.cover.frameChange M.centre) η i q))
    (i : Fin M.cover.size) :
    ∀ᵐ x ∂volume.restrict strip, toC x ∈ (M.cover.chart i).target →
      M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
      chartPoint (M.cover.chart i) x ∈ G →
      TR.jetExpr (M.pathLead K i) (M.pathZero K i) x
        (b, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x) = 0 := by
  refine M.ae_jetExpr_eq_zero_of_lift hv hK h' hreg hadapt hG hΦ hinj hends hside hvΦ hbd hE hb η i
    fun x hx hxG => ?_
  obtain ⟨hxs, hq, -⟩ := M.of_mem_offEast hx.1
  set q := chartPoint (M.cover.chart i) x
  have hxq : Complex.equivRealProdCLM ((M.cover.chart i).toFun q) = x := by
    rw [(M.chartPoint_mem hxs).2, ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨hlt, hcu⟩ := hval i q hq
  dsimp only
  rw [← hxq, M.patch_eq_rep hv hp (M.isFrame hbd hv) η hq (subset_tsupport _ hx.2)]
  exact ⟨hlt, hcu.symm.trans (hG' q hxG)⟩

omit [CompactSpace X] [BorderedRiemannSurface X] in
/-- The value in the frame of a flat chart, where the factor is that of the strip. -/
theorem fibreReading_flat {i : Fin M.cover.size} (hi : Disjoint (M.cover.nbhd i) E) {q : X}
    {x : ℝ × ℝ} (hx : (M.cover.chart i).toFun q = toC x) (z : H.Surface) :
    M.cover.fibreReading M.system M.centre i q z = scalarEquiv.symm ((frame x.1)⁻¹ *
      flatDifference M.system (M.cover.readingChart i) (M.centre q) z) := by
  rw [SourceCover.fibreReading, SourceCover.readingFactor, if_pos hi, hx]
  simp [toC, Complex.equivRealProdCLM_symm_apply]

/-- **Components far out.**  Far out in the chart of a puncture at an end the component of a
section that stands for a map is the difference of the value from the crossing in the frame of the
strip, at a point over the coordinate near the puncture where nothing is deformed. -/
theorem exists_rep_eq_flatDifference (hp : 2 < p) (hp' : p ≠ ⊤) (hv : IsStripMap v Pm Pp)
    (hL : M.cover.IsFrame (M.cover.frameChange M.centre)) (hdE : Disjoint (Pm ∪ Pp) E) {q : X}
    (hq : q ∈ Pm ∪ Pp) {i : Fin M.cover.size} (hi : q ∈ M.cover.nbhd i) {ε : ℝ}
    (hhigh : ∀ N ∈ 𝓝 q, ∃ R : ℝ, ∀ w ∈ closedStrip, R < ε * w.im →
      w ∈ (M.cover.chart i).target ∧ (M.cover.chart i).invFun w ∈ N) {N : Set X} (hN : N ∈ 𝓝 q) :
    ∃ R : ℝ, ∀ x ∈ strip, R < ε * x.2 → ∃ r ∈ N, r ∉ Pm ∪ Pp ∧ v r = toC x ∧
      (∀ b : M.data.Parameter, M.data.deform b r = v r) ∧
      ∀ η : (M.cover.system hv hL).sections p,
        (∀ i, ∀ q ∈ (M.cover.chart i).source, q ∉ E →
          M.cover.patch (M.cover.frameChange M.centre) η.1 i q =
            M.cover.fibreReading M.system M.centre i q (M.curve η.1 q)) →
        CR.rep (η.1 i) x = scalarEquiv.symm ((frame x.1)⁻¹ *
          flatDifference M.system (M.cover.readingChart i) (u q) (M.curve η.1 r)) := by
  have hiE := M.disjoint_east_of_puncture hdE hq hi
  have hcv := M.cover.coord_eq i ⟨q, hi, hv.subset_boundary hq⟩
  have hnb := M.cover.insert_source_mem_nhds hq hi
  have hB : ∀ᶠ r in 𝓝 q, r ∉ Pm ∪ Pp → ∀ b : M.data.Parameter, M.data.deform b r = v r := by
    set B : Set X := (⋃ i, M.data.core i) ∪
      {r | r ∉ Pm ∪ Pp ∧ v r ∈ ⋃ l, closedBall (M.data.centre l) (M.data.bump l).rOut}
    have hBc : IsClosed B := M.data.isClosed_iUnion_core.union (hv.isClosed_setOf_mem_of_isCompact
      (isCompact_iUnion fun l => isCompact_closedBall _ _))
    have hqB : q ∈ Bᶜ := by
      rintro (h | h)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact M.data.inside j q (M.data.core_subset j hj) (hv.subset_boundary hq)
      · exact h.1 hq
    filter_upwards [hBc.isOpen_compl.mem_nhds hqB] with r hr hrP b
    refine M.data.deform_eq_self b (fun j hj => hr (.inl (mem_iUnion.2 ⟨j, hj⟩))) fun l => ?_
    by_contra hlt
    exact hr (.inr ⟨hrP, mem_iUnion.2 ⟨l, mem_closedBall.2 (not_le.1 hlt).le⟩⟩)
  obtain ⟨R, hR⟩ := hhigh _ (inter_mem (inter_mem hN hB)
    (inter_mem (M.isCentre.eventually_const q hq) (M.cover.eventually_psi_eq_one (.inl hq) hi)))
  refine ⟨R, fun x hx hxR => ?_⟩
  obtain ⟨ht, ⟨⟨hrN, hrB⟩, hc, hψ⟩⟩ := hR (toC x)
    (by simpa [StripCover.closedStrip, Complex.equivRealProdCLM_symm_apply] using hx.1)
    (by simpa [Complex.equivRealProdCLM_symm_apply] using hxR)
  set r := (M.cover.chart i).invFun (toC x)
  have hrs : r ∈ (M.cover.chart i).source := (M.cover.chart i).map_target' ht
  have hrx : (M.cover.chart i).toFun r = toC x := (M.cover.chart i).right_inv' ht
  have hrP : r ∉ Pm ∪ Pp := disjoint_left.1 (M.cover.disjoint_source i) hrs
  refine ⟨r, hrN, hrP, (hcv hrs).symm.trans hrx, hrB hrP, fun η hη => ?_⟩
  have hrep := M.cover.rep_section hv hL hp hp' η i hrs
  rw [hrx, ContinuousLinearEquiv.apply_symm_apply] at hrep
  rw [hrep, show M.cover.psi i r = 1 from hψ, one_smul,
    hη i r hrs (disjoint_left.1 hiE (M.cover.mem_nbhd hrs)), M.fibreReading_flat hiE hrx,
    show M.centre r = u q from hc]

end BorderedFloer.Strips.CurveModel
