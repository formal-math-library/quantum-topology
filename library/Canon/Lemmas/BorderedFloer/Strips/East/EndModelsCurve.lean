/-
The maps of the family through a collision of levels.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsDisc
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelFibre
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The maps through a collision

A split of the level `t₀` of a model gives at each of its punctures a disc and exponents for two
levels with the sum of that of its chord.  For two offsets `δ` and a family of sections the map is
in the discs the value of the merged factor times the exponential of the patched values and
elsewhere that of the model; near the rims of the discs the two agree.

## Main definitions

* `BorderedFloer.Strips.East.LevelSplit`: splits of a level.
* `BorderedFloer.Strips.East.LevelSplit.splitEast`: the punctures at east infinity.
* `BorderedFloer.Strips.East.LevelSplit.splitCurve`: the maps.

## Main results

* `BorderedFloer.Strips.East.LevelSplit.eq_of_mem_disc`: the discs are disjoint.
* `BorderedFloer.Strips.East.LevelSplit.splitCurve_of_far`: the maps outside the rims.
* `BorderedFloer.Strips.East.LevelSplit.mem_splitEast_iff`: the punctures in the discs.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.East

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A split of the level at `t₀` of a model into two: at each puncture there a disc, and the
exponents of the two levels, which add up to that of the disc. -/
structure LevelSplit (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) (t₀ : ℝ) where
  /-- The charts of the discs. -/
  chart : X → Fin M.cover.size
  /-- The angles. -/
  angle : X → ℝ
  /-- The holomorphic functions. -/
  holo : X → ℂ → ℂ
  /-- The exponents of the two levels. -/
  exps : X → Fin 2 → ℝ
  /-- The radius of the discs. -/
  radius : ℝ
  /-- The cut-off of the correction. -/
  cut : ContDiffBump (0 : ℂ)
  /-- It is carried by the discs. -/
  cut_lt : cut.rOut < radius
  /-- The discs. -/
  spec : ∀ q ∈ E, v q = 1 + t₀ * Complex.I →
    IsMergeDisc M t₀ q (chart q) radius (angle q) (∑ j, exps q j) (holo q) ∧ ∀ j, 0 ≤ exps q j

namespace LevelSplit

variable {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (S : LevelSplit M t₀)

/-- The punctures of the level. -/
def level (_S : LevelSplit M t₀) : Set X :=
  {q | q ∈ E ∧ v q = 1 + t₀ * Complex.I}

/-- The disc at a puncture of the level. -/
def disc (q : X) : Set X :=
  {p | p ∈ (M.cover.chart (S.chart q)).source ∧
    Complex.equivRealProdCLM ((M.cover.chart (S.chart q)).toFun p) ∈ mergeRegion t₀ S.radius}

/-- The cut-off of the correction on the plane. -/
def bump (x : ℝ × ℝ) : ℝ :=
  S.cut (edgeCoord t₀ x)

/-- Half the inner radius of the cut-off, inside which the powers are taken. -/
def innerRadius : ℝ :=
  S.cut.rIn / 2

/-- The value in the chart at the puncture in a disc. -/
def value (δ : Fin 2 → ℝ) (q : X) (x : ℝ × ℝ) : ℂ :=
  Complex.exp ((S.angle q : ℂ) * Complex.I + S.holo q (edgeCoord t₀ x)) *
    mergedFactor (S.exps q) t₀ S.innerRadius S.bump δ x

/-- The punctures at east infinity of the maps with offsets `δ`. -/
def splitEast (δ : Fin 2 → ℝ) : Set X :=
  (E \ S.level) ∪ {p | ∃ q ∈ S.level, ∃ j, S.exps q j ≠ 0 ∧
    p = chartPoint (M.cover.chart (S.chart q)) (1, t₀ + δ j)}

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

open scoped Classical in
/-- The map with offsets `δ` of a family of sections. -/
def splitCurve (δ : Fin 2 → ℝ) (η : Fin M.cover.size → TR.StripSections 1 p) (z : X) : H.Surface :=
  if h : ∃ q ∈ S.level, z ∈ S.disc q then
    H.endChart.symm (S.value δ h.choose
        (Complex.equivRealProdCLM ((M.cover.chart (S.chart h.choose)).toFun z)) *
      Complex.exp (scalarEquiv
        (M.cover.patch (M.cover.frameChange M.centre) η (S.chart h.choose) z)))
  else M.curve η z

theorem isMergeDisc {q : X} (hq : q ∈ S.level) :
    IsMergeDisc M t₀ q (S.chart q) S.radius (S.angle q) (∑ j, S.exps q j) (S.holo q) :=
  (S.spec q hq.1 hq.2).1

/-- The cut-off is smooth, one on the double inner disc and zero outside the outer one. -/
theorem bump_spec : ContDiff ℝ ∞ S.bump ∧
    (∀ x, ‖edgeCoord t₀ x‖ < 2 * S.innerRadius → S.bump x = 1) ∧
    ∀ x, S.cut.rOut ≤ ‖edgeCoord t₀ x‖ → S.bump x = 0 := by
  refine ⟨S.cut.contDiff.comp contDiff_edgeCoord, fun x hx => S.cut.one_of_mem_closedBall ?_,
    fun x hx => S.cut.zero_of_le_dist (by simpa using hx)⟩
  rw [innerRadius, mul_div_cancel₀ _ two_ne_zero] at hx
  exact mem_closedBall_zero_iff.2 hx.le

/-- The inner radius is positive and within the cut-off and the discs. -/
theorem innerRadius_spec :
    0 < S.innerRadius ∧ S.innerRadius < S.cut.rOut ∧ 2 * S.innerRadius < S.radius := by
  have h1 := S.cut.rIn_pos
  have h2 := S.cut.rIn_lt_rOut
  have h3 := S.cut_lt
  rw [innerRadius]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A disc is the image of the half disc. -/
theorem disc_eq_image {q : X} (hq : q ∈ S.level) :
    S.disc q = chartPoint (M.cover.chart (S.chart q)) '' mergeRegion t₀ S.radius := by
  ext z
  have hd := S.isMergeDisc hq
  refine ⟨fun hz => ⟨_, hz.2, M.chartPoint_coord hz.1⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  have h := M.chartPoint_mem ⟨mem_strip_of_mem_mergeRegion hd.radius.2 hx, (hd.part x hx).1⟩
  refine ⟨h.1, ?_⟩
  rw [h.2, ContinuousLinearEquiv.apply_symm_apply]
  exact hx

/-- The disc is open. -/
theorem isOpen_disc (q : X) : IsOpen (S.disc q) := by
  set C := M.cover.chart (S.chart q)
  have h : S.disc q = C.source ∩
      (fun p => Complex.equivRealProdCLM (C.toFun p)) ⁻¹' {x | ‖edgeCoord t₀ x‖ < S.radius} := by
    ext z
    refine ⟨fun hz => ⟨hz.1, hz.2.2⟩, fun hz => ⟨hz.1, ?_, hz.2⟩⟩
    simpa [closedStrip] using ((C.mem_region hz.1).2).2
  rw [h]
  exact (Complex.equivRealProdCLM.continuous.comp_continuousOn
    C.continuousOn_toFun).isOpen_inter_preimage C.open_source
      (isOpen_lt (contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.norm continuous_const)

/-- A puncture is in its disc. -/
theorem mem_disc_self {q : X} (hq : q ∈ S.level) : q ∈ S.disc q := by
  have hd := S.isMergeDisc hq
  rw [S.disc_eq_image hq]
  have he : edgeCoord t₀ (1, t₀) = 0 := by simp [edgeCoord_one]
  have hx : ((1 : ℝ), t₀) ∈ mergeRegion t₀ S.radius :=
    ⟨le_rfl, by rw [he, norm_zero]; exact hd.radius.1⟩
  exact ⟨_, hx, (hd.east _ hx).2 he⟩

/-- In a disc only its chart carries a cut-off function. -/
theorem psi_ne_zero_iff {q : X} (hq : q ∈ S.level) {z : X} (hz : z ∈ S.disc q)
    (j : Fin M.cover.size) : M.cover.psi j z ≠ 0 ↔ j = S.chart q := by
  rw [S.disc_eq_image hq] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  have hd := S.isMergeDisc hq
  refine ⟨fun h => by_contra fun hj => h ((hd.others x hx j hj).1), fun h => ?_⟩
  rw [h, (hd.one x hx).1]
  exact one_ne_zero

/-- **The discs are disjoint.** -/
theorem eq_of_mem_disc {q q' z : X} (hq : q ∈ S.level) (hq' : q' ∈ S.level) (hz : z ∈ S.disc q)
    (hz' : z ∈ S.disc q') : q = q' := by
  have h := (S.psi_ne_zero_iff hq' hz' (S.chart q)).1 ((S.psi_ne_zero_iff hq hz _).2 rfl)
  exact M.cover.puncture_single (S.chart q)
    ⟨.inr hq.1, (S.isMergeDisc hq).puncture.2.1⟩
    ⟨.inr hq'.1, h ▸ (S.isMergeDisc hq').puncture.2.1⟩

/-- The map in a disc. -/
theorem splitCurve_of_mem (δ : Fin 2 → ℝ) (η : Fin M.cover.size → TR.StripSections 1 p) {q z : X}
    (hq : q ∈ S.level) (hz : z ∈ S.disc q) :
    S.splitCurve δ η z = H.endChart.symm (S.value δ q
        (Complex.equivRealProdCLM ((M.cover.chart (S.chart q)).toFun z)) *
      Complex.exp (scalarEquiv
        (M.cover.patch (M.cover.frameChange M.centre) η (S.chart q) z))) := by
  classical
  have h : ∃ q ∈ S.level, z ∈ S.disc q := ⟨q, hq, hz⟩
  rw [splitCurve, dif_pos h, S.eq_of_mem_disc h.choose_spec.1 hq h.choose_spec.2 hz]

/-- The map outside the discs. -/
theorem splitCurve_of_notMem (δ : Fin 2 → ℝ) (η : Fin M.cover.size → TR.StripSections 1 p) {z : X}
    (hz : ∀ q ∈ S.level, z ∉ S.disc q) : S.splitCurve δ η z = M.curve η z := by
  classical
  exact dif_neg fun ⟨q, hq, hzq⟩ => hz q hq hzq

/-- The map of the model in a disc. -/
theorem curve_of_mem_disc (η : Fin M.cover.size → TR.StripSections 1 p) {q z : X}
    (hq : q ∈ S.level) (hz : z ∈ S.disc q) :
    M.curve η z = H.endChart.symm (H.endChart (M.centre z) * Complex.exp (scalarEquiv
      (M.cover.patch (M.cover.frameChange M.centre) η (S.chart q) z))) := by
  classical
  have h : ∃ i, z ∈ (M.cover.chart i).source ∧ M.cover.psi i z ≠ 0 :=
    ⟨S.chart q, hz.1, (S.psi_ne_zero_iff hq hz _).2 rfl⟩
  rw [CurveModel.curve, dif_pos h, (S.psi_ne_zero_iff hq hz _).1 h.choose_spec.2,
    CurveModel.point, if_neg (not_disjoint_iff.2 ⟨q, (S.isMergeDisc hq).puncture.2.1, hq.1⟩)]

/-- Outside the rim the value is that of the centre. -/
theorem value_of_far (δ : Fin 2 → ℝ) {q z : X} (hq : q ∈ S.level) (hz : z ∈ S.disc q)
    (hfar : S.cut.rOut ≤
      ‖edgeCoord t₀ (Complex.equivRealProdCLM ((M.cover.chart (S.chart q)).toFun z))‖) :
    S.value δ q (Complex.equivRealProdCLM ((M.cover.chart (S.chart q)).toFun z)) =
      H.endChart (M.centre z) := by
  have h := (S.isMergeDisc hq).value _ hz.2
  rw [M.chartPoint_coord hz.1] at h
  rw [value, mergedFactor_of_cutoff (S.innerRadius_spec.2.1.le.trans hfar) (S.bump_spec.2.2 _ hfar),
    h]

/-- **Outside the rims the map is that of the model.** -/
theorem splitCurve_of_far (δ : Fin 2 → ℝ) (η : Fin M.cover.size → TR.StripSections 1 p) {z : X}
    (hfar : ∀ q ∈ S.level, z ∈ S.disc q → S.cut.rOut ≤
      ‖edgeCoord t₀ (Complex.equivRealProdCLM ((M.cover.chart (S.chart q)).toFun z))‖) :
    S.splitCurve δ η z = M.curve η z := by
  by_cases h : ∃ q ∈ S.level, z ∈ S.disc q
  · obtain ⟨q, hq, hz⟩ := h
    rw [S.splitCurve_of_mem δ η hq hz, S.curve_of_mem_disc η hq hz,
      S.value_of_far δ hq hz (hfar q hq hz)]
  · push Not at h
    exact S.splitCurve_of_notMem δ η h

/-- **The zeros of the value** are the offsets that carry an exponent. -/
theorem value_eq_zero_iff {δ : Fin 2 → ℝ} (hδ : ‖δ‖ < S.innerRadius) (q : X) (x : ℝ × ℝ) :
    S.value δ q x = 0 ↔ ∃ j, S.exps q j ≠ 0 ∧ edgeCoord t₀ x = δ j := by
  rw [value, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _),
    mergedFactor_eq_zero_iff S.innerRadius_spec.1 hδ]

/-- The punctures at east infinity in a disc are the zeros of the value. -/
theorem mem_splitEast_iff {δ : Fin 2 → ℝ} (hδ : ‖δ‖ < S.innerRadius) {q z : X}
    (hq : q ∈ S.level) (hz : z ∈ S.disc q) :
    z ∈ S.splitEast δ ↔
      S.value δ q (Complex.equivRealProdCLM ((M.cover.chart (S.chart q)).toFun z)) = 0 := by
  obtain ⟨-, -, hR⟩ := S.innerRadius_spec
  have hreg : ∀ j, ((1 : ℝ), t₀ + δ j) ∈ mergeRegion t₀ S.radius := fun j => by
    refine ⟨le_rfl, ?_⟩
    rw [edgeCoord_one, Complex.norm_real, add_sub_cancel_left]
    linarith [norm_le_pi_norm δ j, norm_nonneg δ]
  rw [S.value_eq_zero_iff hδ]
  constructor
  · rintro (⟨hE, hnl⟩ | ⟨q', hq', j, hj, rfl⟩)
    · obtain ⟨x, hx, rfl⟩ := (S.disc_eq_image hq).subset hz
      refine absurd ?_ hnl
      rw [((S.isMergeDisc hq).east x hx).2 (((S.isMergeDisc hq).east x hx).1.1 hE)]
      exact hq
    · have hz' : chartPoint (M.cover.chart (S.chart q')) (1, t₀ + δ j) ∈ S.disc q' :=
        (S.disc_eq_image hq').symm.subset ⟨_, hreg j, rfl⟩
      obtain rfl := S.eq_of_mem_disc hq' hq hz' hz
      refine ⟨j, hj, ?_⟩
      have hd := S.isMergeDisc hq'
      rw [(M.chartPoint_mem ⟨mem_strip_of_mem_mergeRegion hd.radius.2 (hreg j),
        (hd.part _ (hreg j)).1⟩).2, ContinuousLinearEquiv.apply_symm_apply, edgeCoord_one,
        add_sub_cancel_left]
  · rintro ⟨j, hj, he⟩
    refine .inr ⟨q, hq, j, hj, ?_⟩
    conv_lhs => rw [← M.chartPoint_coord hz.1]
    congr 1
    rw [← ContinuousLinearEquiv.apply_symm_apply Complex.equivRealProdCLM ((1 : ℝ), t₀ + δ j),
      toC_eq_eastPoint t₀ ((1 : ℝ), t₀ + δ j), edgeCoord_one, add_sub_cancel_left, ← he,
      ← toC_eq_eastPoint, ContinuousLinearEquiv.apply_symm_apply]

end LevelSplit

end BorderedFloer.Strips.East
