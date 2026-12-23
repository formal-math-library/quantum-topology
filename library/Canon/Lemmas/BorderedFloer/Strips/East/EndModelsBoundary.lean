/-
The boundary condition of the maps through a collision.
-/
import Canon.Lemmas.BorderedFloer.CurveOccupancy
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsValues
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ZeroCriterion

/-!
# The boundary of the maps through a collision

On the edge of a disc the value of offsets runs on rays whose angles are that of the disc and the
exponents of the offsets above.  If these are rays of ends of arcs, the map of a small family
keeps the boundary condition there.

## Main definitions

* `BorderedFloer.Strips.East.LevelSplit.IsRayOffset`: offsets with this property.

## Main results

* `BorderedFloer.Strips.East.LevelSplit.splitCurve_polar`: the rays on the edge of a disc.
* `BorderedFloer.Strips.East.LevelSplit.splitCurve_mem_alphaSet`: the boundary condition.
* `BorderedFloer.Strips.East.LevelSplit.splitEast_subset_boundary`: the punctures.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.East.LevelSplit

open Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (S : LevelSplit M t₀)

/-- Between the offsets the angles are those of ends of arcs. -/
def IsRayOffset (δ : Fin 2 → ℝ) : Prop :=
  ∀ q ∈ S.level, ∀ s : ℝ, (∀ j, S.exps q j ≠ 0 → s ≠ δ j) → ∃ a : Fin (4 * k),
    Complex.exp (((S.angle q + π * ∑ j, if s < δ j then S.exps q j else 0 : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((H.angle a : ℂ) * Complex.I)

/-- A point of a disc is on the boundary exactly over the edge. -/
theorem mem_boundary_iff_edge {q z : X} (hq : q ∈ S.level) (hz : z ∈ S.disc q) :
    z ∈ (𝓡∂ 2).boundary X ↔
      (Complex.equivRealProdCLM ((M.cover.chart (S.chart q)).toFun z)).1 = 1 := by
  rw [(M.cover.chart (S.chart q)).mem_boundary_iff z hz.1, Complex.equivRealProdCLM_apply]
  have h1 : ((M.cover.chart (S.chart q)).toFun z).re ≤ 1 := hz.2.1
  have h2 := mem_strip_of_mem_mergeRegion (S.isMergeDisc hq).radius.2 hz.2
  have h3 : ‖edgeCoord t₀ (Complex.equivRealProdCLM ((M.cover.chart (S.chart q)).toFun z))‖ < 1 :=
    hz.2.2.trans_le (S.isMergeDisc hq).radius.2
  have h4 : 0 < ((M.cover.chart (S.chart q)).toFun z).re := by
    have h := (Complex.abs_im_le_norm _).trans_lt h3
    simp only [edgeCoord, Complex.equivRealProdCLM_apply, Complex.mul_im, Complex.neg_re,
      Complex.I_re, Complex.neg_im, Complex.I_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.equivRealProdCLM_symm_apply, Complex.add_re, Complex.add_im, Complex.mul_re] at h
    ring_nf at h
    linarith [(abs_lt.1 h).2]
  constructor
  · intro h
    by_contra hne
    exact h ⟨h4, lt_of_le_of_ne h1 hne⟩
  · intro h hIoo
    exact hIoo.2.ne h

/-- The punctures at east infinity are on the boundary. -/
theorem splitEast_subset_boundary {δ : Fin 2 → ℝ} (hδ : ‖δ‖ < S.radius)
    (hEb : E ⊆ (𝓡∂ 2).boundary X) : S.splitEast δ ⊆ (𝓡∂ 2).boundary X := by
  rintro z (⟨hz, -⟩ | ⟨q, hq, j, -, rfl⟩)
  · exact hEb hz
  have hd := S.isMergeDisc hq
  have hx : ((1 : ℝ), t₀ + δ j) ∈ mergeRegion t₀ S.radius := by
    refine ⟨le_rfl, ?_⟩
    rw [edgeCoord_one, Complex.norm_real, add_sub_cancel_left]
    exact (norm_le_pi_norm δ j).trans_lt hδ
  obtain ⟨hs, hc⟩ := M.chartPoint_mem ⟨mem_strip_of_mem_mergeRegion hd.radius.2 hx, (hd.part _
      hx).1⟩
  rw [(M.cover.chart (S.chart q)).mem_boundary_iff _ hs, hc]
  simp [Complex.equivRealProdCLM_symm_apply]

variable [BorderedRiemannSurface X] [CompactSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

include hv hbd in
/-- **The rays on the edge of a disc.**  The angle of the map is that of the disc and the exponents
of the offsets above. -/
theorem splitCurve_polar (hp' : p ≠ ⊤) {δ : Fin 2 → ℝ} (hδ : S.IsSmallOffset δ)
    {η : Fin M.cover.size → TR.StripSections 1 p} {q z : X}
    (hq : q ∈ S.level) (hz : z ∈ S.disc q) (hzb : z ∈ (𝓡∂ 2).boundary X)
    (hzE : z ∉ S.splitEast δ)
    (hη : ‖M.cover.patch (M.cover.frameChange M.centre) η (S.chart q) z‖ < M.radius) :
    (v z).re = 1 ∧
      let s := (Complex.equivRealProdCLM ((M.cover.chart (S.chart q)).toFun z)).2 - t₀
      (∀ j, S.exps q j ≠ 0 → s ≠ δ j) ∧
        S.splitCurve δ η z ∈ H.endChart.source ∧ H.endChart (S.splitCurve δ η z) ≠ 0 ∧
        H.endChart (S.splitCurve δ η z) = (‖H.endChart (S.splitCurve δ η z)‖ : ℂ) * Complex.exp
          (((S.angle q + π * ∑ j, if s < δ j then S.exps q j else 0 : ℝ) : ℂ) * Complex.I) := by
  have hd := S.isMergeDisc hq
  set C := M.cover.chart (S.chart q)
  set x := Complex.equivRealProdCLM (C.toFun z) with hx
  have hx1 : x.1 = 1 := (S.mem_boundary_iff_edge hq hz).1 hzb
  refine ⟨?_, ?_⟩
  · have h := (hd.part x hz.2).2
    rw [M.chartPoint_coord hz.1, ContinuousLinearEquiv.symm_apply_apply] at h
    rw [h]
    exact hx1
  suffices hS : ∀ s : ℝ, x.2 - t₀ = s → (∀ j, S.exps q j ≠ 0 → s ≠ δ j) ∧
      S.splitCurve δ η z ∈ H.endChart.source ∧ H.endChart (S.splitCurve δ η z) ≠ 0 ∧
      H.endChart (S.splitCurve δ η z) = (‖H.endChart (S.splitCurve δ η z)‖ : ℂ) * Complex.exp
        (((S.angle q + π * ∑ j, if s < δ j then S.exps q j else 0 : ℝ) : ℂ) * Complex.I) from
    hS _ rfl
  intro s hs
  subst hs
  have hL := M.isFrame hbd hv
  obtain ⟨h1, h2, -⟩ := splitCurve_mem hδ hq hz hη
  have hpr := M.patch_eq_rep hv hp' hL η hz.1 (subset_tsupport _
    (show M.cover.psi (S.chart q) z ≠ 0 from (S.psi_ne_zero_iff hq hz _).2 rfl))
  have hxs : x = (1, t₀ + (x.2 - t₀)) := Prod.ext hx1 (by simp)
  set s := x.2 - t₀
  have hne : ∀ j, S.exps q j ≠ 0 → s ≠ δ j := fun j hj e => hzE <| by
    refine (S.mem_splitEast_iff hδ.1 hq hz).2 ((S.value_eq_zero_iff hδ.1 q _).2 ⟨j, hj, ?_⟩)
    rw [← hx, hxs, edgeCoord_one, add_sub_cancel_left, e]
  obtain ⟨r, hr, hm⟩ := mergedFactor_axis S.bump_spec.2.1 hδ.1 hne (κ := S.exps q) (t₀ := t₀)
  have he : edgeCoord t₀ x = (s : ℂ) := by rw [hxs, edgeCoord_one, add_sub_cancel_left]
  have hg : (S.holo q (s : ℂ)).im = 0 :=
    hd.holomorphic.2 _ (mem_ball_zero_iff.2 (he ▸ hz.2.2)) (Complex.ofReal_im s)
  set w := M.cover.patch (M.cover.frameChange M.centre) η (S.chart q) z with hw
  have hwim : (scalarEquiv w).im = 0 := by
    have h := CR.rep_mem_right (combine (M.cover.reading hv hL) p η (S.chart q)) x.2
    have e : ((1 : ℝ), x.2) = x := Prod.ext hx1.symm rfl
    rw [e, hx, hpr] at h
    simpa [scalarEquiv_apply] using h 0
  set G := S.holo q (s : ℂ) with hG
  have hval : S.value δ q x * Complex.exp (scalarEquiv w) =
      ((Real.exp G.re * r * Real.exp (scalarEquiv w).re : ℝ) : ℂ) * Complex.exp
        (((S.angle q + π * ∑ j, if s < δ j then S.exps q j else 0 : ℝ) : ℂ) * Complex.I) := by
    rw [value, he, ← hG, hxs, hm]
    rw [show G = (G.re : ℂ) from Complex.ext rfl (by simpa using hg),
      show scalarEquiv w = ((scalarEquiv w).re : ℂ) from Complex.ext rfl (by simpa using hwim)]
    simp only [Complex.ofReal_re, Complex.ofReal_mul, Complex.ofReal_exp, Complex.exp_add,
      Complex.ofReal_add, add_mul]
    ring
  refine ⟨hne, h1, ?_, ?_⟩ <;> rw [h2, hval]
  · exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) (Complex.exp_ne_zero _)
  · rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg (by positivity)]

include hv hbd in
/-- **The boundary condition in a disc.** -/
theorem splitCurve_mem_alphaSet (hp' : p ≠ ⊤) {δ : Fin 2 → ℝ} (hδ : S.IsSmallOffset δ)
    (hray : S.IsRayOffset δ) {η : Fin M.cover.size → TR.StripSections 1 p} {q z : X}
    (hq : q ∈ S.level) (hz : z ∈ S.disc q) (hzb : z ∈ (𝓡∂ 2).boundary X)
    (hzE : z ∉ S.splitEast δ)
    (hη : ‖M.cover.patch (M.cover.frameChange M.centre) η (S.chart q) z‖ < M.radius) :
    (v z).re = 1 ∧ S.splitCurve δ η z ∈ H.alphaSet := by
  obtain ⟨hre, hne, hs, -, hpol⟩ := S.splitCurve_polar hv hbd hp' hδ hq hz hzb hzE hη
  obtain ⟨a, ha⟩ := hray q hq _ hne
  exact ⟨hre, .inr (mem_iUnion.2 ⟨Z.matching a, CurveOccupancy.mem_arc_of_polar hs (ha ▸ hpol)⟩)⟩

end BorderedFloer.Strips.East.LevelSplit
