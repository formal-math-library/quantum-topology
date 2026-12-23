/-
The section of the curve of a model lies below the change radius.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.CurveValues
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PatchEnds

/-!
# The curve below the change radius

In a model whose curve is within half a change radius of the centre over the closures of the flat
charts, the section of the curve is smooth, decays at the ends and stays, with its readings, below
half that radius; so it lies in the domain of the glued equation, and every
statement for families below the radius applies to it.

## Main results

* `BorderedFloer.Strips.SourceCover.rep_combine_transfer_strip`: families through transfers on
  the whole strip.
* `BorderedFloer.Strips.CurveModel.exists_section_below_radius`: the section of the curve.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips

open Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A family through transfers whose second weights are the plateaus is on the whole strip the
patched field with the first weight, extended by zero. -/
theorem SourceCover.rep_combine_transfer_strip [BorderedRiemannSurface X] [CompactSpace X]
    {d : ℕ} {r : ℝ} (C : SourceCover H u v Pm Pp E r) (hv : IsStripMap v Pm Pp)
    {L : Fin C.size → Fin C.size → X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hL : C.IsFrame L)
    (hp : p ≠ ⊤) (η : Fin C.size → TR.StripSections d p) (i : Fin C.size)
    {a : Fin C.size → X → ℝ} (ha : C.IsWeight a) {x : ℝ × ℝ} (hx : x ∈ strip) :
    CR.rep (combine (C.transfer hv hL ha C.isWeight_plateau) p η i) x =
      chartField (C.chart i) (fun q => a i q • C.patch L η i q) x := by
  by_cases hxt : toC x ∈ (C.chart i).target
  · obtain ⟨q, hq, rfl⟩ : ∃ q ∈ (C.chart i).source,
        Complex.equivRealProdCLM ((C.chart i).toFun q) = x :=
      ⟨_, (C.chart i).map_target' hxt, by rw [(C.chart i).right_inv' hxt]; simp⟩
    rw [C.rep_combine_transfer hv hL hp η i hq ha, chartField_coord _ _ hq]
  · rw [rep_combine hp _ _ _ hx, chartField_of_notMem _ _ hxt]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [C.transfer_mult hv hL ha C.isWeight_plateau i j hx, chartField_of_notMem _ _ hxt,
      zero_apply]

/-- A smooth field that decays exponentially with its derivative is smooth decaying. -/
theorem isSmoothDecaying_of_exp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} (hf : ContDiffOn ℝ ∞ f strip) {δ K : ℝ} (hδ : 0 < δ)
    (hK : ∀ a ∈ strip, ‖f a‖ ≤ K * Real.exp (-δ * |a.2|) ∧
      ‖fderivWithin ℝ f strip a‖ ≤ K * Real.exp (-δ * |a.2|)) : IsSmoothDecaying f := by
  refine ⟨hf, fun ε hε => ⟨|K| / (ε * δ), fun a ha hT => ?_⟩⟩
  have hexp : K * Real.exp (-δ * |a.2|) ≤ ε := by
    have h1 : |K| ≤ ε * Real.exp (δ * |a.2|) := by
      have h2 : |K| ≤ ε * (δ * |a.2|) := by
        rw [div_le_iff₀ (by positivity)] at hT
        linarith
      exact h2.trans (mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (δ * |a.2|)]) hε.le)
    calc K * Real.exp (-δ * |a.2|) ≤ ε * Real.exp (δ * |a.2|) * Real.exp (-δ * |a.2|) :=
          mul_le_mul_of_nonneg_right ((le_abs_self K).trans h1) (Real.exp_pos _).le
      _ = ε := by rw [mul_assoc, ← Real.exp_add]; simp
  exact ⟨(hK a ha).1.trans hexp, (hK a ha).2.trans hexp⟩

namespace CurveModel

variable [BorderedRiemannSurface X] [CompactSpace X] {P : Type} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
  {U₀ : Set P} {p₀ : P} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {Js : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- **The section of the curve below the change radius.**  Where the curve is within half a
change radius of the centre it is the map of a smooth decaying section whose values and readings
are at most half the radius; this section is in the domains of the glued equations. -/
theorem exists_section_below_radius (h : IsSimpleCurve H Js x y ρs Pm Pp E u v)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {δ η₀ : ℝ} (hδ : M.IsChangeRadius δ) (hη₀ : 0 < η₀)
    (hclose : ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ closure (M.cover.nbhd i),
      let c := M.cover.readingChart i
      u q ∈ c.source ∧ (M.centre q, u q) ∈ M.system.domain ∧ ∀ z : ℂ, ‖z - c (u q)‖ < η₀ →
        z ∈ c.target ∧ (M.centre q, c.symm z) ∈ M.system.domain ∧
          ‖flatDifference M.system c (M.centre q) (c.symm z)‖ < δ / 2 ∧
          M.expMap i (c (M.centre q))
            (flatDifference M.system c (M.centre q) (c.symm z)) = z)
    (hp2 : 2 < p) (hp : p ≠ ⊤) :
    ∃ ξ : (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p,
      M.curve ξ.1 = u ∧
      (∀ i, IsSmoothDecaying (CR.rep ((ξ : Fin M.cover.size → TR.StripSections 1 p) i))) ∧
      (∀ i, ∀ q ∈ (M.cover.chart i).source,
        M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q =
            M.cover.fibreReading M.system M.centre i q (u q) ∧
          ‖M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q‖ ≤ δ / 2) ∧
      (∀ i a, ‖CR.rep (combine
        (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap)) p ξ.1 i) a‖ ≤ δ / 2) ∧
      ((0 : M.data.Parameter), ξ.1) ∈ gluedDomain
          (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap)) M.params
          (fun _ => M.radius) ∧
      (M.base, ξ.1) ∈ gluedDomain
        (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap)) M.domain
        fun _ => M.radius := by
  have hv := h.isStripMap
  have hL := M.isFrame h.boundary hv
  have hδ2 : 0 < δ / 2 := half_pos hδ.pos
  have hδr : δ / 2 < M.radius := (half_lt_self hδ.pos).trans_le hδ.le_radius
  obtain ⟨ξ, hcurve, hξ⟩ := M.exists_curve_section h hJ h.boundary hδ2 hη₀
    (fun i hi q hq => hclose i hi q (subset_closure hq)) hp2 hp
  have hpatch : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q‖ ≤ δ / 2 := fun i q hq => by
    rw [(hξ i q hq).2.1]
    exact (hξ i q hq).2.2.le
  have hread : ∀ i a, ‖CR.rep (combine (M.cover.reading hv hL) p ξ.1 i) a‖ ≤ δ / 2 := fun i a => by
    by_cases ha : a ∈ strip
    · rw [SourceCover.reading, M.cover.rep_combine_transfer_strip hv hL hp ξ.1 i
        M.cover.isWeight_plateau ha]
      by_cases hat : toC a ∈ (M.cover.chart i).target
      · rw [chartField_of_mem _ _ hat, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (M.cover.plateau_mem i _).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (M.cover.plateau_mem i _).2).trans
          (hpatch i _ ((M.cover.chart i).map_target' hat))
      · rw [chartField_of_notMem _ _ hat, norm_zero]
        exact hδ2.le
    · rw [CR.rep_of_notMem _ ha, norm_zero]
      exact hδ2.le
  refine ⟨ξ, hcurve, fun i => ?_, fun i q hq => ⟨(hξ i q hq).2.1, hpatch i q hq⟩, hread,
    mem_gluedDomain_of_bound M.isOpen_params.2.2.2 (c := fun _ => δ / 2) (fun _ => hδr) hread,
    mem_gluedDomain_of_bound M.isOpen_domain.2 (c := fun _ => δ / 2) (fun _ => hδr) hread⟩
  obtain ⟨hsm, d, hd, K, hK⟩ := M.cover.exists_cutoff_decay hv i
    (g := fun q => M.cover.fibreReading M.system M.centre i q (u q))
    (M.isCentre.contDiffOn_reading h
      (fun hi q hq => ⟨M.mapsTo_centre i hq, (hclose i hi q (subset_closure hq)).2.1⟩) hJ)
    fun q hq hqi => by
      obtain ⟨ε, hε, -, hhigh, hfar⟩ := M.cover.exists_end_side hv hq hqi
      obtain ⟨R₁, d, hd, D, hD⟩ := M.isCentre.exists_reading_bounds (e := M.system) h
        hJ hq hqi hε hhigh
      obtain ⟨R, hR⟩ := hfar R₁
      exact ⟨d, hd, R, D, fun a ha haR hT =>
        ⟨(hD a ha (hR a hT haR)).2.2.1, (hD a ha (hR a hT haR)).2.2.2⟩⟩
  refine (isSmoothDecaying_of_exp hsm hd hK).congr fun a ha => ?_
  have hsec : combine
      (M.cover.transfer hv hL M.cover.isWeight_psi M.cover.isWeight_plateau) p ξ.1 = ξ.1 :=
    ((M.cover.system hv hL).mem_sections_iff hp2 hp).1 ξ.2
  rw [← hsec, M.cover.rep_combine_transfer_strip hv hL hp ξ.1 i M.cover.isWeight_psi ha]
  by_cases hat : toC a ∈ (M.cover.chart i).target
  · simp only [chartField_of_mem _ _ hat, (hξ i _ ((M.cover.chart i).map_target' hat)).2.1]
  · simp only [chartField_of_notMem _ _ hat]

end CurveModel

end BorderedFloer.Strips
