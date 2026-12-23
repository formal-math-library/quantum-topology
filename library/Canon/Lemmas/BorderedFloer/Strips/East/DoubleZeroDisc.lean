/-
The equations in the discs of a matched zero at two merging sheets.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleDiscReadings
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleHolomorphic
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleZero
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.JetChange

/-!
# Matched zeros in the discs

In the disc of a sheet only the weight of its chart is not zero, so there the reading of a family
is its section in that chart.  Hence a family at which the equations of all charts hold satisfies
the equations of the two discs, and its readings are holomorphic near their centres.

## Main results

* `BorderedFloer.Strips.East.DoublePair.SolvesEquations.hasDiscEquations`: the disc equations.
* `BorderedFloer.Strips.East.DoublePair.IsMatchedZero.differentiableOn_reading`: the readings.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.East.DoublePair

open Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} {D : DoublePair M t₀}
  [BorderedRiemannSurface X] [CompactSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {hv : IsStripMap v Pm Pp}
  {hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet)}
  {s : ℝ × ℝ} {z : (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)}

/-- **In a disc a reading of a family is its section**, as are their jets almost everywhere. -/
theorem ae_jet_reading (hp' : p ≠ ⊤) (η : Fin M.cover.size → TR.StripSections 1 p) (k : Bool) :
    ∀ᵐ x ∂volume.restrict (openMergeRegion t₀ D.radius),
      CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η (D.chart k)) x =
        CR.jet (η (D.chart k)) x := by
  set O := openMergeRegion t₀ D.radius
  set c := D.chart k
  set ξ := combine (M.cover.reading hv (M.isFrame hbd hv)) p η c
  have hd := D.spec k
  have hOm : ∀ x ∈ O, x ∈ mergeRegion t₀ D.radius := fun x hx => (openMergeRegion_spec hx).1
  have hOs : O ⊆ strip := fun x hx => mem_strip_of_mem_mergeRegion hd.radius.2 (hOm x hx)
  have heq : EqOn (CR.rep (ξ - η c)) 0 O := fun x hx => by
    rw [map_sub, Pi.sub_apply, D.rep_combine_eq (hbd := hbd) hp' η k (hOm x hx), sub_self,
      Pi.zero_apply]
  have hsub : CR.jet (ξ - η c) =ᵐ[volume.restrict O] fun x => CR.jet ξ x - CR.jet (η c) x :=
    ae_restrict_of_ae_restrict_of_subset hOs (Lp.coeFn_sub (CR.jet ξ) (CR.jet (η c)))
  filter_upwards [ae_jet_eq_zero (ξ - η c) (isOpen_openMergeRegion t₀ D.radius) hOs heq, hsub]
    with x hx hs
  exact sub_eq_zero.1 (hs.symm.trans hx)

/-- **The equations of the charts give those of the two discs.** -/
theorem SolvesEquations.hasDiscEquations (hp' : p ≠ ⊤) (h : D.SolvesEquations hv hbd s z) :
    D.HasDiscEquations s z.2 z.1 := fun k => by
  have hd := D.spec k
  have hOs : openMergeRegion t₀ D.radius ⊆ strip := fun x hx =>
    mem_strip_of_mem_mergeRegion hd.radius.2 (openMergeRegion_spec hx).1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hOs (h (D.chart k)),
    ae_jet_reading (hv := hv) (hbd := hbd) hp' z.2 k,
    ae_restrict_mem (isOpen_openMergeRegion t₀ D.radius).measurableSet] with x hx hj hxO
  obtain ⟨hxm, -⟩ := openMergeRegion_spec hxO
  have h1 := hx (M.mem_target ⟨hOs hxO, (hd.part x hxm).1⟩) (by
    rw [(hd.one x hxm).1]
    exact one_ne_zero)
  rwa [hj, D.chartTerm_chart] at h1

/-- **The readings of a matched zero are holomorphic** on the inner disc. -/
theorem IsMatchedZero.differentiableOn_reading (h : D.IsMatchedZero hv hbd s z) (hp : 2 < p)
    (hp' : p ≠ ⊤) (k : Bool) : DifferentiableOn ℂ (D.reading z.2 k) (ball 0 D.cut.rIn) :=
  DoublePair.differentiableOn_reading h.regular.1 (h.solves.hasDiscEquations hp') hp hp' k

end BorderedFloer.Strips.East.DoublePair
