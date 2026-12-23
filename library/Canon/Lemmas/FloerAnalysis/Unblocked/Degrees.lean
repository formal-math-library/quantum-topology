/-
Relative degrees of two diagrams that agree away from the basepoint regions.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeClasses
import Canon.Lemmas.FloerAnalysis.Unblocked.Measures

/-!
# Relative degrees away from the regions of the basepoints

Let a biholomorphism of open pieces of two surfaces match the unblocked parts of two diagrams, and
let the second have one basepoint.  A class of the second diagram becomes one that avoids the
basepoint when its domain is lowered by a constant, and the lowered domain, carried back, is up to a
constant the domain of a class of the first diagram.  The relative degree does not see constants, so
it is the same.

## Main results

* `FloerAnalysis.PointedDiagram.maslovIndex_add_eq_measures`: the index and shifted domains.
* `FloerAnalysis.hasDegreeDifference_of_matchesUnblocked`: the degrees are carried back.
-/

noncomputable section

open Set Manifold3 HeegaardFloer
open scoped Manifold ContDiff
open SymmetricProductSpace (points)

namespace FloerAnalysis

/-- **The index and shifted domains.**  The index formula for the domain of a class plus a constant
gives the index plus twice the constant for every basepoint. -/
theorem PointedDiagram.maslovIndex_add_eq_measures (D : PointedDiagram) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1} {μ : ℤ}
    {f : D.Surface → ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) (n : ℤ) :
    (μ : ℚ) + 2 * n * D.k = eulerMeasure (range ∘ D.lower) (range ∘ D.upper) (fun q => f q + n) +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) (fun q => f q + n) x.1 +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) (fun q => f q + n) y.1 := by
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have hreg : ∀ R ∈ regions (range ∘ D.lower) (range ∘ D.upper), ∀ s ∈ R,
      f s = regionValue f R := fun R hR s hs =>
    hf.eqOn_region D.isCurveFamily_lower.isClosed_range D.isCurveFamily_upper.isClosed_range hR hs
  rw [D.maslovIndex_eq_measures x y hμ hf,
    eulerMeasure_add_const D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      D.contMDiff_lower D.contMDiff_upper hreg,
    pointMeasure_add_const f n fun p => D.isCrossing_of_mem_points x,
    pointMeasure_add_const f n fun p => D.isCrossing_of_mem_points y,
    D.isOfType.eulerCharacteristic_eq_of_punctured]
  have hd : (D.d : ℚ) + 1 = D.genus + D.k := by exact_mod_cast D.d_add_one
  push_cast
  linear_combination 2 * (n : ℚ) * (-hd)

/-- **The relative degrees are carried back** from a diagram with one basepoint to one that agrees
with it away from the regions of the basepoints. -/
theorem hasDegreeDifference_of_matchesUnblocked {D D' : PointedDiagram}
    {e : OpenPartialHomeomorph D.Surface D'.Surface}
    (h : MatchesUnblocked e D.lower D.upper D.w D'.lower D'.upper D'.w)
    (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
    (hk : D'.k = 1) {x y : D.Generator} {x' y' : D'.Generator}
    (hx : points x'.1 = (points x.1).map e) (hy : points y'.1 = (points y.1).map e) {m : ℤ}
    (hm : D'.HasDegreeDifference x' y' m) : D.HasDegreeDifference x y m := by
  have H : IsHolomorphicMatch e D.lower D.upper D.w D'.lower D'.upper D'.w :=
    { h with
      contMDiffOn := he
      contMDiffOn_symm := hes
      lower := D.isCurveFamily_lower
      upper := D.isCurveFamily_upper
      crosses := D.crosses
      lower' := D'.isCurveFamily_lower
      upper' := D'.isCurveFamily_upper
      crosses' := D'.crosses }
  obtain ⟨φ', μ', n', hμ', hn', rfl⟩ := hm
  obtain ⟨f, hf⟩ := exists_isDomain φ'
  obtain ⟨c, hc⟩ : ∃ c, ∀ i, n' i = c := ⟨n' ⟨0, by omega⟩, fun i => congrArg n' (by
    have : Subsingleton (Fin D'.k) := hk ▸ inferInstanceAs (Subsingleton (Fin 1))
    exact Subsingleton.elim _ _)⟩
  -- the domain, lowered so that it vanishes at the basepoint
  obtain ⟨hev, hK⟩ := Link.eventually_and_hasCorners_of_isDomain hf
  have hψ := BP.eq_on_regions fun p hp => (hev p hp).mono fun q (hq : f q = f p) =>
    congrArg (· + -c) hq
  have h0 : ∀ i, f (D'.w i) + -c = 0 := fun i => by
    rw [← hc i, (hf _ (D'.w_notMem i) _).1 (hn' i)]
    exact add_neg_cancel _
  have hKψ : DomainBoundary.HasCorners (circleSet D'.lower) (circleSet D'.upper)
      (fun q => f q + -c) x'.1 y'.1 := fun p hp => by
    obtain ⟨Ψ, hΨ, hax, halt⟩ := hK p hp
    refine ⟨Ψ, hΨ, hax, ?_⟩
    simp only [CornerChart.alternatingSum] at halt ⊢
    linarith
  -- carried back
  have hcross : ∀ z : D.Generator, ∀ p ∈ points z.1, p ∈ circleSet D.lower ∩ circleSet D.upper :=
    fun z p hp => (BP.isCrossing_iff D).1 (D.isCrossing_of_mem_points z hp)
  have hsource : ∀ z : D.Generator, ∀ p ∈ points z.1, p ∈ e.source := fun z p hp =>
    (mem_iUnion.1 (hcross z p hp).1).elim fun i hi => h.lower_subset i hi
  have hg := H.indicator_eq_of_mem_region hψ h0
  have hgw : ∀ i, e.source.indicator ((fun q => f q + -c) ∘ e) (D.w i) = 0 := fun i =>
    H.indicator_eq_zero (IsHolomorphicMatch.eq_zero_of_mem_component hψ h0) (i := i)
      (mem_connectedComponentIn (by rw [iUnion_union_distrib]; exact D.w_notMem i))
  have h1 := D'.maslovIndex_add_eq_measures hμ' hf (-c)
  rw [← H.eulerMeasure_indicator hψ h0, ← H.pointMeasure_indicator hψ h0 (hcross x) hx,
    ← H.pointMeasure_indicator hψ h0 (hcross y) hy] at h1
  have hgK := H.hasCorners_indicator hψ h0 (hsource x) (hsource y) hx hy hKψ
  set g := e.source.indicator ((fun q => f q + -c) ∘ e)
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  obtain ⟨φ, r, hφ, -⟩ := Link.exists_class_of_hasCorners x y (g := g) (fun p hp => by
    filter_upwards [(BP.PairData.isClosed_old (D := D)).isOpen_compl.connectedComponentIn.mem_nhds
      (mem_connectedComponentIn hp)] with q hq using hg p hp q hq) hgK
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ
  have h2 := D.maslovIndex_add_eq_measures hμ hφ r
  simp only [sub_add_cancel] at h2
  rw [← h1] at h2
  have h3 : μ + 2 * r * D.k = μ' + 2 * -c * D'.k := by exact_mod_cast h2
  refine ⟨φ, μ, fun _ => -r, hμ, fun i => (hφ _ (D.w_notMem i) _).2 (by simp [hgw i]), ?_⟩
  simp only [maslovDifference, hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  linarith

end FloerAnalysis
