/-
Non-negative domains between generators of an admissible bordered diagram.
-/
import Canon.Lemmas.BorderedFloer.DomainCornerJumps
import Canon.Lemmas.BorderedFloer.DomainFiniteness

/-!
# Positive domains

A positive domain from `x` to `y` is constant on the regions, non-negative, zero at the basepoint
and has the corners of a domain from `x` to `y`.  The domains of curves are positive, positive
domains add, and two with the same ends differ by a periodic domain.  So in an admissible diagram
their multiplicity at each point is bounded by the ends alone.

## Main results

* `BorderedFloer.Boundedness.isPositiveDomain_of_isCurve`: the domains of curves.
* `BorderedFloer.Boundedness.IsPositiveDomain.add`: juxtaposition.
* `BorderedFloer.Boundedness.exists_bound`: bounded multiplicities.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Boundedness

open IndexAdditivity

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- A non-negative domain from `x` to `y` with multiplicity zero at the basepoint. -/
structure IsPositiveDomain (x y : H.Generator) (n : H.Surface → ℤ) : Prop where
  /-- It is constant on the regions. -/
  eq_on_regions : ∀ a ∉ H.alphaSet ∪ H.betaSet,
    ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a
  /-- It is non-negative. -/
  nonneg : ∀ a ∉ H.alphaSet ∪ H.betaSet, 0 ≤ n a
  /-- It vanishes at the basepoint. -/
  baseRay : ∀ a ∈ H.baseRay, n a = 0
  /-- It has the corners of a domain from `x` to `y`. -/
  corners : HasCornerJumps n x y

variable {H} {x y w : H.Generator} {n n' : H.Surface → ℤ}

/-- The domain of a curve is positive. -/
theorem isPositiveDomain_of_isCurve {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {J : H.StructureFamily}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
    {v : X → ℂ} {V : Set H.Surface} (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    (hJ : J ∈ H.structuresSplitOver V) (hn : H.IsDomain u n) : IsPositiveDomain H x y n where
  eq_on_regions := hn.1
  nonneg _ ha := DomainCorners.domain_nonneg hn ha
  baseRay _ ha := DomainCorners.domain_baseRay h hn ha
  corners := DomainCorners.hasCornerJumps (Strips.isSimpleCurve_of_isCurve h) hJ.1
    (fun s hs b w hw => (hJ.2 s hs).1 b w hw) hn

/-- Positive domains add. -/
theorem IsPositiveDomain.add (h : IsPositiveDomain H x y n) (h' : IsPositiveDomain H y w n') :
    IsPositiveDomain H x w (n + n') where
  eq_on_regions a ha b hb := by
    simp [h.eq_on_regions a ha b hb, h'.eq_on_regions a ha b hb]
  nonneg a ha := add_nonneg (h.nonneg a ha) (h'.nonneg a ha)
  baseRay a ha := by simp [h.baseRay a ha, h'.baseRay a ha]
  corners := h.corners.add h'.eq_on_regions h'.corners

/-- Two positive domains with the same ends differ by a periodic domain. -/
theorem IsPositiveDomain.isPeriodicDomain_sub (h : IsPositiveDomain H x y n)
    (h' : IsPositiveDomain H x y n') : H.IsPeriodicDomain (n' - n) := by
  have hconst : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, (n' - n) b = (n' - n) a :=
    fun a ha b hb => by simp [h.eq_on_regions a ha b hb, h'.eq_on_regions a ha b hb]
  refine ⟨fun a ha b hb => hconst a ha.2 b (by rwa [← compl_eq_univ_sdiff] at hb),
    fun a ha => by simp [h.baseRay a ha, h'.baseRay a ha], fun p hp c hc q hq => ?_⟩
  obtain ⟨Ψ, hΨ, hax, he⟩ := h.corners p hp
  obtain ⟨Ψ', hΨ', hax', he'⟩ := h'.corners p hp
  have hu := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  rw [← CornerChart.alternatingSum_eq_of_isStraightening h'.eq_on_regions one_ne_zero one_ne_zero
    hΨ hΨ' hax hax'] at he'
  have h0 : CornerChart.alternatingSum (n' - n) (CornerChart.onUniv Ψ) = 0 := by
    simp only [CornerChart.alternatingSum, Pi.sub_apply] at he he' ⊢
    linarith
  have hc0 : CornerChart.alternatingSum (n' - n) c = 0 := by
    rcases CornerChart.alternatingSum_eq_or_neg hconst hc hu with e | e <;> simp [e, h0]
  have hq' : ∀ i, (n' - n) (q i) = (n' - n) (quadrantPoint c i) := fun i => by
    obtain ⟨z, hz, hzq⟩ := hq i
    rw [← hzq]
    exact CornerChart.apply_eq_quadrantPoint hconst hc hz
  rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [hq', show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
    show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl]
  simp only [CornerChart.alternatingSum] at hc0
  linear_combination hc0

/-- **Bounded multiplicities.** In an admissible diagram the multiplicity of a positive domain at a
point off the curves is bounded by its ends alone. -/
theorem exists_bound (hadm : H.IsAdmissible) (x y : H.Generator) {a : H.Surface}
    (ha : a ∉ H.alphaSet ∪ H.betaSet) :
    ∃ N : ℤ, ∀ n, IsPositiveDomain H x y n → n a ≤ N := by
  obtain ⟨s, -, hs, hsn⟩ := DomainFiniteness.finite_nonneg_domains_of_isAdmissible H hadm
    (𝒟 := {n | IsPositiveDomain H x y n}) (fun n hn => hn.nonneg)
    fun n hn n' hn' => IsPositiveDomain.isPeriodicDomain_sub hn hn'
  obtain ⟨N, hN⟩ := (hs.image fun n => n a).bddAbove
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨n', hn', he⟩ := hsn n hn
  rw [he ha]
  exact hN ⟨n', hn', rfl⟩

end BorderedFloer.Boundedness
