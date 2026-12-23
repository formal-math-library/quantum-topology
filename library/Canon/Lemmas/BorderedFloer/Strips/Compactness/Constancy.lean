/-
Limits whose tuples stay near the tuples of crossings are constant.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Cells
import Canon.Lemmas.BorderedFloer.Strips.Compactness.SimpleLimit
import Canon.Lemmas.BorderedFloer.Strips.Transversality.Continuation

/-!
# Constancy near the crossings

A curve that misses one point in each region off the curves passes only through crossings of the
generator at its lower end.  So there is a neighbourhood of the tuples of crossings such that a
limit of tautological maps with all tuples in its closure is constant.

## Main results

* `BorderedFloer.Strips.IsSimpleCurve.range_subset_generator`: curves that miss all regions.
* `BorderedFloer.Strips.exists_constancy_nhd`: the neighbourhood.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {M : ℕ} {V : Set H.Surface}

/-- **Missing all regions.**  A simple curve that misses a set with a point in every region passes
only through the points of the generator at its lower end. -/
theorem IsSimpleCurve.range_subset_generator {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
    {v : X → ℂ} (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {P : Set H.Surface} (hmeet : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∃ z ∈ P, z ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a)
    (hmiss : ∀ q, u q ∉ P) : range u ⊆ x.1 := by
  have := h.source.1
  have := h.source.2
  -- the values off the curves form relatively open and closed sets
  have hcurves : ∀ q, u q ∈ H.alphaSet ∪ H.betaSet := fun q => by_contra fun hq => by
    obtain ⟨z, hzP, hz⟩ := hmeet (u q) hq
    set U := interior (range u)
    set C := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ (u q)
    have hint : ∀ r, u r ∉ H.alphaSet ∪ H.betaSet → u r ∈ U := fun r hr => by
      obtain ⟨-, h2, -⟩ := (h.local_cases hJ (h.notMem_boundary hr)).resolve_left
        (h.not_eventually_eq hJ hr)
      exact mem_interior_iff_mem_nhds.2 (mem_of_superset (h2 univ univ_mem)
        (image_subset_range u _))
    have hC : C ⊆ U := isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      isOpen_interior ⟨u q, mem_connectedComponentIn hq, hint q hq⟩ fun a ⟨ha, haC⟩ => by
        obtain ⟨r, rfl⟩ := (isCompact_range h.continuous.1).isClosed.closure_subset_iff.2
          interior_subset ha
        exact hint r (connectedComponentIn_subset _ _ haC)
    obtain ⟨r, hr⟩ := interior_subset (hC hz)
    exact hmiss r (hr ▸ hzP)
  rintro _ ⟨q, rfl⟩
  obtain ⟨U, hUo, hqU, hUC, -, hdense⟩ :=
    BorderedRiemannSurface.exists_nhds_connected_inter_interior (mem_connectedComponent (x := q))
  obtain ⟨r, -, hrU, hri⟩ := mem_closure_iff.1 (hdense hqU) U hUo hqU
  rcases h.local_cases hJ (fun hb => (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hri, hb⟩)
    with h1 | ⟨-, h2, -⟩
  · obtain ⟨p, hpC, hpP⟩ := h.branchedCover.1 q
    have hall := h.eqOn_component_of_eventually_eq hJ (hUC hrU) h1
    rw [hall mem_connectedComponent, show u r = u p from (hall hpC).symm]
    exact h.asymptotic.1.2 ▸ mem_image_of_mem u hpP
  · have h3 : u r ∈ interior (H.alphaSet ∪ H.betaSet) := mem_interior_iff_mem_nhds.2
      (mem_of_superset (h2 univ univ_mem) (image_subset_iff.2 fun p _ => hcurves p))
    simp [interior_curves_eq_empty] at h3

variable (H) in
/-- **Constancy.**  The tuples of crossings have an open neighbourhood such that a limit of
tautological maps with all tuples in its closure is one tuple of crossings. -/
theorem exists_constancy_nhd :
    ∃ O : Set (SymmetricProductSpace H.Surface H.genus), IsOpen O ∧ crossingTuples H ⊆ O ∧
      ∀ (J : H.StructureFamily) (V : Set H.Surface) (M : ℕ)
        (w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
        (W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus) (B : Set ℂ),
        (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V → IsOpen V →
        H.puncture ∈ V → IsLimitMap H J M w W B → (∀ p ∈ closedStrip, W p ∈ closure O) →
        ∃ Q ∈ crossingTuples H, ∀ p ∈ closedStrip, W p = Q := by
  have : CompactSpace (SymmetricProductSpace H.Surface H.genus) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨P, hP, hPd, hmeet⟩ := DomainFiniteness.exists_finite_meetsEveryRegion H
  have hopen : IsOpen {s : SymmetricProductSpace H.Surface H.genus |
      ∀ a ∈ SymmetricProductSpace.points s, a ∈ Pᶜ} :=
    SymmetricProductSpace.isOpen_setOf_forall_mem hP.isClosed.isOpen_compl
  obtain ⟨O, hO, hFO, hOP⟩ := normal_exists_closure_subset (finite_crossingTuples H).isClosed
    hopen fun Q hQ a ha haP => disjoint_left.1 hPd haP (.inl (hQ a ha).1)
  refine ⟨O, hO, hFO, fun J V M w W B hJ hV hpV h hW => ?_⟩
  obtain ⟨x, y, ρs, X, _, _, Pm, Pp, E, u, v, wW, hc, hT, hwW, -⟩ :=
    h.exists_simpleCurve hJ hV hpV
  obtain ⟨w', hw', hpts, -⟩ := hc.exists_isTautological
  rw [← hT.unique hw'] at hpts
  have hmem : ∀ p ∈ closedStrip, ∀ a, a ∈ SymmetricProductSpace.points (W p) →
      ∃ q, q ∉ Pm ∪ Pp ∧ v q = p.1 + p.2 * Complex.I ∧ u q = a :=
    fun p hp a ha => (hpts p hp.1 a).1 (by rwa [hwW p hp])
  have hmiss : ∀ q, u q ∉ P := fun q hq => by
    by_cases hqP : q ∈ Pm ∪ Pp
    · refine disjoint_left.1 hPd hq (.inr ?_)
      rcases hqP with hqP | hqP
      · exact (x.2.1 (hc.asymptotic.1.2 ▸ mem_image_of_mem u hqP)).2
      · exact (y.2.1 (hc.asymptotic.2.2 ▸ mem_image_of_mem u hqP)).2
    · have hp : ((v q).re, (v q).im) ∈ closedStrip := ⟨hc.strip q hqP, mem_univ _⟩
      refine hOP (hW _ hp) (u q) ?_ hq
      rw [← hwW _ hp]
      exact (hpts _ (hc.strip q hqP) _).2 ⟨q, hqP, (Complex.re_add_im _).symm, rfl⟩
  have hrange := hc.range_subset_generator hJ hmeet hmiss
  have hcross : ∀ p ∈ closedStrip, W p ∈ crossingTuples H := fun p hp a ha => by
    obtain ⟨q, -, -, rfl⟩ := hmem p hp a ha
    exact ⟨(x.2.1 (hrange (mem_range_self q))).1.1, (x.2.1 (hrange (mem_range_self q))).2⟩
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ closedStrip := ⟨by simp, mem_univ _⟩
  refine ⟨W (0, 0), hcross _ h0, fun p hp => ?_⟩
  by_contra hne
  have hsub : (W '' closedStrip).Subsingleton :=
    ((isPreconnected_Icc.prod isPreconnected_univ).image _ h.continuousOn
      ).isDiscrete_iff_subsingleton.1
      ((finite_crossingTuples H).subset (image_subset_iff.2 hcross)).isDiscrete
  exact hne (hsub (mem_image_of_mem W hp) (mem_image_of_mem W h0))

end BorderedFloer.Strips

end
