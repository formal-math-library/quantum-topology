/-
Curves parallel to a boundary circle, pushed into the pair of pants next to it.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Nested
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.ParallelCurves

/-!
# Annuli at a boundary circle

A curve which cobounds an annulus with a boundary circle can be moved along this annulus into the
pair of pants at the circle.  An annulus between a piece and a boundary circle comes from each model
of the piece.

## Main results

* `AdditionalLemmas.Lego.exists_annulus_pants`: the annulus inside a pair of pants.
* `AdditionalLemmas.Lego.exists_annulus_lift`: the annulus of the model.
-/

open scoped Manifold ContDiff Topology
open Set Function Topology Surface BordismPresentation BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N : Marking X} {U : Set S}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y] [IsManifold (𝓡∂ 2) ∞ Y]
  {Z : ESurface (𝓡∂ 2) Y} {π : Y → S}

/-- **Lifts of annuli.**  A closed annulus in the surface which is inside the piece but for one of its
boundary circles, which is off the piece, comes from an annulus at a boundary circle of the model. -/
theorem exists_annulus_lift (hπ : IsInnerModel Z M U π) {G : Circle × unitInterval → S}
    (hG : IsEmbedding G) (hU : ∀ p, p.2 ≠ 1 → G p ∈ U) (hU' : ∀ z, G (z, 1) ∉ U) :
    ∃ d, IsBoundaryCircle (𝓡∂ 2) d ∧ CoboundAnnulus (π ⁻¹' (G '' {p | p.2 = 0})) d := by
  have := Z.t2Space
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have hdense : Dense (Iio (1 : unitInterval)) := dense_iff_closure_eq.2 <| by
    rw [closure_Iio' ⟨0, zero_lt_one⟩]
    exact eq_univ_of_forall fun x => x.2.2
  obtain ⟨F, hF, hπF⟩ := exists_lift_of_dense hπ hG.continuous
    (T₀ := univ ×ˢ Iio 1) (dense_univ.prod hdense) (fun p O hO => by
      obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hO
      obtain ⟨a, b, -, hab, habB⟩ := exists_Icc_mem_subset_of_mem_nhds hB
      obtain ⟨C, hCA, hC, hpC, hpre⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 this _ _ hA
      refine ⟨C ×ˢ Icc a b, prod_mem_nhds (hC.mem_nhds hpC) hab, (prod_mono hCA habB).trans hAB, ?_⟩
      rw [prod_inter_prod, inter_univ]
      exact hpre.isPreconnected.prod (ordConnected_Icc.inter ordConnected_Iio).isPreconnected)
    fun p hp => hU p hp.2.ne
  have hFi : Injective F := fun p q h => hG.injective <| by rw [← hπF, ← hπF, h]
  have hFe : IsEmbedding F := (hF.isClosedEmbedding hFi).isEmbedding
  refine ⟨F '' {p | p.2 = 1}, isBoundaryCircle_of_subset hπ ?_ ?_, F, hFe, ?_, rfl⟩
  · refine ⟨fun z => F (z, 1), ((hF.comp (Continuous.prodMk_left _)).isClosedEmbedding fun z w h => ?_
      ).isEmbedding, ?_⟩
    · exact congrArg Prod.fst (hFi h)
    · ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨(z, 1), rfl, rfl⟩
      · rintro ⟨⟨z, _⟩, rfl, rfl⟩
        exact ⟨z, rfl⟩
  · rintro _ ⟨⟨z, _⟩, rfl, rfl⟩
    by_contra h
    exact hU' z (hπF (z, 1) ▸ hπ.mapsTo_interior h)
  · ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (hπF p).symm⟩
    · rintro ⟨p, hp, e⟩
      have hp1 : p.2 ≠ 1 := fun h1 => zero_ne_one ((show p.2 = 0 from hp).symm.trans h1)
      exact ⟨p, hp, (hπ.eq_of_apply_eq (hπ.preimage_eq.subset (show π y ∈ U from e ▸ hU p hp1))
        (e.symm.trans (hπF p).symm)).symm⟩

/-- **Annuli in pairs of pants.**  A curve in the interior which cobounds an annulus with a boundary
circle cobounds one with a curve which does so inside a pair of pants. -/
theorem exists_annulus_pants [FiniteDimensional ℝ E] [T2Space S] (N : Marking X) {c d : Set S} (hd : IsBoundaryCircle I d)
    (hcd : CoboundAnnulus c d) (hc : Disjoint c (I.boundary S)) :
    ∃ (P : Set S) (G : Circle × unitInterval → S), IsPants N P ∧ IsEmbedding G ∧
      (∀ p, p.2 ≠ 1 → G p ∈ P) ∧ (∀ z, G (z, 1) ∉ P) ∧ CoboundAnnulus c (G '' {p | p.2 = 0}) := by
  obtain ⟨G, hG, rfl, hGd⟩ := hcd
  have hint : ∀ p, G p ∈ I.boundary S → p.2 = 1 := fun p hp =>
    eq_one_of_mem_boundary X.finrank_eq_two hG hc hp
  have hG1 : ∀ z, G (z, 1) ∈ I.boundary S := fun z => by
    obtain ⟨x, -, rfl⟩ := hd
    exact connectedComponentIn_subset _ _ (hGd.subset ⟨(z, 1), rfl, rfl⟩)
  -- a thin annulus at the circle misses the curves
  have hO : IsOpen (⋃₀ N.curves)ᶜ := by
    rw [sUnion_eq_biUnion]
    exact (N.finite_curves.isClosed_biUnion fun c hc => isClosed_curve N hc).isOpen_compl
  obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      ∀ (z : Circle) (u : unitInterval), s ≤ u → G (z, u) ∉ ⋃₀ N.curves := by
    obtain ⟨u, v, -, hv, hu, h1v, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
      (isCompact_singleton (x := (1 : unitInterval))) (hO.preimage hG.continuous) fun p hp => by
        rintro ⟨c, hc, hpc⟩
        obtain ⟨z, t⟩ := p
        obtain rfl : t = 1 := hp.2
        exact disjoint_left.1 (N.disjoint_boundary c hc) hpc (hG1 z)
    obtain ⟨l, hl, hlv⟩ := exists_Ioc_subset_of_mem_nhds (hv.mem_nhds (h1v rfl)) ⟨0, zero_lt_one⟩
    have hl' : (l : ℝ) < 1 := hl
    refine ⟨(l + 1) / 2, by linarith [l.2.1], by linarith, fun z t ht => huv ⟨hu (mem_univ z), hlv ⟨?_, ?_⟩⟩⟩
    · exact (show (l : ℝ) < t by linarith)
    · exact t.2.2
  let τ : unitInterval → unitInterval := fun u => ⟨s + (1 - s) * u, by
    constructor <;> nlinarith [u.2.1, u.2.2]⟩
  let σ : unitInterval → unitInterval := fun u => ⟨s * u, by
    constructor <;> nlinarith [u.2.1, u.2.2]⟩
  have hτ : Continuous τ := by fun_prop
  have hσ : Continuous σ := by fun_prop
  have hτi : Injective τ := fun u v h => Subtype.ext <| by
    have := congrArg Subtype.val h
    simpa [τ, (sub_pos.2 hs1).ne'] using this
  have hσi : Injective σ := fun u v h => Subtype.ext <| by
    have := congrArg Subtype.val h
    simpa [σ, hs0.ne'] using this
  have hemb : ∀ {ρ : unitInterval → unitInterval}, Continuous ρ → Injective ρ →
      IsEmbedding (G ∘ Prod.map id ρ) := fun h h' =>
    ((hG.continuous.comp (continuous_id.prodMap h)).isClosedEmbedding
      (hG.injective.comp (injective_id.prodMap h'))).isEmbedding
  have hτ1 : τ 1 = 1 := Subtype.ext (by simp [τ])
  have hlev : ∀ (ρ : unitInterval → unitInterval) (a : unitInterval),
      (G ∘ Prod.map id ρ) '' {p | p.2 = a} = range fun z => G (z, ρ a) := fun ρ a => by
    ext x
    constructor
    · rintro ⟨⟨z, _⟩, rfl, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(z, a), rfl, rfl⟩
  -- it lies in one pair of pants
  have hreg : ∀ p : Circle × unitInterval, p.2 ≠ 1 → G (p.1, τ p.2) ∈ region I N.curves := fun p hp => by
    refine mem_region.2 ⟨fun h => hp (hτi ((hint _ h).trans hτ1.symm)), fun c hc h => ?_⟩
    refine hs p.1 (τ p.2) ?_ ⟨c, hc, h⟩
    show s ≤ s + (1 - s) * p.2
    nlinarith [p.2.2.1]
  obtain ⟨P, hP, h1P⟩ := exists_isPants_mem N (hreg (1, 0) zero_ne_one)
  have hpre : IsPreconnected ((fun p : Circle × unitInterval => G (p.1, τ p.2)) '' (univ ×ˢ Iio 1)) :=
    (isPreconnected_univ.prod isPreconnected_Iio).image _
      (hG.continuous.comp (continuous_id.prodMap hτ)).continuousOn
  refine ⟨P, G ∘ Prod.map id τ, hP, hemb hτ hτi, fun p hp => ?_, fun z hz => ?_,
    G ∘ Prod.map id σ, hemb hσ hσi, ?_, ?_⟩
  · refine subset_of_isPreconnected hP hpre ?_ ⟨_, ⟨(1, 0),
      ⟨mem_univ _, show (0 : unitInterval) < 1 from zero_lt_one⟩, rfl⟩, h1P⟩
      ⟨p, ⟨mem_univ _, unitInterval.lt_one_iff_ne_one.2 hp⟩, rfl⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hreg q hq.2.ne
  · refine (mem_region.1 (subset_region hP hz)).1 ?_
    show G (z, τ 1) ∈ _
    rw [hτ1]
    exact hG1 z
  · rw [hlev, show σ 0 = id 0 from Subtype.ext (by simp [σ]), ← hlev]
    rfl
  · rw [hlev, hlev, show σ 1 = τ 0 from Subtype.ext (by simp [σ, τ])]

end AdditionalLemmas.Lego
