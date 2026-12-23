/-
The closed components of curves in the resolved conifold lie apart from the other components.
-/
import Canon.Lemmas.BareCurves.Official.FlatOpen
import Canon.Lemmas.BareCurves.Official.FlatValue
import Canon.Lemmas.BareCurves.Official.Proofs.Near
import Canon.Lemmas.BareCurves.Official.Proofs.Regions
import Canon.Lemmas.BareCurves.Path.BraneSeries
import Canon.Lemmas.BareCurves.Value.Confined
import Canon.Lemmas.BareCurves.Value.Separated

/-!
# Closed components near the zero section

Let the almost complex structure be flat where the resolved conifold is the cotangent bundle of
three-space, with a small slope.  Then the closed components of the curves of finitely many classes
lie near the zero section, and the other components in the flat part.

## Main result

* `BareCurves.exists_forall_isSeparated`: the two open sets.
-/

open AlgebraicTopology ConifoldTransition Filter KnotContact Manifold Set SkeinCount Topology
open ConifoldTransition.ResolvedConifoldTest (coneForm)
open Homfly (Annulus.region)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable (E X : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **The closed components lie apart** from the others, for the curves of finitely many classes. -/
theorem exists_forall_isSeparated : ∃ c > (0 : ℝ), ∀ {e : X → Coord}
    {i : thickening Annulus.region → X}
    {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {K K₁ : SpaceKnot}
    {b g φ : ℝ → ℝ} {N N' : ℝ → Space} {R h β r κ : ℝ} {τ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}
    {d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ},
    IsFlatConormal E K b g N N' R h e i → IsParameter K b φ K₁ β → IsDegree e i d →
    IsCutArea τ F → (∀ x, e (i (torusPoint x)) = conifoldMap (F x)) → 0 < κ →
    ∀ 𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2), 𝒜.Finite →
      (∀ A ∈ 𝒜, ((d A).1 + 1) * (2 * Real.pi * β) * κ ≤ c * h) →
      ∃ a₀ > (0 : ℝ), ∀ a ∈ Ioc 0 a₀, ∀ (σ : SymplecticForm 𝓘(ℝ, E) X)
        {p₀ : OrientedFrameBundle (thickeningOrientation Annulus.region)}
        {𝔰 : SpinStructureB _ p₀} {J : EndoField E X} (B : Brane J i 𝔰),
        IsRestriction e σ (fun x => coneForm + a • τ x) →
        IsLagrangianPath i (fun _ => e) (fun _ => σ) (fun _ => J) →
        IsFlatBrane K b g N N' (R + 2 / κ) h r κ e B → ∃ U₁ U₂ : Set X,
          IsSeparated σ J i 𝒜 U₁ U₂ ∧ Disjoint U₁ (range B.chain.toFun) ∧
            ∀ x ∈ U₂, ∃ q : Phase, ‖q.1‖ < R + 2 / κ ∧ h < ‖q.2‖ ∧ e x = flatPoint q := by
  obtain ⟨c, hc, H⟩ := exists_forall_component_mem_flatPart E X
  refine ⟨c, hc, fun {e i F K K₁ b g φ N N' R h β r κ τ d} hK hφ hd hτ hi hκ 𝒜 h𝒜 hA => ?_⟩
  have he := hK.isSmoothEmbedding
  have hr := hK.range_eq
  have := he.isEmbedding.t2Space
  have hh := hK.height_pos
  have hR : R ≤ R + 2 / κ := by
    have := div_pos two_pos hκ
    linarith
  have hmem (A) (hA' : A ∈ 𝒜) := H hK hφ hd hτ hi hκ le_rfl A (hA A hA')
  choose! a₁ ha₁ hmem using hmem
  obtain ⟨ψ, j, hψ, -, a₂, ha₂, hpart⟩ := hK.exists_isOpenPart hτ hκ hR
  obtain ⟨a₀, ha₀, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (((eventually_all_finite h𝒜).2 fun A hA => Ioc_mem_nhdsGT (ha₁ A hA)).and (Ioc_mem_nhdsGT ha₂))
  refine ⟨a₀, ha₀, fun a ha σ p₀ 𝔰 J B hσ hp hfl => ?_⟩
  obtain ⟨ha1, ha2⟩ := hsmall ha
  have hJ := hp.isAlmostComplexStructure 0
  have hT := hp.isTamed 0
  have hL := hp.isLagrangianEmbedding 0
  obtain ⟨σ', hσ', -, ho⟩ := hpart a ha2 σ hσ hL J hfl.isFlatOn
  obtain ⟨K₀, hK₀, A₀, ε₀, hε₀, hconf⟩ := hp.exists_isConfined_of_finite (fun _ => ⟨he, hr⟩) h𝒜
  replace hconf (n : ℤ) : IsConfined σ J 𝒜 n K₀ A₀ ε₀ := hconf n 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨U₁, U₂, K₁, K₂, ⟨hU₁, hU₁n, hK₁, hKU₁⟩, ⟨hU₂, hU₂n, hK₂, hKU₂⟩, hcl, hdisj, hd₁, hd₂, hC,
    hiU, hflat, hz, hf⟩ := hK.exists_regions hκ le_rfl hK₀
      B.chain.isProperMap.isClosedMap.isClosed_range (by
        rintro _ ⟨w, rfl⟩
        exact hfl.chain_ne_zero w)
  -- the holomorphic curves
  have hcurve (u : BareMap (range i)) (hu : u.IsHolomorphic fun _ => J)
      (hu' : ∃ A ∈ 𝒜, HasClass (range i) u.toFun A) (p : u.carrier) : u.toFun p ∈ K₁ ∪ K₂ := by
    have h1 := (hconf (eulerCharacteristic u.carrier) u (fun _ => J)
      (fun p => isWithin_self hT _ _ _) hu le_rfl hu').1 p
    by_cases hp' : (connectedComponent p ∩ (𝓡∂ 2).boundary u.carrier).Nonempty
    · obtain ⟨A, hA', huA⟩ := hu'
      have hn : IsNearlyHolomorphic σ J u := isNearlyHolomorphic_of_isWithin hT le_rfl (by norm_num)
        (fun p v w => by simp; positivity) hu (fun _ => hJ.comp_self _) fun p =>
          isWithin_self hT 0 _ _
      obtain ⟨q, hq1, hq2, hq⟩ := hmem A hA' a (ha1 A hA') σ J hσ hJ hT hfl.isFlatOn u (fun _ => J)
        (fun p => isWithin_self hT _ _ _) hu (hn.areaDensity_nonneg hJ hT) huA p hp'
      exact .inr (hf _ h1 q hq1.le hq2.le hq)
    · have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
      let v : BareMap (∅ : Set X) := part u ⟨connectedComponent p, isOpen_connectedComponent⟩
        isClosed_connectedComponent fun q hq hb => hp' ⟨q, hq, hb⟩
      exact .inl (hz _ h1 (mem_zeroSection_of_isHolomorphic he hr hfl.coneForm_nonneg
        hfl.coneForm_pos (u := v) (isHolomorphic_part hu) ⟨p, mem_connectedComponent⟩).2)
  refine ⟨U₁, U₂, ⟨hU₁, hU₂, hU₁n, hU₂n, hcl, hdisj, hiU, ⟨K₁, hKU₁, hK₁, fun u hu hu' hp p => ?_⟩,
    ⟨K₂, hKU₂, hK₂, fun u hu hu' hp p => ?_⟩, ⟨K₁ ∪ K₂, union_subset_union hKU₁ hKU₂, hK₁.union hK₂,
      hcurve⟩, fun n => ?_, ?_⟩, hC, hflat⟩
  · exact (hcurve u hu hu' p).resolve_right fun h => hd₂.le_bot ⟨h, hp p⟩
  · exact (hcurve u hu hu' p).resolve_left fun h => hd₁.le_bot ⟨h, hp p⟩
  · obtain ⟨ε, hε, h1⟩ := (hconf n).exists_forall_mem hJ hT hL
      hK.isClosedEmbedding.isClosed_range he hK₀ hε₀ (hU₁.union hU₂)
        fun u hu _ hu' p => union_subset_union hKU₁ hKU₂ (hcurve u hu hu' p)
    refine ⟨ε, hε, fun u J' hJ' hu hn hu' => ?_⟩
    have h2 (p) := ((h1 u J' hJ' hu hn hu').1 p).2
    refine ⟨h2, fun hu0 p => ?_⟩
    obtain ⟨q, hq, hqb⟩ := hu0 p
    exact isPreconnected_connectedComponent.subset_right_of_subset_union
      (hU₁.preimage u.continuous_toFun) (hU₂.preimage u.continuous_toFun) (hdisj.preimage _)
      (fun p _ => h2 p) ⟨q, hq, (h2 q).resolve_left fun h => hiU.le_bot ⟨h, u.mapsTo_boundary hqb⟩⟩
      mem_connectedComponent
  · refine ⟨1 / 2, by norm_num, fun u J' hJ' hu hU => ?_⟩
    obtain ⟨v, rfl⟩ := (ho (spinTest 𝔰)).exists_push_eq (u := u) fun p => by
      obtain ⟨q, hq1, hq2, hq⟩ := hflat _ (hU p)
      exact ⟨⟨q, hq1, hq2⟩, he.isEmbedding.injective ((hψ _).trans hq.symm)⟩
    exact (ho (spinTest 𝔰)).mem_reduced_of_push hκ hh hσ' hJ' hu

end BareCurves
