/-
Proof of the invariance of the Goldman measure.
-/
import Canon.Goldman.Ergodicity.Proofs.MappingClass
import Canon.Goldman.Ergodicity.Statements
import Canon.Lemmas.Goldman.Ergodicity.Density
import Canon.Lemmas.Goldman.Ergodicity.FiniteMass
import Canon.Lemmas.Goldman.Ergodicity.LiouvilleInvariance
import Canon.Lemmas.Goldman.Ergodicity.MassBound
import Canon.Lemmas.Goldman.Ergodicity.OrbifoldChartStructure
import Canon.Lemmas.Goldman.Ergodicity.PairingFrame
import Canon.Lemmas.Goldman.Symplectic.FundamentalChain
import Canon.Lemmas.Goldman.Symplectic.PairingAt

/-!
# Invariance of the Goldman measure: proof

The classes with minimal infinitesimal centraliser carry exactly one Liouville measure of the
pairing, it has finite mass, and the mapping classes, which act by homeomorphisms preserving the
pairing, preserve it.

## Main results

* `Goldman.mappingClassGroup_preserves_goldmanMeasure_proved`: the theorem.
-/

open Set Filter Function MeasureTheory LieGroup.ChartCalculus
open CharacterVariety (HomConj outAction)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

universe u

namespace Goldman

/-- **Invariance of the Goldman measure.**

Route: Goldman takes the dense open smooth part and its dimension from his calculation of the
Zariski tangent spaces; here they are `Goldman.mem_minimal_iff_finite_stabiliser`,
`Goldman.dense_image_minimalInfinitesimalCentralizer` (exact twists along the handles),
`Goldman.isSmoothPoint_of_mem_minimal` and `Goldman.finrank_H1_eq_orbitSpaceDim`; the orbifold
charts are slices made invariant under the centraliser (`Goldman.exists_orbifoldChart`,
`Goldman.exists_isOrbifoldChart`).  The invariance of the pairing, which he deduces from the
naturality of the cup product and of the fundamental class, is
`Goldman.IsFundamentalGroupCycle.cupPairing_mappingClass`.  Departures: the measure is built from
slices and shown unique by `Goldman.exists_unique_isLiouvilleMeasure`, so its invariance
is a consequence of uniqueness (`Goldman.IsLiouvilleMeasure.map_outAction`); the finiteness of its
mass follows from `Goldman.IsLiouvilleMeasure.measure_univ_le` and a bound by the law of the
relator (`Goldman.exists_sum_setLIntegral_pairingDensity_le_of_frame`, whose hypothesis is
`Goldman.exists_pairingDensity_le_mul_abs_det`), in place of a compactification or an algebraicity
argument. -/
theorem mappingClassGroup_preserves_goldmanMeasure_proved
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ)
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x : S)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E]
    {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
    [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hsymm : B.IsSymm) (hpos : ∀ X, X ≠ 0 → 0 < B X X)
    (hinv : ∀ (h : G) X Y, B (LieGroup.adRepresentation 𝓘(ℝ, E) G h X)
      (LieGroup.adRepresentation 𝓘(ℝ, E) G h Y) = B X Y) :
    let W := minimalInfinitesimalCentralizer 𝓘(ℝ, E) G (FundamentalGroup.Concat S x)
    letI : TopologicalSpace (HomConj (FundamentalGroup.Concat S x) G) := homConjTopology _ _
    letI : MeasurableSpace (HomConj (FundamentalGroup.Concat S x) G) := borel _
    let d := (2 * g - 2) * Module.finrank ℝ E +
      2 * Module.finrank ℝ (LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (∀ φ : FundamentalGroup.Concat S x →* G, φ ∈ W ↔
      ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) ''
        {h | (MulAut.conj h).toMonoidHom.comp φ = φ}).Finite) ∧
    IsOpen (HomConj.mk '' W) ∧ Dense (HomConj.mk '' W) ∧
    (∀ φ ∈ W, IsSmoothPoint 𝓘(ℝ, E) φ ∧
      Module.finrank ℝ (groupCohomology.H1
          (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ))) = d) ∧
    (∀ φ ∈ W, ∃ (D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
        (σ : EuclideanSpace ℝ (Fin d) → (FundamentalGroup.Concat S x →* G))
        (a : G → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsOrbifoldChart 𝓘(ℝ, E) W φ D σ a) ∧
    (∀ f : Surface.HomeoMod oS (∅ : Set S),
      IsHomeomorph (outAction (G := G) (Surface.HomeoMod.outerAction oS x f)) ∧
      Set.MapsTo (outAction (Surface.HomeoMod.outerAction oS x f))
        (HomConj.mk '' W) (HomConj.mk '' W)) ∧
    (∃ c, IsFundamentalGroupCycle oS x c) ∧
    ∀ c, IsFundamentalGroupCycle oS x c →
      (∀ f : Surface.HomeoMod oS (∅ : Set S), ∀ α : MulAut (FundamentalGroup.Concat S x),
        Surface.HomeoMod.outerAction oS x f = QuotientGroup.mk α →
          ∀ φ ∈ W, ∀ u v : groupCohomology.cocycles₁
              (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ)),
            cupPairing 𝓘(ℝ, E) B (φ.comp (α⁻¹ : MulAut _).toMonoidHom) c
                (fun γ => u ((α⁻¹ : MulAut _) γ)) (fun γ => v ((α⁻¹ : MulAut _) γ)) =
              cupPairing 𝓘(ℝ, E) B φ c u v) ∧
      (∀ φ ∈ W, ∀ u : groupCohomology.cocycles₁
            (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ)),
          cupPairing 𝓘(ℝ, E) B φ c u u = 0 ∧
          ((∀ v : groupCohomology.cocycles₁
              (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ)),
              cupPairing 𝓘(ℝ, E) B φ c u v = 0) ↔
            ∃ X, ∀ γ, u γ = LieGroup.adRepresentation 𝓘(ℝ, E) G (φ γ) X - X)) ∧
      ∃ ν : Measure (HomConj (FundamentalGroup.Concat S x) G),
        IsLiouvilleMeasure 𝓘(ℝ, E) B c W ν ∧
        (∀ ν', IsLiouvilleMeasure 𝓘(ℝ, E) B c W ν' → ν' = ν) ∧
        ν Set.univ < ⊤ ∧
        ∀ f : Surface.HomeoMod oS (∅ : Set S),
          ν.map (outAction (Surface.HomeoMod.outerAction oS x f)) = ν := by
  intro W _
  let _ := homTopology (FundamentalGroup.Concat S x) G
  let _ := homConjTopology (FundamentalGroup.Concat S x) G
  let _ : MeasurableSpace (HomConj (FundamentalGroup.Concat S x) G) := borel _
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  let Bl : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := B
  let Bc : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).toLinearMap ∘ₗ Bl)
  have hBc : ∀ X Y, Bc X Y = B X Y := fun _ _ => rfl
  have hB : ∀ (k : G) (a b : E),
      Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b := fun k a b =>
    (congrArg₂ (fun s t : E => Bl s t) (adRepresentation_apply k a)
      (adRepresentation_apply k b)).symm.trans (hinv k a b)
  have hsym : ∀ a b : E, Bc a b = Bc b a := fun a b => hsymm.eq a b
  have hposc : ∀ a : E, a ≠ 0 → 0 < Bc a a := fun a ha => hpos a ha
  have hnd : ∀ a : E, (∀ b, Bc a b = 0) → a = 0 := fun a ha => by
    by_contra hne
    exact (hposc a hne).ne' (ha a)
  have hWo : IsOpen W := isOpen_minimalInfinitesimalCentralizer e Bc hB hsym hnd
  refine ⟨fun φ => mem_minimal_iff_finite_stabiliser φ, ?_,
    dense_image_minimalInfinitesimalCentralizer Bc hB hsym hposc hg e,
    fun φ hφ => ⟨isSmoothPoint_of_mem_minimal e Bc hB hsym hnd hφ,
      (finrank_H1_eq_orbitSpaceDim e Bc hB hsym hnd hφ).trans (orbitSpaceDim_eq (by omega))⟩,
    fun φ hφ => ?_,
    fun f => ⟨isHomeomorph_outAction _,
      mapsTo_outAction_minimalInfinitesimalCentralizer 𝓘(ℝ, E) _⟩,
    exists_isFundamentalGroupCycle oS hS, fun c hc => ?_⟩
  · refine isOpen_coinduced.2 ?_
    convert hWo using 1
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro φ ⟨ψ, hψ, h⟩
    obtain ⟨k, rfl⟩ := homConj_mk_eq_iff.1 h
    exact conj_mem_minimal k hψ
  · exact exists_isOrbifoldChart e (by omega) Bc hB hsym hnd hφ
  have hcyc : ∀ h : FundamentalGroup.Concat S x → ℝ, ∑ ab ∈ c.support,
      (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0 := fun h => by
    have h0 := hc.linearCombination_coboundary oS hS h
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul] using h0
  have hpairing : ∀ f : Surface.HomeoMod oS (∅ : Set S),
      ∀ α : MulAut (FundamentalGroup.Concat S x),
      Surface.HomeoMod.outerAction oS x f = QuotientGroup.mk α → ∀ φ ∈ W,
        ∀ u v : groupCohomology.cocycles₁
            (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ)),
          cupPairing 𝓘(ℝ, E) B (φ.comp (α⁻¹ : MulAut _).toMonoidHom) c
              (fun γ => u ((α⁻¹ : MulAut _) γ)) (fun γ => v ((α⁻¹ : MulAut _) γ)) =
            cupPairing 𝓘(ℝ, E) B φ c u v := fun f α hα φ _ u v => by
    obtain ⟨f', rfl⟩ := QuotientGroup.mk_surjective f
    exact hc.cupPairing_mappingClass hS B hinv (f' : S ≃ₜ S) f'.2.1 α hα φ u v
  obtain ⟨r₀, hr₀, hval⟩ := exists_forall_linearCombination_eq_handleSum oS ℝ hS (by omega) e
  have hsymp : ∀ φ ∈ W, IsSymplecticPairingAt 𝓘(ℝ, E) B c φ := fun φ _ =>
    isSymplecticPairingAt_of_handleSum e hBc hB hsym hnd hcyc hr₀ (fun f hf hf1 => by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul] using
        hval c hc f hf hf1) φ
  obtain ⟨ν, hν, huniq⟩ := exists_unique_isLiouvilleMeasure e hBc hB hsym hnd hcyc
    (U := W) subset_rfl hWo hsymp
  refine ⟨hpairing, hsymp, ν, hν, huniq, ?_, fun f => ?_⟩
  · obtain ⟨r, -, hr⟩ := exists_forall_linearCombination_eq_handleSum oS ℝ hS (by omega) e
    obtain ⟨C, hC⟩ := exists_sum_setLIntegral_pairingDensity_le_of_frame e Bc (B := B) (c := c) hB
      hsym hposc hg fun Lp =>
        let ⟨κ, hκ, h⟩ := exists_pairingDensity_le_mul_abs_det e B Bc hBc hB hsym hposc c
          (fun f hf hf1 => by
            simpa [Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul] using
              hr c hc f hf hf1) Lp
        ⟨κ, hκ, fun σ q hσ s hs => h σ q hσ s hs (thickFrame e σ q s) fun cc v w i => by
          simp [thickFrame, add_assoc]⟩
    refine (IsLiouvilleMeasure.measure_univ_le (C := (C : ℝ≥0∞)) hBc e hB hcyc hg hsym hposc hν
      fun t D K σ h hdisj => hC t D K σ (fun i => (h i).1.isOpen) (fun i => (h i).1.contMDiffAt)
        (fun i => (h i).1.mem_minimal) (fun i => ⟨(h i).2.1, (h i).2.2.1⟩)
        (fun i q hq => ((h i).2.2.2.2 q hq).1) ?_).trans_lt ENNReal.coe_lt_top
    intro i _ j _ q hq q' hq' k hk
    have hmk := homConj_mk_eq_iff.2 ⟨k, hk⟩
    rcases eq_or_ne i j with rfl | hij
    · obtain rfl := (h i).2.2.2.1 hq hq' hmk
      exact ⟨rfl, rfl, ((h i).2.2.2.2 q hq).2 k hk⟩
    · exact ((hdisj hij).le_bot ⟨⟨q, hq, rfl⟩, ⟨q', hq', hmk.symm⟩⟩).elim
  · obtain ⟨α, hα⟩ := QuotientGroup.mk_surjective (Surface.HomeoMod.outerAction oS x f)
    rw [← hα]
    refine huniq _ (hν.map_outAction e hBc hB hsym hnd subset_rfl α (fun φ => ⟨fun h => ?_,
      fun h => comp_mem_minimalInfinitesimalCentralizer 𝓘(ℝ, E) h α⟩) fun φ hφ u v hu hv => ?_)
    · have h' := comp_mem_minimalInfinitesimalCentralizer 𝓘(ℝ, E) h α⁻¹
      convert h' using 1
      ext γ
      simp
    · obtain ⟨u', rfl⟩ := exists_cocycleValues_eq hu
      obtain ⟨v', rfl⟩ := exists_cocycleValues_eq hv
      have key : ∀ (ψ : FundamentalGroup.Concat S x →* G) (p q : FundamentalGroup.Concat S x → E),
          cupPairing 𝓘(ℝ, E) B ψ c p q = cupSum Bc ψ c p q := fun ψ p q => by
        refine Finset.sum_congr rfl fun ab _ => ?_
        dsimp only
        rw [zsmul_eq_mul, hBc]
        exact congrArg (fun z : E => (c ab : ℝ) * B _ z) (adRepresentation_apply (ψ ab.1) _)
      rw [← key, ← key]
      exact hpairing f α hα.symm φ hφ u' v'

end Goldman
