/-
The classes with central centraliser and their volume, as the Verlinde asymptotic needs them.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.CentralMeasure
import Canon.Goldman.VolumeFormula.Proofs
import Canon.Lemmas.Goldman.Ergodicity.Density

/-!
# The classes with central centraliser for a simply connected group

For a compact connected simply connected group, the classes with central centraliser are open
and dense, form a manifold of dimension `2 (g - 1) dim G`, and the Liouville measure of
`(1/4π²) ∫ ⟨a ∧ b⟩` on them has the mass of Witten's formula.

## Main results

* `LowDimensionalTopology.WittenAsymptotic.dense_image_centralLocus`: density.
* `LowDimensionalTopology.WittenAsymptotic.centralClasses_clauses`
-/

open scoped Manifold ContDiff ENNReal
open MeasureTheory LieGroup.ChartCalculus

noncomputable section

namespace LowDimensionalTopology.WittenAsymptotic

open Goldman

/-- The classes with central centraliser are dense among the classes of representations of a
surface group in a compact connected group. -/
theorem dense_image_centralLocus
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) {g : ℕ} (x : S)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
    [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (hsymm : B.IsSymm)
    (hpos : ∀ X, X ≠ 0 → 0 < B X X)
    (hinv : ∀ (h : G) Z W, B (LieGroup.adRepresentation 𝓘(ℝ, E) G h Z)
      (LieGroup.adRepresentation 𝓘(ℝ, E) G h W) = B Z W) :
    letI := homConjTopology (FundamentalGroup S x)ᵐᵒᵖ G
    Dense (CharacterVariety.HomConj.mk '' centralLocus (FundamentalGroup S x)ᵐᵒᵖ G) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let _ := homConjTopology (FundamentalGroup S x)ᵐᵒᵖ G
  have : PathConnectedSpace S := hS.pathConnectedSpace
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  let Bl : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := B
  let Bc : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).toLinearMap ∘ₗ Bl)
  have hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b :=
    fun k a b => (congrArg₂ (fun s t : E => Bl s t) (adRepresentation_apply k a)
      (adRepresentation_apply k b)).symm.trans (hinv k a b)
  have hnd : ∀ a : E, (∀ b, Bc a b = 0) → a = 0 := fun a ha =>
    by_contra fun h => (hpos a h).ne' (ha a)
  obtain ⟨c, hc⟩ := exists_isFundamentalGroupCycle oS (x := x) hS
  obtain ⟨r, hr, hval⟩ := exists_forall_linearCombination_eq_handleSum oS ℝ hS (by omega) e
  refine dense_closure.1 ((dense_image_minimalInfinitesimalCentralizer Bc hB
    (fun a b => hsymm.eq a b) hpos hg e).mono
    (CompactErgodicity.image_minimal_subset_closure_centralLocus e B (fun _ _ => rfl) hB
      (fun a b => hsymm.eq a b) hnd (c := c) (fun h => ?_) hr (fun f hf hf1 => ?_) hg hpos))
  · simpa [Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul] using
      hc.linearCombination_coboundary oS hS h
  · simpa [Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul] using hval c hc f hf hf1

/-- The clauses of the asymptotic statement about the classes with central centraliser: the
open dense manifold, the finite centre, the convergent series, and the measure with its mass. -/
theorem centralClasses_clauses
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ) (x : S)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
    [SimplyConnectedSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [MeasurableSpace G] [BorelSpace G] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (e : Fin (Module.finrank ℝ E) → GroupLieAlgebra 𝓘(ℝ, E) G)
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (hsymm : B.IsSymm)
    (hpos : (LinearMap.BilinMap.toQuadraticMap B).PosDef)
    (hinv : ∀ (h : G) Z W, B (LieGroup.adRepresentation 𝓘(ℝ, E) G h Z)
      (LieGroup.adRepresentation 𝓘(ℝ, E) G h W) = B Z W)
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0) :
    let π := (FundamentalGroup S x)ᵐᵒᵖ
    let U := centralLocus π G
    let n := (g - 1) * Module.finrank ℝ E
    let m := 2 * g - 2
    let V := EuclideanSpace ℝ (Fin (2 * n))
    let B' := (4 * Real.pi ^ 2)⁻¹ • B
    letI : TopologicalSpace (CharacterVariety.HomConj π G) := homConjTopology π G
    IsOpen (CharacterVariety.HomConj.mk '' U) ∧ Dense (CharacterVariety.HomConj.mk '' U) ∧
      (∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
        (_ : ChartedSpace V M)
        (_ : IsManifold 𝓘(ℝ, V) ∞ M) (p : U → M),
        IsSmoothQuotient 𝓘(ℝ, E) 𝓘(ℝ, V) U p) ∧
      Finite (Subgroup.center G) ∧ Representation.wittenZeta G m < ⊤ ∧
      (∃ c : π × π →₀ ℤ, IsFundamentalGroupCycle oS x c) ∧
      ∀ c : π × π →₀ ℤ, IsFundamentalGroupCycle oS x c →
        ∃ ν, IsLiouvilleMeasure 𝓘(ℝ, E) B' c U ν ∧
          (∀ ν', IsLiouvilleMeasure 𝓘(ℝ, E) B' c U ν' → ν' = ν) ∧
          ν Set.univ < ⊤ ∧
          ν Set.univ = (Nat.card (Subgroup.center G) : ℝ≥0∞) *
            Manifold.frameVolume (I := 𝓘(ℝ, E)) (fun i => mulInvariantVectorField (e i)) Set.univ
              ^ m * (ENNReal.ofReal ((2 * Real.pi) ^ (2 * n)))⁻¹ *
            Representation.wittenZeta G m := by
  intro π U n m V B'
  have hpos' : ∀ X, X ≠ 0 → 0 < B X X := fun X hX => hpos X hX
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : PathConnectedSpace S := hS.pathConnectedSpace
  obtain ⟨⟨hfin, hzeta⟩, ⟨hM, -⟩, hc, hν⟩ :=
    liouvilleMeasure_univ_eq_wittenZeta_proved oS g hS hg x B hsymm hpos' hinv e he
  have hd : (2 * g - 2) * Module.finrank ℝ E = 2 * n := by
    rw [show 2 * g - 2 = 2 * (g - 1) by omega, mul_assoc]
  refine ⟨CompactErgodicity.isOpen_image_centralLocus (E := E),
    dense_image_centralLocus oS x B hS hg hsymm hpos' hinv, ?_, hfin, hzeta, hc, fun c h => ?_⟩
  · rw [hd] at hM
    obtain ⟨M, i₁, i₂, i₃, i₄, p, hp, -⟩ := hM
    exact ⟨M, i₁, i₂, i₃, i₄, p, hp⟩
  · have h' := hν c h
    rw [hd] at h'
    exact h'

end LowDimensionalTopology.WittenAsymptotic
