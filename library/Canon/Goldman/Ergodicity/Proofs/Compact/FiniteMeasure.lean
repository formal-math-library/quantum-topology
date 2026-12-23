/-
The Liouville measure of the classes with central centraliser is finite.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Clauses
import Canon.Goldman.Ergodicity.Proofs.Invariance

/-!
# The mass of the classes with central centraliser

The classes with central centraliser are open among those with minimal infinitesimal centraliser,
so their Liouville measure is the restriction of that of the latter, which is finite.

## Main results

* `Goldman.CompactErgodicity.measure_univ_lt_top_centralLocus`
-/

open MeasureTheory Set LieGroup.ChartCalculus
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Goldman.CompactErgodicity

/-- The Liouville measure of a set of representations restricts to the open set of classes of a
subset as the Liouville measure of this subset. -/
theorem isLiouvilleMeasure_restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {π : Type} [Group π] (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    {c : π × π →₀ ℤ} {U W : Set (π →* G)} (hUW : U ⊆ W)
    (hU : IsOpen[homConjTopology π G] (HomConj.mk '' U))
    (hUcov : IsCoveredByParametrizations 𝓘(ℝ, E) U)
    {μ : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
      @Measure (HomConj π G) (borel (HomConj π G))}
    (hμ : IsLiouvilleMeasure 𝓘(ℝ, E) B c W μ) :
    letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    IsLiouvilleMeasure 𝓘(ℝ, E) B c U (μ.restrict (HomConj.mk '' U)) := by
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  have : BorelSpace (HomConj π G) := ⟨rfl⟩
  refine ⟨fun φ hφ => hμ.1 φ (hUW hφ),
    by rw [Measure.restrict_apply' hU.measurableSet, compl_inter_self, measure_empty],
    fun n V ρ hV hρ hx A hA hAm hinj => ?_, hUcov⟩
  rw [Measure.restrict_apply' hU.measurableSet, inter_eq_left.2]
  · exact hμ.2.2.1 n V ρ hV hρ (fun y hy => ⟨hUW (hx y hy).1, (hx y hy).2⟩) A hA hAm hinj
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, (hx y (hA hy)).1, rfl⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S] {oS : Manifold.Orientation (𝓡 2) S} {g : ℕ}
  {x : S} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}

/-- **The mass is finite**: the Liouville measure of the classes with central centraliser is a
finite measure. -/
theorem measure_univ_lt_top_centralLocus (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (hsymm : B.IsSymm) (hpos : ∀ X, X ≠ 0 → 0 < B X X)
    (hinv : ∀ (h : G) X Y, B (LieGroup.adRepresentation 𝓘(ℝ, E) G h X)
      (LieGroup.adRepresentation 𝓘(ℝ, E) G h Y) = B X Y)
    {c : FundamentalGroup.Concat S x × FundamentalGroup.Concat S x →₀ ℤ}
    (hc : IsFundamentalGroupCycle oS x c)
    {ν : letI : TopologicalSpace (HomConj (FundamentalGroup.Concat S x) G) := homConjTopology _ _
      @Measure (HomConj (FundamentalGroup.Concat S x) G)
        (borel (HomConj (FundamentalGroup.Concat S x) G))}
    (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c (centralLocus (FundamentalGroup.Concat S x) G) ν) :
    ν univ < ⊤ := by
  let _ := homTopology (FundamentalGroup.Concat S x) G
  let _ := homConjTopology (FundamentalGroup.Concat S x) G
  let _ : MeasurableSpace (HomConj (FundamentalGroup.Concat S x) G) := borel _
  obtain ⟨-, -, -, -, -, -, -, h⟩ :=
    mappingClassGroup_preserves_goldmanMeasure_proved oS g hS hg x B hsymm hpos hinv
  obtain ⟨-, -, νW, hνW, -, hfin, -⟩ := h c hc
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨Bc, hBc, hB, hsym, hposc, hnd⟩ := exists_continuousForm B hsymm hpos hinv
  obtain ⟨hcyc, -⟩ := exists_evaluation oS g hS x hg hc e
  obtain ⟨ν', -, huniq⟩ := exists_unique_isLiouvilleMeasure e hBc hB hsym hnd hcyc
    centralLocus_subset_minimal
    (isOpen_centralLocus_of_compact (E := E) (G := G) (FundamentalGroup.Concat S x)) hν.1
  have hres := isLiouvilleMeasure_restrict B (U := centralLocus (FundamentalGroup.Concat S x) G)
    centralLocus_subset_minimal (isOpen_image_centralLocus (E := E)) hν.2.2.2 hνW
  rw [huniq ν hν, ← huniq _ hres]
  exact (Measure.restrict_apply_le _ _).trans_lt hfin

end Goldman.CompactErgodicity
