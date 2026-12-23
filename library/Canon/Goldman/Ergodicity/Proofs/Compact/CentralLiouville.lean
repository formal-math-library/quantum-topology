/-
The Liouville measures of the classes with central and with minimal centraliser agree.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.FiniteMeasure

/-!
# The Lebesgue class of the nonsingular points

Goldman's simple points are the representations whose infinitesimal centraliser is the centre of
the Lie algebra: the representation space is smooth there.  Those whose centraliser is the centre
of the group are fewer, but the other simple points have classes of measure zero.  So both sets
have the same Liouville measure, and the same null sets.

## Main results

* `Goldman.CompactErgodicity.measure_compl_image_centralLocus`: the other classes are null.
* `Goldman.isLiouvilleMeasure_centralLocus_iff`: the Liouville measures agree.
-/

open MeasureTheory Set LieGroup.ChartCalculus
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Goldman

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S] {oS : Manifold.Orientation (𝓡 2) S} {g : ℕ}
  {x : S} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}

namespace CompactErgodicity

omit [PathConnectedSpace S] in
/-- **Almost every simple class has central centraliser**: the Liouville measure of the classes
with minimal infinitesimal centraliser is zero on the classes of all other representations. -/
theorem measure_compl_image_centralLocus (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (hsymm : B.IsSymm) (hpos : ∀ X, X ≠ 0 → 0 < B X X)
    (hinv : ∀ (h : G) X Y, B (LieGroup.adRepresentation 𝓘(ℝ, E) G h X)
      (LieGroup.adRepresentation 𝓘(ℝ, E) G h Y) = B X Y)
    {c : FundamentalGroup.Concat S x × FundamentalGroup.Concat S x →₀ ℤ}
    (hc : IsFundamentalGroupCycle oS x c)
    {μ : letI : TopologicalSpace (HomConj (FundamentalGroup.Concat S x) G) := homConjTopology _ _
      @Measure (HomConj (FundamentalGroup.Concat S x) G)
        (borel (HomConj (FundamentalGroup.Concat S x) G))}
    (hμ : IsLiouvilleMeasure 𝓘(ℝ, E) B c
      (minimalInfinitesimalCentralizer 𝓘(ℝ, E) G (FundamentalGroup.Concat S x)) μ) :
    μ (HomConj.mk '' centralLocus (FundamentalGroup.Concat S x) G)ᶜ = 0 := by
  let _ := homTopology (FundamentalGroup.Concat S x) G
  let _ := homConjTopology (FundamentalGroup.Concat S x) G
  let _ : MeasurableSpace (HomConj (FundamentalGroup.Concat S x) G) := borel _
  have : BorelSpace (HomConj (FundamentalGroup.Concat S x) G) := ⟨rfl⟩
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨Bc, hBc, hB, hsym, hposc, hnd⟩ := exists_continuousForm B hsymm hpos hinv
  obtain ⟨hcyc, r, hr, hval⟩ := exists_evaluation oS g hS x hg hc e
  obtain ⟨D, A, σ, hσ, hA, hdisj, hcov⟩ := exists_slicePieces hBc hB hsym hcyc e hnd subset_rfl
    (isOpen_minimalInfinitesimalCentralizer e Bc hB hsym hnd)
  rw [hμ.measure_eq_tsum e hB hsym hnd subset_rfl hσ (fun n => (hA n).1) (fun n => (hA n).2.1)
    (fun n => (hA n).2.2.1) hdisj hcov _ (isOpen_image_centralLocus (E := E)).measurableSet.compl,
    ENNReal.tsum_eq_zero]
  refine fun n => setLIntegral_measure_zero _ _ (measure_mono_null (fun q hq => ?_)
    (volume_setOf_pairingDensity_ne_zero_fixed_eq_zero e B Bc hBc c hB hcyc hposc hg
      (hσ n).1.isOpen (fun γ q hq => ((hσ n).1.contMDiffAt q hq γ).contMDiffWithinAt)
      (hσ n).1.mem_minimal
      fun q hq => finrank_H1_eq_orbitSpaceDim e Bc hB hsym hnd ((hσ n).1.mem_minimal q hq)))
  refine ⟨(hA n).1 hq.1, pairingDensity_ne_zero_of_isSliceChart e B hBc hB hsym hnd hcyc hr hval
    (hσ n).1 ((hA n).1 hq.1), ?_⟩
  by_contra hk
  push Not at hk
  exact hq.2 ⟨_, fun k hk' => by_contra fun hc => hk k hc hk', rfl⟩

end CompactErgodicity

open CompactErgodicity

/-- **The Lebesgue class of the nonsingular points.**  Let `S` be a closed oriented surface of
genus `g ≥ 2` and `G` a compact connected Lie group with an invariant inner product `B` on its Lie
algebra.  A measure on the classes of representations is the Liouville measure of those whose
centraliser is the centre of `G` exactly when it is the Liouville measure of all simple points,
those whose infinitesimal centraliser is the centre of the Lie algebra. -/
theorem isLiouvilleMeasure_centralLocus_iff [CompleteSpace E]
    [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (hsymm : B.IsSymm) (hpos : ∀ X, X ≠ 0 → 0 < B X X)
    (hinv : ∀ (h : G) X Y, B (LieGroup.adRepresentation 𝓘(ℝ, E) G h X)
      (LieGroup.adRepresentation 𝓘(ℝ, E) G h Y) = B X Y)
    {c : FundamentalGroup.Concat S x × FundamentalGroup.Concat S x →₀ ℤ}
    (hc : IsFundamentalGroupCycle oS x c)
    (ν : @Measure (HomConj (FundamentalGroup.Concat S x) G) (@borel _ (homConjTopology _ _))) :
    IsLiouvilleMeasure 𝓘(ℝ, E) B c (centralLocus (FundamentalGroup.Concat S x) G) ν ↔
      IsLiouvilleMeasure 𝓘(ℝ, E) B c
        (minimalInfinitesimalCentralizer 𝓘(ℝ, E) G (FundamentalGroup.Concat S x)) ν := by
  let _ := homConjTopology (FundamentalGroup.Concat S x) G
  let _ : MeasurableSpace (HomConj (FundamentalGroup.Concat S x) G) := borel _
  have : BorelSpace (HomConj (FundamentalGroup.Concat S x) G) := ⟨rfl⟩
  obtain ⟨-, ν₀, hν₀, huniq, -⟩ := centralLocus_measure oS g hS hg x B hsymm hpos hinv hc
  have hW : ∀ μ : Measure (HomConj (FundamentalGroup.Concat S x) G),
      IsLiouvilleMeasure 𝓘(ℝ, E) B c
        (minimalInfinitesimalCentralizer 𝓘(ℝ, E) G (FundamentalGroup.Concat S x)) μ →
      IsLiouvilleMeasure 𝓘(ℝ, E) B c (centralLocus (FundamentalGroup.Concat S x) G) μ :=
    fun μ hμ => by
      have h := isLiouvilleMeasure_restrict B centralLocus_subset_minimal
        (isOpen_image_centralLocus (E := E)) hν₀.2.2.2 hμ
      rwa [Measure.restrict_eq_self_of_ae_mem] at h
      exact measure_compl_image_centralLocus hS hg hsymm hpos hinv hc hμ
  refine ⟨fun hν => ?_, hW ν⟩
  obtain ⟨-, -, -, -, -, -, -, h⟩ :=
    mappingClassGroup_preserves_goldmanMeasure_proved oS g hS hg x B hsymm hpos hinv
  obtain ⟨-, -, μ, hμ, -⟩ := h c hc
  rwa [huniq ν hν, ← huniq μ (hW μ hμ)]

end Goldman
