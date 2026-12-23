/-
Smooth forms with the values of an integral class relative to the boundary.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Charts
import Canon.Lemmas.Manifold.DeRhamPeriods.Comparison
import Canon.Lemmas.RelativeCohomology.RealClass
import Canon.Lemmas.RelativeCohomology.TorsionKernel

/-!
# Forms with the values of an integral relative class

On a compact manifold with boundary every integral class relative to the boundary is given by the
integrals of a smooth form over the smooth relative cycles, and these integrals determine the class
up to torsion.

## Main results

* `ComparisonTheorems.FramingNumber.exists_isSmoothForm_forall_chainIntegral_eq`: the form.
* `ComparisonTheorems.FramingNumber.exists_zsmul_sub_eq_zero`: the integrals determine the class.
-/

open AlgebraicTopology Manifold Manifold.DeRhamPeriods Manifold.LocalCohomology Set
open SingularSubdivision
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.FramingNumber

/-- An integral class has the integrals of a form as values on the smooth relative cycles exactly if
its real class has the periods of the form. -/
theorem hasPeriods_realClass_iff {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {S : Set M} {q : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    {c : relativeCohomology ℤ M ℤ S q} :
    HasPeriods S η (realClass M S q c) ↔ ∀ (z : SmoothSimplex I M q →₀ ℤ)
      (hz : toSingularChain q z ∈ relativeCycles M S q),
        chainIntegral I η z = relativeCohomology.evalChain ℤ ℤ (toSingularChain q z) hz c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hs (z : SmoothSimplex I M q →₀ ℤ) :
      (chainEquiv (TopCat.of M) q).symm (toSChain q z) = toSingularChain q z :=
    (LinearEquiv.symm_apply_eq _).2 (chainEquiv_toSingularChain z).symm
  have hv {z : SmoothSimplex I M q →₀ ℤ} (hz : toSChain q z ∈ relCycles I S univ q) :
      relativeCohomology.evalChain ℝ ℝ ((chainEquiv (TopCat.of M) q).symm (toSChain q z))
        (symm_mem_relativeCycles hz) (realClass M S q (Submodule.Quotient.mk φ)) =
          (Finsupp.linearCombination ℤ φ.1 (toSingularChain q z) : ℤ) := by
    rw [← hs]
    exact evalChain_realClass (symm_mem_relativeCycles hz) φ
  refine ⟨fun h z hz => ?_, fun h z hz => ?_⟩
  · have hz' : toSChain q z ∈ relCycles I S univ q := mem_relCycles.2
      ⟨⟨toSChain_mem z, fun _ _ => subset_univ _⟩, by
        rw [← chainEquiv_toSingularChain]
        exact mem_relativeCycles_iff_isRelCycle.1 hz⟩
    rw [← schainIntegral_toSChain, ← h _ hz', hv hz']
    rfl
  · obtain ⟨z, rfl⟩ := exists_toSChain_eq (relCycles_le_smoothIn hz).1
    have hz' := symm_mem_relativeCycles hz
    rw [hs] at hz'
    rw [hv hz, schainIntegral_toSChain, h z hz']
    rfl

variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] {q : ℕ}

variable (n M) in
/-- A compact manifold is determined by periods relative to its boundary. -/
theorem isPeriodDetermined_boundary : IsPeriodDetermined (I := 𝓡∂ n)
    (tangentialZero ((𝓡∂ n).boundary M)) ((𝓡∂ n).boundary M) (univ : Set M) :=
  isPeriodDetermined_univ (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)) subset_rfl
    fun _ _ => .of_forall fun _ hy => hy

/-- **Every integral class relative to the boundary is given by the integrals of a smooth form.** -/
theorem exists_isSmoothForm_forall_chainIntegral_eq
    (c : relativeCohomology ℤ M ℤ ((𝓡∂ n).boundary M) q) :
    ∃ η : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ, IsSmoothForm (𝓡∂ n) η ∧
      ∀ (z : SmoothSimplex (𝓡∂ n) M q →₀ ℤ)
        (hz : singularChainBoundary M q (toSingularChain q z) ∈
          singularChainsIn M ((𝓡∂ n).boundary M) (q - 1)),
        chainIntegral (𝓡∂ n) η z =
          relativeCohomology.evalChain ℤ ℤ (toSingularChain q z) hz c := by
  obtain ⟨η, hη, hc⟩ := (isPeriodDetermined_boundary n M).exists_cocycle_hasPeriods
    (realClass M _ q c)
  exact ⟨η, isSmoothForm_of_forall_contDiffWithinAt fun x => (hη.1 x (mem_univ x)).1,
    hasPeriods_realClass_iff.1 hc⟩

/-- **The integrals determine the class up to torsion.** -/
theorem exists_zsmul_sub_eq_zero {η : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ}
    {c c' : relativeCohomology ℤ M ℤ ((𝓡∂ n).boundary M) q}
    (h : ∀ (z : SmoothSimplex (𝓡∂ n) M q →₀ ℤ)
      (hz : singularChainBoundary M q (toSingularChain q z) ∈
        singularChainsIn M ((𝓡∂ n).boundary M) (q - 1)),
      chainIntegral (𝓡∂ n) η z = relativeCohomology.evalChain ℤ ℤ (toSingularChain q z) hz c)
    (h' : ∀ (z : SmoothSimplex (𝓡∂ n) M q →₀ ℤ)
      (hz : singularChainBoundary M q (toSingularChain q z) ∈
        singularChainsIn M ((𝓡∂ n).boundary M) (q - 1)),
      chainIntegral (𝓡∂ n) η z = relativeCohomology.evalChain ℤ ℤ (toSingularChain q z) hz c') :
    ∃ k : ℤ, k ≠ 0 ∧ k • (c - c') = 0 := by
  have h0 : realClass M _ q (c - c') = 0 :=
    (isPeriodDetermined_boundary n M).eq_zero_of_hasPeriods_zero
      (hasPeriods_realClass_iff.2 fun z hz => by
        rw [map_sub, Int.cast_sub, ← h z hz, ← h' z hz, sub_self, ← schainIntegral_toSChain,
          schainIntegral_zero])
  obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ (c - c')
  rw [← hφ] at h0 ⊢
  have hz : ∀ z ∈ relativeCycles M ((𝓡∂ n).boundary M) q, Finsupp.linearCombination ℤ φ.1 z = 0 :=
    fun z hz => Int.cast_injective (α := ℝ) (by
      rw [← evalChain_realClass hz φ, h0, map_zero, Int.cast_zero])
  cases q with
  | zero => exact ⟨1, one_ne_zero, by
      rw [one_smul, show φ = 0 from Subtype.ext (eq_zero_of_forall_relativeCycles hz)]
      rfl⟩
  | succ q =>
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) ((𝓡∂ n).boundary M) :=
      BoundaryChart.boundaryChartedSpace n M
    have : CompactSpace ((𝓡∂ n).boundary M) := isCompact_iff_compactSpace.1
      (ModelWithCorners.isClosed_boundary (I := 𝓡∂ n) (M := M) (n := ∞) (by simp)).isCompact
    obtain ⟨_, hM⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ n) M
    obtain ⟨_, hb⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 (n - 1)) ((𝓡∂ n).boundary M)
    exact relativeCohomology.exists_zsmul_eq_zero (finite_relativeCycles_quotient hM hb q) hz

end ComparisonTheorems.FramingNumber
