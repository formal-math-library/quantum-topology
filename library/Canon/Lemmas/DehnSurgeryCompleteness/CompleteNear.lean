/-
Hyperbolic structures that are complete near an end.
-/
import Canon.Lemmas.DehnSurgeryCompleteness.CuspDeformation
import Canon.Lemmas.DehnSurgeryCompleteness.CuspEnd
import Canon.Lemmas.DehnSurgeryCompleteness.Pullback
import Canon.Lemmas.DehnSurgeryCompleteness.TubeEnd
import Canon.Lemmas.Hyperbolic.CuspRegion

/-!
# Completeness near an end

A hyperbolic structure is complete near a cusp, and it is not complete near an end whose developing
map covers a deleted neighbourhood of a geodesic. A structure on a manifold whose ends are cusps of
another structure is complete exactly when it is complete near each end.

## Main statements

* `Hyperbolic.DevelopingPair.IsCuspEnd.isCompleteNear`
* `Hyperbolic.DevelopingPair.IsTubeEnd.not_isCompleteNear`
* `Hyperbolic.DevelopingPair.isComplete_iff_forall_isCompleteNear`
* `Hyperbolic.DevelopingPair.not_isCompleteNear_of_forall_exists_cauchy`: a criterion for structures
  whose group consists of horizontal translations.
-/

open Filter Set Topology

namespace Hyperbolic.DevelopingPair

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {P : DevelopingPair S.homeomorph} {m l : S.Γ}

/-- A hyperbolic structure is complete near a cusp. -/
theorem IsCuspEnd.isCompleteNear (h : P.IsCuspEnd m l) (hS : S.IsCuspGenerators m l) :
    P.IsCompleteNear m l :=
  ComparisonTheorems.CompleteEnd.exists_tendsto_of_isCuspEnd hS h

/-- A hyperbolic structure is not complete near an end whose developing map covers a deleted
neighbourhood of a geodesic: the Cauchy sequences that approach the geodesic do not converge. -/
theorem IsTubeEnd.not_isCompleteNear {u v : ℂ} (h : P.IsTubeEnd m l u v)
    (hS : S.IsCuspGenerators m l) : ¬ P.IsCompleteNear m l := by
  obtain ⟨g₁, g₂, g, r, N, -, h2, h1, hm, hl, hN, hcov, hax, -⟩ := h
  have image_axis : ∀ {ψ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {w : ℂ},
      (∀ p, ψ (g • p) = g • UpperHalfSpace.axial w p) →
      ψ '' ((fun p => g • p) '' {p : UpperHalfSpace | p.z = 0}) =
        (fun p => g • p) '' {p : UpperHalfSpace | p.z = 0} := fun {ψ w} hw => by
    have key : ∀ (w : ℂ) (p : UpperHalfSpace), p.z = 0 → (UpperHalfSpace.axial w p).z = 0 :=
      fun w p hp => (congrArg _ hp).trans (mul_zero _)
    rw [image_image]
    refine Subset.antisymm (image_subset_iff.2 fun p hp => ⟨_, key w p hp, (hw p).symm⟩) ?_
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨UpperHalfSpace.axial (-w) p, key _ p hp, (hw _).trans (congrArg (g • ·) ?_)⟩
    refine UpperHalfSpace.ext ((key _ _ (key _ p hp)).trans hp.symm) ?_
    change Real.exp w.re * (Real.exp (-w).re * p.t) = p.t
    rw [← mul_assoc, ← Real.exp_add, Complex.neg_re, add_neg_cancel, Real.exp_zero, one_mul]
  rintro ⟨g₃, g₄, M, hM2, hM1, hMm, -, hM⟩
  obtain ⟨x, hx, hc, hy⟩ :=
    ComparisonTheorems.CompleteEnd.exists_cauchy_forall_not_tendsto_of_isCoveringMapOn hS hm hl h2 h1
      ((Geodesic.verticalLine_or_halfCircle_iff _).2 ⟨g, rfl⟩) (image_axis fun p => (hax p).1)
      (image_axis fun p => (hax p).2) hN hcov hMm hM2 hM1
  exact (hM x hx hc).elim hy

/-- A complete hyperbolic structure is complete near every end. -/
theorem IsComplete.isCompleteNear (h : P.IsComplete) (hS : S.IsCuspGenerators m l) :
    P.IsCompleteNear m l := by
  obtain ⟨g, a, b, -, hm, hl, -⟩ := hS
  exact ⟨g, g, horoball g, le_rfl, le_rfl, image_horoball_of_shift hm, image_horoball_of_shift hl,
    fun _ _ hx => ComparisonTheorems.CompleteEnd.exists_tendsto_of_isComplete h hx⟩

/-- Let the ends of `X` be the cusps of a basis of cusps of `S`. A hyperbolic structure on `X` is
complete exactly when it is complete near each end. -/
theorem isComplete_iff_forall_isCompleteNear {k : ℕ} {m l : Fin k → S.Γ} (hS : S.IsCuspBasis m l) :
    P.IsComplete ↔ ∀ i, P.IsCompleteNear (m i) (l i) := by
  obtain ⟨g, a, b, hg⟩ := hS.exists_isCuspCoordinates
  refine ⟨fun h i => h.isCompleteNear ⟨g i, a i, b i, hg.linearIndependent i, hg.shift_meridian i,
    hg.shift_longitude i, fun γ hγ hne => (hg.eq_of_nonempty i i γ hγ hne).2⟩, fun h => ?_⟩
  choose g₁ g₂ N h2 h1 hm _ hN using h
  choose T _ hT using fun i => exists_forall_lt_t_smul_mem_horoball
    ((hg.linearIndependent i).ne_zero 0) (hg.shift_meridian i) (h2 i) (h1 i) (hm i)
  obtain ⟨B, hB⟩ := (finite_range T).bddAbove
  have hdeep : ∀ i, S.deepCusp (g i) B ⊆ S.proj '' N i := fun i => by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact mem_image_of_mem _ (h2 i (hT i p ((hB ⟨i, rfl⟩).trans_lt hp)))
  have := P.secondCountableTopology
  -- every Cauchy sequence has a convergent subsequence
  have key : ∀ u : ℕ → X, (∀ ε > 0, ∃ K, ∀ i ≥ K, ∀ j ≥ K, P.hyperbolicEDist (u i) (u j) < ε) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x, Tendsto (fun n => u (φ n)) atTop (𝓝 x) := fun u hu => by
    by_cases hf : ∃ᶠ n in atTop, u n ∈ (⋃ i, S.deepCusp (g i) B)ᶜ
    · obtain ⟨x, -, φ, hφ, hx⟩ := (hg.isCompact_compl_iUnion_deepCusp B).tendsto_subseq' hf
      exact ⟨φ, hφ, x, hx⟩
    · obtain ⟨i, hi⟩ : ∃ i, ∃ᶠ n in atTop, u n ∈ S.deepCusp (g i) B := by
        by_contra! hcon
        simp only [not_frequently] at hcon hf
        obtain ⟨n, hn, hn'⟩ := ((eventually_all.2 hcon).and hf).exists
        exact hn' fun hmem => (mem_iUnion.1 hmem).elim hn
      obtain ⟨φ, hφ, hmem⟩ := extraction_of_frequently_atTop hi
      refine ⟨φ, hφ, hN i _ (fun n => hdeep i (hmem n)) fun ε hε => ?_⟩
      obtain ⟨K, hK⟩ := hu ε hε
      exact ⟨K, fun i hi j hj => hK _ (hi.trans (hφ.id_le i)) _ (hj.trans (hφ.id_le j))⟩
  refine (Checks.MetricCompleteness.isComplete_iff P).2
    (EMetric.complete_of_cauchySeq_tendsto (α := P.manifoldStructure.Metrized) fun u hu => ?_)
  obtain ⟨φ, hφ, x, hx⟩ := key u fun ε hε => by
    obtain ⟨K, hK⟩ := EMetric.cauchySeq_iff.1 hu ε hε
    exact ⟨K, fun i hi j hj =>
      (P.pathEDist_manifoldStructure _ _).symm.trans_lt (hK i hi j hj)⟩
  exact ⟨x, tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop
    (hx.trans_eq (P.manifoldStructure.nhds_metrized_eq x).symm)⟩

/-- Let `m` be a horizontal translation. If the image in `X` of every horoball about infinity
contains a Cauchy sequence for the path metric of `P` without a limit in `X`, then `P` is not
complete near the end. -/
theorem not_isCompleteNear_of_forall_exists_cauchy {c : ℂ} (hc : c ≠ 0)
    (hm : ∀ p, (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos)
    (h : ∀ T : ℝ, ∃ u : ℕ → X, (∀ n, u n ∈ S.proj '' {p | T < p.t}) ∧
      (∀ ε > 0, ∃ k, ∀ i ≥ k, ∀ j ≥ k, P.hyperbolicEDist (u i) (u j) < ε) ∧
      ∀ x, ¬ Tendsto u atTop (𝓝 x)) : ¬ P.IsCompleteNear m l := by
  rintro ⟨g₁, g₂, N, h2, h1, hN, -, hlim⟩
  obtain ⟨T, hT⟩ := ComparisonTheorems.CompleteEnd.exists_setOf_lt_t_subset hc hm h2 h1 hN
  obtain ⟨u, hu, hcauchy, hu'⟩ := h T
  exact (hlim u (fun n => image_mono hT (hu n)) hcauchy).elim hu'

end Hyperbolic.DevelopingPair
