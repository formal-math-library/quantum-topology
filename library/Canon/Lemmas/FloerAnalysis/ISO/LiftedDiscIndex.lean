/-
Discs from a generator to itself that lift to distinct points where a transverse field is not zero.
-/
import Canon.Lemmas.FloerAnalysis.IND.MaslovSplit

/-!
# The index of a lifted disc

Let a Whitney disc from `x` to `x` be given at every point of the closed disc by a tuple of
distinct points, at none of which a field nowhere tangent to the curves vanishes.  Then the glued
self-incidence and the glued product of the field have no zeros on the disc, and the counts of
turns at the two ends are equal, so the Maslov index is zero.

## Main results

* `FloerAnalysis.IND.isMaslovIndex_zero_of_lift`: the index is zero.
-/

noncomputable section

namespace FloerAnalysis

namespace IND

open Set Metric HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.CurveFamily
  SymmetricProductSpace TransverseField
open scoped Manifold ContDiff Topology ComplexConjugate

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Circle → S} {x : SymmetricProductSpace S d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {V : S → ℂ}

/-- **Index zero.**  A disc from a generator to itself whose points are everywhere distinct and
off the zeros of a field transverse to the curves has Maslov index zero. -/
theorem isMaslovIndex_zero_of_lift (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) (hV : IsContinuousField V)
    (hVa : ∀ k t, (conj (velocity (a k) t) * V (a k t)).im ≠ 0)
    (hVb : ∀ k t, (conj (velocity (b k) t) * V (b k t)).im ≠ 0)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x x u)
    (hlift : ∀ z ∈ closedBall (0 : ℂ) 1,
      ∃ p : Fin d → S, Function.Injective p ∧ mk p = diskExtension u z ∧ ∀ k, V (p k) ≠ 0) :
    IsMaslovIndex (range ∘ a) (range ∘ b) (Quot.mk _ ⟨u, hu⟩) 0 := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨μ, hμ, -⟩ := ClassMaslov.exists_maslovIndex_family contMDiff_mk mk_eq_mk_iff
    (fun p hp => bijective_mfderiv_mk hp) ha hb (ContinuousMap.HomotopicWith.refl u hu)
  suffices μ = 0 from this ▸ ⟨u, hu, rfl, hμ⟩
  have hray : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ closedBall (0 : ℂ) 1 :=
    fun z hz t ht => by
      rw [mem_closedBall_zero_iff] at hz ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_one₀ ht.2 (norm_nonneg z) hz
  have hf := MultiplicityUnique.continuousOn_diskExtension u
  obtain ⟨FR, sR, hRc, hR, hRg, hFR⟩ :=
    exists_glued_incidence (isCompact_closedBall (0 : ℂ) 1) hray hf hV
  obtain ⟨FH, sH, hHc, hH, hHg, hFH⟩ :=
    exists_glued_field (isCompact_closedBall (0 : ℂ) 1) hray hf hV
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1,
      discr (pointsChart (diskExtension u z)).1 (diskExtension u z) ≠ 0 ∧
        fieldProd V (pointsChart (diskExtension u z)).1 (diskExtension u z) ≠ 0 := fun z hz => by
    obtain ⟨p, hp, hpu, hVp⟩ := hlift z hz
    have hsrc : ∀ k, p k ∈ (pointsChart (diskExtension u z)).1.1.source := fun k =>
      mem_pointsChart _ _ (hpu ▸ mem_points_mk.2 ⟨k, rfl⟩)
    rw [← hpu] at hsrc ⊢
    simp only [discr, offDiagProd_mk, fieldProd, pointsProd_mk, Finset.prod_ne_zero_iff]
    refine ⟨fun i _ j hj => sub_ne_zero.2 fun h => ?_, fun k _ => ?_⟩
    · exact (Finset.ne_of_mem_erase hj) (hp ((pointsChart (mk p)).1.injOn (hsrc j) (hsrc i) h))
    · exact mul_ne_zero (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _)
        (pointsChart (mk p)).2 (mem_chart_source ℂ _) (hsrc k)) (hVp k)
  have hnR : HasWinding FR 0 := hasWinding_zero_of_forall_ne_zero hRc fun z hz => by
    rw [hFR _ z hz (mem_pointsChart _)]
    exact mul_ne_zero (hR _ z hz (mem_pointsChart _)).2 (mul_ne_zero (hne z hz).1 (hne z hz).2)
  have hnH : HasWinding FH 0 := hasWinding_zero_of_forall_ne_zero hHc fun z hz => by
    rw [hFH _ z hz (mem_pointsChart _)]
    exact mul_ne_zero (hH _ z hz (mem_pointsChart _)).2 (hne z hz).2
  obtain ⟨px, rfl⟩ := mk_surjective x
  simpa using maslovIndex_eq ha hb hab hV hVa hVb hu hμ rfl rfl hR hRg hFR hH hHg hFH hnR hnH

end IND

end FloerAnalysis
