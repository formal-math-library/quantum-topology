/-
The Maslov index of a disc as the windings of the self-incidence and of a field, with the counts
at the two ends.
-/
import Canon.Lemmas.FloerAnalysis.IND.Maslov
import Canon.Lemmas.FloerAnalysis.IND.Split
import Canon.Lemmas.SymmetricProduct.ContinuouslyDifferentiable

/-!
# The Maslov index from two glued sections

For two crossing families of curves and a continuous field nowhere tangent to them, the Maslov
index of a Whitney disc in the symmetric product is the winding of the glued self-incidence plus
that of the glued product of the field over the points, plus the count of the turns at the end
`y`, minus the count at `x`.

## Main results

* `FloerAnalysis.IND.exists_injective_lift_of_norm_eq_one`: on the circle a disc has a tuple of
  distinct points on the curves.
* `FloerAnalysis.IND.exists_windings`: the two glued functions and their windings exist.
* `FloerAnalysis.IND.maslovIndex_eq`: the index in terms of the two windings.
-/

noncomputable section

namespace FloerAnalysis

namespace IND

open Set Metric HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.CurveFamily
  SymmetricProductSpace TransverseField
open scoped Manifold ContDiff Topology ComplexConjugate

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {a b : Fin d → Circle → S} {x y : SymmetricProductSpace S d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {V : S → ℂ}

/-- On the unit circle a Whitney disc has a tuple of distinct points, all on the curves. -/
theorem exists_injective_lift_of_norm_eq_one (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hu : IsWhitneyDisk (torus fun k => range (a k)) (torus fun k => range (b k)) x y u) {z : ℂ}
    (hz : ‖z‖ = 1) :
    ∃ p : Fin d → S, Function.Injective p ∧ mk p = diskExtension u z ∧
      ∀ k, (∃ j t, a j t = p k) ∨ ∃ j t, b j t = p k := by
  have hzK : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  have hval : diskExtension u z = u ⟨z, hzK⟩ := by rw [diskExtension, dif_pos hzK]
  have hinj : ∀ {c : Fin d → Circle → S}, IsCurveFamily c → ∀ p : Fin d → S,
      (∀ k, p k ∈ range (c k)) → Function.Injective p := fun hc p hp i j h => by
    by_contra hne
    exact Set.disjoint_left.1 (hc.disjoint hne) (hp i) (show p i ∈ range (_) from h ▸ hp j)
  rcases le_total 0 z.re with h | h
  · obtain ⟨p, hp, hpu⟩ := hu.2.2.1 ⟨z, hzK⟩ hz h
    exact ⟨p, hinj ha p hp, hpu.trans hval.symm, fun k => Or.inl
      ⟨k, (hp k).choose, (hp k).choose_spec⟩⟩
  · obtain ⟨p, hp, hpu⟩ := hu.2.2.2 ⟨z, hzK⟩ hz h
    exact ⟨p, hinj hb p hp, hpu.trans hval.symm, fun k => Or.inr
      ⟨k, (hp k).choose, (hp k).choose_spec⟩⟩

variable [RiemannSurface S] [Nonempty S]

/-- For a field without zeros on the curves the glued self-incidence and the glued product of
the field along a Whitney disc exist and have windings. -/
theorem exists_windings (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hV : IsContinuousField V)
    (hVa : ∀ k t, V (a k t) ≠ 0) (hVb : ∀ k t, V (b k t) ≠ 0)
    (hu : IsWhitneyDisk (torus fun k => range (a k)) (torus fun k => range (b k)) x y u) :
    ∃ (FR FH : ℂ → ℂ) (sR sH : Chart S → ℂ → ℂ) (nR nH : ℤ),
      ((∀ φ, ∀ c ∈ closedBall (0 : ℂ) 1, c ∈ pointsIn (diskExtension u) φ →
          ContinuousWithinAt (sR φ) (closedBall 0 1) c ∧ sR φ c ≠ 0) ∧
        (∀ φ ψ, ∀ c ∈ closedBall (0 : ℂ) 1, c ∈ pointsIn (diskExtension u) φ →
          c ∈ pointsIn (diskExtension u) ψ → sR φ c = sR ψ c *
            pairProd (chartSlope φ.1 ψ.1) (diskExtension u c) (diskExtension u c)) ∧
        (∀ φ, ∀ c ∈ closedBall (0 : ℂ) 1, c ∈ pointsIn (diskExtension u) φ →
          FR c = sR φ c * selfIncidence V φ.1 (diskExtension u c)) ∧ HasWinding FR nR) ∧
      (∀ φ, ∀ c ∈ closedBall (0 : ℂ) 1, c ∈ pointsIn (diskExtension u) φ →
          ContinuousWithinAt (sH φ) (closedBall 0 1) c ∧ sH φ c ≠ 0) ∧
      (∀ φ ψ, ∀ c ∈ closedBall (0 : ℂ) 1, c ∈ pointsIn (diskExtension u) φ →
          c ∈ pointsIn (diskExtension u) ψ → sH φ c = sH ψ c *
            pointsProd (fun p => chartSlope φ.1 ψ.1 p p) (diskExtension u c)) ∧
      (∀ φ, ∀ c ∈ closedBall (0 : ℂ) 1, c ∈ pointsIn (diskExtension u) φ →
          FH c = sH φ c * fieldProd V φ.1 (diskExtension u c)) ∧ HasWinding FH nH := by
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
  have hne : ∀ z : ℂ, ‖z‖ = 1 →
      discr (pointsChart (diskExtension u z)).1 (diskExtension u z) ≠ 0 ∧
        fieldProd V (pointsChart (diskExtension u z)).1 (diskExtension u z) ≠ 0 := fun z hz => by
    obtain ⟨p, hp, hpu, hon⟩ := exists_injective_lift_of_norm_eq_one ha hb hu hz
    have hsrc : ∀ k, p k ∈ (pointsChart (diskExtension u z)).1.1.source := fun k =>
      mem_pointsChart _ _ (hpu ▸ mem_points_mk.2 ⟨k, rfl⟩)
    rw [← hpu] at hsrc ⊢
    simp only [discr, offDiagProd_mk, fieldProd, pointsProd_mk, Finset.prod_ne_zero_iff]
    refine ⟨fun i _ j hj => sub_ne_zero.2 fun h => ?_, fun k _ => ?_⟩
    · exact (Finset.ne_of_mem_erase hj) (hp ((pointsChart (mk p)).1.injOn (hsrc j) (hsrc i) h))
    · refine mul_ne_zero (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _)
        (pointsChart (mk p)).2 (mem_chart_source ℂ _) (hsrc k)) ?_
      rcases hon k with ⟨j, t, h⟩ | ⟨j, t, h⟩
      · exact h ▸ hVa j t
      · exact h ▸ hVb j t
  have hsphere : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  obtain ⟨nR, hnR⟩ := exists_hasWinding (hRc.mono hsphere) fun z hz => by
    have hzK : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    rw [hFR _ z hzK (mem_pointsChart _)]
    exact mul_ne_zero (hR _ z hzK (mem_pointsChart _)).2 (mul_ne_zero (hne z hz).1 (hne z hz).2)
  obtain ⟨nH, hnH⟩ := exists_hasWinding (hHc.mono hsphere) fun z hz => by
    have hzK : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    rw [hFH _ z hzK (mem_pointsChart _)]
    exact mul_ne_zero (hH _ z hzK (mem_pointsChart _)).2 (hne z hz).2
  exact ⟨FR, FH, sR, sH, nR, nH, ⟨hR, hRg, hFR, hnR⟩, hH, hHg, hFH, hnH⟩

/-- The Maslov index of a disc is the winding of the glued self-incidence plus that of the glued
product of a transverse field, plus the count of turns at `y`, minus that at `x`. -/
theorem maslovIndex_eq (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hV : IsContinuousField V) (hVa : ∀ k t, (conj (velocity (a k) t) * V (a k t)).im ≠ 0)
    (hVb : ∀ k t, (conj (velocity (b k) t) * V (b k t)).im ≠ 0)
    (hu : IsWhitneyDisk (torus fun k => range (a k)) (torus fun k => range (b k)) x y u) {μ : ℤ}
    (hμ : HasMaslovIndex (mk : (Fin d → S) → SymmetricProductSpace S d)
      (fun k => range (a k)) (fun k => range (b k)) x y u μ)
    {px py : Fin d → S} (hpx : mk px = x) (hpy : mk py = y) {FR FH : ℂ → ℂ}
    {sR sH : Chart S → ℂ → ℂ}
    (hR : ∀ φ, ∀ c ∈ closedBall (0 : ℂ) 1, c ∈ pointsIn (diskExtension u) φ →
      ContinuousWithinAt (sR φ) (closedBall 0 1) c ∧ sR φ c ≠ 0)
    (hRg : ∀ φ ψ, ∀ c ∈ closedBall (0 : ℂ) 1, c ∈ pointsIn (diskExtension u) φ →
      c ∈ pointsIn (diskExtension u) ψ → sR φ c = sR ψ c *
        pairProd (chartSlope φ.1 ψ.1) (diskExtension u c) (diskExtension u c))
    (hFR : ∀ φ, ∀ c ∈ closedBall (0 : ℂ) 1, c ∈ pointsIn (diskExtension u) φ →
      FR c = sR φ c * selfIncidence V φ.1 (diskExtension u c))
    (hH : ∀ φ, ∀ c ∈ closedBall (0 : ℂ) 1, c ∈ pointsIn (diskExtension u) φ →
      ContinuousWithinAt (sH φ) (closedBall 0 1) c ∧ sH φ c ≠ 0)
    (hHg : ∀ φ ψ, ∀ c ∈ closedBall (0 : ℂ) 1, c ∈ pointsIn (diskExtension u) φ →
      c ∈ pointsIn (diskExtension u) ψ → sH φ c = sH ψ c *
        pointsProd (fun p => chartSlope φ.1 ψ.1 p p) (diskExtension u c))
    (hFH : ∀ φ, ∀ c ∈ closedBall (0 : ℂ) 1, c ∈ pointsIn (diskExtension u) φ →
      FH c = sH φ c * fieldProd V φ.1 (diskExtension u c))
    {nR nH : ℤ} (hnR : HasWinding FR nR) (hnH : HasWinding FH nH) :
    μ = nR + nH + ∑ k, Index.turnTerm a b V (py k) - ∑ k, Index.turnTerm a b V (px k) := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨Ψ, hΨ, key⟩ := Index.maslovIndex_eq_winding_add SymmetricProductSpace.contMDiff_mk
    isQuotientMap_mk mk_eq_mk_iff ha hb hab hV hVa hVb hu hμ hpx hpy
  refine key _ (hasWinding_det_field hΨ V hR hRg hFR hH hHg hFH (fun z hz => ?_) hnR hnH)
  obtain ⟨p, hp, hpu, -⟩ := exists_injective_lift_of_norm_eq_one ha hb hu hz
  refine ⟨p, hp, hpu, ?_⟩
  rw [Index.fieldSq_eq SymmetricProductSpace.contMDiff_mk isQuotientMap_mk mk_eq_mk_iff V Ψ u hpu,
    Index.tupleFieldSq, mul_assoc]

end IND

end FloerAnalysis
