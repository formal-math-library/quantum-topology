/-
Sums of sequences of curves in a symplectisation.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CylinderWeight
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Subsequences

/-!
# Sums of curves with multiplicities

If finitely many sequences of curves converge, then so do their unions, with multiplicities.  This
holds for limits with constant multiplicities on the parts of their supports, for example for
cylinders over closed orbits.

## Main results

* `EmbeddedContact.TendstoCurve.sum`: convergence is additive.
* `EmbeddedContact.tendstoCurve_sum`: convergence to cylinders is additive.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Manifold3 FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {κ : Type*} [Fintype κ] {n : κ → ℕ}

/-- **The multiplicity** of the cylinders over a sum of orbit sets. -/
theorem cylinderWeight_sum {M : Type*} (q : κ → Set M →₀ ℕ) (p : ℝ × M) :
    cylinderWeight (∑ k, n k • q k) p = ∑ k, n k * cylinderWeight (q k) p := by
  classical
  have h1 (q : Set M →₀ ℕ) :
      cylinderWeight q p = Finsupp.liftAddHom (fun C => if p.2 ∈ C then .id ℕ else 0) q := by
    rw [cylinderWeight, Finset.sum_filter, Finsupp.liftAddHom_apply]
    exact Finset.sum_congr rfl fun C _ => by by_cases hp : p.2 ∈ C <;> simp [hp]
  simp only [h1, map_sum, map_nsmul, smul_eq_mul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M}
  {Z : κ → ℕ → Set (ℝ × M)} {c : κ → ℕ → (ℂ → ℝ × M) → ℤ} {a : ℕ → ℝ}

/-- **Convergence is additive**, if the multiplicities of the limits are constant near each point of
their supports. -/
theorem TendstoCurve.sum {m : κ → ℝ × M → ℕ} (hn : ∀ k, 0 < n k)
    (hm : ∀ k x, m k x ≠ 0 → ∀ᶠ p in 𝓝 x, m k p ≠ 0 → m k p = m k x)
    (hc : ∀ k i, IsDiscCount (Z k i) (c k i)) (h : ∀ k, TendstoCurve α X univ (Z k) (c k) a (m k)) :
    TendstoCurve α X univ (fun i => ⋃ k, Z k i) (fun i D => ∑ k, n k * c k i D) a
      fun p => ∑ k, n k * m k p := by
  have h0 (k : κ) {p : ℝ × M} (hp : m k p ≠ 0) : ∑ k, n k * m k p ≠ 0 := fun h =>
    hp ((mul_eq_zero.1 (Finset.sum_eq_zero_iff.1 h k (Finset.mem_univ k))).resolve_left (hn k).ne')
  refine ⟨fun K hK _ hK0 => ?_, fun φ D hφ hD _ hDφ hr hm0 hs => ?_⟩
  · filter_upwards [eventually_all.2 fun k => (h k).eventually_notMem K hK (subset_univ K)
      fun p hp => by_contra fun h => h0 k h (hK0 p hp)] with i hi p hp hpZ
    obtain ⟨k, hk⟩ := mem_iUnion.1 hpZ
    exact hi k p hp hk
  · have h1 (k : κ) : ∀ᶠ i in atTop, c k i (fun z => raise (a i) (D z)) =
        intersectionSign α φ D 0 0 * m k (φ 0) := by
      by_cases hk : m k (φ 0) = 0
      · filter_upwards [(h k).eventually_notMem (D '' closedBall 0 1)
          ((isCompact_closedBall 0 1).image hD.continuous) (subset_univ _) (by
            rintro _ ⟨z, hz, rfl⟩
            by_contra h2
            rw [(hm0 z hz).1 (h0 k h2), hDφ] at h2
            exact h2 hk)] with i hi
        rw [hk, Nat.cast_zero, mul_zero]
        exact (hc k i).eq_zero (by
          exact (hD.fst.add (contMDiff_const (c := a i))).prodMk hD.snd) fun z hz =>
          hi (D z) (mem_image_of_mem D hz)
      · refine (h k).eventually_eq φ D hφ hD (mapsTo_univ _ _) hDφ (fun U hU => ?_)
          (fun z hz => ⟨fun h => (hm0 z hz).1 (h0 k h), fun h => by rwa [h, hDφ]⟩) hs
        filter_upwards [hr U hU, hm k (φ 0) hk] with p hp hp2 hpk
        exact ⟨hp2 hpk, (hp (h0 k hpk)).2⟩
    filter_upwards [eventually_all.2 h1] with i hi
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hi k, Nat.cast_mul, mul_left_comm]

/-- The multiplicity of the cylinders over an orbit set is constant near each of its points. -/
theorem eventually_cylinderWeight_eq [T2Space M] (hα : IsContactForm o α) {q : Set M →₀ ℕ}
    (hq : IsOrbitSet α q) {x : ℝ × M} (hx : cylinderWeight q x ≠ 0) :
    ∀ᶠ p in 𝓝 x, cylinderWeight q p ≠ 0 → cylinderWeight q p = cylinderWeight q x := by
  obtain ⟨C, hC, hxC⟩ := cylinderWeight_ne_zero_iff.1 hx
  have h2 : ∀ᶠ p in 𝓝 x, ∀ C' ∈ q.support, p.2 ∈ C' → C' = C := by
    refine (Finset.eventually_all _).2 fun C' hC' => ?_
    by_cases h3 : x.2 ∈ C'
    · exact .of_forall fun _ _ => eq_of_mem_reebOrbits hα (hq C' hC') (hq C hC) h3 hxC
    · filter_upwards [(continuous_snd.tendsto x).eventually
        ((isCompact_of_mem_reebOrbits hα (hq C' hC')).isClosed.isOpen_compl.mem_nhds h3)]
        with p hp hp' using (hp hp').elim
  filter_upwards [h2] with p hp hpq
  obtain ⟨C', hC', hpC⟩ := cylinderWeight_ne_zero_iff.1 hpq
  obtain rfl := hp C' hC' hpC
  rw [cylinderWeight_eq hα hq (hq _ hC') hpC, cylinderWeight_eq hα hq (hq _ hC') hxC]

/-- **Convergence to cylinders** is additive. -/
theorem tendstoCurve_sum [T2Space M] (hα : IsContactForm o α) (hn : ∀ k, 0 < n k)
    {q : κ → Set M →₀ ℕ} (hq : ∀ k, IsOrbitSet α (q k)) (hc : ∀ k i, IsDiscCount (Z k i) (c k i))
    (h : ∀ k, TendstoCurve α X univ (Z k) (c k) a (cylinderWeight (q k))) :
    TendstoCurve α X univ (fun i => ⋃ k, Z k i) (fun i D => ∑ k, n k * c k i D) a
      (cylinderWeight (∑ k, n k • q k)) := by
  rw [funext (cylinderWeight_sum q)]
  exact TendstoCurve.sum hn (fun k _ hx => eventually_cylinderWeight_eq hα (hq k) hx) hc h

end EmbeddedContact
