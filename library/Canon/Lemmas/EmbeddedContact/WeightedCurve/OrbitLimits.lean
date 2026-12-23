/-
Sequences of curves in a symplectisation that tend to cylinders over closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CylinderWeight
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LeafMaps
import Canon.Lemmas.EmbeddedContact.WeightedCurve.RegularConvergence
import Canon.Lemmas.Manifold3.ReebFlow

/-!
# Convergence to cylinders over closed orbits

A sequence of curves tends to the cylinders over an orbit set if its limits lie over these orbits
and over each of them there is one point with the right multiplicity.

## Main results

* `EmbeddedContact.eventually_exists_leafMap_eq_of_cylinderWeight`: the cylinders near a point.
* `EmbeddedContact.tendstoCurve_cylinderWeight_of_isRegularLimit`: the convergence.
-/

open Complex Filter Metric Set Topology Manifold3 FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {X : M → ℝ × Space →L[ℝ] ℝ × Space} {ϕ : ℝ → M → M}

/-- **The cylinders** over an orbit set are closed. -/
theorem isClosed_setOf_cylinderWeight_ne_zero (hα : IsContactForm o α) {q : Set M →₀ ℕ}
    (hq : IsOrbitSet α q) : IsClosed {p : ℝ × M | cylinderWeight q p ≠ 0} := by
  have h : {p : ℝ × M | cylinderWeight q p ≠ 0} = Prod.snd ⁻¹' ⋃ C ∈ q.support, C := by
    ext p
    simp [cylinderWeight_ne_zero_iff]
  rw [h]
  exact (q.support.finite_toSet.isClosed_biUnion fun C hC =>
    (isCompact_of_mem_reebOrbits hα (hq C hC)).isClosed).preimage continuous_snd

/-- **Points of the cylinder over a closed orbit** near a point of it. -/
theorem eventually_exists_leafMap_eq (hα : IsContactForm o α) (hϕ : IsReebFlow α ϕ)
    {C : Set M} (hC : C ∈ reebOrbits α) {p : ℝ × M} (hp : p.2 ∈ C) (w : ℂ) {U : Set ℂ}
    (hU : U ∈ 𝓝 w) : ∀ᶠ q in 𝓝 (leafMap ϕ p w), q.2 ∈ C → ∃ z ∈ U, leafMap ϕ p z = q := by
  obtain ⟨γ, T, hγ, rfl⟩ := hC
  obtain ⟨t₀, ht₀⟩ := hp
  have h1 (t : ℝ) : ϕ t p.2 = γ (t + t₀) := ht₀ ▸ flow_trajectory hα hϕ hγ.2.1 t t₀
  have hγc : Continuous γ := (contMDiff_trajectory hα hγ.2.1).continuous
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  let K : Set ℝ := Icc (w.im - T / 2) (w.im + T / 2) \ ball w.im (ε / 2)
  have hK : IsCompact K := isCompact_Icc.diff isOpen_ball
  have h2 : ∀ᶠ y in 𝓝 (γ (w.im + t₀)), y ∉ (fun t => γ (t + t₀)) '' K := by
    refine (hK.image (hγc.comp (continuous_add_const t₀))).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨t, ht, h3⟩
    have h4 := eq_of_isReebOrbit hγ h3 (by
      rw [add_sub_add_right_eq_sub, abs_lt]
      constructor <;> linarith [ht.1.1, ht.1.2, hγ.1])
    exact ht.2 (by rw [add_right_cancel h4]; exact mem_ball_self (half_pos hε))
  have h3 : ∀ᶠ s in 𝓝 (p.1 + w.re), |s - (p.1 + w.re)| < ε / 2 :=
    (Metric.ball_mem_nhds _ (half_pos hε))
  have h4 : leafMap ϕ p w = (p.1 + w.re, γ (w.im + t₀)) := Prod.ext rfl (h1 _)
  rw [h4, nhds_prod_eq]
  filter_upwards [h3.prod_mk h2] with q hq hqC
  obtain ⟨t', ht'⟩ := hqC
  obtain ⟨t, ht, htt⟩ := hγ.2.2.1.exists_mem_Ico hγ.1 t' (w.im + t₀ - T / 2)
  have h5 : γ (t - t₀ + t₀) = q.2 := by rw [sub_add_cancel, ← htt, ht']
  have h6 : |t - t₀ - w.im| < ε / 2 := by
    by_contra h6
    refine hq.2 ⟨t - t₀, ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, fun h => h6 ?_⟩, h5⟩
    rwa [mem_ball, Real.dist_eq] at h
  refine ⟨⟨q.1 - p.1, t - t₀⟩, hεU ?_, Prod.ext ?_ ((h1 _).trans h5)⟩
  · rw [mem_ball_iff_norm]
    refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h7 := hq.1
    simp only [sub_re, sub_im]
    rw [← sub_sub] at h7
    linarith
  · exact add_sub_cancel _ _


omit [T2Space M] in
/-- The cylinder over a trajectory is immersed. -/
theorem curveDeriv_leafMap_ne_zero (hϕ : IsReebFlow α ϕ) (q : ℝ × M) (w : ℂ) :
    curveDeriv (planeMap ∅ (leafMap ϕ q)) w ≠ 0 := fun h => by
  obtain ⟨R, -, h1⟩ := exists_curveDeriv_leafMap hϕ q w
  have h2 := h1 1
  rw [h] at h2
  exact zero_ne_one (congrArg Prod.fst h2)

/-- The cylinders over an orbit set near a point of one of them. -/
theorem eventually_exists_leafMap_eq_of_cylinderWeight (hα : IsContactForm o α)
    (hϕ : IsReebFlow α ϕ) {p : Set M →₀ ℕ} (hp : IsOrbitSet α p) {C : Set M} (hC : C ∈ p.support)
    {q₀ : ℝ × M} (hq₀ : q₀.2 ∈ C) (w : ℂ) {U : Set ℂ} (hU : U ∈ 𝓝 w) :
    ∀ᶠ q in 𝓝 (leafMap ϕ q₀ w), cylinderWeight p q ≠ 0 →
      cylinderWeight p q = p C ∧ ∃ z ∈ U, leafMap ϕ q₀ z = q := by
  have h2 : (leafMap ϕ q₀ w).2 ∈ C := by
    obtain ⟨γ, T, hγ, rfl⟩ := hp C hC
    obtain ⟨t, ht⟩ := hq₀
    exact ⟨w.im + t, (flow_trajectory hα hϕ hγ.2.1 _ _).symm.trans (congrArg _ ht)⟩
  have h3 : ∀ᶠ q in 𝓝 (leafMap ϕ q₀ w), ∀ C' ∈ p.support, q.2 ∈ C' → C' = C := by
    refine (Finset.eventually_all _).2 fun C' hC' => ?_
    by_cases h4 : C' = C
    · exact .of_forall fun _ _ => h4
    · filter_upwards [(continuous_snd.tendsto (leafMap ϕ q₀ w)).eventually
        ((isCompact_of_mem_reebOrbits hα (hp C' hC')).isClosed.isOpen_compl.mem_nhds fun h5 =>
          h4 (eq_of_mem_reebOrbits hα (hp C' hC') (hp C hC) h5 h2))] with q hq hqC
      exact (hq hqC).elim
  filter_upwards [eventually_exists_leafMap_eq hα hϕ (hp C hC) hq₀ w hU, h3] with q h4 h3 hq
  obtain ⟨C', hC', hqC'⟩ := cylinderWeight_ne_zero_iff.1 hq
  have hqC := h3 C' hC' hqC' ▸ hqC'
  exact ⟨cylinderWeight_eq hα hp (hp C hC) hqC, h4 hqC⟩

/-- **Convergence to cylinders over closed orbits**: it is enough that the limits lie over the
orbits and that one point over each orbit is regular, with the right multiplicity. -/
theorem tendstoCurve_cylinderWeight_of_isRegularLimit [CompactSpace M]
    (hα : IsContactForm o α) (hX : IsTamedStructure α X) {Z : ℕ → Set (ℝ × M)}
    {c : ℕ → (ℂ → ℝ × M) → ℤ} (hc : ∀ n, IsDiscCount (Z n) (c n)) {p : Set M →₀ ℕ}
    (hp : IsOrbitSet α p) (hS : ∀ q ∈ limitSet Z, cylinderWeight p q ≠ 0)
    (h : ∀ C ∈ p.support, ∃ q : ℝ × M, q.2 ∈ C ∧ IsRegularLimit α X Z c q (p C)) :
    TendstoCurve α X univ Z c 0 (cylinderWeight p) := by
  obtain ⟨ϕ, hϕ⟩ := Reeb.exists_isReebFlow hα
  refine tendstoCurve_of_isRegularLimit hX hc isOpen_univ (fun q _ hq => hS q hq) fun q _ hq => ?_
  suffices h1 : IsRegularLimit α X Z c q (cylinderWeight p q) from
    fun h2 => h2.self_of_nhds ⟨hq, h1⟩
  obtain ⟨C, hC, hqC⟩ := cylinderWeight_ne_zero_iff.1 hq
  obtain ⟨q₀, hq₀, h1⟩ := h C hC
  rw [cylinderWeight_eq hα hp (hp C hC) hqC]
  obtain ⟨w, rfl⟩ : ∃ w, leafMap ϕ q₀ w = q := by
    obtain ⟨γ, T, hγ, rfl⟩ := hp C hC
    obtain ⟨t, ht⟩ := hq₀
    obtain ⟨t', ht'⟩ := hqC
    refine ⟨⟨q.1 - q₀.1, t' - t⟩, Prod.ext (add_sub_cancel _ _) ?_⟩
    rw [leafMap, ← ht, flow_trajectory hα hϕ hγ.2.1, sub_add_cancel, ht']
  refine IsRegularLimit.of_isHolomorphicMap hX hc (isHolomorphicMap_leafMap hα hX hϕ q₀)
    (curveDeriv_leafMap_ne_zero hϕ q₀) (fun w U hU => ?_) (w₀ := 0) (by rwa [leafMap_zero hϕ]) w
  exact (eventually_exists_leafMap_eq_of_cylinderWeight hα hϕ hp hC hq₀ w hU).mono
    fun q h3 hqZ => (h3 (hS q hqZ)).2

end EmbeddedContact
