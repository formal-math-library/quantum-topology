/-
Holomorphic curves without energy are cylinders over closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CylinderWeight
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Leaves
import Canon.Lemmas.Manifold3.ReebFlow
import Canon.Lemmas.Topology.InvariantOrbits
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Curves without energy are cylinders

A holomorphic curve with multiplicities in the symplectisation of a closed contact manifold, or in
the part of it above a level, is a union of cylinders over closed Reeb orbits if it has no
`dα`-energy.

## Main results

* `EmbeddedContact.IsWeightedCurve.exists_eq_cylinderWeight`: curves without energy are cylinders
  over closed orbits.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FarFloer.Taubes Manifold3 Manifold3.Reeb

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {m : ℝ × M → ℕ}

omit [T2Space M] [CompactSpace M] in
/-- **Periodic orbits of the Reeb flow** are closed Reeb orbits. -/
theorem orbit_mem_reebOrbits {ϕ : Flow ℝ M} (hϕ : IsReebFlow α ϕ) {x : M} {T : ℝ} (hT : 0 < T)
    (h : ϕ T x = x) (h' : ∀ s t : ℝ, ϕ s x = ϕ t x → ∃ m : ℤ, s - t = m * T) :
    ϕ.orbit x ∈ reebOrbits α := by
  refine ⟨fun t => ϕ t x, T, ⟨hT, hϕ.2.2 x, fun t => ?_, fun s hs t ht hst => ?_⟩, rfl⟩
  · exact (ϕ.map_add t T x).trans (congrArg (ϕ t) h)
  · obtain ⟨m, hm⟩ := h' s t hst
    have h1 : |(m : ℝ)| < 1 := by
      refine lt_of_mul_lt_mul_right ?_ hT.le
      rw [← abs_of_pos hT, ← abs_mul, ← hm, one_mul, abs_of_pos hT]
      exact abs_lt.2 ⟨by linarith [hs.1, ht.2], sub_lt_iff_lt_add.2
          (lt_add_of_lt_of_nonneg hs.2 ht.1)⟩
    obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    simpa [sub_eq_zero] using hm

/-- **Curves without energy** are cylinders over closed orbits. -/
theorem IsWeightedCurve.exists_eq_cylinderWeight (hα : IsContactForm o α)
    (hX : IsTamedStructure α X) {T : EReal} (hm : IsWeightedCurve X {p | T < p.1} m)
    (h : ∀ φ, IsHolomorphicMap X (ball 0 1) φ → (∀ z ∈ ball (0 : ℂ) 1, T < (φ z).1 ∧ m (φ z) ≠ 0) →
      ∀ z ∈ ball (0 : ℂ) 1, ∀ v w : ℂ, Manifold.extDeriv (𝓡 3) α (φ z).2
        ![(planeMap ∅ φ).projDeriv z v, (planeMap ∅ φ).projDeriv z w] = 0) :
    ∃ q, IsOrbitSet α q ∧ ∀ p : ℝ × M, T < p.1 → m p = cylinderWeight q p := by
  classical
  by_cases hT : ∃ s : ℝ, T < s
  swap
  · exact ⟨0, fun C hC => by simp at hC, fun p hp => (hT ⟨_, hp⟩).elim⟩
  obtain ⟨s₀, hs₀⟩ := hT
  obtain ⟨φ, hφ⟩ := exists_isReebFlow hα
  obtain ⟨ϕ, rfl⟩ : ∃ ϕ : Flow ℝ M, ϕ = φ := ⟨⟨φ, hφ.1.continuous, flow_add hα hφ, hφ.2.1⟩, rfl⟩
  have hc {s : ℝ} (hs : T < s) (t : ℝ) (x : M) : m (s, ϕ t x) = m (s₀, x) :=
    hm.apply_flow_eq hα hX hφ h hs₀ hs t x
  have hc' {x y : M} (hy : y ∈ ϕ.orbit x) : m (s₀, y) = m (s₀, x) := by
    obtain ⟨t, rfl⟩ := hy
    exact hc hs₀ t x
  let K : Set M := {x | m (s₀, x) ≠ 0}
  have h1 (x : M) := hm.eventually_leafMap hα hX hφ h (p := (s₀, x)) hs₀
  have h2 (x : M) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y in 𝓝 x, y ∈ K → ∃ t ∈ Icc (-ε) ε, ϕ t x = y := by
    filter_upwards [(Continuous.prodMk_right s₀).continuousAt.eventually
      ((h1 x).1 _ (closedBall_mem_nhds 0 hε))] with y hy hyK
    obtain ⟨w, hw, hwy⟩ := hy hyK
    exact ⟨w.im, abs_le.1 ((Complex.abs_im_le_norm w).trans (mem_closedBall_zero_iff.1 hw)),
      congrArg Prod.snd hwy⟩
  have hKc : IsClosed K := isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2 fun x hx => by
    filter_upwards [h2 x one_pos] with y hy hyK
    exact hx ((hc' ((hy hyK).imp fun t ht => ht.2)).symm.trans_ne hyK)
  have hK : ϕ.IsLocallyOrbit K ∅ := by
    refine Flow.isLocallyOrbit_of_isInvariant hKc.isCompact (fun t x hx => ?_) fun x hx => ?_
    · exact (hc hs₀ t x).trans_ne hx
    · obtain ⟨W, hW, hWi⟩ := (h1 x).2.2 hx
      obtain ⟨δ, hδ, hδW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hW
      refine ⟨δ, hδ, fun t ht t' ht' htt' => ?_, h2 x hδ⟩
      have h3 (t : ℝ) (ht : t ∈ Icc (-δ) δ) : (t * Complex.I : ℂ) ∈ W :=
        hδW (by simpa using abs_le.2 ht)
      have h4 := hWi (h3 t ht) (h3 t' ht') (by simpa [leafMap] using htt')
      simpa using h4
  have hr {x : M} (hx : x ∈ K) : ϕ.orbit x ∈ reebOrbits α := by
    obtain ⟨P, hP, hP1, hP2, -⟩ := hK.exists_period hx (disjoint_empty _)
    exact orbit_mem_reebOrbits hφ hP hP1 hP2
  let f : Set M → ℕ := Function.extend ϕ.orbit (fun x => m (s₀, x)) 0
  have hf (x : M) : f (ϕ.orbit x) = m (s₀, x) :=
    Function.FactorsThrough.extend_apply (f := ϕ.orbit) (g := fun x => m (s₀, x))
      (fun x y hxy => hc' (hxy.subset (ϕ.mem_orbit_self x))) 0 x
  have hf' : f.support ⊆ ϕ.orbit '' K := fun C hC => by
    by_cases h3 : ∃ x, ϕ.orbit x = C
    · obtain ⟨x, rfl⟩ := h3
      exact ⟨x, (hf x).symm.trans_ne hC, rfl⟩
    · exact (hC (Function.extend_apply' _ _ _ h3)).elim
  have hq : IsOrbitSet α (Finsupp.ofSupportFinite f (hK.finite_orbits.subset hf')) := fun C hC => by
    obtain ⟨x, hx, rfl⟩ := hf' (Finsupp.mem_support_iff.1 hC)
    exact hr hx
  refine ⟨_, hq, fun p hp => ?_⟩
  have h3 : m p = m (s₀, p.2) := by simpa [ϕ.map_zero_apply] using hc hp 0 p.2
  by_cases hx : p.2 ∈ K
  · rw [cylinderWeight_eq hα hq (hr hx) (ϕ.mem_orbit_self p.2), h3]
    exact (hf p.2).symm
  · rw [h3, not_not.1 hx, eq_comm]
    by_contra h4
    obtain ⟨C, hC, hpC⟩ := cylinderWeight_ne_zero_iff.1 h4
    obtain ⟨x, hxK, rfl⟩ := hf' (Finsupp.mem_support_iff.1 hC)
    exact hx ((hc' hpC).trans_ne hxK)

end EmbeddedContact
