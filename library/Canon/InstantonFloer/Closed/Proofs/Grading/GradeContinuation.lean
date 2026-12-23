/-
The gap of the Hessian under a small change of the perturbation and the point, and the grading
along such a change.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.RegularOpen
import Canon.InstantonFloer.Closed.Proofs.Grading.TrivialKernel
import Canon.InstantonFloer.Closed.Proofs.Spectral.Conjugation
import Canon.InstantonFloer.Closed.Proofs.Spectral.Grade
import Canon.InstantonFloer.Closed.Proofs.Spectral.Shift

/-!
# The grading near a perturbation

The Hessian at an irreducible non-degenerate point has no eigenvalue near zero for near
perturbations at near points, and at the trivial connection none but zero, whose eigenvectors are
the constants.  So when a number is below all these eigenvalues the flow from the trivial
connection to the point is that of the near perturbation to the near point.

## Main results

* `FarTopology.InstantonClosed.exists_gap_hessian_near`: no eigenvalue near zero.
* `FarTopology.InstantonClosed.exists_gap_trivial_near`: none but zero at the trivial connection.
* `FarTopology.InstantonClosed.exists_common_isGrade`: a common grading.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π₀ π : P.Element} {α A : Form M}

omit [T2Space M] in
/-- A number is no eigenvalue when its shifted Hessian on the fields has no kernel. -/
theorem eigenspace_eq_bot_of_forall (hA : IsConnection A) {μ : ℝ}
    (h : ∀ v : PairFields e, hessianEnd P π hA v = μ • v → v = 0) :
    SpectralFlow.eigenspace (shiftedHessian P π μ A) 0 = ⊥ := by
  have hbot : SpectralFlow.eigenspace ((shiftedEnd P π μ hA).toPMap ⊤) 0 = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun v hv => h v <| by
      rw [SpectralFlow.mem_eigenspace_toPMap_iff, zero_smul, shiftedEnd, LinearMap.sub_apply,
        sub_eq_zero] at hv
      simpa using hv
  rw [eigenspace_shiftedHessian P π μ hA, hbot, Submodule.map_bot]

omit [T2Space M] in
/-- A smooth eigenvector of a number that is no eigenvalue vanishes. -/
theorem eq_zero_of_eigenspace_eq_bot (hA : IsConnection A) {μ : ℝ}
    (h : SpectralFlow.eigenspace (shiftedHessian P π μ A) 0 = ⊥) {u : Pair M}
    (hu : IsSmoothPair u) (heq : hessian P π A u = μ • u) : u = 0 := by
  have hv : ofPair e u hu ∈ SpectralFlow.eigenspace ((shiftedEnd P π μ hA).toPMap ⊤) 0 := by
    rw [SpectralFlow.mem_eigenspace_toPMap_iff, zero_smul]
    refine toPair_injective ?_
    rw [toPair_shiftedEnd, map_zero, toPair_ofPair, heq, sub_self]
  have hmem := Submodule.mem_map_of_mem (f := (toPair : PairFields e →ₗ[ℝ] Pair M)) hv
  rwa [← eigenspace_shiftedHessian P π μ hA, h, Submodule.mem_bot, toPair_ofPair] at hmem

omit [T2Space M] [CompactSpace M] in
/-- With no eigenvalue there, no kernel is counted. -/
theorem eigenCount_eq_zero_of_eigenspace_eq_bot {μ : ℝ}
    (h : SpectralFlow.eigenspace (shiftedHessian P π μ A) 0 = ⊥) :
    SpectralFlow.eigenCount (shiftedHessian P π μ A) {0} = 0 := by
  rw [SpectralFlow.eigenCount, SpectralFlow.spectralSubspace, iSup_singleton, h, finrank_bot]

omit [T2Space M] in
/-- Gauge transformations keep what is no eigenvalue. -/
theorem eigenspace_gaugeTransform_eq_bot {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    (hA : IsConnection A) {μ : ℝ}
    (h : SpectralFlow.eigenspace (shiftedHessian P π μ A) 0 = ⊥) :
    SpectralFlow.eigenspace (shiftedHessian P π μ (gaugeTransform e g A)) 0 = ⊥ := by
  rw [eigenspace_shiftedHessian_gaugeTransform P π μ hg hA, h, Submodule.map_bot]

/-- **No eigenvalue near zero** for near perturbations at near connections, at an irreducible
non-degenerate point. -/
theorem exists_gap_hessian_near [PreconnectedSpace M] (hα : IsConnection α)
    (hirr : IsIrreducible e α) (hnd : IsNondegenerate P π₀ α) :
    ∃ c > 0, ∀ (π : P.Element) (A : Form M), IsConnection A → ‖π - π₀‖ ≤ c →
      (∀ a x, ‖A a x - α a x‖ ≤ c) → ∀ μ : ℝ, |μ| ≤ c →
        SpectralFlow.eigenspace (shiftedHessian P π μ A) 0 = ⊥ := by
  obtain ⟨m, hm, hle⟩ :=
    (solvableOperator_hessianEnd P π₀ hα).toRegularOperator.exists_pos_le_norm_sub_orthogonal 0
  obtain ⟨C, hC, hCb⟩ := exists_norm_hessianEnd_sub_le_add (P := P) π₀
  refine ⟨m / (2 * C + 2), by positivity, fun π A hA hπ hd μ hμ =>
    eigenspace_eq_bot_of_forall hA fun v hv => ?_⟩
  have hker : LinearMap.ker (hessianEnd P π₀ hα - (0 : ℝ) • LinearMap.id) = ⊥ := by
    rw [zero_smul, sub_zero]
    refine LinearMap.ker_eq_bot'.2 fun w hw => toPair_injective ?_
    rw [map_zero]
    exact eq_zero_of_isNondegenerate P π₀ hirr hnd (isSmoothPair_toPair w)
      (by rw [← toPair_hessianEnd P π₀ hα, hw, map_zero])
  have h1 := hle v (by rw [hker, Submodule.bot_orthogonal_eq_top]; exact Submodule.mem_top)
  rw [zero_smul, sub_zero] at h1
  have h2 := hCb π hα hA (m / (2 * C + 2)) (by positivity) hd v
  rw [hv] at h2
  have h3 := norm_le_norm_add_norm_sub' (hessianEnd P π₀ hα v) (μ • v)
  rw [norm_sub_rev, norm_smul, Real.norm_eq_abs] at h3
  have hc : (2 * C + 1) * (m / (2 * C + 2)) < m := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  by_contra hne
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hne
  nlinarith [mul_le_mul_of_nonneg_right hμ hv0.le, mul_le_mul_of_nonneg_left hπ hC,
    mul_lt_mul_of_pos_right hc hv0]

/-- **No eigenvalue but zero near zero at the trivial connection**, for near perturbations at
which it is non-degenerate. -/
theorem exists_gap_trivial_near [ConnectedSpace M] (hnd : IsNondegenerate P π₀ 0) :
    ∃ c > 0, ∀ π : P.Element, ‖π - π₀‖ ≤ c → IsNondegenerate P π 0 → ∀ μ : ℝ, μ ≠ 0 → |μ| ≤ c →
      SpectralFlow.eigenspace (shiftedHessian P π μ (0 : Form M)) 0 = ⊥ := by
  obtain ⟨m, hm, hle⟩ := (solvableOperator_hessianEnd P π₀
    (isConnection_trivial (M := M))).toRegularOperator.exists_pos_le_norm_sub_orthogonal 0
  obtain ⟨K, hK, hKb⟩ := exists_norm_gradientDerivEnd_le_norm P
  refine ⟨m / (K + 2), by positivity, fun π hπ hndπ μ hμ0 hμ =>
    eigenspace_eq_bot_of_forall isConnection_trivial fun v hv => ?_⟩
  set T := hessianEnd P π (isConnection_trivial (M := M))
  set T₀ := hessianEnd P π₀ (isConnection_trivial (M := M))
  have horth : v ∈ (LinearMap.ker (T₀ - (0 : ℝ) • LinearMap.id))ᗮ := by
    rw [zero_smul, sub_zero]
    refine (Submodule.mem_orthogonal' _ _).2 fun w hw => ?_
    have hw' : T w = 0 := (hessianEnd_trivial_eq_zero_iff hndπ w).2
      ((hessianEnd_trivial_eq_zero_iff hnd w).1 hw)
    have h := (solvableOperator_hessianEnd P π (isConnection_trivial (M := M))).isSymmetric v w
    rw [show T v = μ • v from hv, show T w = 0 from hw', inner_zero_right, real_inner_smul_left]
      at h
    exact (mul_eq_zero.1 h).resolve_left hμ0
  have h1 := hle v horth
  rw [zero_smul, sub_zero] at h1
  have h2 : ‖μ • v - T₀ v‖ ≤ K * ‖π - π₀‖ * ‖v‖ := by
    rw [← hv, hessianEnd_sub_element]
    exact hKb _ _ v
  have h3 := norm_le_norm_add_norm_sub' (T₀ v) (μ • v)
  rw [norm_sub_rev, norm_smul, Real.norm_eq_abs] at h3
  have hc : (K + 1) * (m / (K + 2)) < m := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  by_contra hne
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hne
  nlinarith [mul_le_mul_of_nonneg_right hμ hv0.le, mul_le_mul_of_nonneg_left hπ hK,
    mul_lt_mul_of_pos_right hc hv0]

/-- **A common grading**: where one number is no eigenvalue at the trivial connection and at the
point along the segment of perturbations and points, and is a shift at both ends of it, both ends
have a common grading. -/
theorem exists_common_isGrade {δ : ℝ} (h₀ : IsShift P π₀ δ) (h₁ : IsShift P π δ)
    (hα : α ∈ criticalSet P π₀ ∧ IsIrreducible e α) (hA : A ∈ criticalSet P π ∧ IsIrreducible e A)
    (hleft : ∀ u ∈ Icc (0 : ℝ) 1,
      SpectralFlow.eigenspace (shiftedHessian P (π₀ + u • (π - π₀)) δ (0 : Form M)) 0 = ⊥)
    (hright : ∀ u ∈ Icc (0 : ℝ) 1, SpectralFlow.eigenspace
      (shiftedHessian P (π₀ + u • (π - π₀)) δ ((1 - u) • α + u • A)) 0 = ⊥) :
    ∃ i, IsGrade P π₀ α i ∧ IsGrade P π A i := by
  set ρ : ℝ → P.Element := fun u => π₀ + u • (π - π₀)
  set F : ℝ → ℝ → Form M := fun u t => (1 - t) • (0 : Form M) + t • ((1 - u) • α + u • A)
  have hseg : ∀ u, IsPath 0 ((1 - u) • α + u • A) (F u) := fun u =>
    isPath_segment isConnection_trivial ((hα.1.1.smul _).add (hA.1.1.smul _))
  have hF : ∀ u t, IsConnection (F u t) := fun u t => (hseg u).2.2.1 t
  have hFc : ∀ a, Continuous fun p : (ℝ × ℝ) × M => F p.1.1 p.1.2 a p.2 := fun a => by
    simp only [F, Pi.add_apply, Pi.smul_apply, smul_zero, zero_add]
    have := (hα.1.1 a).1.continuous
    have := (hA.1.1 a).1.continuous
    fun_prop
  obtain ⟨n, hn⟩ := exists_isSpectralFlow_shiftedHessian P π₀ δ (hseg 0)
  choose C hC hCb using fun q => exists_norm_hessianEnd_sub_le_add (P := P) q
  have key := SpectralFlow.isSpectralFlow_of_homotopy (γ := 0) (ν := 1) zero_le_one toPair
    toPair_injective (D := fun u t => shiftedHessian P (ρ u) δ (F u t))
    (T := fun u t => shiftedEnd P (ρ u) δ (hF u t))
    (fun u _ t _ μ => eigenspace_shiftedHessian P (ρ u) δ (hF u t) μ)
    (fun u _ t _ => regularOperator_shiftedEnd P (ρ u) δ (hF u t))
    (fun u _ t _ ε hε => ?_) (fun u hu => ?_) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) (n := n)
  · refine ⟨n,
      (isGrade_iff_of_isShift P π₀ h₀ (.inr hα)).2 ⟨F 0, n, by simpa using hseg 0, hn, rfl⟩,
      (isGrade_iff_of_isShift P π h₁ (.inr hA)).2 ⟨F 1, n, by simpa using hseg 1, ?_, rfl⟩⟩
    simpa [ρ] using key (by simpa [ρ] using hn)
  · have hpos : 0 < ε / (2 * (C (ρ u) + 1)) := by have := hC (ρ u); positivity
    have h1 := eventually_forall_norm_sub_le (B := fun q : ℝ × ℝ => F q.1 q.2) hFc (u, t) hpos
    have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (u, t), ‖ρ q.1 - ρ u‖ ≤ ε / (2 * (C (ρ u) + 1)) := by
      have hc : Continuous fun q : ℝ × ℝ => ‖ρ q.1 - ρ u‖ := by fun_prop
      exact (hc.continuousAt.eventually (Iio_mem_nhds (by simpa using hpos))).mono fun q hq => hq.le
    refine ((h1.and h2).filter_mono nhdsWithin_le_nhds).mono fun q hq v => ?_
    rw [shiftedEnd, shiftedEnd, LinearMap.sub_apply, LinearMap.sub_apply,
      sub_sub_sub_cancel_right]
    refine (hCb (ρ u) (ρ q.1) (hF u t) (hF q.1 q.2) _ hpos hq.1 v).trans ?_
    refine mul_le_mul ?_ (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _) hε.le
    have := hC (ρ u)
    have he : (C (ρ u) + 1) * (ε / (2 * (C (ρ u) + 1))) = ε / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hq.2 this, norm_nonneg (ρ q.1 - ρ u), hpos]
  · have h0 := left_mem_Icc.2 (zero_le_one' ℝ)
    simp only [(hseg _).1, (hseg _).2.1]
    rw [eigenCount_eq_zero_of_eigenspace_eq_bot (hleft u hu),
      eigenCount_eq_zero_of_eigenspace_eq_bot (hleft 0 h0),
      eigenCount_eq_zero_of_eigenspace_eq_bot (hright u hu),
      eigenCount_eq_zero_of_eigenspace_eq_bot (hright 0 h0)]
    exact ⟨rfl, rfl⟩

end FarTopology.InstantonClosed

end
