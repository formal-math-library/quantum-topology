/-
The eigenvalues of a differentiable path of operators near a transversal crossing of zero.
-/
import Canon.Lemmas.Checks.SpectralFlow.TrialSpace

/-!
# Eigenvalues near a transversal crossing

Let `A` be self-adjoint with compact resolvent and let its kernel be the sum of a subspace `P` on
which the quadratic form of `B` is positive and a subspace `N` on which it is negative.  Then the
operators `A + ε (B + o(1))`, for small positive `ε`, have no kernel, and of the eigenvalues into
which the eigenvalue zero of `A` splits, `dim P` are positive and `dim N` are negative.

## Main definitions and results

* `Checks.CrossingSum.Splits`: the hypothesis on the kernel.
* `Checks.CrossingSum.Splits.eventually_eigenCount_eq`: the count of the eigenvalues.
-/

open Module Filter Topology Set
open scoped RealInnerProductSpace

noncomputable section

namespace Checks.CrossingSum

open SpectralFlow SpectralFlow.CompactResolvent

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {j A B : X →L[ℝ] 𝓗} {P N : Submodule ℝ X}

/-- The kernel of `A` has the dimension of `P` plus that of `N`, two subspaces of it on which the
quadratic form of `B` is positive and negative. -/
structure Splits (j A B : X →L[ℝ] 𝓗) (P N : Submodule ℝ X) : Prop where
  /-- The first subspace lies in the kernel. -/
  apply_pos : ∀ v ∈ P, A v = 0
  /-- The second subspace lies in the kernel. -/
  apply_neg : ∀ v ∈ N, A v = 0
  /-- The form is positive on the first subspace and negative on the second. -/
  exists_pos : ∃ m > 0, (∀ v ∈ P, m * ‖v‖ ^ 2 ≤ ⟪B v, j v⟫) ∧ ∀ v ∈ N, m * ‖v‖ ^ 2 ≤ -⟪B v, j v⟫
  /-- The two subspaces fill the kernel. -/
  eigenCount_eq : eigenCount (toPMap j A) {0} = finrank ℝ P + finrank ℝ N

/-- For the opposite direction the two subspaces change places. -/
theorem Splits.neg (h : Splits j A B P N) : Splits j A (-B) N P := by
  obtain ⟨m, hm, h1, h2⟩ := h.exists_pos
  refine ⟨h.apply_neg, h.apply_pos, ⟨m, hm, fun v hv => ?_, fun v hv => ?_⟩,
    h.eigenCount_eq.trans (add_comm _ _)⟩
  · simpa using h2 v hv
  · simpa using h1 v hv

variable [CompleteSpace X] [CompleteSpace 𝓗]

/-- An operator is injective when the multiplicity of its eigenvalue zero is zero. -/
theorem injective_of_eigenCount_eq_zero (h : CompactResolvent j A)
    (h0 : eigenCount (toPMap j A) {0} = 0) : Function.Injective A := by
  have := h.finiteDimensional_spectralSubspace 0 0
  rw [Icc_self] at this
  have h1 := Submodule.finrank_eq_zero.1 h0
  rw [← Icc_self, spectralSubspace_Icc_self, eigenspace_toPMap_eq_bot_iff h.injective] at h1
  simpa using h1

/-- **The eigenvalues near a transversal crossing.**  Operators `A + ε (B + o(1))` with small
positive `ε` have no kernel and as many eigenvalues in `[0, a]` as the form of `B` has positive
dimensions on the kernel of `A`. -/
theorem Splits.eventually_eigenCount_eq (hs : Splits j A B P N) (h : CompactResolvent j A)
    {ι : Type*} {l : Filter ι} {F : ι → X →L[ℝ] 𝓗} {ε : ι → ℝ} (hε : ∀ᶠ i in l, 0 < ε i)
    (hε0 : Tendsto ε l (𝓝 0)) (hF : Tendsto (fun i => (ε i)⁻¹ • (F i - A)) l (𝓝 B))
    (hreg : ∀ᶠ i in l, CompactResolvent j (F i)) {a : ℝ} (ha : 0 < a)
    (hoff : ∀ μ ∈ Icc (-a) a, μ ≠ 0 → Function.Injective (A - μ • j)) :
    ∀ᶠ i in l, Function.Injective (F i) ∧ eigenCount (toPMap j (F i)) (Icc 0 a) = finrank ℝ P := by
  obtain ⟨m, hm, hP, hN⟩ := hs.exists_pos
  set η := m / (2 * (‖j‖ + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηj : η * ‖j‖ ≤ m / 2 := by
    have h1 : η * (‖j‖ + 1) = m / 2 := by rw [hη]; field_simp
    linarith
  set M := ‖B‖ + η with hM
  have hM0 : 0 < M := by positivity
  have hlim : Tendsto F l (𝓝 A) := by
    have h1 := (hε0.smul hF).add_const A
    rw [zero_smul, zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [hε] with i hi
    rw [smul_inv_smul₀ hi.ne', sub_add_cancel]
  have hker : eigenCount (toPMap j A) (Icc (-a) a) = eigenCount (toPMap j A) {0} :=
    congrArg (fun W : Submodule ℝ 𝓗 => finrank ℝ W) (spectralSubspace_eq_of_subset _
      (singleton_subset_iff.2 ⟨by linarith, ha.le⟩) fun μ hμ hne =>
        (eigenspace_toPMap_eq_bot_iff h.injective).2 (hoff μ hμ hne))
  have hmem : ∀ c : ℝ, |c| ≤ a → c ≠ 0 → Function.Injective (A - c • j) := fun c hc hc0 =>
    hoff c (abs_le.1 hc) hc0
  filter_upwards [hε, hε0.eventually (gt_mem_nhds (by positivity : 0 < a * m / (2 * M ^ 2))),
    hF.eventually (Metric.closedBall_mem_nhds B hη0), hreg,
    h.eventually_injective hlim (hmem (a / 2) (by rw [abs_of_pos] <;> linarith) (by positivity)),
    h.eventually_injective hlim
      (hmem (-(a / 2)) (by rw [abs_neg, abs_of_pos] <;> linarith) (neg_ne_zero.2 (by positivity))),
    h.eventually_eigenCount_eq hlim hreg
      (hmem (-a) (by rw [abs_neg, abs_of_pos ha]) (neg_ne_zero.2 ha.ne'))
      (hmem a (abs_of_pos ha).le ha.ne')] with i hi hi0 hiB hR h1 h2 h3
  set G := (ε i)⁻¹ • (F i - A) with hG
  have hFG : ∀ v, A v = 0 → F i v = ε i • G v := fun v hv => by
    rw [hG, _root_.smul_apply, smul_inv_smul₀ hi.ne', _root_.sub_apply, hv, sub_zero]
  have hGB : ∀ v, |⟪G v, j v⟫ - ⟪B v, j v⟫| ≤ m / 2 * ‖v‖ ^ 2 := fun v => by
    rw [← inner_sub_left]
    calc |⟪G v - B v, j v⟫| ≤ ‖(G - B) v‖ * ‖j v‖ := abs_real_inner_le_norm _ _
      _ ≤ (η * ‖v‖) * (‖j‖ * ‖v‖) := by
          refine mul_le_mul ((le_trans ((G - B).le_opNorm v) ?_)) (j.le_opNorm v) (norm_nonneg _)
            (by positivity)
          exact mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using hiB) (norm_nonneg _)
      _ = η * ‖j‖ * ‖v‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hηj (sq_nonneg _)
  have hGM : ‖G‖ ≤ M := by
    have h4 : ‖G - B‖ ≤ η := by simpa [dist_eq_norm] using hiB
    linarith [norm_sub_norm_le G B]
  have hsq : ∀ v, v ≠ 0 → A v = 0 →
      ‖F i v‖ ^ 2 < ε i * (a * (m / 2 * ‖v‖ ^ 2)) := fun v hv0 hv => by
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv0
    rw [lt_div_iff₀ (by positivity)] at hi0
    have h5 : ‖F i v‖ ≤ ε i * (M * ‖v‖) := by
      rw [hFG v hv, norm_smul, Real.norm_eq_abs, abs_of_pos hi]
      exact mul_le_mul_of_nonneg_left ((G.le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hGM (norm_nonneg _))) hi.le
    calc ‖F i v‖ ^ 2 ≤ (ε i * (M * ‖v‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
      _ = ε i * ((ε i * (2 * M ^ 2)) * (‖v‖ ^ 2 / 2)) := by ring
      _ < ε i * (a * m * (‖v‖ ^ 2 / 2)) := by gcongr
      _ = _ := by ring
  have hp : finrank ℝ P ≤ eigenCount (toPMap j (F i)) (Ioc 0 a) :=
    finrank_le_eigenCount_Ioc hR ha h1 fun v hv hv0 => by
      refine (hsq v hv0 (hs.apply_pos v hv)).trans_le ?_
      rw [hFG v (hs.apply_pos v hv), real_inner_smul_left, mul_left_comm]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hi.le) ha.le
      linarith [(abs_le.1 (hGB v)).1, hP v hv]
  have hn : finrank ℝ N ≤ eigenCount (toPMap j (F i)) (Ico (-a) 0) :=
    finrank_le_eigenCount_Ico hR ha h2 fun v hv hv0 => by
      refine (hsq v hv0 (hs.apply_neg v hv)).trans_le ?_
      rw [hFG v (hs.apply_neg v hv), real_inner_smul_left, mul_left_comm, ← mul_neg, ← mul_neg]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hi.le) ha.le
      linarith [(abs_le.1 (hGB v)).2, hN v hv]
  have h4 := hR.eigenCount_Icc_neg_eq_add ha.le ha.le
  have h5 : eigenCount (toPMap j (F i)) (Icc 0 a) =
      eigenCount (toPMap j (F i)) {0} + eigenCount (toPMap j (F i)) (Ioc 0 a) := by
    have := hR.finiteDimensional_spectralSubspace 0 a
    have hsub : Ioc 0 a ⊆ Icc 0 a := Ioc_subset_Icc_self
    have hsub' : ({0} : Set ℝ) ⊆ Icc 0 a := singleton_subset_iff.2 ⟨le_rfl, ha.le⟩
    have := Submodule.finiteDimensional_of_le (spectralSubspace_mono (toPMap j (F i)) hsub)
    have := Submodule.finiteDimensional_of_le (spectralSubspace_mono (toPMap j (F i)) hsub')
    rw [← eigenCount_union _ (by simp), singleton_union, Ioc_insert_left ha.le]
  have h6 := hs.eigenCount_eq
  exact ⟨injective_of_eigenCount_eq_zero hR (by omega), by omega⟩

end Checks.CrossingSum
