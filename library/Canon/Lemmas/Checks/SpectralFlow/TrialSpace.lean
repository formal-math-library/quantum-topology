/-
Trial spaces for the eigenvalues of an operator with compact resolvent.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.OrthogonalGap
import Canon.Lemmas.SpectralFlow.CompactResolvent.Invariance
import Canon.Lemmas.SpectralFlow.Hilbert

/-!
# Trial spaces for operators with compact resolvent

Let `T` be self-adjoint with compact resolvent on the domain `X`.  On the vectors orthogonal to
the spectral subspace of a set which holds all eigenvalues closer than `d` to `c`, the operator
`T - c` is bounded below by `d`.  So a subspace of the domain on which the quadratic form of `T`
exceeds the square of `T` over `a` has at most as many dimensions as `T` has eigenvalues in
`(0, a]`.

## Main results

* `Checks.CrossingSum.le_norm_sub_of_orthogonal`: the lower bound.
* `Checks.CrossingSum.finrank_le_eigenCount_Ioc`, `Checks.CrossingSum.finrank_le_eigenCount_Ico`:
  trial spaces for positive and for negative eigenvalues.
-/

open Module ContinuousLinearMap Set
open scoped RealInnerProductSpace

noncomputable section

namespace Checks.CrossingSum

open SpectralFlow SpectralFlow.CompactResolvent

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- A vector is orthogonal to a spectral subspace once it is orthogonal to the eigenvectors whose
eigenvalue lies in the set. -/
theorem mem_orthogonal_spectralSubspace (h : CompactResolvent j T) {s : Set ℝ} {v : 𝓗}
    (hv : ∀ b, ∀ μ ∈ s, T b = μ • j b → ⟪j b, v⟫ = 0) :
    v ∈ (spectralSubspace (toPMap j T) s)ᗮ := by
  have hle : spectralSubspace (toPMap j T) s ≤ (ℝ ∙ v)ᗮ := by
    refine iSup₂_le fun μ hμ x hx => ?_
    rw [eigenspace_toPMap h.injective] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact hv b μ hμ (sub_eq_zero.1 hb)
  rw [Submodule.mem_orthogonal]
  exact fun w hw => (Submodule.mem_orthogonal_singleton_iff_inner_left.1 (hle hw))

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- An eigenvector lies in the spectral subspace of a set that contains its eigenvalue. -/
theorem apply_mem_spectralSubspace (h : CompactResolvent j T) {s : Set ℝ} {b : X} {μ : ℝ}
    (hμ : μ ∈ s) (hb : T b = μ • j b) : j b ∈ spectralSubspace (toPMap j T) s := by
  refine eigenspace_le_spectralSubspace _ hμ ?_
  rw [eigenspace_toPMap h.injective]
  exact ⟨b, sub_eq_zero.2 hb, rfl⟩

/-- **Off a spectral subspace the shifted operator is bounded below** by the distance from the
shift to the other eigenvalues. -/
theorem le_norm_sub_of_orthogonal (h : CompactResolvent j T) {s : Set ℝ} {c d : ℝ} (hd : 0 < d)
    (hinj : Function.Injective (T - c • j))
    (hgap : ∀ b μ, b ≠ 0 → T b = μ • j b → μ ∉ s → d ≤ |μ - c|) {a : X}
    (ha : j a ∈ (spectralSubspace (toPMap j T) s)ᗮ) : d * ‖j a‖ ≤ ‖T a - c • j a‖ := by
  have hbij := h.bijective_of_injective hinj
  set C := spectralSubspace (toPMap j T) s
  set R := resolventMap j T c
  set P := Cᗮ.starProjection
  have hne : ∀ b μ, b ≠ 0 → T b = μ • j b → μ - c ≠ 0 := fun b μ hb0 hb h0 => hb0 <| by
    refine (injective_iff_map_eq_zero _).1 hinj b ?_
    rw [_root_.sub_apply, _root_.smul_apply, hb, ← sub_smul, h0, zero_smul]
  -- the shifted operator keeps the complement
  have hto : ∀ b, j b ∈ Cᗮ → (T - c • j) b ∈ Cᗮ := fun b hb =>
    mem_orthogonal_spectralSubspace h fun b₀ μ hμ hb₀ => by
      rw [← h.symm_sub_smul, _root_.sub_apply, _root_.smul_apply, hb₀, ← sub_smul,
        real_inner_smul_left, hb _ (apply_mem_spectralSubspace h hμ hb₀), mul_zero]
  -- and so does the resolvent
  have hR : ∀ w ∈ Cᗮ, R w ∈ Cᗮ := fun w hw => by
    obtain ⟨b, rfl⟩ := hbij.2 w
    rw [resolventMap_apply_sub hbij]
    refine mem_orthogonal_spectralSubspace h fun b₀ μ hμ hb₀ => ?_
    rcases eq_or_ne b₀ 0 with rfl | hb₀0
    · simp
    have h1 := hw _ (apply_mem_spectralSubspace h hμ hb₀)
    rw [← h.symm_sub_smul, _root_.sub_apply, _root_.smul_apply, hb₀, ← sub_smul,
      real_inner_smul_left] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hne b₀ μ hb₀0 hb₀)
  have hnorm : ‖P ∘L R ∘L P‖ ≤ d⁻¹ := by
    refine FarTopology.InstantonClosed.norm_le_of_forall_eigenvalue ?_
      (((isCompactOperator_resolventMap h c).comp_clm P).clm_comp P) (inv_nonneg.2 hd.le)
      fun ν hν v hv0 hv => ?_
    · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro v w
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, P]
      rw [Submodule.inner_starProjection_left_eq_right,
        ← Submodule.inner_starProjection_left_eq_right Cᗮ v]
      exact (isSelfAdjoint_resolventMap h hbij).isSymmetric _ _
    · simp only [ContinuousLinearMap.comp_apply] at hv
      have hvC : v ∈ Cᗮ := by
        have h1 : v = ν⁻¹ • P (R (P v)) := by rw [hv, inv_smul_smul₀ hν]
        rw [h1]
        exact Cᗮ.smul_mem _ (Submodule.starProjection_apply_mem _ _)
      rw [show P v = v from Submodule.starProjection_eq_self_iff.2 hvC,
        show P (R v) = R v from Submodule.starProjection_eq_self_iff.2 (hR v hvC)] at hv
      obtain ⟨b, rfl⟩ := hbij.2 v
      rw [resolventMap_apply_sub hbij] at hv
      have hjb : j b ∈ Cᗮ := hv ▸ Cᗮ.smul_mem ν hvC
      have hb0 : b ≠ 0 := fun h0 => hv0 (by simp [h0])
      have heig : T b = (ν⁻¹ + c) • j b := by
        rw [add_smul, hv, inv_smul_smul₀ hν, ← hv]
        simp
      have h2 := hgap b _ hb0 heig fun hs => hb0 <| by
        have h3 := hjb _ (apply_mem_spectralSubspace h hs heig)
        exact h.injective ((inner_self_eq_zero.1 h3).trans (map_zero j).symm)
      rw [add_sub_cancel_right, abs_inv] at h2
      exact le_inv_of_le_inv₀ hd h2
  have hw : P (R (P ((T - c • j) a))) = j a := by
    rw [show P ((T - c • j) a) = (T - c • j) a from
        Submodule.starProjection_eq_self_iff.2 (hto a ha), resolventMap_apply_sub hbij,
      show P (j a) = j a from Submodule.starProjection_eq_self_iff.2 ha]
  have h3 := (le_opNorm (P ∘L R ∘L P) ((T - c • j) a)).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hw, inv_mul_eq_div,
    le_div_iff₀ hd, mul_comm] at h3
  simpa using h3

/-- **Trial spaces.**  Let all eigenvalues outside `s` keep the distance `|c|` from `c`.  A
subspace of the domain on which the quadratic form `2 c ⟪T v, v⟫` exceeds `‖T v‖ ^ 2` has at most as
many dimensions as there are eigenvalues in `s`. -/
theorem finrank_le_eigenCount (h : CompactResolvent j T) {s : Set ℝ}
    [FiniteDimensional ℝ (spectralSubspace (toPMap j T) s)] {c : ℝ} (hc : c ≠ 0)
    (hinj : Function.Injective (T - c • j)) (hs : ∀ μ, μ ∉ s → |c| ≤ |μ - c|)
    {Y : Submodule ℝ X} (hY : ∀ v ∈ Y, v ≠ 0 → ‖T v‖ ^ 2 < 2 * c * ⟪T v, j v⟫) :
    finrank ℝ Y ≤ eigenCount (toPMap j T) s := by
  have hcard : finrank ℝ (Y.map (j : X →ₗ[ℝ] 𝓗)) = finrank ℝ Y :=
    (Y.equivMapOfInjective (j : X →ₗ[ℝ] 𝓗) h.injective).finrank_eq.symm
  rw [← hcard]
  refine (SpectralFlow.finrank_le_of_forall_mem_orthogonal_eq_zero ?_).2
  rintro _ ⟨v, hv, rfl⟩ hvo
  by_contra hne
  have hv0 : v ≠ 0 := fun h0 => hne (by simp [h0])
  have h1 := le_norm_sub_of_orthogonal h (abs_pos.2 hc) hinj (fun _ μ _ _ hμ => hs μ hμ) hvo
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    sq_abs] at h2
  linarith [hY v hv hv0]

variable {a : ℝ} {Y : Submodule ℝ X}

/-- A subspace of the domain on which `a ⟪T v, v⟫` exceeds `‖T v‖ ^ 2` gives as many eigenvalues in
`(0, a]`. -/
theorem finrank_le_eigenCount_Ioc (h : CompactResolvent j T) (ha : 0 < a)
    (hinj : Function.Injective (T - (a / 2) • j))
    (hY : ∀ v ∈ Y, v ≠ 0 → ‖T v‖ ^ 2 < a * ⟪T v, j v⟫) :
    finrank ℝ Y ≤ eigenCount (toPMap j T) (Ioc 0 a) := by
  have := h.finiteDimensional_spectralSubspace 0 a
  have hsub : Ioc 0 a ⊆ Icc 0 a := Ioc_subset_Icc_self
  have := Submodule.finiteDimensional_of_le (spectralSubspace_mono (toPMap j T) hsub)
  refine finrank_le_eigenCount h (c := a / 2) (by positivity) hinj (fun μ hμ => ?_)
    fun v hv hv0 => ?_
  · rw [abs_of_pos (by positivity), le_abs]
    by_contra hcon
    exact hμ ⟨by linarith [(not_or.1 hcon).2], by linarith [(not_or.1 hcon).1]⟩
  · have := hY v hv hv0
    linarith

/-- A subspace of the domain on which `-a ⟪T v, v⟫` exceeds `‖T v‖ ^ 2` gives as many eigenvalues in
`[-a, 0)`. -/
theorem finrank_le_eigenCount_Ico (h : CompactResolvent j T) (ha : 0 < a)
    (hinj : Function.Injective (T - (-(a / 2)) • j))
    (hY : ∀ v ∈ Y, v ≠ 0 → ‖T v‖ ^ 2 < -(a * ⟪T v, j v⟫)) :
    finrank ℝ Y ≤ eigenCount (toPMap j T) (Ico (-a) 0) := by
  have := h.finiteDimensional_spectralSubspace (-a) 0
  have hsub : Ico (-a) 0 ⊆ Icc (-a) 0 := Ico_subset_Icc_self
  have := Submodule.finiteDimensional_of_le (spectralSubspace_mono (toPMap j T) hsub)
  refine finrank_le_eigenCount h (c := -(a / 2)) (neg_ne_zero.2 (by positivity)) hinj
    (fun μ hμ => ?_) fun v hv hv0 => ?_
  · rw [abs_neg, abs_of_pos (by positivity), le_abs]
    by_contra hcon
    exact hμ ⟨by linarith [(not_or.1 hcon).2], by linarith [(not_or.1 hcon).1]⟩
  · have := hY v hv hv0
    linarith

end Checks.CrossingSum
