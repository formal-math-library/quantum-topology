/-
The minimal index of a spatial tensor product of inclusions.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorQuasiBasis
import Canon.Lemmas.Subfactor.IndexMultiplicative
import Canon.Lemmas.VonNeumann.MinimalIndex
import Canon.Lemmas.VonNeumann.SpatialTensor.Centre

/-!
# Spatial tensor products of inclusions of finite index

The spatial tensor product of two factors is a factor, and that of two inclusions of finite
minimal index has finite minimal index: the products of two quasi-bases are a quasi-basis.

## Main results

* `FieldTheoryResults.ConformalNets.mem_of_elementary`: where elementary tensors go, all elements go.
* `FieldTheoryResults.ConformalNets.isFactorB_spatialTensor`: a tensor product of factors is a factor.
* `FieldTheoryResults.ConformalNets.minimalIndex_spatialTensor_ne_top`: finiteness of the index.
-/

universe u

open Filter Topology VonNeumannAlgebra Subfactor

noncomputable section

namespace FieldTheoryResults.ConformalNets

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

/-- A normal linear map of `M ⊗̄ N` with the values at elementary tensors in a von Neumann
algebra has all its values there. -/
theorem mem_of_elementary (f : (spatialTensor M N).toStarSubalgebra →ₗ[ℂ] (L →L[ℂ] L))
    (hf : IsNormalMap fun z => f z) (R : VonNeumannAlgebra L)
    (h : ∀ x y (hz : HilbertTensor.map x y ∈ spatialTensor M N), x ∈ M → y ∈ N → f ⟨_, hz⟩ ∈ R)
    (z : (spatialTensor M N).toStarSubalgebra) : f z ∈ R := by
  rw [← commutant_commutant R, mem_commutant_iff]
  intro S hS
  let g : (spatialTensor M N).toStarSubalgebra →ₗ[ℂ] (L →L[ℂ] L) :=
    { toFun := fun z => S * f z - f z * S
      map_add' := fun x y => by rw [map_add, mul_add, add_mul]; abel
      map_smul' := fun c x => by
        rw [map_smul, RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_sub] }
  refine sub_eq_zero.1 (eq_zero_of_tensor_of_tendsto g (2 * ‖S‖) (fun z => ?_)
    (fun x v w => ?_) (fun x y hz hx hy => ?_) z)
  · refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    have h := hf.1 z
    nlinarith [norm_nonneg S, norm_nonneg (f z)]
  · show Tendsto (fun y => inner ℂ w ((S * f y - f y * S) v)) _
      (𝓝 (inner ℂ w ((S * f x - f x * S) v)))
    simp only [sub_apply, inner_sub_right, mul_apply_eq_comp,
      ← ContinuousLinearMap.adjoint_inner_left S]
    have h := IsNormalMap.tendsto f hf (g := id) (g₀ := x) (r := 1)
      (l := comap toWOT (𝓝 (toWOT x)) ⊓
        𝓟 {y | ‖(y : HilbertTensor H K →L[ℂ] HilbertTensor H K)‖ ≤ 1})
      (mem_inf_of_right (mem_principal.2 fun _ hy => hy)) (tendsto_comap.mono_left inf_le_left)
    exact (h v _).sub (h (S v) w)
  · show S * f _ - f _ * S = 0
    rw [sub_eq_zero]
    exact (mem_commutant_iff.1 hS _ (h x y hz hx hy)).symm

omit [CompleteSpace H] [CompleteSpace K] in
/-- The Hilbert tensor product of nonzero spaces is nonzero. -/
theorem nontrivial_hilbertTensor [Nontrivial H] [Nontrivial K] :
    Nontrivial (HilbertTensor H K) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  obtain ⟨w, hw⟩ := exists_ne (0 : K)
  refine nontrivial_of_ne (tensorVector v w) 0 fun h => ?_
  have h' := HilbertTensor.inner_tensorVector v v w w
  rw [h, inner_zero_left] at h'
  rcases mul_eq_zero.1 h'.symm with h₁ | h₁
  · exact hv (inner_self_eq_zero.1 h₁)
  · exact hw (inner_self_eq_zero.1 h₁)

/-- **The spatial tensor product of two factors is a factor.** -/
theorem isFactorB_spatialTensor (hM : M.IsFactorB) (hN : N.IsFactorB) :
    (spatialTensor M N).IsFactorB := fun z hz hz' => by
  obtain ⟨k, hk⟩ := exists_mul_map_eq_smul (p := 1) (q := 1) hz hz' (IsStarProjection.one _)
    (fun x hx hx' => (hM x hx hx').imp fun c hc => by rw [mul_one]; exact hc)
    (fun x hx hx' => (hN x hx hx').imp fun c hc => by rw [mul_one]; exact hc)
  exact ⟨k, by simpa [HilbertTensor.map_one] using hk⟩

/-- A finite minimal index comes with factors, an expectation and a finite quasi-basis. -/
theorem exists_quasiBasis_of_minimalIndex_ne_top {N M : VonNeumannAlgebra H}
    (h : minimalIndex N M ≠ ⊤) :
    Nontrivial H ∧ N.IsFactorB ∧ M.IsFactorB ∧
      ∃ (n : ℕ) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) (b : Fin n → H →L[ℂ] H),
        IsExpectation N M E ∧ IsQuasiBasis M E b := by
  obtain ⟨E, hE⟩ : ∃ E, kosakiIndex N M E ≠ ⊤ := by
    by_contra hne
    exact h (iInf₂_eq_top.2 fun E _ => not_not.1 fun hE => hne ⟨E, hE⟩)
  have hd : Nontrivial H ∧ N.IsFactorB ∧ M.IsFactorB ∧ IsExpectation N M E := by
    by_contra hd
    exact hE (iInf_neg hd)
  have := hd.1
  rw [kosakiIndex_eq_quasiBasisIndex hd.2.1 hd.2.2.1 hd.2.2.2] at hE
  obtain ⟨n, b, r, hb, -⟩ := exists_basis_of_quasiBasisIndex_ne_top hE
  exact ⟨hd.1, hd.2.1, hd.2.2.1, n, E, b, hd.2.2.2, hb⟩

/-- **The spatial tensor product of two inclusions of finite index has finite index.** -/
theorem minimalIndex_spatialTensor_ne_top {N₁ M₁ : VonNeumannAlgebra H}
    {N₂ M₂ : VonNeumannAlgebra K} (h₁ : minimalIndex N₁ M₁ ≠ ⊤)
    (h₂ : minimalIndex N₂ M₂ ≠ ⊤) :
    minimalIndex (spatialTensor N₁ N₂) (spatialTensor M₁ M₂) ≠ ⊤ := by
  obtain ⟨_, hN₁, hM₁, n, E₁, b₁, hE₁, hb₁⟩ := exists_quasiBasis_of_minimalIndex_ne_top h₁
  obtain ⟨_, hN₂, hM₂, m, E₂, b₂, hE₂, hb₂⟩ := exists_quasiBasis_of_minimalIndex_ne_top h₂
  have : Nontrivial (HilbertTensor H K) := nontrivial_hilbertTensor
  obtain ⟨F, hF, hb⟩ := exists_tensor_quasiBasis hE₁ hb₁ hE₂ hb₂
  refine ne_top_of_le_ne_top
    (hb.quasiBasisIndex_ne_top (isFactorB_spatialTensor hM₁ hM₂) hF) ?_
  refine (iInf₂_le F ⟨hF, hb.isNormalOn hF⟩).trans_eq ?_
  exact kosakiIndex_eq_quasiBasisIndex (isFactorB_spatialTensor hN₁ hN₂)
    (isFactorB_spatialTensor hM₁ hM₂) hF

end FieldTheoryResults.ConformalNets
