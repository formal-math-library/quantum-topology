import Canon.AlgebraicTopology.Spectrum.Orthogonal.LabelledConfiguration

open scoped InnerProductSpace

noncomputable section

variable {K : Type*} [TopologicalSpace K]

/-- `C₀(K)` for a based space `(K, k₀)`: continuous functions `K → ℂ` vanishing at `k₀`.
See more: Schwede, Global homotopy theory, Remark 6.3.2.
Catalogue: ht-con-c-algebra-homomorphism-model-of-c-u-k-for-compact-k. -/
def ContinuousMap.vanishingAt (K : Type*) [TopologicalSpace K] (k₀ : K) :
    NonUnitalStarSubalgebra ℂ C(K, ℂ) where
  carrier := {f | f k₀ = 0}
  add_mem' {f g} (hf : f k₀ = 0) (hg : g k₀ = 0) := show (f + g) k₀ = 0 by
    simp only [ContinuousMap.add_apply, hf, hg, add_zero]
  zero_mem' := rfl
  mul_mem' {f g} (hf : f k₀ = 0) (hg : g k₀ = 0) := show (f * g) k₀ = 0 by
    simp only [ContinuousMap.mul_apply, hf, hg, mul_zero]
  smul_mem' c f (hf : f k₀ = 0) := show (c • f) k₀ = 0 by
    simp only [ContinuousMap.coe_smul, Pi.smul_apply, hf, smul_eq_mul, mul_zero]
  star_mem' {f} (hf : f k₀ = 0) := show (star f) k₀ = 0 by
    simp only [ContinuousMap.star_apply, hf, star_zero]

namespace LabelledConfiguration

variable (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℂ U]

/-- A point of `colim_{V ∈ s(U)} C*(C₀(K), End_ℂ(V))`: a *-homomorphism from `C₀(K)` to operators
on `U` (adjoint taken through `⟪·, ·⟫`) whose values are supported on one finite-dimensional `V`
(extension by `0` on `V^⊥` is the colimit map); the zero homomorphism is the basepoint.
See more: Schwede, Global homotopy theory, Remark 6.3.2.
Catalogue: ht-con-c-algebra-homomorphism-model-of-c-u-k-for-compact-k. -/
@[ext]
structure StarHomModel (K : Type*) [TopologicalSpace K] (k₀ : K) where
  /-- The underlying homomorphism `C₀(K) → End_ℂ(U)`. -/
  toHom : ContinuousMap.vanishingAt K k₀ →ₙₐ[ℂ] Module.End ℂ U
  inner_map_star : ∀ f x y, ⟪toHom (star f) x, y⟫_ℂ = ⟪x, toHom f y⟫_ℂ
  exists_finiteDimensional :
    ∃ V : Submodule ℂ U, FiniteDimensional ℂ V ∧ ∀ f, LinearMap.range (toHom f) ≤ V

variable {U} {k₀ : K}

namespace StarHomModel

/-- The stage `C*(C₀(K), End_ℂ(W))` of the colimit: the homomorphisms with all values ranged in
`W` (for `W` finite-dimensional).
See more: Schwede, Global homotopy theory, Remark 6.3.2.
Catalogue: ht-con-c-algebra-homomorphism-model-of-c-u-k-for-compact-k. -/
def stage (W : Submodule ℂ U) : Set (StarHomModel U K k₀) :=
  {φ | ∀ f, LinearMap.range (φ.toHom f) ≤ W}

/-- The point-norm topology of the stage of a finite-dimensional `W`: pointwise convergence in `f`
of the operators `φ(f)|_W` in `W →L[ℂ] U` (operator norm).
See more: Schwede, Global homotopy theory, Remark 6.3.2.
Catalogue: ht-con-c-algebra-homomorphism-model-of-c-u-k-for-compact-k. -/
@[instance_reducible]
def stageTopology (W : Submodule ℂ U) [FiniteDimensional ℂ W] :
    TopologicalSpace (stage (K := K) (k₀ := k₀) W) :=
  TopologicalSpace.induced
    (fun φ f => LinearMap.toContinuousLinearMap (φ.1.toHom f ∘ₗ W.subtype))
    (inferInstance : TopologicalSpace (ContinuousMap.vanishingAt K k₀ → W →L[ℂ] U))

end StarHomModel

/-- The colimit topology: the finest topology in which every stage `C*(C₀(K), End_ℂ(W))`, `W`
finite-dimensional, with its point-norm topology maps continuously into the model.
See more: Schwede, Global homotopy theory, Remark 6.3.2.
Catalogue: ht-con-c-algebra-homomorphism-model-of-c-u-k-for-compact-k. -/
instance : TopologicalSpace (StarHomModel U K k₀) :=
  ⨆ W : {W : Submodule ℂ U // FiniteDimensional ℂ W},
    haveI := W.2
    TopologicalSpace.coinduced
      (Subtype.val : StarHomModel.stage (K := K) (k₀ := k₀) W.1 → StarHomModel U K k₀)
      (StarHomModel.stageTopology W.1)

/-- The basepoint of the model: the zero homomorphism.
See more: Schwede, Global homotopy theory, Remark 6.3.2.
Catalogue: ht-con-c-algebra-homomorphism-model-of-c-u-k-for-compact-k. -/
instance : Zero (StarHomModel U K k₀) :=
  ⟨{ toHom := 0
     inner_map_star := fun _ _ _ => by
       simp only [NonUnitalAlgHom.coe_zero, Pi.zero_apply, LinearMap.zero_apply, inner_zero_left,
         inner_zero_right]
     exists_finiteDimensional := ⟨⊥, inferInstance, fun _ => by
       simp only [NonUnitalAlgHom.coe_zero, Pi.zero_apply, LinearMap.range_zero, le_refl]⟩ }⟩

open OrthogonalConfiguration in
/-- The comparison map `C(U, K) → colim_V C*(C₀(K), End_ℂ(V))`: a configuration
`[E₁,…,Eₙ; k₁,…,kₙ]` goes to the *-homomorphism `f ↦ ∑ᵢ f(kᵢ) p_{Eᵢ}`, supported on `⨆ₐ Eₐ`.
See more: Schwede, Global homotopy theory, Remark 6.3.2.
Catalogue: ht-con-c-algebra-homomorphism-model-of-c-u-k-for-compact-k. -/
def toStarHomModel : LabelledConfiguration U K k₀ → StarHomModel U K k₀ :=
  fun (E : OrthogonalConfiguration U K k₀) =>
  haveI hW := E.finiteDimensional_iSup
  have hfd (k : K) : FiniteDimensional ℂ (E.space k) :=
    Submodule.finiteDimensional_of_le (le_iSup E.space k)
  have hfin : {k | E.space k ≠ ⊥}.Finite := by
    refine (Submodule.finite_ne_bot_of_iSupIndep (OrthogonalFamily.independent
      (OrthogonalFamily.of_pairwise (V := fun k => (E.space k).comap (⨆ a, E.space a).subtype)
        fun a b hab => ?_))).subset fun k hk hk' => hk ?_
    · exact Submodule.isOrtho_iff_inner_eq.2 fun u hu v hv =>
        (E.pairwise_isOrtho hab).inner_eq hu hv
    · exact (inf_eq_right.2 (le_iSup E.space k)).symm.trans
        ((Submodule.map_comap_subtype _ _).symm.trans
          ((congrArg (Submodule.map _) hk').trans (Submodule.map_bot _)))
  have hmem (k : K) (x : U) : projection E k x ∈ E.space k :=
    (E.space k).starProjection_apply_mem x
  have hzero (k : K) (hk : E.space k = ⊥) : projection E k = 0 :=
    ContinuousLinearMap.ext fun x => (Submodule.mem_bot ℂ).1 (hk ▸ hmem k x)
  have hsum (c : K → ℂ) :
      ∑ᶠ k, c k • projection E k = ∑ k ∈ hfin.toFinset, c k • projection E k :=
    finsum_eq_sum_of_support_subset _ fun k hk => hfin.mem_toFinset.2 fun h =>
      hk (by simp only [hzero k h, smul_zero])
  have hidem (k : K) : projection E k * projection E k = projection E k :=
    (E.space k).isIdempotentElem_starProjection
  have horth (k l : K) (h : k ≠ l) : projection E k * projection E l = 0 :=
    (E.pairwise_isOrtho h).starProjection_comp_starProjection
  { toHom :=
      { toFun f := ((∑ᶠ k, (f : C(K, ℂ)) k • projection E k : U →L[ℂ] U) : U →ₗ[ℂ] U)
        map_smul' c f := by
          rw [← ContinuousLinearMap.toLinearMap_smul, hsum, hsum, Finset.smul_sum]
          simp only [NonUnitalStarSubalgebra.coe_smul, ContinuousMap.smul_apply, smul_eq_mul,
            smul_smul, MonoidHom.id_apply]
        map_zero' := by
          simp only [ZeroMemClass.coe_zero, ContinuousMap.zero_apply, zero_smul, finsum_zero,
            ContinuousLinearMap.toLinearMap_zero]
        map_add' f g := by
          rw [← ContinuousLinearMap.toLinearMap_add, hsum, hsum, hsum, ← Finset.sum_add_distrib]
          simp only [NonUnitalStarSubalgebra.coe_add, ContinuousMap.add_apply, add_smul]
        map_mul' f g := by
          rw [← ContinuousLinearMap.toLinearMap_mul, hsum, hsum, hsum, Finset.sum_mul_sum]
          refine congrArg _ (Finset.sum_congr rfl fun k hk => ((Finset.sum_eq_single k
            (fun l _ hlk => by rw [smul_mul_smul_comm, horth k l (Ne.symm hlk), smul_zero])
            fun h => absurd hk h).trans ?_).symm)
          rw [smul_mul_smul_comm, hidem]
          rfl }
    inner_map_star f x y := by
      simp only [NonUnitalAlgHom.coe_mk, ContinuousLinearMap.coe_coe, hsum,
        sum_apply, smul_apply, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, StarMemClass.coe_star, ContinuousMap.star_apply,
        Complex.star_def, Complex.conj_conj]
      exact Finset.sum_congr rfl fun k _ =>
        congrArg _ ((E.space k).inner_starProjection_left_eq_right x y)
    exists_finiteDimensional := ⟨⨆ a, E.space a, hW, fun f => by
      rintro _ ⟨x, rfl⟩
      simp only [NonUnitalAlgHom.coe_mk, ContinuousLinearMap.coe_coe, hsum,
        sum_apply, smul_apply]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (le_iSup E.space k (hmem k x))⟩ }

end LabelledConfiguration
