import Canon.AlgebraicTopology.Spectrum.Orthogonal.LabelledConfiguration.StarHomModel

open LabelledConfiguration OrthogonalConfiguration Topology

noncomputable section

namespace LabelledConfiguration.StarHomModelSanity

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  {K : Type*} [TopologicalSpace K] {k₀ : K}

open scoped Classical in
/-- The configuration `[L; k₁]`: the subspace `L` at the label `k₁ ≠ k₀`, zero elsewhere. -/
def single (k₁ : K) (hk₁ : k₁ ≠ k₀) (L : Submodule ℂ U) [FiniteDimensional ℂ L] :
    LabelledConfiguration U K k₀ where
  space k := if k = k₁ then L else ⊥
  space_basepoint := if_neg hk₁.symm
  pairwise_isOrtho a b hab := by
    dsimp only
    split_ifs with ha hb
    · exact absurd (ha.trans hb.symm) hab
    · exact Submodule.isOrtho_bot_right
    · exact Submodule.isOrtho_bot_left
    · exact Submodule.isOrtho_bot_left
  finiteDimensional_iSup := Submodule.finiteDimensional_of_le (S₂ := L) (iSup_le fun k => by
    split_ifs
    · exact le_rfl
    · exact bot_le)

/-- For `K` a point, `C₀(K) = 0` and the model of `C(U, *)` is a single point. -/
theorem subsingleton_starHomModel_unit : Subsingleton (StarHomModel U Unit ()) :=
  ⟨fun φ ψ => StarHomModel.ext (NonUnitalAlgHom.ext fun f => by
    have hf : f = 0 := Subtype.ext (ContinuousMap.ext fun _ => f.2)
    rw [hf, map_zero, map_zero])⟩

/-- On an infinite-dimensional `U` no point of the model sends a function to the identity
(an infinite-rank projection is not in the colimit over finite-dimensional `V`). -/
theorem starHomModel_toHom_ne_id (hU : ¬ FiniteDimensional ℂ U) (φ : StarHomModel U K k₀)
    (f : ContinuousMap.vanishingAt K k₀) : φ.toHom f ≠ LinearMap.id := by
  intro h
  obtain ⟨V, hV, hr⟩ := φ.exists_finiteDimensional
  have hV' : V = ⊤ := top_le_iff.1 (by simpa [h] using hr f)
  subst hV'
  exact hU (Module.Finite.equiv Submodule.topEquiv)

/-- The empty configuration goes to the basepoint, the zero homomorphism. -/
theorem toStarHomModel_empty :
    toStarHomModel (OrthogonalConfiguration.empty : LabelledConfiguration U K k₀) = 0 := by
  have hp (k : K) :
      projection (OrthogonalConfiguration.empty : LabelledConfiguration U K k₀) k = 0 :=
    ContinuousLinearMap.ext fun x =>
      (Submodule.mem_bot ℂ).1 (Submodule.starProjection_apply_mem (⊥ : Submodule ℂ U) x)
  refine StarHomModel.ext (NonUnitalAlgHom.ext fun f => ?_)
  change ((∑ᶠ k, (f : C(K, ℂ)) k • projection
    (OrthogonalConfiguration.empty : LabelledConfiguration U K k₀) k : U →L[ℂ] U) : U →ₗ[ℂ] U) = 0
  simp only [hp, smul_zero, finsum_zero, ContinuousLinearMap.toLinearMap_zero]

/-- The configuration `[L; k₁]` goes to the homomorphism `f ↦ f(k₁) p_L`. -/
theorem toStarHomModel_single (k₁ : K) (hk₁ : k₁ ≠ k₀) (L : Submodule ℂ U)
    [FiniteDimensional ℂ L] (f : ContinuousMap.vanishingAt K k₀) :
    (toStarHomModel (single k₁ hk₁ L)).toHom f =
      (((f : C(K, ℂ)) k₁ • L.starProjection : U →L[ℂ] U) : U →ₗ[ℂ] U) := by
  have hp (k : K) (hk : k ≠ k₁) : projection (single k₁ hk₁ L) k = 0 :=
    ContinuousLinearMap.ext fun x => (Submodule.mem_bot ℂ).1 (by
      have hsp : (single k₁ hk₁ L).space k = ⊥ := if_neg hk
      have : FiniteDimensional ℂ ((single k₁ hk₁ L).space k) := hsp ▸ inferInstance
      exact hsp ▸ Submodule.starProjection_apply_mem ((single k₁ hk₁ L).space k) x)
  have hp₁ : projection (single k₁ hk₁ L) k₁ = L.starProjection := by
    simp only [projection, single, ↓reduceIte]
  change ((∑ᶠ k, (f : C(K, ℂ)) k • projection (single k₁ hk₁ L) k : U →L[ℂ] U) : U →ₗ[ℂ] U) = _
  rw [finsum_eq_single _ k₁ fun k hk => by rw [hp k hk, smul_zero], hp₁]

/-- Each stage `C*(C₀(K), End_ℂ(W))` with its point-norm topology maps continuously into the model
(the colimit topology is the finest such). -/
theorem continuous_stage_val (W : Submodule ℂ U) [FiniteDimensional ℂ W] :
    Continuous[StarHomModel.stageTopology W, inferInstance]
      (Subtype.val : StarHomModel.stage (K := K) (k₀ := k₀) W → StarHomModel U K k₀) :=
  continuous_iff_coinduced_le.2 (le_iSup_of_le (⟨W, inferInstance⟩ :
    {W : Submodule ℂ U // FiniteDimensional ℂ W}) le_rfl)

end LabelledConfiguration.StarHomModelSanity
