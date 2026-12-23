import Canon.Lemmas.BandInsulator.FreeBundle

/-!
# Free systems are the systems of lattice functions

A system is free when it is, by a unitary map with a continuous Bloch symbol, the space
`ℓ²(Π) ⊗ ℂ^N` of lattice functions.

## Main results

* `AltlandZirnbauer.LatticeSystem.isFree_iff_exists_latticeSpace`
-/

noncomputable section

open KTheory Matrix
open scoped InnerProductSpace

namespace AltlandZirnbauer.LatticeSystem

variable {d : ℕ} {σ : LatticeSymmetry d}

/-- A system is **free over the translations** exactly when it is `ℓ²(Π) ⊗ ℂ^N`: some unitary map
of its Hilbert space onto the lattice functions with values in `ℂ^N` has a continuous Bloch
symbol. -/
theorem isFree_iff_exists_latticeSpace (S : LatticeSystem σ) :
    S.IsFree ↔ ∃ (N : ℕ) (e : S.space ≃ₗᵢ[ℂ] σ.LatticeSpace N)
      (U : σ.Torus → EuclideanSpace ℂ (Fin N) → EuclideanSpace ℂ (Fin S.rank)),
        σ.HasBlochSymbol 1 (fun f => S.frame (e.symm f)) U := by
  constructor
  · intro h
    obtain ⟨N, ⟨T⟩⟩ := h.exists_trivialisation
    let W : C(σ.Torus, Matrix (Fin S.rank) (Fin N) ℂ) := T.W
    let V : C(σ.Torus, Matrix (Fin N) (Fin S.rank) ℂ) :=
      ⟨fun χ => (W χ)ᴴ, W.continuous.matrix_conjTranspose⟩
    have hVW : ∀ f, σ.mulOp V (σ.mulOp W f) = f := fun f => by
      rw [← ContinuousLinearMap.comp_apply, σ.mulOp_comp V W (ContinuousMap.const _ 1)
        fun χ => (T.left χ).symm, σ.mulOp_one _ fun _ => rfl]
      rfl
    have hWV : ∀ f, σ.mulOp W (σ.mulOp V f) = S.projOp f := fun f => by
      rw [← ContinuousLinearMap.comp_apply, σ.mulOp_comp W V S.projMatrix fun χ => (T.right χ).symm,
        S.projOp_eq]
    have hproj : ∀ f, S.projOp (σ.mulOp W f) = σ.mulOp W f := fun f => by rw [← hWV, hVW]
    have hinner : ∀ f f', ⟪σ.mulOp W f, σ.mulOp W f'⟫_ℂ = ⟪f, f'⟫_ℂ := fun f f' => by
      rw [← ContinuousLinearMap.adjoint_inner_left, σ.adjoint_mulOp W V fun _ => rfl, hVW]
    let e : S.space →ₗᵢ[ℂ] σ.LatticeSpace N :=
      ⟨(σ.mulOp V).toLinearMap.comp S.frame.toLinearMap, fun v => by
        show ‖σ.mulOp V (S.frame v)‖ = ‖v‖
        have h := hinner (σ.mulOp V (S.frame v)) (σ.mulOp V (S.frame v))
        rw [hWV, S.projOp_frame] at h
        rw [← S.frame.norm_map v, norm_eq_sqrt_re_inner (𝕜 := ℂ), ← h,
          norm_eq_sqrt_re_inner (𝕜 := ℂ)]⟩
    have he : ∀ f, e (S.toSpace (σ.mulOp W f)) = f := fun f => by
      show σ.mulOp V (S.frame (S.toSpace (σ.mulOp W f))) = f
      rw [S.frame_toSpace, hproj, hVW]
    refine ⟨N, .ofSurjective e fun f => ⟨_, he f⟩, _,
      (?_ : σ.symbolOp 1 W = _) ▸ σ.hasBlochSymbol_symbolOp 1 W⟩
    funext f
    rw [σ.symbolOp_one, ← hproj, ← S.frame_toSpace]
    exact congrArg S.frame ((LinearIsometryEquiv.eq_symm_apply _).2 (he f))
  · rintro ⟨N, e, U, hU⟩
    obtain ⟨K, hK, -⟩ := σ.exists_eq_symbolOp 1 (fun f f' => by simp)
      (fun c f => by simp [signConj]) (S.frame.continuous.comp e.symm.continuous) hU
    have hA : ∀ f, S.frame (e.symm f) = σ.mulOp K f := fun f =>
      (congrFun hK f).trans (σ.symbolOp_one K f)
    let L : C(σ.Torus, Matrix (Fin N) (Fin S.rank) ℂ) :=
      ⟨fun χ => (K χ)ᴴ, K.continuous.matrix_conjTranspose⟩
    have hL : ∀ f f', ⟪σ.mulOp L f, f'⟫_ℂ = ⟪f, S.frame (e.symm f')⟫_ℂ := fun f f' => by
      rw [← σ.adjoint_mulOp K L fun _ => rfl, ContinuousLinearMap.adjoint_inner_left, hA]
    have hleft : ∀ χ, (K χ)ᴴ * K χ = 1 := fun χ => by
      refine DFunLike.congr_fun (σ.mulOp_injective (a₁ := ⟨fun χ => (K χ)ᴴ * K χ,
        K.continuous.matrix_conjTranspose.matrix_mul K.continuous⟩)
        (a₂ := ContinuousMap.const _ 1) (ContinuousLinearMap.ext fun f => ?_)) χ
      rw [← σ.mulOp_comp L K _ fun _ => rfl, σ.mulOp_one _ fun _ => rfl]
      refine ext_inner_right ℂ fun f' => ?_
      rw [ContinuousLinearMap.comp_apply, hL, ← hA, S.frame.inner_map_map, e.symm.inner_map_map]
      rfl
    have hright : ∀ χ, K χ * (K χ)ᴴ = S.projMatrix χ := fun χ => by
      refine DFunLike.congr_fun (σ.mulOp_injective (a₁ := ⟨fun χ => K χ * (K χ)ᴴ,
        K.continuous.matrix_mul K.continuous.matrix_conjTranspose⟩)
        (a₂ := S.projMatrix) (ContinuousLinearMap.ext fun f => ?_)) χ
      rw [← σ.mulOp_comp K L _ fun _ => rfl, ← S.projOp_eq, ContinuousLinearMap.comp_apply, ← hA,
        ← S.frame_toSpace]
      refine congrArg S.frame ((LinearIsometryEquiv.symm_apply_eq _).2
        (ext_inner_right ℂ fun f' => ?_))
      rw [hL, ← S.projOp_frame, ← S.inner_projOp, ← S.frame_toSpace, S.frame.inner_map_map,
        LinearIsometryEquiv.inner_map_eq_flip]
    exact isFree_of_conjTranspose_mul K.continuous hleft hright

end AltlandZirnbauer.LatticeSystem

end
