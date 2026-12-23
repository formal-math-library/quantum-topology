import Canon.Lemmas.BandInsulator.SystemBand

/-!
# Systems with a trivial Bloch bundle are free in another frame

A continuous orthonormal frame of the Bloch bundle, the image of a field of projections in a
trivial bundle, gives the same system a frame onto all lattice functions.

## Main results

* `AltlandZirnbauer.LatticeSystem.exists_isFree_of_frame`: the free system.
-/

noncomputable section

open KTheory Matrix
open scoped InnerProductSpace

namespace AltlandZirnbauer.LatticeSystem

open FreeFermion (cj)

variable {d : ℕ} {σ : LatticeSymmetry d}

/-- A system whose Bloch bundle has a continuous orthonormal frame is, by a unitary that carries
the representation, a free system. -/
theorem exists_isFree_of_frame (S : LatticeSystem σ) {N : ℕ}
    (W : C(σ.Torus, Matrix (Fin S.rank) (Fin N) ℂ))
    (hleft : ∀ χ, (W χ)ᴴ * W χ = 1) (hright : ∀ χ, W χ * (W χ)ᴴ = S.projMatrix χ) :
    ∃ S' : LatticeSystem σ, S'.IsFree ∧ (∀ χ, S'.proj χ = ContinuousLinearMap.id ℂ _) ∧ S'.rank =
        N ∧
      ∃ e : S.space ≃ₗᵢ[ℂ] S'.space, ∀ g v, e (S.rep g v) = S'.rep g (e v) := by
  classical
  let V : C(σ.Torus, Matrix (Fin N) (Fin S.rank) ℂ) :=
    ⟨fun χ => (W χ)ᴴ, W.continuous.matrix_conjTranspose⟩
  have hVW : ∀ f, σ.mulOp V (σ.mulOp W f) = f := fun f => by
    rw [← ContinuousLinearMap.comp_apply, σ.mulOp_comp V W (ContinuousMap.const _ 1)
      fun χ => (hleft χ).symm, σ.mulOp_one _ fun _ => rfl]
    rfl
  have hWV : ∀ f, σ.mulOp W (σ.mulOp V f) = S.projOp f := fun f => by
    rw [← ContinuousLinearMap.comp_apply, σ.mulOp_comp W V S.projMatrix fun χ => (hright χ).symm,
      S.projOp_eq]
  have hproj : ∀ f, S.projOp (σ.mulOp W f) = σ.mulOp W f := fun f => by rw [← hWV, hVW]
  have hinner : ∀ f f', ⟪σ.mulOp W f, σ.mulOp W f'⟫_ℂ = ⟪f, f'⟫_ℂ := fun f f' => by
    rw [← ContinuousLinearMap.adjoint_inner_left, σ.adjoint_mulOp W V fun _ => rfl, hVW]
  let frame' : S.space →ₗᵢ[ℂ] σ.LatticeSpace N :=
    ⟨(σ.mulOp V).toLinearMap.comp S.frame.toLinearMap, fun v => by
      show ‖σ.mulOp V (S.frame v)‖ = ‖v‖
      have h : σ.mulOp W (σ.mulOp V (S.frame v)) = S.frame v := by rw [hWV, S.projOp_frame]
      have e := hinner (σ.mulOp V (S.frame v)) (σ.mulOp V (S.frame v))
      rw [h] at e
      rw [← S.frame.norm_map v, norm_eq_sqrt_re_inner (𝕜 := ℂ), ← e,
        norm_eq_sqrt_re_inner (𝕜 := ℂ)]⟩
  have hsurj : ∀ f, frame' (S.toSpace (σ.mulOp W f)) = f := fun f => by
    show σ.mulOp V (S.frame (S.toSpace (σ.mulOp W f))) = f
    rw [S.frame_toSpace, hproj, hVW]
  have hone : σ.symbolOp 1 (ContinuousMap.const σ.Torus (1 : Matrix (Fin N) (Fin N) ℂ)) =
      (ContinuousLinearMap.id ℂ (σ.LatticeSpace N) : σ.LatticeSpace N → σ.LatticeSpace N) :=
    funext fun f => by rw [σ.symbolOp_one, σ.mulOp_one _ fun _ => rfl]
  refine ⟨{
      space := S.space
      rep := S.rep
      rep_inl := S.rep_inl
      rep_inner := S.rep_inner
      rank := N
      proj := ContinuousMap.const _ (ContinuousLinearMap.id ℂ _)
      proj_isProjection := fun _ => ⟨rfl, fun _ _ => rfl⟩
      projOp := ContinuousLinearMap.id ℂ _
      projOp_symbol := ?_
      frame := frame'
      frame_range := fun f => ⟨fun _ => rfl, fun _ => ⟨_, hsurj f⟩⟩
      frame_translation := fun n l v => ?_
      rep_symbol := fun e => ?_ }, ⟨N, ContinuousMap.const _ (ContinuousLinearMap.id ℂ _),
        fun _ => ⟨fun _ _ => rfl, rfl⟩⟩, fun _ => rfl, rfl, LinearIsometryEquiv.refl ℂ _,
      fun _ _ => rfl⟩
  · have h := σ.hasBlochSymbol_symbolOp 1 (ContinuousMap.const σ.Torus
      (1 : Matrix (Fin N) (Fin N) ℂ))
    rw [hone] at h
    convert h using 1
    funext χ v
    simp [LatticeSymmetry.symbolMap, LatticeSymmetry.anti, FreeFermion.cjVec]
  · show (σ.mulOp V (S.frame (S.rep (σ.splitting n) v)) : σ.translations → _) l =
      (σ.mulOp V (S.frame v) : σ.translations → _) (n⁻¹ * l)
    let Z : ∀ k, C(σ.Torus, Matrix (Fin k) (Fin k) ℂ) := fun k =>
      ⟨fun χ => ((χ n : Circle) : ℂ) • 1, (σ.charFun n).continuous.smul continuous_const⟩
    have hS : S.frame (S.rep (σ.splitting n) v) = σ.mulOp (Z S.rank) (S.frame v) :=
      lp.ext (funext fun l => by
        rw [σ.mulOp_charFun _ n (fun _ => rfl)]
        exact S.frame_translation n l v)
    let M : C(σ.Torus, Matrix (Fin N) (Fin S.rank) ℂ) :=
      ⟨fun χ => ((χ n : Circle) : ℂ) • V χ, (σ.charFun n).continuous.smul V.continuous⟩
    rw [hS, ← σ.mulOp_charFun (Z N) n (fun _ => rfl), ← ContinuousLinearMap.comp_apply,
      σ.mulOp_comp V (Z S.rank) M (fun χ => by
        show ((χ n : Circle) : ℂ) • V χ = V χ * (((χ n : Circle) : ℂ) •
            (1 : Matrix (Fin S.rank) (Fin S.rank) ℂ))
        rw [Matrix.mul_smul, Matrix.mul_one]), ← ContinuousLinearMap.comp_apply,
      σ.mulOp_comp (Z N) V M (fun χ => by
        show ((χ n : Circle) : ℂ) • V χ = (((χ n : Circle) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *
            V χ
        rw [Matrix.smul_mul, Matrix.one_mul])]
  · let g := σ.extension.ext.rightHom e
    let M₁ : C(σ.Torus, Matrix (Fin N) (Fin S.rank) ℂ) :=
      ⟨fun χ => V (σ.momentumAct g χ) * S.repMatrix e χ,
        (V.continuous.comp (σ.momentumAct g).continuous).matrix_mul (S.repMatrix e).continuous⟩
    let M : C(σ.Torus, Matrix (Fin N) (Fin N) ℂ) :=
      ⟨fun χ => M₁ χ * cj (σ.anti g) (W χ),
        M₁.continuous.matrix_mul ((FreeFermion.continuous_cj _).comp W.continuous)⟩
    refine ⟨_, (?_ : σ.symbolOp g M = _) ▸ σ.hasBlochSymbol_symbolOp g M⟩
    funext f
    have hinv : Function.invFun frame' f = S.toSpace (σ.mulOp W f) :=
      frame'.injective ((Function.invFun_eq ⟨_, hsurj f⟩).trans (hsurj f).symm)
    show _ = σ.mulOp V (S.frame (S.rep e (Function.invFun frame' f)))
    rw [hinv, S.inFrame_rep, ← σ.symbolOp_one V, σ.symbolOp_comp 1 g V (S.repMatrix e) M₁
      (fun χ => by simp [M₁, LatticeSymmetry.anti]), one_mul, ← σ.symbolOp_one W,
      σ.symbolOp_comp g 1 M₁ W M (fun χ => by simp [M, σ.momentumAct_one]), mul_one]

end AltlandZirnbauer.LatticeSystem

end
