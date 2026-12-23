import Canon.Lemmas.ComplementaryLemmas.SmoothFunction.AbsPow
import Canon.Lemmas.ComplementaryLemmas.SmoothFunction.InducedLine

/-!
# Characters of `ℝˣ`

The representation attached to the parameter `|x|^{iy}` of `GL(1, ℝ)` is the character `|x|^{iy}`.
-/

open Matrix Matrix.GeneralLinearGroup
open scoped NNReal Topology ContDiff

noncomputable section

namespace ComplementaryLemmas

/-- A representation on a Hausdorff line that acts by a character is its own top quotient. -/
theorem nonempty_topQuotient_equiv_charRep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [T1Space V] {ρ : Representation ℂ G V} {c : G →* ℂ} (e : V ≃ₗ[ℂ] ℂ)
    (he : ∀ g v, e (ρ g v) = c g * e v) : Nonempty (ρ.topQuotient.Equiv (charRep c)) := by
  have h := radical_eq_bot_of_finrank_eq_one ρ (e.finrank_eq.trans (Module.finrank_self ℂ))
  refine ⟨Representation.Equiv.mk ((Submodule.quotEquivOfEqBot _ h).trans e) fun g => ?_⟩
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  exact he g v

/-- The space induced from the character `|det|^{iy}` of `GL(1, ℝ)` is a Hausdorff line on which the
group acts by this character. -/
theorem exists_induced_equiv_absPow (abs : ℝˣ →* ℝ≥0) (y : ℝ) {lam : Fin 1 → ℝ} (h : lam 0 = 0) :
    ∃ e : Representation.inducedSpace (blockDiagonalHom (κ := fun _ : Fin 1 => Fin 1) ℝ)
        (sigmaBlockUnipotent (κ := fun _ : Fin 1 => Fin 1) ℝ) (blockTwist abs lam)
        (Representation.piTensor fun _ : Fin 1 => charRep ((absPow y).comp det)) ≃ₗ[ℂ] ℂ,
      Continuous e ∧ ∀ g f, e (Representation.induced _ _ _ _ g f) = absPow y (det g) * e f := by
  have := TensorSpace.continuousSMul (W := fun _ : Fin 1 => ℂ)
  obtain ⟨e, he, he'⟩ := exists_induced_equiv
    (i := blockDiagonalHom (κ := fun _ : Fin 1 => Fin 1) ℝ)
    (U := sigmaBlockUnipotent (κ := fun _ : Fin 1 => Fin 1) ℝ) (χ := blockTwist abs lam)
    (σ := Representation.piTensor fun _ : Fin 1 => charRep ((absPow y).comp det))
    (c := (absPow y).comp det) (absPow_det y).1 (absPow_det y).2 blockDiagonalHom_surjective
    sigmaBlockUnipotent_eq fun m v => by
      rw [blockTwist_eq_one abs h, one_smul,
        piTensor_eq_smul (c := fun _ g => absPow y (det g)) fun _ _ _ => rfl, Fin.prod_univ_one,
        MonoidHom.comp_apply, det_blockDiagonalHom]
  have hc : Continuous e :=
    ((continuous_eval_const (1 : GL (Σ _ : Fin 1, Fin 1) ℝ)).comp continuous_subtype_val).congr
      fun f => (he f).symm
  refine ⟨e.trans (TensorSpace.lineEquiv (Fin 1)),
    (TensorSpace.continuous_lineEquiv (Fin 1)).comp hc, fun g f => ?_⟩
  · change TensorSpace.lineEquiv (Fin 1) (e _) = _ * TensorSpace.lineEquiv (Fin 1) (e f)
    rw [he', map_smul, smul_eq_mul]
    rfl

/-- The top quotient of the representation induced from `|det|^{iy}` is this character. -/
theorem nonempty_topQuotient_equiv_absPow (abs : ℝˣ →* ℝ≥0) (y : ℝ) :
    Nonempty ((Representation.induced (blockDiagonalHom (κ := fun _ : Fin 1 => Fin 1) ℝ)
      (sigmaBlockUnipotent (κ := fun _ : Fin 1 => Fin 1) ℝ) (blockTwist abs (spehExponent 1))
        (Representation.piTensor fun _ : Fin 1 => charRep ((absPow y).comp det))).topQuotient.Equiv
      (charRep ((absPow y).comp det))) := by
  obtain ⟨e, hc, he⟩ := exists_induced_equiv_absPow abs y (lam := spehExponent 1) (by
    simp [spehExponent])
  have := T2Space.of_injective_continuous e.injective hc
  exact nonempty_topQuotient_equiv_charRep e he

/-- `π_ψ` for `ψ = |x|^{iy} ⊠ ν_1`, a parameter of `GL(1, ℝ)`, is the character `|x|^{iy}`. -/
theorem nonempty_discreteRep_equiv_absPow (abs : ℝˣ →* ℝ≥0) (y : ℝ) :
    Nonempty ((absData.discreteRep abs (V := fun _ => ℂ) absBlock (y, 1)).Equiv
      (charRep ((absPow y).comp det))) :=
  nonempty_topQuotient_equiv_absPow abs y

/-- If `GL(1, ℝ)` acts by `|det|^{iy}` on a line `W`, then so it does on the representation induced
from the whole group and `W`. -/
theorem nonempty_induced_equiv_absPow (abs : ℝˣ →* ℝ≥0) (y : ℝ) {n W : Type*} [Fintype n]
    [DecidableEq n] [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [ContinuousSMul ℂ W]
    {ρ : Representation ℂ (GL n ℝ) W} (E : ρ.Equiv (charRep ((absPow y).comp det))) :
    Nonempty ((Representation.induced (blockDiagonalHom (κ := fun _ : Fin 1 => n) ℝ)
      (sigmaBlockUnipotent (κ := fun _ : Fin 1 => n) ℝ) (blockTwist abs 0)
        (Representation.piTensor fun _ : Fin 1 => ρ)).Equiv (charRep ((absPow y).comp det))) := by
  have hρ : ∀ g v, ρ g v = absPow y (det g) • v := fun g v => E.toLinearEquiv.injective <| by
    rw [map_smul]
    exact E.toIntertwiningMap.isIntertwining _ _ g v
  have := TensorSpace.continuousSMul (W := fun _ : Fin 1 => W)
  obtain ⟨e, -, he⟩ := exists_induced_equiv (i := blockDiagonalHom (κ := fun _ : Fin 1 => n) ℝ)
    (U := sigmaBlockUnipotent (κ := fun _ : Fin 1 => n) ℝ) (χ := blockTwist abs 0)
    (σ := Representation.piTensor fun _ : Fin 1 => ρ)
    (c := (absPow y).comp det) (absPow_det y).1 (absPow_det y).2 blockDiagonalHom_surjective
    sigmaBlockUnipotent_eq fun m v => by
      rw [blockTwist_eq_one abs rfl, one_smul,
        piTensor_eq_smul (c := fun _ g => absPow y (det g)) fun _ => hρ, Fin.prod_univ_one,
        MonoidHom.comp_apply, det_blockDiagonalHom]
  let T : TensorSpace (fun _ : Fin 1 => W) ≃ₗ[ℂ] W :=
    PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => W) 0
  refine ⟨Representation.Equiv.mk (e.trans (T.trans E.toLinearEquiv)) fun g => ?_⟩
  refine LinearMap.ext fun f => ?_
  change E.toLinearEquiv (T (e (Representation.induced _ _ _ _ g f))) =
    absPow y (det g) • E.toLinearEquiv (T (e f))
  rw [he, map_smul, map_smul]
  rfl

/-- `π_ψ` for the parameter `ψ = |x|^{iy}` of `GL(1, ℝ)` is the character `|x|^{iy}`. -/
theorem nonempty_paramRep_equiv_absPow (abs : ℝˣ →* ℝ≥0) (y : ℝ) :
    Nonempty ((absData.paramRep abs (V := fun _ => ℂ) absBlock fun _ : Fin 1 => (y, 1)).Equiv
      (charRep ((absPow y).comp det))) := by
  have : ContinuousSMul ℂ (TensorSpace fun _ : Fin ((y, 1) : absData.Block × ℕ+).2 => ℂ) :=
    TensorSpace.continuousSMul (W := fun _ : Fin 1 => ℂ)
  refine (nonempty_topQuotient_equiv_absPow abs y).elim fun E => ?_
  exact nonempty_induced_equiv_absPow
    (ρ := absData.discreteRep abs (V := fun _ => ℂ) absBlock (y, 1)) abs y E

end ComplementaryLemmas
