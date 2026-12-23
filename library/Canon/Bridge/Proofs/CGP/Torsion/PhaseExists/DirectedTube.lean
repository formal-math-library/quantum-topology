/-
Directed tubes from systems of tubes of period one.
-/
import Canon.Lemmas.Knot.TubePreserves
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Basic

/-!
# Directed tubes from solid tori of period one

The solid tori of a surgery gluing have period one and their discs turn against the meridians of
the directed solid tori.  Read at the speed `1 / 2π`, with the discs reflected and halved, they are
a tube of period `2π`, and velocities along the cores stay velocities along the cores.

## Main definitions

* `Canon.directedChange`: the change of coordinates.

## Main results

* `Canon.IsTubeSystem.exists_directedTube`
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Canon

/-- The change `(t, w) ↦ (t / 2π, conj w / 2)` of coordinates of a solid torus. -/
def directedChange : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹ (by positivity))).prodCongr
    (Complex.conjCLE.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 (1 / 2 : ℝ) (by norm_num))))

theorem directedChange_apply (p : ℝ × ℂ) :
    directedChange p = ((2 * Real.pi)⁻¹ * p.1, ((1 / 2 : ℝ) : ℂ) * starRingEnd ℂ p.2) := by
  refine Prod.ext rfl ?_
  show (1 / 2 : ℝ) • starRingEnd ℂ p.2 = _
  rw [Complex.real_smul]

theorem directedChange_axis (a : ℝ) : directedChange (a, 0) = ((2 * Real.pi)⁻¹ * a, 0) := by
  simp [directedChange_apply]

theorem norm_directedChange_snd (p : ℝ × ℂ) : ‖(directedChange p).2‖ = ‖p.2‖ / 2 := by
  rw [directedChange_apply]
  simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  norm_num
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {n : ℕ} {σ : Fin n → ℝ × ℂ → M}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The differential of a tube of a system after the change of coordinates. -/
theorem IsTubeSystem.mfderiv_directedChange (h : IsTubeSystem σ) (i : Fin n) (p v : ℝ × ℂ) :
    (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (σ i ∘ directedChange) p v :
      EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (directedChange p) (directedChange v) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
    mfderiv_comp p ((h.isLocalDiffeomorph i _).mdifferentiableAt (by simp))
      directedChange.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv, directedChange.fderiv]
  rfl

/-- **The directed tube of a system of solid tori of period one.** -/
theorem IsTubeSystem.exists_directedTube (h : IsTubeSystem σ) :
    ∃ (K : Knot.Link (𝓡 3) M n) (T : Knot.Tube K),
      (∀ i p, T i p = σ i (directedChange p)) ∧
      ∀ i p (v : ℝ × ℂ),
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p v : EuclideanSpace ℝ (Fin 3)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (directedChange p) (directedChange v) := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hper : ∀ i t w, σ i (directedChange (t + 2 * Real.pi, w)) =
      σ i (directedChange (t, w)) := fun i t w => by
    rw [directedChange_apply, directedChange_apply, mul_add, inv_mul_cancel₀ hπ]
    exact h.periodic i _ _
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (σ i ∘ directedChange) := fun i =>
    (h.isLocalDiffeomorph i).contMDiff.comp directedChange.toContinuousLinearMap.contMDiff
  have hinj : ∀ i p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (σ i ∘ directedChange) p) :=
    fun i p v w e => directedChange.injective <|
      ((h.isLocalDiffeomorph i _).mfderivToContinuousLinearEquiv (by simp)).injective
        ((h.mfderiv_directedChange i p v).symm.trans
          (e.trans (h.mfderiv_directedChange i p w)))
  have hinj' : ∀ i p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i ∘ directedChange) p) :=
    fun i p => by
      have := hinj i p
      rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
  have hne : ∀ i j (s t : ℝ) (w w' : ℂ),
      σ i (directedChange (s, w)) = σ j (directedChange (t, w')) →
      i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro i j s t w w' e
    obtain ⟨hij, hw, k, hk⟩ := h.eq_imp i j _ _ e
    simp only [directedChange_apply] at hw hk
    refine ⟨hij, (starRingEnd ℂ).injective
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by norm_num)) hw), -k, ?_⟩
    field_simp at hk
    push_cast
    linear_combination -hk
  let K : Knot.Link (𝓡 3) M n :=
    { toFun := fun i t => σ i (directedChange (t, 0))
      contMDiff' := fun i => (hsm i).comp (contMDiff_id.prodMk_space contMDiff_const)
      periodic' := fun i t => hper i t 0
      mfderiv_ne_zero' := fun i t e => by
        have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i ∘ directedChange) (t, 0) :=
          (hsm i).mdifferentiableAt (by simp)
        have hc : HasFDerivAt (fun s : ℝ => ((s, 0) : ℝ × ℂ))
            ((ContinuousLinearMap.id ℝ ℝ).prod 0) t :=
          (hasFDerivAt_id t).prodMk (hasFDerivAt_const 0 t)
        have h1 := congrArg (fun D => D (1 : ℝ))
          (mfderiv_comp t hd hc.differentiableAt.mdifferentiableAt)
        rw [show (σ i ∘ directedChange) ∘ (fun s : ℝ => ((s, 0) : ℝ × ℂ)) =
          fun s => σ i (directedChange (s, 0)) from rfl, e] at h1
        have h2 : ((1, 0) : ℝ × ℂ) = 0 := hinj' i (t, 0) <| by
          refine Eq.trans ?_ (h1.symm.trans (map_zero _).symm)
          simp [mfderiv_eq_fderiv, hc.fderiv]
          rfl
        exact one_ne_zero (congrArg Prod.fst h2)
      injective' := fun i j s t e => ⟨(hne i j s t 0 0 e).1, (hne i j s t 0 0 e).2.2⟩ }
  refine ⟨K, ⟨fun i p => σ i (directedChange p), fun i => ?_, hper, fun i p => hinj i p, ?_,
    fun i t => rfl⟩, fun i p => rfl, fun i p v => h.mfderiv_directedChange i p v⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hsm i
  · exact fun i j s t w w' e => hne i j s t w w' e

end Canon

end
