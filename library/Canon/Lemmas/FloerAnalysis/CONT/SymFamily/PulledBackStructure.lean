/-
The complex structure of a symmetric product pulled back by a diffeomorphism, in a chart.
-/
import Canon.Lemmas.FloerAnalysis.CONT.StructureFamily

/-!
# The coefficients of a pulled back complex structure

For a diffeomorphism `Φ : X → X'` of complex manifolds as real manifolds and holomorphic
coordinates `c` on `X'`, the coefficients in a chart of `X` of the pullback of multiplication by
`i` are multiplication by `i` conjugated by the derivative of `c ∘ Φ` in that chart.

## Main results

* `FloerAnalysis.injective_fderiv_comp_extChartAt_symm`: that derivative is injective.
* `FloerAnalysis.coefficients_pullbackPath_complexStructurePath`: the formula.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport Set Filter
  Function

namespace FloerAnalysis

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']
  {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'} {c : X' → Fin d → ℂ} {x₀ : X}
  {y : Fin d → ℂ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- The derivative of `c ∘ Φ` in a chart is composed of the derivatives. -/
theorem fderiv_comp_extChartAt_symm_apply
    (hy : y ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)
    (hc : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) c
      (Φ ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y))) (v : Fin d → ℂ) :
    fderiv ℝ (fun y => c (Φ ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y))) y v =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) c (Φ ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y))
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y)
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
            (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y v)) := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have h1 : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy)).mdifferentiableAt (by simp)
  have hD := hasMFDerivAt_iff_hasFDerivAt.1
    ((hc.hasMFDerivAt.comp ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y)
      (((Φ.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt)).comp y h1.hasMFDerivAt)
  set σ : (Fin d → ℂ) → X := ⇑(extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm with hσ
  let L₁ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) c (Φ (σ y))
  let L₂ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ (σ y)
  let L₃ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) σ y
  have hD' : HasFDerivAt (fun y => c (Φ (σ y))) (L₁.comp (L₂.comp L₃)) y := hD
  rw [hD'.fderiv]
  rfl

/-- The derivative of `c ∘ Φ` in a chart, for `c` a differentiable map with a differentiable
left inverse, is injective. -/
theorem injective_fderiv_comp_extChartAt_symm {p : (Fin d → ℂ) → X'}
    (hy : y ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)
    (hc : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) c
      (Φ ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y)))
    (hp : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) p
      (c (Φ ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y))))
    (hpc : ∀ᶠ z in 𝓝 (Φ ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y)), p (c z) = z) :
    Injective (fderiv ℝ (fun y => c (Φ ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y))) y) := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have h1 : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy)).mdifferentiableAt (by simp)
  set x := (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y with hx
  have hΦ : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x :=
    (Φ.contMDiff x).mdifferentiableAt (by simp)
  have hcinj : Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) c (Φ x)) := by
    have h := mfderiv_comp (Φ x) hp hc
    have hpc' : (p ∘ c) =ᶠ[𝓝 (Φ x)] id := hpc
    rw [hpc'.mfderiv_eq, mfderiv_id] at h
    intro v w hvw
    exact (ContinuousLinearMap.ext_iff.1 h v).trans ((congrArg
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) p (c (Φ x))) hvw).trans
      (ContinuousLinearMap.ext_iff.1 h w).symm)
  have hsinj : Injective
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y) := by
    have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, Fin d → ℂ)) hy
    rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ, ← hx] at h
    intro v w hvw
    exact (ContinuousLinearMap.ext_iff.1 h v).symm.trans ((congrArg
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀) x) hvw).trans
      (ContinuousLinearMap.ext_iff.1 h w))
  intro v w hvw
  rw [fderiv_comp_extChartAt_symm_apply hy hc, fderiv_comp_extChartAt_symm_apply hy hc] at hvw
  exact hsinj (ModuliTransport.mfderiv_injective Φ x (hcinj hvw))

/-- **The coefficients of a pulled back complex structure.** -/
theorem coefficients_pullbackPath_complexStructurePath {S S' : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] [Nonempty S']
    {Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d} {c : SymmetricProductSpace S' d → Fin d → ℂ}
    {x₀ : SymmetricProductSpace S d} (hy : y ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)
    (hc : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) c
      (Φ ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y)))
    (hcR : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) c
      (Φ ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y)))
    (hinj : Injective (fderiv ℝ (fun y => c (Φ ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y))) y))
    (s : ℝ) :
    coefficients (pullbackPath Φ (complexStructurePath (SymmetricProductSpace S' d))) x₀ (s, y) =
      (fderiv ℝ (fun y => c (Φ ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y))) y).inverse.comp
        (((Complex.I • ContinuousLinearMap.id ℂ (Fin d → ℂ)).restrictScalars ℝ).comp
          (fderiv ℝ (fun y => c (Φ ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y))) y)) := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set x := (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y with hx
  set A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fderiv ℝ (fun y => c (Φ ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y))) y with hA
  obtain ⟨L, hL⟩ : ∃ L : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ),
      (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = A :=
    ⟨(LinearEquiv.ofInjectiveEndo (A : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ))
      hinj).toContinuousLinearEquiv, by ext v; rfl⟩
  have hA' : ∀ v, A v = mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) c (Φ x)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y v)) :=
    fderiv_comp_extChartAt_symm_apply hy hcR
  have hBA := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓘(ℝ, Fin d → ℂ)) hy
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ, ← hx] at hBA
  rw [← hL, ContinuousLinearMap.inverse_equiv]
  refine ContinuousLinearMap.ext fun v => ?_
  refine L.injective ((DFunLike.congr_fun hL _).trans ((hA' _).trans ?_))
  refine ((congrArg (fun u => mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) c (Φ x)
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x u))
      (ContinuousLinearMap.ext_iff.1 hBA _)).trans ?_)
  refine ((congrArg (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) c (Φ x))
    (intertwines_pullbackPath Φ (complexStructurePath (SymmetricProductSpace S' d)) s x
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y v))).trans
    ((mfderiv_real_smul_I hc _).trans ?_))
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  refine Eq.trans ?_ (L.apply_symm_apply _).symm
  exact congrArg ((Complex.I • ContinuousLinearMap.id ℂ (Fin d → ℂ)).restrictScalars ℝ)
    ((hA' v).symm.trans (DFunLike.congr_fun hL v).symm)

end FloerAnalysis
