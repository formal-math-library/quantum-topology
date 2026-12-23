/-
Holomorphic discs in the first symmetric product of the torus between a meridian and a longitude.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.Lemmas.HeegaardFloer.TorusDisk
import Canon.Lemmas.HeegaardFloer.TorusModel
import Canon.Lemmas.HeegaardFloer.MaslovTransport

/-!
# Constant discs on the torus

For the complex structure of `Sym¹` of the torus of two angles, a holomorphic Whitney disc between
a meridian and a longitude is the constant disc at their crossing.

## Main results

* `FloerAnalysis.TorusDiscs.eq_const`: such a disc is constant.
-/

open scoped Manifold ContDiff

open Metric Set Complex HeegaardFloer

namespace FloerAnalysis.TorusDiscs

/-- **A holomorphic disc between a meridian and a longitude is constant.** -/
theorem eq_const (x₀ y₀ : ℝ) {x y : SymmetricProductSpace AngleTorus 1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hu : IsWhitneyDisk (torus (TorusModel.meridian (Circle.exp y₀)))
      (torus (TorusModel.longitude (Circle.exp x₀))) x y u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) u) :
    u = ContinuousMap.const _
      (SymmetricProductSpace.mk fun _ : Fin 1 =>
        AngleTorus.mk (Circle.exp x₀) (Circle.exp y₀)) := by
  let coordinate : C(SymmetricProductSpace AngleTorus 1, AngleTorus) :=
    ⟨fun x => TorusModel.symmDiffeomorph.symm x 0,
      (continuous_apply 0).comp TorusModel.symmDiffeomorph.symm.continuous⟩
  have coordinate_mk : ∀ p : Fin 1 → AngleTorus, coordinate (SymmetricProductSpace.mk p) = p 0 :=
    fun p => congrFun (TorusModel.symmDiffeomorph.symm_apply_apply p) 0
  have hc : ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) ω coordinate :=
    TorusModel.contMDiff_eval.comp TorusModel.symmDiffeomorph.symm.contMDiff
  have hr : ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) ∞ coordinate :=
    fun x => ⟨(hc x).1, ((hc x).2.restrict_scalars ℝ).of_le le_top⟩
  have hI : ∀ x (v : Fin 1 → ℂ),
      (show ℂ from mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) coordinate x (I • v)) =
        I * (show ℂ from mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) coordinate x v) := by
    intro x v
    have h := (hc.mdifferentiable (by simp) x).hasMFDerivAt
    set D : (Fin 1 → ℂ) →L[ℂ] ℂ := mfderiv 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) coordinate x
    have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) x coordinate) D
        (range 𝓘(ℂ, Fin 1 → ℂ)) (extChartAt 𝓘(ℂ, Fin 1 → ℂ) x x) := h.2
    have hR : HasMFDerivAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) coordinate x (D.restrictScalars ℝ) :=
      ⟨h.1, h2.restrictScalars ℝ⟩
    rw [hR.mfderiv]
    exact D.map_smul I v
  have hext : diskExtension (coordinate.comp u) = coordinate ∘ diskExtension u :=
    funext (MaslovTransport.diskExtension_comp _ u)
  have hol : IsHolomorphicDisk 𝓘(ℝ, ℂ)
      (fun (_ : ℝ) (p : AngleTorus) =>
        ((I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ))
      (coordinate.comp u) := by
    refine ⟨hext ▸ hr.comp_contMDiffOn hhol.1, fun z hz => ?_⟩
    rw [hext, mfderiv_comp z (hr.mdifferentiable (by simp) _)
      ((hhol.1.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))]
    exact (congrArg _ (hhol.2 z hz)).trans (hI _ _)
  have hα : ∀ q, q ∈ torus (TorusModel.meridian (Circle.exp y₀)) →
      coordinate q ∈ {p : AngleTorus | p.2 = Circle.exp y₀} := by
    rintro _ ⟨p, hp, rfl⟩
    rw [coordinate_mk]
    exact hp 0
  have hβ : ∀ q, q ∈ torus (TorusModel.longitude (Circle.exp x₀)) →
      coordinate q ∈ {p : AngleTorus | p.1 = Circle.exp x₀} := by
    rintro _ ⟨p, hp, rfl⟩
    rw [coordinate_mk]
    exact hp 0
  have hW : IsWhitneyDisk {p : AngleTorus | p.2 = Circle.exp y₀} {p | p.1 = Circle.exp x₀}
      (coordinate x) (coordinate y) (coordinate.comp u) := by
    obtain ⟨h1, h2, h3, h4⟩ := hu
    exact ⟨fun z hz => congrArg coordinate (h1 z hz), fun z hz => congrArg coordinate (h2 z hz),
      fun z hz hre => hα _ (h3 z hz hre), fun z hz hre => hβ _ (h4 z hz hre)⟩
  have hcc := TorusDisk.eq_const_of_isHolomorphicDisk (fun _ _ _ => rfl) hW hol
  ext z
  obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (u z)
  have h0 : coordinate (u z) = _ := DFunLike.congr_fun hcc z
  rw [ContinuousMap.const_apply, ← hp, coordinate_mk] at h0
  rw [ContinuousMap.const_apply, ← hp]
  refine congrArg SymmetricProductSpace.mk (funext fun i => ?_)
  rw [Subsingleton.elim i 0, h0]
  simp [AngleTorus.proj]

end FloerAnalysis.TorusDiscs
