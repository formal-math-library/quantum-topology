/-
Open tubes with their radius multiplied by a positive number.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube

/-!
# Tubes of another radius

A surgery gluing along open tubes is one along the tubes read at a positive multiple of the
radius, with the same exterior and the new solid tori read at the same multiple.

## Main results

* `CGP.isSurgeryGluing_radius`, `CGP.fderiv_tube_radius`
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function Canon

namespace CGP

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {c : ℝ}

/-- Reading at another radius is a local diffeomorphism of the open solid torus. -/
theorem isLocalDiffeomorph_radius (hc : c ≠ 0) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ fun q : ℝ × ℂ => (q.1, c • q.2) := fun p =>
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc))).toDiffeomorph.isLocalDiffeomorph p

/-- The derivative of a tube read at another radius. -/
theorem fderiv_tube_radius (h : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) (p v : ℝ × ℂ) :
    fderiv ℝ (fun q : ℝ × ℂ => τ i (q.1, c • q.2)) p v =
      fderiv ℝ (τ i) (p.1, c • p.2) (v.1, c • v.2) := by
  have hs : HasFDerivAt (fun q : ℝ × ℂ => (q.1, c • q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
  exact congrArg (fun T => T v)
    ((((h.smooth i).differentiable (by simp)) _).hasFDerivAt.comp p hs).fderiv

/-- Tubes read at another radius are tubes. -/
theorem isOpenTubeFamily_radius (h : L.IsOpenTubeFamily τ) (hc : c ≠ 0) :
    L.IsOpenTubeFamily fun i p => τ i (p.1, c • p.2) where
  smooth i := (h.smooth i).comp (contDiff_fst.prodMk (contDiff_snd.const_smul c))
  periodic i t z := h.periodic i t _
  deriv_bijective i p := by
    have e : Bijective fun v : ℝ × ℂ => (v.1, c • v.2) :=
      Prod.map_bijective.2 ⟨bijective_id, MulAction.bijective (Units.mk0 c hc)⟩
    rw [show ⇑(fderiv ℝ (fun q : ℝ × ℂ => τ i (q.1, c • q.2)) p) =
        fderiv ℝ (τ i) (p.1, c • p.2) ∘ fun v : ℝ × ℂ => (v.1, c • v.2) from
      funext (fderiv_tube_radius h i p)]
    exact (h.deriv_bijective i _).comp e
  eq_imp i j p q e := by
    obtain ⟨h1, h2, h3⟩ := h.eq_imp _ _ _ _ e
    exact ⟨h1, smul_right_injective ℂ hc h2, h3⟩
  core i t := by simp [h.core]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- A surgery gluing read at another radius. -/
theorem isSurgeryGluing_radius (g : L.IsSurgeryGluing o τ ψ σ) (hc : 0 < c) :
    L.IsSurgeryGluing o (fun i p => τ i (p.1, c • p.2)) ψ fun i p => σ i (p.1, c • p.2) where
  tubes := isOpenTubeFamily_radius g.tubes hc.ne'
  exterior_localDiffeomorph := g.exterior_localDiffeomorph
  exterior_injective := g.exterior_injective
  exterior_oriented := g.exterior_oriented
  solid_localDiffeomorph i p :=
    (isLocalDiffeomorph_radius hc.ne' p).comp (hg := g.solid_localDiffeomorph i _)
  solid_periodic i t z := g.solid_periodic i t _
  gluing i t u r hr := by
    simpa [Complex.real_smul, mul_assoc] using g.gluing i t u _ (mul_pos hc hr)
  core_eq_imp i j s t e := g.core_eq_imp i j s t (by simpa using e)
  core_notMem i t := by simpa using g.core_notMem i t
  cover x := by simpa using g.cover x

end CGP
