/-
The equation of a strip in finitely many directions of a family of paths.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.Proofs.NullSingular

/-!
# The derivative of the equation in the parameters

For a smooth family of paths over a normed space the parameters are restricted to those of the form
`c + L t`, with `t` in a space of finite dimension.  The derivative of the equation in the
parameters is linear in the direction.

## Main results

* `FloerAnalysis.GenericCurves.exists_parameterDerivative`: the derivative in all directions.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis.TR FarFloer

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {D : Based.BasedDiagram} {A : Based.AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {x y : SymmetricProductSpace D.Surface D.d}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {G : P → A.PathsOf}

/-- The equation of the paths with parameters `c + L t`. -/
theorem isStripCoeff_comp
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x y Φ Ψ V W ρ R)
    (hU : IsOpen U)
    (hG : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun b : P × (ℝ × (Fin D.d → ℂ)) => coefficients (G b.1).1 x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)))
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (c : P) (L : Q →L[ℝ] P) :
    IsStripCoeff ((fun t => c + L t) ⁻¹' U) ρ (R + 1) (chartLead Φ fun t => (G (c + L t)).1)
      (chartZero Φ fun t => (G (c + L t)).1) := by
  have hτ : ContDiff ℝ ∞ fun t : Q => c + L t := by fun_prop
  refine Based.TR.isStripCoeff_of_paths h (hU.preimage hτ.continuous) (fun t => G (c + L t))
    fun x₀ => ?_
  have h1 := (hG x₀).comp (s := ((fun t => c + L t) ⁻¹' U) ×ˢ
    (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target))
      ((hτ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun b hb => ⟨hb.1, hb.2⟩
  exact h1

/-- The derivative in the section of the equation in finitely many directions. -/
theorem fderiv_stripMap_comp (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x y Φ Ψ V W ρ R)
    (hU : IsOpen U)
    (hG : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun b : P × (ℝ × (Fin D.d → ℂ)) => coefficients (G b.1).1 x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)))
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] (c : P)
    (L : Q →L[ℝ] P) {z : Q × StripSections D.d p}
    (hz : z ∈ stripDomain ((fun t => c + L t) ⁻¹' U) ρ) :
    DifferentiableAt ℝ (stripMap (chartLead Φ fun t => (G (c + L t)).1)
      (chartZero Φ fun t => (G (c + L t)).1)) z ∧
      (fderiv ℝ (stripMap (chartLead Φ fun t => (G (c + L t)).1)
        (chartZero Φ fun t => (G (c + L t)).1)) z).comp (ContinuousLinearMap.inr ℝ Q _) =
          linearisation Φ (G (c + L z.1)).1 z.2 := by
  have hs := isStripCoeff_comp h hU hG c L
  have h1 := ((contDiffOn_stripMap (p := p) hp hp' hs).contDiffAt
    ((isOpen_stripDomain hp hp' hs.isOpen ρ).mem_nhds hz)).differentiableAt (by simp)
  refine ⟨h1, fderiv_slice Φ (fun t => (G (c + L t)).1) z.1 z.2 h1 ?_⟩
  exact ((contDiffOn_stripMap hp hp' (Based.TR.isStripCoeff_const h _ _)).contDiffAt
    ((isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds
      (x := ((0 : EuclideanSpace ℝ (Fin 0)), z.2)) ⟨mem_univ _, hz.2⟩)).differentiableAt (by simp)

/-- **The derivative in the parameters** is linear in the direction. -/
theorem exists_parameterDerivative (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x y Φ Ψ V W ρ R)
    (hU : IsOpen U)
    (hG : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun b : P × (ℝ × (Fin D.d → ℂ)) => coefficients (G b.1).1 x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)))
    {c : P} (hc : c ∈ U) {ξ : StripSections D.d p} (hξ : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r) :
    ∃ K : P →ₗ[ℝ] Lp (Fin D.d → ℂ) p (volume.restrict strip),
      (∀ e η, fderiv ℝ (stripMap (chartLead Φ fun s : ℝ => (G (c + s • e)).1)
        (chartZero Φ fun s : ℝ => (G (c + s • e)).1)) (0, ξ) (1, η) =
          K e + linearisation Φ (G c).1 ξ η) ∧
      ∀ {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
        (L : Q →L[ℝ] P) (a : Q) (η : StripSections D.d p),
        fderiv ℝ (stripMap (chartLead Φ fun t => (G (c + L t)).1)
          (chartZero Φ fun t => (G (c + L t)).1)) (0, ξ) (a, η) =
            K (L a) + linearisation Φ (G c).1 ξ η := by
  have hfd : ∀ {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
      (L : Q →L[ℝ] P), _ := fun {Q} _ _ _ L =>
    fderiv_stripMap_comp hp hp' h hU hG c L (z := ((0 : Q), ξ)) ⟨by simpa using hc, hξ⟩
  let κ : P → Lp (Fin D.d → ℂ) p (volume.restrict strip) := fun e =>
    fderiv ℝ (stripMap (chartLead Φ fun s : ℝ => (G (c + s • e)).1)
      (chartZero Φ fun s : ℝ => (G (c + s • e)).1)) (0, ξ) (1, 0)
  have key : ∀ {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
      (L : Q →L[ℝ] P) (a : Q), fderiv ℝ (stripMap (p := p) (chartLead Φ fun t => (G (c + L t)).1)
        (chartZero Φ fun t => (G (c + L t)).1)) (0, ξ) (a, 0) = κ (L a) := fun {Q} _ _ _ L a => by
    have h1 := fderiv_stripMap_comp_linear Φ (K := fun s : ℝ => (G (c + s • L a)).1)
      (ContinuousLinearMap.toSpanSingleton ℝ a) (fun s => by simp) (hfd L).1
    simp [κ, h1]
  let K : P →ₗ[ℝ] Lp (Fin D.d → ℂ) p (volume.restrict strip) :=
    { toFun := κ
      map_add' := fun e e' => by
        let L : ℝ × ℝ →L[ℝ] P := (ContinuousLinearMap.toSpanSingleton ℝ e).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ e')
        have h1 := key L (1, 1)
        have h2 : (((1, 1) : ℝ × ℝ), (0 : StripSections D.d p)) = ((1, 0), 0) + ((0, 1), 0) := by
          simp
        rw [h2, map_add, key, key] at h1
        simpa [L] using h1.symm
      map_smul' := fun r e => by
        have h1 := key (ContinuousLinearMap.toSpanSingleton ℝ e) r
        have h2 : (r, (0 : StripSections D.d p)) = r • (1, 0) := by simp
        rw [h2, map_smul, key] at h1
        simpa using h1.symm }
  have hall : ∀ {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
      (L : Q →L[ℝ] P) (a : Q) (η : StripSections D.d p),
      fderiv ℝ (stripMap (chartLead Φ fun t => (G (c + L t)).1)
        (chartZero Φ fun t => (G (c + L t)).1)) (0, ξ) (a, η) =
          K (L a) + linearisation Φ (G c).1 ξ η := fun {Q} _ _ _ L a η => by
    have h1 : (a, η) = (a, (0 : StripSections D.d p)) + (0, η) := by simp
    have h2 := DFunLike.congr_fun (hfd L).2 η
    rw [map_zero, add_zero] at h2
    rw [h1, map_add, key, ← h2]
    rfl
  exact ⟨K, fun e η => by simpa using hall (.toSpanSingleton ℝ e) 1 η, hall⟩

end FloerAnalysis.GenericCurves
