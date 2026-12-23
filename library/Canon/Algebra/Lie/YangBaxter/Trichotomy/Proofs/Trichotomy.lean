/-
The trichotomy of Belavin and Drinfeld.
-/
import Canon.Algebra.Lie.YangBaxter.Trichotomy.Statements
import Canon.Lemmas.Lie.SpectralYangBaxter.Equivalence
import Canon.Lemmas.Lie.SpectralYangBaxter.OfTensor
import Canon.Lemmas.Lie.SpectralYangBaxter.Translates

/-!
# The trichotomy of Belavin and Drinfeld

A nondegenerate solution near the origin extends to the plane.  Its poles form a discrete group of
quasi-periods: with two periods independent over the reals it is elliptic, and otherwise a gauge
step leads from it to a rational function or to a rational function of an exponential.

## Main results

* `LieAlgebra.belavinDrinfeld_trichotomy_proved`: the theorem.
-/

noncomputable section

open TensorProduct Module Filter Topology Set

namespace LieAlgebra

section

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

/-- A quasi-period of the contraction is one of the tensor. -/
theorem contractCLM_symm_add_quasiPeriod {G : ℂ → g →L[ℂ] g} {A : g ≃ₗ⁅ℂ⁆ g} {w : ℂ}
    (hA : ∀ z η, G (z + w) η = A (G z η)) (u : ℂ) :
    (contractCLM g).symm (G (u + w)) =
      LinearMap.rTensor g (A : g →ₗ[ℂ] g) ((contractCLM g).symm (G u)) := by
  refine (contractCLM g).injective (ContinuousLinearMap.ext fun η => ?_)
  rw [LinearEquiv.apply_symm_apply, hA, contractCLM_apply, killingContract_rTensor,
    LinearMap.comp_apply, ← contractCLM_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- A solution near the origin extends to the plane, and either it has two quasi-periods that are
independent over the reals or a gauge step leads from it to a rational function of `u` or of an
exponential. -/
theorem exists_extension_trichotomy {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (h0 : (0 : ℂ) ∈ U) (r : ℂ → g ⊗[ℂ] g) (hr : IsDifferenceYangBaxterSolution r U)
    (hnd : IsNondegenerateOn r U) :
    ∃ R : ℂ → g ⊗[ℂ] g, IsMeromorphicMapOn R univ ∧ r =ᶠ[codiscreteWithin U] R ∧
      ((∃ (ω₁ ω₂ : ℂ) (A₁ A₂ : g ≃ₗ⁅ℂ⁆ g), LinearIndependent ℝ ![ω₁, ω₂] ∧
          (fun u => R (u + ω₁)) =ᶠ[codiscrete ℂ]
            (fun u => LinearMap.rTensor g (A₁ : g →ₗ[ℂ] g) (R u)) ∧
          (fun u => R (u + ω₂)) =ᶠ[codiscrete ℂ]
            (fun u => LinearMap.rTensor g (A₂ : g →ₗ[ℂ] g) (R u))) ∨
        (∃ (k : ℂ) (f : ℂ → g ⊗[ℂ] g), k ≠ 0 ∧ IsRationalMap f ∧
          IsGaugeStep R fun u => f (Complex.exp (k * u))) ∨
        ∃ f : ℂ → g ⊗[ℂ] g, IsRationalMap f ∧ IsGaugeStep R f) := by
  obtain ⟨G, hG, hN, hRG⟩ :=
    (isSolutionOn_contractCLM hU hUc.isPreconnected h0 hr hnd).exists_extension hUc
  refine ⟨fun u => (contractCLM g).symm (G u), fun φ u _ => ?_, hRG.mono fun u hu => ?_, ?_⟩
  · let L : (g →L[ℂ] g) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap (φ ∘ₗ (contractCLM g).symm.toLinearMap)
    exact ((hG.meromorphic u (mem_univ u)).continuousLinearMap_apply L).congr
      (Eventually.of_forall fun z => by simp [L])
  · simp only [← hu, LinearEquiv.symm_apply_apply]
  rcases hG.quasiPeriods_dichotomy hN with ⟨ω₁, ω₂, hω, hω₁, hω₂⟩ | ⟨ω, hω⟩
  · obtain ⟨A₁, hA₁⟩ := mem_quasiPeriods.1 hω₁
    obtain ⟨A₂, hA₂⟩ := mem_quasiPeriods.1 hω₂
    exact Or.inl ⟨ω₁, ω₂, A₁, A₂, hω,
      Eventually.of_forall (contractCLM_symm_add_quasiPeriod hA₁),
      Eventually.of_forall (contractCLM_symm_add_quasiPeriod hA₂)⟩
  obtain ⟨k, H, a, hz, -, hHG, ha, hk₀, hk₁⟩ := hG.exists_normalForm_of_cyclic hN hω
  by_cases hk : k = 0
  · obtain ⟨P, hP⟩ := hk₀ hk
    exact Or.inr (Or.inr (hG.exists_isGaugeStep_rational hz hHG ha hk P hP))
  · obtain ⟨n, hn, P, hP⟩ := hk₁ hk
    exact Or.inr (Or.inl (hG.exists_isGaugeStep_exp hz hHG ha hk hn P hP))

end

attribute [local instance 2000] NormedSpace.complexToReal NormedField.toNormedSpace in
/-- The trichotomy of Belavin and Drinfeld: a nondegenerate solution of the classical Yang–Baxter
equation near the origin extends meromorphically to the plane, and there it is elliptic, or one
gauge step leads from it to a rational function of an exponential, or one leads to a rational
function.

Route: departure from the cited paper, which proves it from the cubic curve of a solution: this
follows the original proof of Belavin and Drinfeld (1982). So the curve with its sheaf of Lie
algebras, the multipliers, the sheaves over elliptic curves (triangle equations), the twisted loop
algebras and the Taylor series of the geometric r-matrix are not needed. The simple pole with scalar
residue, unitarity, the extension to the plane and the discrete group of poles with quasi-periods
are theirs (`IsSolutionOn.exists_residue`, `IsSolutionOn.killingAdjoint_neg`,
`IsSolutionOn.exists_extension`, `IsSolutionOn.quasiPeriods_dichotomy`). For at most one period the
trace invariants, few of bounded pole order (`IsSolutionOn.exists_dependence`), identify the poles
with the zeros of a degenerate sine (`IsSolutionOn.exists_degenerateSine`) and bound the product of
two translates (`IsSolutionOn.exists_killingForm_translate_eq`). Unlike in their proof, the
quasi-polynomial form comes from this addition formula (`IsSolutionOn.finiteDimensional_translates`)
and the element `a` from a derivation of quasi-polynomials that kills the sine
(`IsSolutionOn.exists_normalForm`). -/
theorem belavinDrinfeld_trichotomy_proved {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsSimple ℂ g] {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (h0 : (0 : ℂ) ∈ U) (r : ℂ → g ⊗[ℂ] g) (hr : IsDifferenceYangBaxterSolution r U)
    (hnd : IsNondegenerateOn r U) :
    ∃ R : ℂ → g ⊗[ℂ] g, IsMeromorphicMapOn R univ ∧ r =ᶠ[codiscreteWithin U] R ∧
      ((∃ (ω₁ ω₂ : ℂ) (A₁ A₂ : g ≃ₗ⁅ℂ⁆ g), LinearIndependent ℝ ![ω₁, ω₂] ∧
          (fun u => R (u + ω₁)) =ᶠ[codiscrete ℂ]
            (fun u => LinearMap.rTensor g (A₁ : g →ₗ[ℂ] g) (R u)) ∧
          (fun u => R (u + ω₂)) =ᶠ[codiscrete ℂ]
            (fun u => LinearMap.rTensor g (A₂ : g →ₗ[ℂ] g) (R u))) ∨
        (∃ (k : ℂ) (f : ℂ → g ⊗[ℂ] g), k ≠ 0 ∧ IsRationalMap f ∧
          IsGaugeStep R fun u => f (Complex.exp (k * u))) ∨
        ∃ f : ℂ → g ⊗[ℂ] g, IsRationalMap f ∧ IsGaugeStep R f) :=
  exists_extension_trichotomy hU hUc h0 r hr hnd

end LieAlgebra
