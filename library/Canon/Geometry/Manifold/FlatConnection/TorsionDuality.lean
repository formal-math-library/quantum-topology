import Canon.Geometry.Manifold.FlatConnection.ReidemeisterTorsion
import Canon.Geometry.Manifold.ChernSimons.Action

open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace ChernSimons.OrientedVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] {o : HQFT.ManifoldOrientation (𝓡 3) M}

def pairing03 (V : OrientedVolume M o) (B : LinearMap.BilinForm ℝ E)
    (α : M → EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] E)
    (β : M → EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] E) : ℝ :=
  (V.integral fun x u v z ↦ ((B (α x ![]) (β x ![u, v, z]) : ℝ) : ℂ)).re

def pairing12 (V : OrientedVolume M o) (B : LinearMap.BilinForm ℝ E)
    (α : M → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] E)
    (β : M → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] E) : ℝ :=
  (V.integral fun x u v z ↦ ((B (α x ![u]) (β x ![v, z]) - B (α x ![v]) (β x ![u, z]) +
    B (α x ![z]) (β x ![u, v]) : ℝ) : ℂ)).re

end ChernSimons.OrientedVolume

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M]
  {o : HQFT.ManifoldOrientation (𝓡 3) M}

abbrev halfLine (A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] GroupLieAlgebra I G) : Type _ :=
  Module.detLine ℝ (twistedCohomology I (𝓡 3) A 0) ⊗[ℝ]
    Module.Dual ℝ (Module.detLine ℝ (twistedCohomology I (𝓡 3) A 1))

abbrev dualLine (A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] GroupLieAlgebra I G) : Type _ :=
  halfLine I A ⊗[ℝ] halfLine I A

variable {I} (V : ChernSimons.OrientedVolume M o) (B : LinearMap.BilinForm ℝ E)

def IsPoincareDualForm (A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] GroupLieAlgebra I G)
    (τ : torsionLine I (𝓡 3) A) (ρ : dualLine I A) : Prop :=
  (∀ x y z, B (lieBracketL I G x y) z = -B y (lieBracketL I G x z)) ∧ B.IsSymm ∧
    B.Nondegenerate ∧
  ∃ (h : ∀ i, Module.Basis (Fin (Module.finrank ℝ (twistedCohomology I (𝓡 3) A i))) ℝ
      (twistedCohomology I (𝓡 3) A i))
    (rep : ∀ i, Fin (Module.finrank ℝ (twistedCohomology I (𝓡 3) A i)) →
      twistedCocycles I (𝓡 3) A i)
    (e₃ : Module.finrank ℝ (twistedCohomology I (𝓡 3) A 0) =
      Module.finrank ℝ (twistedCohomology I (𝓡 3) A 3))
    (e₂ : Module.finrank ℝ (twistedCohomology I (𝓡 3) A 1) =
      Module.finrank ℝ (twistedCohomology I (𝓡 3) A 2)),
    (∀ i a, (Submodule.Quotient.mk (rep i a) : twistedCohomology I (𝓡 3) A i) = h i a) ∧
    (∀ a b, V.pairing03 B (rep 0 a) (rep 3 (finCongr e₃ b)) = if a = b then 1 else 0) ∧
    (∀ a b, V.pairing12 B (rep 1 a) (rep 2 (finCongr e₂ b)) = if a = b then 1 else 0) ∧
    ∃ (c : ℝ) (f₁₃ : Module.Dual ℝ (⨂[ℝ] i : {i : Fin (Module.finrank ℝ
        (EuclideanSpace ℝ (Fin 3)) + 1) // ¬ Even (i : ℕ)},
        Module.detLine ℝ (twistedCohomology I (𝓡 3) A i.1)))
      (f₁ : Module.Dual ℝ (Module.detLine ℝ (twistedCohomology I (𝓡 3) A 1))),
      f₁₃ (⨂ₜ[ℝ] i, (exteriorPower.ιMulti ℝ _ (h i.1) :
        Module.detLine ℝ (twistedCohomology I (𝓡 3) A i.1))) = 1 ∧
      f₁ (exteriorPower.ιMulti ℝ _ (h 1)) = 1 ∧
      τ = c • (show torsionLine I (𝓡 3) A from
        (⨂ₜ[ℝ] i : {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1) // Even (i : ℕ)},
          (exteriorPower.ιMulti ℝ _ (h i.1) :
            Module.detLine ℝ (twistedCohomology I (𝓡 3) A i.1))) ⊗ₜ[ℝ] f₁₃) ∧
      ρ = c • (show dualLine I A from
        ((exteriorPower.ιMulti ℝ _ (h 0) :
          Module.detLine ℝ (twistedCohomology I (𝓡 3) A 0)) ⊗ₜ[ℝ] f₁) ⊗ₜ[ℝ]
        ((exteriorPower.ιMulti ℝ _ (h 0) :
          Module.detLine ℝ (twistedCohomology I (𝓡 3) A 0)) ⊗ₜ[ℝ] f₁))

variable [BoundarylessManifold (𝓡 3) M]

def IsTorsionSquareRoot (A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] GroupLieAlgebra I G)
    (σ : halfLine I A) : Prop :=
  ∃ (τ : torsionLine I (𝓡 3) A) (ρ : dualLine I A), IsReidemeisterTorsion I (𝓡 3) A τ ∧
    IsPoincareDualForm V B A τ ρ ∧ σ ⊗ₜ[ℝ] σ = ρ

def IsTorsionSqrtNumber (A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] GroupLieAlgebra I G)
    (v : Module.detLine ℝ (twistedCohomology I (𝓡 3) A 0)) (r : ℝ) : Prop :=
  Subsingleton (twistedCohomology I (𝓡 3) A 1) ∧ v ≠ 0 ∧ 0 < r ∧
    ∃ (σ : halfLine I A) (f₀ : Module.Dual ℝ (Module.detLine ℝ (twistedCohomology I (𝓡 3) A 1))),
      IsTorsionSquareRoot V B A σ ∧
      f₀ (exteriorPower.ιMulti ℝ _ 0 : Module.detLine ℝ (twistedCohomology I (𝓡 3) A 1)) = 1 ∧
      σ = r • (v ⊗ₜ[ℝ] f₀)

end LieGroup
