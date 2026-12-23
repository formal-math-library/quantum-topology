import Canon.Lemmas.ClassicalLanglands.CurveBridge.Omega
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.CurveDuality
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.TwistedDuality

/-!
# The duality of determinants of cohomology on a curve

On a smooth projective connected curve over an algebraically closed field of characteristic zero
the residue duality of functions and forms on a two-chart cover extends to the boxes over every
base, so `D(E) ≅ D(E^∨ ⊗ ω)` naturally, with `ω` the canonical bundle.

## Main statements

* `AlgebraicGeometry.DetCohomology.exists_isNaturalDuality`.
-/

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace
open ClassicalLanglands.Picard ClassicalLanglands.CurveBridge
open ClassicalLanglands.DetCohomology.Lattice

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The canonical bundle of a smooth curve is a vector bundle. -/
theorem Scheme.isVectorBundle_canonicalBundle [IsSmoothProjectiveCurve f] :
    (Scheme.canonicalBundle f).IsVectorBundle :=
  Scheme.Modules.isVectorBundle_of_frames (hasFrames_canonicalBundle f)

namespace DetCohomology

variable [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve f]

/-- The residue functional on a two-chart cover extends to the boxes over every base. -/
theorem exists_isBoxForm (C : TwoChartCover f) :
    ∃ (u : Γ(X, C.U₀ ⊓ C.U₁)ˣ) (ρ : Γ(Scheme.canonicalBundle f, C.U₀ ⊓ C.U₁) → k),
      (u : Γ(X, C.U₀ ⊓ C.U₁)) = X.presheaf.map (homOfLE inf_le_left).op C.t ∧
        IsBoxForm u (Scheme.canonicalBundle f) ρ := by
  let _ : ∀ U : X.Opens, Algebra k Γ(X, U) := fun U => (constants f U).toAlgebra
  let _ : ∀ U : X.Opens, Module k Γ(Scheme.canonicalBundle f, U) := fun U =>
    Module.compHom _ (constants f U)
  have _ : ∀ U : X.Opens, IsScalarTower k Γ(X, U) Γ(Scheme.canonicalBundle f, U) := fun U =>
    .of_algebraMap_smul fun _ _ => rfl
  have := (Scheme.isVectorBundle_canonicalBundle f).isQuasicoherent
  obtain ⟨v, i₀, i₁, w₀, w₁, P₀, hv, hi₀, hi₁, hw₀, hw₁, hP₀, ⟨n, F, hF⟩, ⟨n₁, F₁, hF₁⟩⟩ :=
    ClassicalLanglands.DetCohomology.exists_curveDuality C
  refine ⟨v, fun w => P₀.B 1 w, hv, fun S V => ?_⟩
  obtain ⟨P, hP, hρ⟩ := exists_boxDuality (Scheme.canonicalBundle f) (fun U => rfl)
    C.isAffineOpen₀ C.isAffineOpen₁ (C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t) V.2 v hi₀ hi₁
    hw₀ hw₁ P₀ hP₀ hF hF₁
  refine ⟨P, hP, fun w => ?_⟩
  have := hρ 1 w
  rwa [map_one] at this

/-- **Duality for determinants of cohomology.** -/
theorem exists_isNaturalDuality : ∃ ν, IsNaturalDuality f (Scheme.canonicalBundle f) ν := by
  have := ClassicalLanglands.CurveBridge.isIntegral f
  obtain ⟨C⟩ := nonempty_twoChartCover f
  obtain ⟨u, ρ, hu, hρ⟩ := exists_isBoxForm f C
  exact exists_isNaturalDuality_of_isBoxForm hu hρ (Scheme.isVectorBundle_canonicalBundle f)

end DetCohomology

end AlgebraicGeometry

end
