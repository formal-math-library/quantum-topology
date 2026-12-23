import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPoints

/-!
# Geometric fixed points of orthogonal spectra

The functor `OrthogonalSpectrum.fixedPointFunctor` satisfies the conditions of
`OrthogonalSpectrum.GeometricFixedPoints`.
-/

open CategoryTheory OrthogonalSpectrum

noncomputable section

universe u v

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPoints

variable (G : Type v) [Group G] [Finite G]

/-- The geometric fixed points of Nikolaus–Scholze, Definition II.2.3(ii), for any finite group
`G`: `(Φ^G X)ₙ = X(ℝⁿ ⊗ ρG)^G` on the nose (each level identification is the identity). -/
def geometricFixedPoints : OrthogonalSpectrum.GeometricFixedPoints.{u} G where
  functor := fixedPointFunctor G
  level _ _ := Homeomorph.refl _
  level_base _ _ := rfl
  level_act _ _ _ _ := rfl
  level_σ _ _ _ _ _ _ _ := rfl
  level_map _ _ _ := rfl

/-- The geometric fixed points `Φ^{C₂} : C₂Sp^O ⥤ Sp^O` of Nikolaus–Scholze, Definition II.2.3(ii),
at `G = C₂` (`Multiplicative (ZMod 2)`): `(Φ^{C₂} X)ₙ = X(ℝⁿ ⊗ ρC₂)^{C₂}`, built outright. -/
def geomFixedPointsC2 :
    OrthogonalSpectrum.GeometricFixedPoints.{0} (Multiplicative (ZMod 2)) :=
  geometricFixedPoints _

/-- The classical geometric fixed points `Φ^{C_p} : C_pSp^O ⥤ TSp^O` with trivial `T`-action
(Nikolaus–Scholze, Construction III.6.5), `C_p = μ_p ⊆ ℂˣ`: the source functor of a classical
comparison `Φ^{C_p} ⟶ Φ^{C_p}_{U,lax}`, built from `geometricFixedPoints`. -/
def classicalGeomFixedPointsCircle (p : ℕ) [Fact p.Prime] :
    GSpectrum.{u} (pruferLevel p 1) ⥤ CircleSpectrum.{u} :=
  (geometricFixedPoints (pruferLevel p 1)).functor ⋙ trivialCircle

end HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPoints
