/-
Strong flattenings of the ideal triangulations of a hyperbolic manifold.
-/
import Canon.FiniteTypeFoundations.ComplexVolume.Proofs.Unordered.LiftValue
import Canon.Hyperbolic.BlochInvariant.Proofs.Cusps
import Canon.Lemmas.FiniteTypeFoundations.RefinedBlochInvariant.Independence
import Canon.Lemmas.FurtherNotions.UnorderedGluing.ShapedLifts

/-!
# Strong flattenings of ideal triangulations

Every ideal triangulation of an oriented hyperbolic manifold of finite volume has a strong
flattening, and its sum of dilogarithms is that of an ordered triangulation up to a multiple of a
sixth of the square of `π`.

## Main results

* `FurtherNotions.ShapedTriangulation.exists_isStrongFlattening`
* `FurtherNotions.ShapedTriangulation.sum_eq`
-/

noncomputable section

open Hyperbolic FiniteTypeFoundations FurtherNotions.UnorderedGluing
open scoped Manifold

namespace FurtherNotions.ShapedTriangulation

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : CompleteStructure M} {x : M}
  {ρ : FundamentalGroup M x →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- **Every ideal triangulation has a strong flattening.** -/
theorem exists_isStrongFlattening (K : ShapedTriangulation.{u, v} o ρ) (hρ : S.IsHolonomy ρ)
    (hS : S.IsPositive o) (hvol : S.volume < ⊤) : ∃ F, IsStrongFlattening K.tri K.shape F := by
  obtain ⟨str, q, hL, hq, hz, -⟩ := K.exists_isLifted hρ hS
  have hΓ : (S.transport K.homeo).IsOriented := hS.isOriented
  obtain ⟨k, m, l, g, a, b, h⟩ := CompleteStructure.exists_isCuspCoordinates hΓ hvol
  exact hL.exists_isStrongFlattening K.isOrientedIdeal hq hΓ h hz

/-- **The dilogarithm sum of an ideal triangulation** is that of an ordered one, up to a multiple of
a sixth of `π²`. -/
theorem sum_eq (K : ShapedTriangulation.{u, v} o ρ) (hρ : S.IsHolonomy ρ) (hS : S.IsPositive o)
    (hvol : S.volume < ⊤) {F : K.tri.Tet → FlattenedBloch.Flattening}
    (hF : IsStrongFlattening K.tri K.shape F)
    {R : DegreeOneTriangulation S.Γ} {F₀ : Fin R.gluing.numTet → FlattenedBloch.Flattening}
    (hz₀ : ∀ t, (F₀ t).z = R.idealization.shape t)
    (hF₀ : FlattenedBloch.IsStrongFlattening R.gluing R.sign F₀) :
    toSixths (∑ t, extendedRogers (F t)) =
      toSixths (∑ t, R.sign t • extendedRogers (F₀ t)) := by
  obtain ⟨str, q, hL, hq, hz, hdeg⟩ := K.exists_isLifted hρ hS
  have hΓ : (S.transport K.homeo).IsOriented := hS.isOriented
  obtain ⟨k, m, l, g, a, b, h⟩ := CompleteStructure.exists_isCuspCoordinates hΓ hvol
  obtain ⟨φ, I, hφ, hI⟩ :=
    DegreeOneTriangulation.exists_hasDegreeOne (S := S.transport K.homeo) hΓ h hvol hz₀ hF₀
  simp only [map_sum, map_zsmul]
  exact hL.sum_eq K.isOrientedIdeal hq hΓ h hz hdeg hF hφ I hI hF₀

end FurtherNotions.ShapedTriangulation

end
