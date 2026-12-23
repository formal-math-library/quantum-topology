/-
The operators of framed links determine the curve operators of a surface.
-/
import Canon.Lemmas.ComparisonTheorems.QuantumRepresentation.Action
import Canon.Lemmas.FurtherNotions.QuantumAction.LinkOperator
import Canon.Lemmas.Skein.ModuleLift
import Canon.WRT.QuantumRepresentation.TheoryAction

/-!
# Framed links determine the curve operators

Every 3-manifold with a framed link can be glued to a bordism with a framed link, so the linear map
of such a bordism is unique.  As the framed links span the skein algebra of a surface, there is at
most one representation of this algebra in which they act by their linear maps.

## Main result

* `ComparisonTheorems.QuantumRepresentation.isCurveOperator_iff`: such a representation gives the curve
  operators.
-/

open scoped Manifold ContDiff
open BordismB Skein WRT FurtherNotions.QuantumAction

namespace ComparisonTheorems.QuantumRepresentation

variable {p : ℕ} {A : ℂˣ}

/-- The linear map of a bordism with a framed link `K` is unique. -/
theorem isLinkedOperator_unique {S S' : ExtendedSurface} {C : ExtendedBordismB S S'}
    {N : Set C.toBordismB.carrier} {U U' : StateSpace p A S →ₗ[ℂ] StateSpace p A S'}
    (h : IsLinkedOperator (StateSpace.mk p A) C N U)
    (h' : IsLinkedOperator (StateSpace.mk p A) C N U')
    (K : FramedLink (𝓡∂ (2 + 1)) C.toBordismB.carrier) (hK : (K : Set C.toBordismB.carrier) = N) :
    U = U' := by
  subst hK
  refine stateSpace_hom_ext fun {E} hE M L => ?_
  obtain ⟨X, J, j₁, j₂, hg, hJ⟩ := exists_framedLink_isGluing ⟨⟨E, hE⟩, M, L,
    (PointStateSpace.isTangle_empty_outCollar_iff M L).2 ⟨L, rfl⟩⟩ C K
  exact (h M X L J j₁ j₂ hg hJ).trans (h' M X L J j₁ j₂ hg hJ).symm

/-- **Framed links determine the curve operators.**  A representation of the skein algebra in which
every framed link acts by its linear map gives all curve operators. -/
theorem isCurveOperator_iff (hp : 3 ≤ p) (hA : IsPrimitiveRoot A (2 * p)) {S : ExtendedSurface}
    {R : SkeinModule (thickenedOrientation S.surface.orientation) ℂ A →ₐ[ℂ]
      Module.End ℂ (StateSpace p A S)}
    (hR : ∀ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ),
      IsLinkedOperator (StateSpace.mk p A)
        (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
        (squeeze S.surface '' (L : Set (S.surface.carrier × ℝ))) (R (SkeinModule.mk _ ℂ A L)))
    {f : SkeinModule (thickenedOrientation S.surface.orientation) ℂ A}
    {U : Module.End ℂ (StateSpace p A S)} : IsCurveOperator p A S f U ↔ U = R f := by
  refine ⟨?_, fun h => ⟨hp, hA, R, hR, h⟩⟩
  rintro ⟨-, -, R', hR', rfl⟩
  refine LinearMap.congr_fun (f := R'.toLinearMap) (g := R.toLinearMap)
    (SkeinModule.hom_ext _ ℂ A fun L => ?_) f
  exact isLinkedOperator_unique (hR' L) (hR L) (L.map (squeeze S.surface))
    (FramedLink.coe_map (contMDiff_squeeze S.surface) (injective_squeeze S.surface)
      (preserves_squeeze S.surface) L)

end ComparisonTheorems.QuantumRepresentation
