/-
Virtual fibring of closed hyperbolic 3-manifolds.
-/
import Canon.Hyperbolic.VirtualProperties.Proofs.Special
import Canon.Hyperbolic.VirtualProperties.Statements
import Canon.Lemmas.Hyperbolic.VirtualProperties.Assembly.VirtuallyFibred
import Canon.Manifold3.VirtualFibringCriterion.Proofs
import Canon.Topology.SpecialCubeComplex.Proofs

/-!
# Virtual fibring of closed hyperbolic 3-manifolds

Agol's criterion applies to a finite covering with special fundamental group.

## Main results

* `Hyperbolic.exists_finite_covering_isFibredOverCircle_proved`
-/

open scoped Manifold ContDiff

namespace Hyperbolic

/-- A finite covering is fibred over the circle.

Route: a subgroup of finite index is that of a compact special cube complex
(`Hyperbolic.exists_isSpecial_mulEquiv_fundamentalGroup_proved`), so it embeds in a right-angled
Artin group
(`CubeComplex.IsSpecial.exists_injective_toRightAngledArtinGroup_and_isVirtualRetract_proved`), and
virtual fibring follows from Agol's criterion
(`Manifold3.exists_finite_covering_isFibredOverCircle_and_isQuasiFibred_proved`) applied to a finite
orientable covering (`Hyperbolic.exists_finite_covering_isFibredOverCircle_of_isSpecial`). -/
theorem exists_finite_covering_isFibredOverCircle_proved (M : Type) [TopologicalSpace M]
    [CompactSpace M] [ConnectedSpace M] (hM : Nonempty (CompleteStructure M)) :
    ∃ (M' : Type) (_ : TopologicalSpace M') (p : M' → M),
      ConnectedSpace M' ∧ IsCoveringMap p ∧ Function.Surjective p ∧
        (∀ x, (p ⁻¹' {x}).Finite) ∧ Manifold3.IsFibredOverCircle M' :=
  exists_finite_covering_isFibredOverCircle_of_isSpecial hM
    (exists_isSpecial_mulEquiv_fundamentalGroup_proved M hM)
    (fun hK y => (hK.exists_injective_toRightAngledArtinGroup_and_isVirtualRetract_proved y).1)
    fun o hirr hsolid hbd x₀ hinf hraag =>
      (Manifold3.exists_finite_covering_isFibredOverCircle_and_isQuasiFibred_proved o hirr hsolid
        hbd x₀ hinf hraag).1

end Hyperbolic
