/-
The invariant at r = 2 of a closed manifold has exactly one value.
-/
import Canon.Bridge.Proofs.CGP.FigureValue
import Canon.Bridge.Proofs.CGP.Torsion.Value
import Canon.Bridge.Proofs.Manifold.EulerCharacteristic
import Canon.Lemmas.SingularHomology.EulerUniverse

/-!
# The value of the invariant at `r = 2` of a closed manifold

When the invariant of the other part of the library on a copy of the manifold has one value, it is the one
value of the invariant here; the first Betti numbers agree.

## Main results

* `CGP.isReducedValue_iff_eq_of_copy`: the value is the one of the copy.
* `CGP.toNat_bettiNumber_copy`: the first Betti number.
-/

open CategoryTheory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace CGP

open AlgebraicTopology QuantumGroup UnrolledSl2

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {X₀ : Canon.ClosedOrientedManifold 3}
  (e : X₀.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
  {w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

omit [IsManifold (𝓡 3) ∞ M] in
include e in
/-- The first Betti number is the rank of the first homology of the copy. -/
theorem toNat_bettiNumber_copy : (bettiNumber 1 M).toNat =
    Module.finrank ℤ (Canon.singularHomology 1 X₀.carrier) :=
  (toNat_bettiNumber_congr e.symm.toHomeomorph 1).trans
    (toNat_bettiNumber_eq_finrank_other (X := X₀.carrier) 1)

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {T : RibbonGraphB.InManifold (WeightModuleB 2) o}

/-- **The one value**: if the copy has the one value `z₀`, so has the manifold with the empty
graph. -/
theorem isReducedValue_iff_eq_of_copy (hA : WordsAreDrawn 2)
    (he : Canon.IsOrientationPreserving X₀.orientation o.toOther e)
    {c : Canon.singularHomology 1 X₀.carrier →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hc : ∀ γ : C(Circle, X₀.carrier), c (Canon.loopHomologyClass γ) =
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop (ContinuousMap.comp ⟨e, e.continuous⟩ γ)) w)
    (hw : w ≠ 0) (hT : T.support = ∅) {z₀ : ℂ}
    (huniq : ∀ z, (∃ (D : Canon.SurgeryRibbonDiagram 2)
      (g : Fin D.numSurgery → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (L : Canon.SpatialFramedLink),
      (Canon.ColouredTriple.ofClosed X₀ c).IsRenormalizedTwo D g L z) → z = z₀) (z : ℂ) :
    IsReducedValue T
      (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
        ⟨Subtype.val, continuous_subtype_val⟩ w) z ↔ z = z₀ := by
  have hval := figuresHaveValues_of_wordsAreDrawn hA
  refine ⟨fun h => huniq z (exists_isRenormalizedTwo_of_isReducedValue hval he hc hT h),
    fun h => ?_⟩
  obtain ⟨z', hz'⟩ := exists_isReducedValue hA hw hT
  rwa [h, ← huniq z' (exists_isRenormalizedTwo_of_isReducedValue hval he hc hT hz')]

end CGP
