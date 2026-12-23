import Canon.CobordismGeneral.Assembly.Proofs.CornerPairs
import Canon.CobordismGeneral.Slices.Proofs.TruncationDuals
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.CornerEnd
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.ShearedUpper
import Canon.CobordismGeneral.Values.Proofs.CapGood.ReversedCap
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.GoodCaps
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.ShearedStart
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.ShearedTop
import Canon.CobordismGeneral.Values.Proofs.Reverse.Duals

/-!
# Pairs with a universal cap are objects, one dimension up

Let the dimension be `j + 3`.  Assume the framed hypothesis in all lower positive dimensions, and
that in dimension `j + 2` theories are pairs of a theory without critical points and a universal
cap on the corner (`IsCornerPairsForm`).  Then taking the value at the point identifies the pairs
of a theory without critical points of the last time and a universal cap, in dimension `j + 3`,
with the objects.

The boundary of the cap is cut into a lower and an upper half by the sheared sides
`shearedSides j`.  The pairs form of dimension `j + 2`, for the truncation of the target and for
its reverse in the last direction, is moved to the sheared cap (`IsPairsForm.to_shearedCap`).
The path `shearedLowerPath j` in the lower half joins the left edge of the sides to this cap, and
its upper image `shearedUpperPath j` joins their right edge to the reversed cap.  Hence the right
edge of a universal cap over a theory on the lower half lies in the components of the upper half,
and the hypothesis in the lower dimensions reduces the pairs to the objects.

## Main results

* `CobordismGeneral.Assembly.isWeakEquivalence_base`: **the step.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord CobordismLow
open CobordismLow.Local (Sub.homOfLE part part_mono pairCorner)
open Canon (mapSpace componentsSubcomplex)
open CobordismGeneral.Generation (cubeCorner cubeCornerBoundary cubeCornerBoundary_le
  cubeCapBoundary exists_isPushout_cubeCorner)
open CobordismGeneral.Slices (forgetLast labelledPoint)
open CobordismGeneral.Values

noncomputable section

namespace CobordismGeneral.Assembly

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}

/-- **Pairs with a universal cap are objects**: the value at the point is a weak equivalence on
pairs of a theory without critical points of the last time and a universal cap, given the framed
hypothesis and the pairs form in lower dimensions. -/
theorem isWeakEquivalence_base (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (hframed : ∀ m, 1 ≤ m → m ≤ j + 2 → ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} m,
      IsSymmetricMonoidalComplete D → HasDuals D →
        HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint m D))
    (hprev : ∀ (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2))
      (hD : IsSymmetricMonoidalComplete D), HasDuals D → IsCornerPairsForm j D hD) :
    Canon.IsWeakEquivalence
      ((componentsSubcomplex (pullback (mapSpace.precomp (cubeCapBoundary (j + 1)) (Local.model C))
        (mapSpace.precomp (Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1))))
          (Local.model C))) (SSet.mapπ₀ (pullback.snd _ _) ⁻¹'
            presentedCaps (B := (part (cubeCorner (j + 1))).toDiagram) hC
              (cubeAll pairCorner (j + 1)))).ι ≫
        pullback.fst _ _ ≫
          mapSpace.precomp (Slices.elementMap (labelledPoint (j + 2))) (Local.model C)) := by
  have hT := Slices.isSymmetricMonoidalComplete_truncation hC
  have hdT := Slices.hasDuals_truncation (Nat.le_add_left 1 (j + 1)) hd
  obtain ⟨e, k, -, hk, sq⟩ := exists_isPushout_cubeCorner j
  have hk₀ := ι₀_reversedCube_shearedUpperPath (j := j) hk
  exact isWeakEquivalence_cubeCapPairs_of_movedCap hC hd
    (hframed (j + 1) (Nat.le_add_left 1 j) (Nat.le_succ _))
    (hframed (j + 2) (Nat.le_add_left 1 (j + 1)) le_rfl)
    (IsPairsForm.to_shearedCap _ (hprev _ _ (hasDuals_revTarget hT hdT (Fin.last (j + 1)))))
    sq isLowerLeft_shearedSides isUpperRight_shearedSides (isHomotopic_precomp_shearedSides _)
    (π₀_mk_cubeSide_lowerSide_shearedSides_mem hC hd.2) shearedUpperBoundaryPath_ι
    ι₁_shearedUpperBoundaryPath ι₁_shearedUpperPath hk₀
    (mk_mem_upperClasses_of_movedCap hC (mk_mem_reversedCaps_of_cap hC hd.2)
      (IsPairsForm.to_shearedCap hT (hprev _ _ hdT)) sq hk
      isLowerLeft_shearedSides isUpperRight_shearedSides
      (φ := Functor.whiskerLeft (forgetLast (j + 2))
        (halfTilt (n := j + 1) (neg_ne_zero.2 one_ne_zero)))
      (Functor.whiskerLeft (forgetLast (j + 2)) (shearedLowerPath j))
      (fun _ ↦ ι₀_shearedLowerPath _)
      (fun _ ↦ ι₁_shearedLowerPath (neg_ne_zero.2 one_ne_zero) _)
      lowerSide_shearedSides_eq_boxPoint ι₀_shearedUpperBoundaryPath ι₁_shearedUpperBoundaryPath
      shearedUpperBoundaryPath_ι hk₀ shearedUpperBoundaryStart_topPoint)

end CobordismGeneral.Assembly
