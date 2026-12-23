import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisLinks
import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkChart
import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkEndStage
import Canon.CobordismGeneral.Generation.Proofs.Slopes.AxisOpen

/-!
# The straightening of the star part

The squeeze and the shrink of the star part lead to the stage of its end, and from a stage the
retraction, the moves to zero and to the marks and the stages of line data lead to natural straight
data whose last vectors are orthogonal to the others.

## Main results

* `CobordismGeneral.Generation.exists_isStarStraightening`: the star part of the forms of births
  straightens.
-/

open CategoryTheory Opposite Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (Sweep)
open scoped Matrix unitInterval

noncomputable section

namespace CobordismGeneral.Generation

variable {j : ℕ}

/-- **The star part of the forms of births straightens.** The conclusion includes orthogonality of
the last framing vector to the others. -/
theorem exists_isStarStraightening (p : Fin (j + 2)) (d : Local.Index (j + 2)) :
    ∃ (n : ℕ) (H : Fin (n + 1) →
        Sweep (axisStarPart p d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d))
      (T : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (axisStarPart p d : SSet.{0}).obj L →
        StraightData (Canon.TopologicalSimplex L.unop.len) (fun r ↦ (d.2.unop r).len)
          (Bridge.toCanonGamma.obj d.1).card ((p : ℕ) + 1)),
      IsStarStraightening H T ∧
        ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (axisStarPart p d : SSet.{0}).obj L) (s) (b : Fin (p : ℕ)),
          ((T x).framing s).1 b.castSucc ⬝ᵥ ((T x).framing s).1 (Fin.last (p : ℕ)) = 0 :=
  have hQo := (isOpenCondition_axisStep (p : ℕ)).isOpen
  have hQc := fun J J' c hc hH hl hC hS h ↦
    axisStep_of_smul_hessian (J := J) (J' := J') (c := c) hc hH hl hC hS h
  (isAxisStage_starShrinkEnd hQo (fun _ h ↦ h.1) hQc).exists_isStarStraightening
    (initial_starShrinkEnd hQo (fun _ h ↦ h.1) hQc ▸ transGen_starShrunk hQo (fun _ h ↦ h.1) hQc)

end CobordismGeneral.Generation
