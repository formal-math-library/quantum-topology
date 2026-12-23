import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisLineData
import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisMarkingStages
import Canon.CobordismGeneral.Generation.Proofs.Legs.LineLinks

/-!
# The links from a stage to natural line data

The end of a stage is retracted onto its birth time, the birth is moved to time zero and the
positions to the marks of the frame there.  These are stages, and the last ends at the families of
natural line data.  So a path of links to the start of any stage gives a straightening.

## Main results

* `CobordismGeneral.Generation.IsAxisStage.exists_isStarStraightening`: the straightening.
-/

open CategoryTheory Opposite Set Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (Sweep spanFold)
open Relation (TransGen)
open scoped Matrix unitInterval

noncomputable section

namespace CobordismGeneral.Generation

variable {j : ℕ} {p : Fin (j + 2)} {d : Local.Index (j + 2)}

/-- The line data at constant data along the axis which end a stage. -/
def IsAxisStage.lineEnd
    {R : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (axisStarPart p d : SSet.{0}).obj L → AxisModel
      (Canon.TopologicalSimplex L.unop.len × I) (fun r ↦ (d.2.unop r).len)
      (Bridge.toCanonGamma.obj d.1).card}
    (hR : IsAxisStage R)
    (hline : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (axisStarPart p d : SSet.{0}).obj L),
      IsAxisLine p ((R x).comap (atTime 1))) :
    ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (axisStarPart p d : SSet.{0}).obj L →
      LineData (Canon.TopologicalSimplex L.unop.len) (fun r ↦ (d.2.unop r).len)
        (Bridge.toCanonGamma.obj d.1).card p :=
  fun _ x ↦ (hline x).lineData (hR.birth_end x) fun _ h ↦ h

namespace IsAxisStage

variable {R : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (axisStarPart p d : SSet.{0}).obj L → AxisModel
    (Canon.TopologicalSimplex L.unop.len × I) (fun r ↦ (d.2.unop r).len)
    (Bridge.toCanonGamma.obj d.1).card}
  (hR : IsAxisStage R)
include hR

/-- **They are natural line data** which keep the sign of the slope. -/
theorem isLineFamily_lineEnd
    (hline : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (axisStarPart p d : SSet.{0}).obj L),
      IsAxisLine p ((R x).comap (atTime 1))) :
    IsLineFamily (hR.lineEnd hline) where
  line _ x := (hline x).isLineData (hR.birth_end x) _ fun s ↦ hR.slope x (s, 1)
  face _ _ f x := by
    obtain ⟨Ψ, hΨ⟩ := hR.face_end f x
    exact ((hline x).comap _).lineData_eq_of_change ((hR.birth_end x).comap _) (fun _ h ↦ h)
      (hline _) (hR.birth_end _) hΨ.toIsAxisChange hΨ.left_eq hΨ.right_eq
  rise _ x s := hR.rise x (s, 1)
  fall _ x s := hR.fall x (s, 1)

/-- **A path of links to the start of a stage gives a straightening.** -/
theorem exists_isStarStraightening
    (h : TransGen StarLink (fun _ x ↦ x.1 : StarValues p
      (fun J : CriticalData (j + 1 + 1) ↦ J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) d)
      hR.initial) :
    ∃ (n : ℕ) (H : Fin (n + 1) →
        Sweep (axisStarPart p d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d))
      (T : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (axisStarPart p d : SSet.{0}).obj L →
        StraightData (Canon.TopologicalSimplex L.unop.len) (fun r ↦ (d.2.unop r).len)
          (Bridge.toCanonGamma.obj d.1).card ((p : ℕ) + 1)),
      IsStarStraightening H T ∧
        ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (axisStarPart p d : SSet.{0}).obj L) (s) (b : Fin (p : ℕ)),
          ((T x).framing s).1 b.castSucc ⬝ᵥ ((T x).framing s).1 (Fin.last (p : ℕ)) = 0 := by
  have hQa : ∀ J : CriticalData (j + 1 + 1),
      (J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) → J.IsAllowed ((p : ℕ) + 1) :=
    fun _ h ↦ h.1
  have hQ : ∀ J : CriticalData (j + 1 + 1),
      (J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) ↔
        J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ) := fun _ ↦ Iff.rfl
  have h₂ := hR.isAxisStage_retracting hQ
  have h₃ := h₂.isAxisStage_centring
  have hl : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (axisStarPart p d : SSet.{0}).obj L),
      IsAxisLine p ((h₂.centring x).comap (atTime 1)) := fun L x ↦ hR.isAxisLine_centring hQ x
  have h₄ := h₃.isAxisStage_marking hl
  have h₅ := h₃.isAxisStage_packing hl
  have hY := h₃.isLineFamily_lineEnd hl
  refine hY.exists_isStarStraightening ?_
  have e₂ : h₂.initial = hR.terminal := funext fun L ↦ funext fun x ↦ hR.retracting_start hQ x
  have e₃ : h₃.initial = h₂.terminal := funext fun L ↦ funext fun x ↦ h₂.centring_start x
  have e₄ : h₄.initial = h₃.terminal := funext fun L ↦ funext fun x ↦ h₃.marking_start hl x
  have e₅ : h₅.initial = h₄.terminal := funext fun L ↦ funext fun x ↦ h₃.packing_start hl x
  have e₆ : h₅.terminal = hY.values := funext fun L ↦ funext fun x ↦
    (h₃.packing_finish hl x).trans ((hl x).family_lineData
      (h₃.birth_end x) _ (fun s ↦ h₃.slope x (s, 1)) (a := L.unop) _).symm
  have t₁ := h.tail (hR.starLink hQa)
  rw [← e₂] at t₁
  have t₂ := t₁.tail (h₂.starLink hQa)
  rw [← e₃] at t₂
  have t₃ := t₂.tail (h₃.starLink hQa)
  rw [← e₄] at t₃
  have t₄ := t₃.tail (h₄.starLink hQa)
  rw [← e₅] at t₄
  exact e₆ ▸ t₄.tail (h₅.starLink hQa)

end IsAxisStage

end CobordismGeneral.Generation
