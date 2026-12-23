import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisStages
import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkSweep
import Mathlib.Logic.Relation

/-!
# Links of a straightening

Two assignments of families to the simplices of the star part are linked when a deformation keeping
the classes leads from one to the other.  A path of links from the inclusion to the families of
natural straight data is a straightening.  The squeeze, the shrink by the chosen marks and every
stage by models with data along the axis are links.

## Main definitions

* `CobordismGeneral.Generation.StarValues`: families over the simplices of the star part.
* `CobordismGeneral.Generation.StarLink`: the links.
* `CobordismGeneral.Generation.starShrunk`: the families at the end of the shrink.

## Main results

* `CobordismGeneral.Generation.exists_isStarStraightening_of_transGen`: paths give straightenings.
* `CobordismGeneral.Generation.transGen_starShrunk`: the path to the end of the shrink.
* `CobordismGeneral.Generation.IsAxisStage.starLink`: a stage is a link.
-/

open CategoryTheory Opposite Set Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (Sweep)
open Relation (TransGen)

noncomputable section

-- The jets hold iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {j : ℕ} {p : Fin (j + 2)} {Q : CriticalData (j + 2) → Prop} {d : Local.Index (j + 2)}

/-- Families over the simplices of the star part. -/
abbrev StarValues (p : Fin (j + 2)) (Q : CriticalData (j + 2) → Prop) (d : Local.Index (j + 2)) :
    Type _ :=
  ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart p Q d : SSet.{0}).obj L →
    ((fieldBord (labelType (j + 2))).obj d).obj L

/-- A deformation keeping the classes leads from the first families to the second. -/
def StarLink (f g : StarValues p Q d) : Prop :=
  ∃ H : Sweep (starPart p Q d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d),
    KeepsStarClasses H ∧
      (∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L),
        H.value x (b := L.unop.len) ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) = f x) ∧
      ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L),
        H.value x (b := L.unop.len) ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) = g x

/-- **A path of links from the inclusion to natural straight data is a straightening.** -/
theorem exists_isStarStraightening_of_transGen {i : ℕ} {g : StarValues p Q d}
    (h : TransGen StarLink (fun _ x ↦ x.1 : StarValues p Q d) g)
    {T : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart p Q d : SSet.{0}).obj L →
      StraightData (Canon.TopologicalSimplex L.unop.len) (fun r ↦ (d.2.unop r).len)
        (Bridge.toCanonGamma.obj d.1).card i}
    (hg : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L),
      g x = (T x).family (a := L.unop) (ContinuousMap.id _))
    (hT : StraightData.IsNatural T) :
    ∃ (n : ℕ) (H : Fin (n + 1) →
      Sweep (starPart p Q d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d)),
      IsStarStraightening H T := by
  suffices key : ∃ (n : ℕ) (H : Fin (n + 1) →
      Sweep (starPart p Q d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d)),
      (∀ l, KeepsStarClasses (H l)) ∧
        (∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L),
          (H 0).value x (b := L.unop.len)
            ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) = x.1) ∧
        (∀ (l : Fin n) ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L),
          (H l.succ).value x (b := L.unop.len)
              ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
            (H l.castSucc).value x (b := L.unop.len)
              ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))) ∧
        ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L),
          (H (Fin.last n)).value x (b := L.unop.len)
            ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) = g x by
    obtain ⟨n, H, hk, hs, hl, hf⟩ := key
    exact ⟨n, H, hk, hs, hl, fun L x ↦ (hf x).trans (hg x), hT⟩
  clear hg
  induction h with
  | single h =>
    obtain ⟨H, hk, hs, hf⟩ := h
    exact ⟨0, fun _ ↦ H, fun _ ↦ hk, hs, fun l ↦ l.elim0, hf⟩
  | tail _ h ih =>
    obtain ⟨n, H, hk, hs, hl, hf⟩ := ih
    obtain ⟨H', hk', hs', hf'⟩ := h
    refine ⟨n + 1, Fin.snoc H H', fun l ↦ ?_, fun L x ↦ ?_, fun l L x ↦ ?_, fun L x ↦ ?_⟩
    · cases l using Fin.lastCases with
      | last => simpa using hk'
      | cast l => simpa using hk l
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
      exact hs x
    · cases l using Fin.lastCases with
      | last => simpa only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc] using
          (hs' x).trans (hf x).symm
      | cast l => simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hl l x
    · simpa only [Fin.snoc_last] using hf' x

section Shrink

variable (hQ : IsOpen {z : SymmetricJet (j + 2) | Q (ofJet z.1)})
  (hQa : ∀ J : CriticalData (j + 1 + 1), Q J → J.IsAllowed ((p : ℕ) + 1))
  (hQc : ∀ ⦃J J' : CriticalData (j + 1 + 1)⦄ ⦃c : ℝ⦄, 0 < c →
    (∀ u v, J'.hessian u v = c * J.hessian u v) → J'.label = J.label → J'.cubic = J.cubic →
      (∀ u (i : Fin ((p : ℕ) + 1)), J'.slope u (rowDir i) = J.slope u (rowDir i)) → Q J → Q J')

/-- The families at the end of the shrink. -/
def starShrunk : StarValues p Q d :=
  fun L x ↦ (starShrinkSweep p d hQ).value x (b := L.unop.len)
    ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))

include hQa hQc in
/-- **The squeeze and the shrink lead to the end of the shrink.** -/
theorem transGen_starShrunk :
    TransGen StarLink (fun _ x ↦ x.1 : StarValues p Q d) (starShrunk hQ) :=
  .tail (.single ⟨starPartSqueeze p Q d,
      keepsStarClasses_starPartSqueeze hQa,
      fun _ x ↦ starPartSqueeze_start x, fun _ _ ↦ rfl⟩)
    ⟨starShrinkSweep p d hQ, keepsStarClasses_starShrinkSweep hQ hQa hQc,
      fun _ x ↦ starShrinkSweep_start hQ x, fun _ _ ↦ rfl⟩

end Shrink

namespace IsAxisStage

variable {R : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart p Q d : SSet.{0}).obj L → AxisModel
    (Canon.TopologicalSimplex L.unop.len × unitInterval) (fun r ↦ (d.2.unop r).len)
    (Bridge.toCanonGamma.obj d.1).card}
  (hR : IsAxisStage R)
include hR

/-- The families at the start of a stage. -/
def initial : StarValues p Q d := fun L x ↦ hR.sweep.value x (b := L.unop.len)
  ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0))

/-- The families at the end of a stage. -/
def terminal : StarValues p Q d := fun L x ↦ hR.sweep.value x (b := L.unop.len)
  ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))

/-- **A stage is a link** from its start to its end. -/
theorem starLink (hQ : ∀ J, Q J → J.IsAllowed ((p : ℕ) + 1)) :
    StarLink hR.initial hR.terminal :=
  ⟨hR.sweep, hR.keepsStarClasses_sweep hQ, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

end IsAxisStage

end CobordismGeneral.Generation
