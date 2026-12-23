import Canon.CobordismGeneral.Generation.Proofs.Classes.OpenClasses
import Canon.CobordismProgram.Wall.Proofs.Continuous.Side
import Canon.CobordismProgram.Wall.Proofs.Folded.Data

/-!
# Labelled bordisms with a wall filtered by the critical points on it

A labelled bordism has a wall when its frame has a last vector pointing to the positive side on
the hyperplane `x₀ = 0` and over the intervals the tangent vectors map onto the first position and
the later times.  It is in the class of an open condition on critical data in one dimension less
when, moreover, the last time restricted to the wall has all its critical data there.  Nothing is
asked of the last time off the wall or across it.

## Main definitions

* `CobordismProgram.Folded.labelledWallSide n`: labelled bordisms with a wall.
* `CobordismProgram.Folded.wallLabelSide hw hQ`: those with critical data of the wall in `Q`,
  the labels read by `w`.
* `CobordismProgram.Folded.wallDataSub hQ`: those with critical data of the wall in `Q`.
* `CobordismProgram.Folded.wallFiltration n k`: the filtration by the index.

## Main results

* `CobordismProgram.Folded.isWallTransverse_of_labelledWallSide`.
* `CobordismProgram.Folded.monotone_wallFiltration`.
-/

open CategoryTheory Opposite Set Canon Canon.Bordism
open CobordismGeneral (labelType CriticalData IsOpenCondition)
open CobordismLow (Opens.fieldBord Opens.value Local.Sub)
open CobordismLow.Tower (PointProperty IsPointProperty)
open CobordismProgram.Excision (Side IsAdmissible sideSub)

noncomputable section

namespace CobordismProgram.Folded

variable {n : ℕ} {L : Type} [TopologicalSpace L]

/-- On the wall the last vector of the frame points to the positive side. -/
def labelledInward : PointProperty (labelType (n + 1) L) :=
  fun _ _ _ x p ↦ p.1.1.1 0 = 0 → 0 < ((Opens.value x p).1 (Fin.last n)).1 0

/-- On the wall the tangent vectors map onto the first position and the times from a direction
on. -/
def labelledLeaves (i : Fin (n + 1)) : PointProperty (labelType (n + 1) L) :=
  fun _ _ _ x p ↦ p.1.1.1 0 = 0 → ∀ (c : ℝ) (w : Fin (n + 1) → ℝ),
    ∃ v ∈ verticalTangent x.family.total p.1, v.1 0 = c ∧ ∀ i', i ≤ i' → v.2 i' = w i'

/-- Pointing to the positive side at the wall is a condition at the points. -/
theorem isPointProperty_labelledInward :
    IsPointProperty (labelledInward (n := n) (L := L)) where
  congr h := by simp only [labelledInward, Wall.value_eq_of_isAlikeAt h, h.fst_eq]
  isOpen x := by
    have hc : Continuous fun p : x.family.total ↦ (Opens.value x p).1 (Fin.last n) :=
      (continuous_apply (Fin.last n)).comp (continuous_fst.comp
        (x.str : TangentField (labelType (n + 1) L) x.family.total).continuous_value)
    simp only [labelledInward, imp_iff_not_or, Set.ofPred_or]
    exact (isClosed_eq (by fun_prop) continuous_const).isOpen_compl.union
      (isOpen_lt continuous_const (((continuous_apply 0).comp continuous_fst).comp hc))

/-- Leaving the wall inside the later times is a condition at the points. -/
theorem isPointProperty_labelledLeaves (i : Fin (n + 1)) :
    IsPointProperty (labelledLeaves (L := L) i) where
  congr h := by simp only [labelledLeaves, Strata.verticalTangent_eq_of_isAlikeAt h, h.fst_eq]
  isOpen x := by
    rw [show {p : x.family.total | labelledLeaves i x p} = {p | p.1.1.1 0 = 0}ᶜ ∪
      {p | ∀ (c : ℝ) (w : Fin (n + 1) → ℝ), ∃ v ∈ verticalTangent x.family.total p.1,
        v.1 0 = c ∧ ∀ i', i ≤ i' → v.2 i' = w i'} from Set.ext fun p ↦ imp_iff_not_or]
    exact (isClosed_eq (by fun_prop) continuous_const).isOpen_compl.union
      (Wall.isOpen_setOf_surjective_wallCoordinate x.family i)

variable (n L) in
/-- The labelled bordisms with a wall. -/
def labelledWallSide : Side (labelType (n + 1) L) where
  everywhere := labelledInward
  overCut := labelledLeaves
  isPointProperty_everywhere := isPointProperty_labelledInward
  isPointProperty_overCut := isPointProperty_labelledLeaves

/-- Labelled bordisms with a wall cross it transversally, also inside the cuts. -/
theorem isWallTransverse_of_labelledWallSide {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
    {x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a}
    (h : IsAdmissible (labelledWallSide n L) x) : Strata.IsWallTransverse x.family where
  exists_ne p hp h0 := ⟨_, ((x.str : TangentField _ x.family.total).isAdmissible ⟨p, hp⟩).2 _,
    (h.1 ⟨p, hp⟩ h0).ne'⟩
  exists_ne_of_mem p hp h0 i j hij :=
    (h.2 i j ⟨p, hp⟩ hij h0 1 0).imp fun _ hv ↦ ⟨hv.1, hv.2.1.trans_ne one_ne_zero, hv.2.2⟩

section Label

variable {L' : Type} [TopologicalSpace L'] {w : L' → L} {Q : CriticalData (n + 1) L → Prop}

/-- The labelled bordisms with a wall whose critical data on it, the labels read by `w`, are in
`Q`, as a side condition. -/
def wallLabelSide (hw : Continuous w) (hQ : IsOpenCondition Q) : Side (labelType (n + 2) L') where
  everywhere := IsWallCriticalIn w Q
  overCut := labelledLeaves
  isPointProperty_everywhere := isPointProperty_isWallCriticalIn hw hQ
  isPointProperty_overCut := isPointProperty_labelledLeaves

/-- They have a wall. -/
theorem isAdmissible_labelledWallSide {hw : Continuous w} {hQ : IsOpenCondition Q} {m : ℕ}
    {k : Fin (n + 2) → ℕ} {a : SimplexCategory}
    {x : StructuredFamily (fieldStructure (labelType (n + 2) L')) m k a}
    (h : IsAdmissible (wallLabelSide hw hQ) x) : IsAdmissible (labelledWallSide (n + 1) L') x :=
  ⟨fun p h0 ↦ (h.1 p h0).1, h.2⟩

end Label

variable {Q Q' : CriticalData (n + 1) → Prop}

/-- The labelled bordisms with a wall whose critical data on it are in `Q`, as a side
condition. -/
abbrev wallDataSide (hQ : IsOpenCondition Q) : Side (labelType (n + 2)) :=
  wallLabelSide continuous_wallLabel hQ

/-- The labelled bordisms with a wall whose critical data on it are in `Q`. -/
abbrev wallDataSub (hQ : IsOpenCondition Q) : Local.Sub (Opens.fieldBord (labelType (n + 2))) :=
  sideSub (wallDataSide hQ)

/-- More data allow more bordisms. -/
theorem wallDataSub_mono (hQ : IsOpenCondition Q) (hQ' : IsOpenCondition Q')
    (h : ∀ J, Q J → Q' J) : wallDataSub hQ ≤ wallDataSub hQ' :=
  fun _ _ _ hσ ↦ ⟨fun p ↦ (hσ.1 p).mono h, hσ.2⟩

variable (n) in
/-- The filtration of the labelled bordisms with a wall by the index of the critical points of
the last time on it. -/
def wallFiltration (k : ℕ) : Local.Sub (Opens.fieldBord (labelType (n + 2))) :=
  wallDataSub (CobordismGeneral.Generation.isOpenCondition_isInFiltration (n := n) k)

/-- The filtration increases. -/
theorem monotone_wallFiltration : Monotone (wallFiltration n) :=
  monotone_nat_of_le_succ fun _ ↦ wallDataSub_mono _ _ fun J h ↦ h.succ J

end CobordismProgram.Folded
