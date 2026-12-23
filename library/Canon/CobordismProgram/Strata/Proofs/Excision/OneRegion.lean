import Canon.CobordismLow.DimensionTwo.Proofs.Small.NarrowLocal
import Canon.CobordismProgram.Strata.Proofs.Excision.Gamma
import Canon.CobordismProgram.Strata.Proofs.Excision.WallThin

/-!
# Excision inside a side condition down to one allowed open set

Let every point of a thin member with a side condition have an allowed open neighbourhood for a
property of parts, and let thin members be thin for the side condition, or let the condition over
the cuts fail at regular points only on the wall.  Then the families with the side condition
inside one allowed open set include locally in all families with it: first in those which split
near each parameter into allowed parts, and these in all.

## Main results

* `CobordismProgram.Excision.isLocal_singleSub_le_sideSub`: from thinness of thin members.
* `CobordismProgram.Excision.isLocal_singleSub_le_sideSub_of_wallThin`: from generic position
  along the wall.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord)
open CobordismLow.Tower (PartProperty IsPartProperty singleSub narrowSub)
open CobordismProgram.Strata (SurjectsOntoWallTimesFrom IsWallThinOver)

noncomputable section

namespace CobordismProgram.Excision

open CobordismLow

variable {n : ℕ} {D : FieldType n} {G : PartProperty D} (hG : IsPartProperty G) {S : Side D}

/-- The families with a side condition inside one allowed open set include locally in all those
with it, once the narrow ones do. -/
theorem isLocal_singleSub_le_sideSub_of_narrowSub
    (h : Local.IsLocal (Local.Sub.homOfLE
      (Local.Sub.inter_le_right (narrowSub hG) (sideSub S)))) :
    Local.IsLocal (Local.Sub.homOfLE (Local.Sub.inter_le_right (singleSub hG) (sideSub S))) := by
  have h' := (isLocal_singleSub_le_narrowSub_side hG S).comp h
  rwa [Local.Sub.homOfLE_comp] at h'

/-- **Excision down to one allowed open set.** When thin members with a side condition are thin
for it and each of their points has an allowed neighbourhood, the families inside one allowed
open set include locally in all families with the side condition. -/
theorem isLocal_singleSub_le_sideSub
    (hthin : ∀ {d : Local.Index n} (y : ((Opens.fieldBord D).obj d) _⦋0⦌), (sideSub S).Mem y →
      ∀ (lo hi : Fin n → ℝ),
        (lo = fun j ↦ (Tower.trimGrid (Tower.halfScale 0) (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).lo 0
            (stdSimplex.vertex 0)) →
        (hi = fun j ↦ (Tower.trimGrid (Tower.halfScale 0) (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).hi (Fin.last _)
            (stdSimplex.vertex 0)) →
        Generic.IsThinOver (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)) (stdSimplex.vertex 0) lo hi →
        IsThinFor S (y : StructuredFamily (fieldStructure D) _ _ _) (stdSimplex.vertex 0) lo hi)
    (hW : ∀ {d : Local.Index n} (y : ((Opens.fieldBord D).obj d) _⦋0⦌), (sideSub S).Mem y →
      ∀ e : Ambient n, (e, stdSimplex.vertex 0) ∈ (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)).total →
        ∃ W : Set (Point n 0), IsOpen W ∧ (e, stdSimplex.vertex 0) ∈ W ∧
          G (y : StructuredFamily (fieldStructure D) _ _ _) W) :
    Local.IsLocal (Local.Sub.homOfLE (Local.Sub.inter_le_right (singleSub hG) (sideSub S))) :=
  isLocal_singleSub_le_sideSub_of_narrowSub hG
    (isLocal_le_sideSub (Tower.isHereditary_narrowSub hG)
      (Tower.isLocalInParameter_narrowSub hG) (Tower.hasWindowMargin_narrowSub hG)
      fun y hy lo hi hlo hhi hth ↦ ⟨hthin y hy lo hi hlo hhi hth,
        Tower.exists_size_containsPieces_of_allowed hG y hlo hhi hth fun e he ↦
          hW y hy e he.1⟩)

/-- **Excision down to one allowed open set along a wall.** When the condition over the cuts
fails at regular points only at critical points of the wall and each point of a family with the
side condition has an allowed neighbourhood, the families inside one allowed open set include
locally in all families with the side condition. -/
theorem isLocal_singleSub_le_sideSub_of_wallThin
    (hcut : ∀ {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
      (θ : StructuredFamily (fieldStructure D) m k a) (i : Fin n) (p : θ.family.total),
        SurjectsOntoTimesFrom (verticalTangent θ.family.total p.1) i →
        (p.1.1.1 0 = 0 → SurjectsOntoWallTimesFrom (verticalTangent θ.family.total p.1) i) →
          S.overCut i θ p)
    (hW : ∀ {d : Local.Index n} (y : ((Opens.fieldBord D).obj d) _⦋0⦌), (sideSub S).Mem y →
      ∀ e : Ambient n, (e, stdSimplex.vertex 0) ∈ (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)).total →
        ∃ W : Set (Point n 0), IsOpen W ∧ (e, stdSimplex.vertex 0) ∈ W ∧
          G (y : StructuredFamily (fieldStructure D) _ _ _) W) :
    Local.IsLocal (Local.Sub.homOfLE (Local.Sub.inter_le_right (singleSub hG) (sideSub S))) :=
  isLocal_singleSub_le_sideSub_of_narrowSub hG
    (isLocal_le_sideSub_of_wallThin (Tower.isHereditary_narrowSub hG)
      (Tower.isLocalInParameter_narrowSub hG) (Tower.hasWindowMargin_narrowSub hG) hcut
      fun y hy _ _ hlo hhi hth _ ↦
        Tower.exists_size_containsPieces_of_allowed hG y hlo hhi hth fun e he ↦
          hW y hy e he.1)

end CobordismProgram.Excision
