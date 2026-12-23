import Canon.CobordismProgram.Strata.Proofs.Excision.WallLine
import Canon.CobordismProgram.Strata.Proofs.Excision.WallRegions
import Canon.CobordismProgram.Wall.Proofs.Halves.HalfTilt

/-!
# Excision for conditions on places and values across the wall

Bordisms transverse to the wall with an open condition on places and values, which on the wall
forces a vector of the subspace to leave it, are the bordisms with a side condition.  So when two
open conditions cover a third, the bordisms inside one of the two include locally in those inside
the third.

## Main definitions

* `CobordismProgram.Walls.CrossesWall P`: at the wall the condition makes a vector leave it.
* `CobordismProgram.Walls.placeSide hP`: the side condition of an open condition.

## Main results

* `CobordismProgram.Walls.sideSub_placeSide`: its families are those with the condition.
* `CobordismProgram.Walls.isLocal_union_placeSub`: excision for two open conditions.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon Canon.Bordism
open CobordismLow (Local.Sub Local.IsLocal Local.Sub.union Local.Sub.homOfLE Local.Sub.inter
  Opens.fieldBord Opens.value)
open CobordismLow.Tower (PointProperty IsPointProperty)
open CobordismProgram.Strata (SurjectsOntoWallTimesFrom)
open CobordismProgram.Excision (Side sideSub wallCut isPointProperty_wallCut)

noncomputable section

namespace CobordismProgram.Walls

variable {n : ℕ} {D : FieldType n} {P Q M : Ambient n × D.Value → Prop}

/-- A condition on places and values, as a condition at the points. -/
def placeProperty (P : Ambient n × D.Value → Prop) : PointProperty D :=
  fun _ _ _ σ p ↦ P (atPlace σ p)

/-- An open condition on places and values is a condition at the points. -/
theorem isPointProperty_placeProperty (hP : IsOpen (Set.ofPred P)) :
    IsPointProperty (placeProperty P) where
  congr h := by
    simp only [placeProperty, atPlace, Excision.value_eq_of_isAlikeAt h, h.fst_eq]
  isOpen σ := hP.preimage (continuous_atPlace σ)

/-- At the wall admissible values with the condition have a vector of their subspace leaving it. -/
def CrossesWall (P : Ambient n × D.Value → Prop) : Prop :=
  ∀ (W : Submodule ℝ (Ambient n)) (z : Ambient n × D.Value),
    D.IsAdmissible W z.2 → P z → wallCoord z.1 = 0 → ∃ v ∈ W, wallCoord v ≠ 0

/-- A stronger condition crosses the wall as well. -/
theorem CrossesWall.mono (h : CrossesWall Q) (hPQ : ∀ z, P z → Q z) : CrossesWall P :=
  fun W z hW hz h0 ↦ h W z hW (hPQ z hz) h0

/-- An open condition on places and values, with cuts regular along the wall, as a side
condition. -/
def placeSide (hP : IsOpen (Set.ofPred P)) : Side D where
  everywhere := placeProperty P
  overCut := wallCut _
  isPointProperty_everywhere := isPointProperty_placeProperty hP
  isPointProperty_overCut := isPointProperty_wallCut _

/-- **The bordisms with the side condition are the transverse ones with the condition.** -/
theorem sideSub_placeSide (hP : IsOpen (Set.ofPred P)) (hc : CrossesWall P) :
    sideSub (placeSide hP) = placeSub D isShapeProperty_isTransverse P := by
  refine Local.Sub.ext fun {d L} z ↦ ?_
  let σ : StructuredFamily (fieldStructure D) _ _ _ := z
  have hplace : (sideSub (placeSide hP)).Mem z → ∀ q : σ.family.total, P (atPlace σ q) :=
    fun h ↦ h.1
  have hcuts : (sideSub (placeSide hP)).Mem z →
      ∀ i j (q : σ.family.total),
        q.1.1.2 i ∈ Icc ((σ.family.intervals i).lo j q.1.2) ((σ.family.intervals i).hi j q.1.2) →
        q.1.1.1 0 = 0 →
          SurjectsOntoWallTimesFrom (verticalTangent σ.family.total q.1) i := fun h ↦ h.2
  refine ⟨fun h ↦ ⟨show IsTransverse σ.family from fun p hp h0 ↦ ⟨?_, fun i j hij ↦ ?_⟩,
      hplace h⟩,
    fun h ↦ ⟨fun p ↦ h.2 p, fun i j p hij (h0 : p.1.1.1 0 = 0) ↦ ?_⟩⟩
  · exact hc _ (atPlace σ ⟨p, hp⟩)
      ((σ.str : TangentField _ σ.family.total).isAdmissible ⟨p, hp⟩) (hplace h ⟨p, hp⟩) h0
  · obtain ⟨e, he, he0, het⟩ := hcuts h i j ⟨p, hp⟩ hij h0 1 0
    exact ⟨e, he, he0.trans_ne one_ne_zero, het⟩
  · obtain ⟨e, he, he0, het⟩ := (h.1 p.1 p.2 h0).2 i j hij
    intro c w
    obtain ⟨v, hv, hvw⟩ := σ.family.isBordismFamily_total.submersive p.1 p.2 i j hij w
    change e.1 0 ≠ 0 at he0
    refine ⟨v + ((c - v.1 0) / e.1 0) • e, add_mem hv (Submodule.smul_mem _ _ he), ?_,
      fun i' hi' ↦ by simp [hvw i' hi', het i' hi']⟩
    change v.1 0 + (c - v.1 0) / e.1 0 * e.1 0 = c
    rw [div_mul_cancel₀ _ he0]
    ring

/-- **Excision for two open conditions.** When two open conditions on places and values cover a
third one on admissible values, the transverse bordisms inside one of the two include locally in
those inside the third. -/
theorem isLocal_union_placeSub (hP : IsOpen (Set.ofPred P)) (hQ : IsOpen (Set.ofPred Q))
    (hM : IsOpen (Set.ofPred M)) (hc : CrossesWall M)
    (hle : Local.Sub.union (placeSub D isShapeProperty_isTransverse P)
      (placeSub D isShapeProperty_isTransverse Q) ≤ placeSub D isShapeProperty_isTransverse M)
    (hcov : ∀ {m : ℕ} {d : Fin n → ℕ} (σ : StructuredFamily (fieldStructure D) m d ⦋0⦌)
      (p : σ.family.total), M (atPlace σ p) → P (atPlace σ p) ∨ Q (atPlace σ p)) :
    Local.IsLocal (Local.Sub.homOfLE hle) := by
  have h := Excision.isLocal_union_le_sideSub_of_wallThin
    (isPointProperty_placeProperty hP) (isPointProperty_placeProperty hQ) (S := placeSide hM)
    (fun y p hp ↦ hcov y p hp)
    fun θ i p _ hw ↦ show p.1.1.1 0 = 0 → _ from hw
  have key : ∀ (A B S : Local.Sub (Opens.fieldBord D)) (hle : A ≤ S)
      (hle' : B ≤ placeSub D isShapeProperty_isTransverse M),
      A = B → S = placeSub D isShapeProperty_isTransverse M →
        Local.IsLocal (Local.Sub.homOfLE hle) → Local.IsLocal (Local.Sub.homOfLE hle') := by
    rintro A B S hle hle' rfl rfl hl
    exact hl
  refine key _ _ _ _ _ ?_ (sideSub_placeSide hM hc) h
  refine Local.Sub.ext fun {d L} z ↦ ?_
  have hS : (sideSub (placeSide hM)).Mem z ↔
      (placeSub D isShapeProperty_isTransverse M).Mem z := by
    rw [sideSub_placeSide hM hc]
  constructor
  · rintro ⟨h | h, hs⟩
    · exact Or.inl ⟨(hS.1 hs).1, h⟩
    · exact Or.inr ⟨(hS.1 hs).1, h⟩
  · intro h
    exact ⟨h.imp (fun h ↦ h.2) fun h ↦ h.2, hS.2 (hle _ h)⟩

/-- The intersection of two conditions. -/
theorem inter_placeSub (P Q : Ambient n × D.Value → Prop) :
    Local.Sub.inter (placeSub D isShapeProperty_isTransverse P)
      (placeSub D isShapeProperty_isTransverse Q) =
        placeSub D isShapeProperty_isTransverse fun z ↦ P z ∧ Q z :=
  Local.Sub.ext fun _ ↦ ⟨fun h ↦ ⟨h.1.1, fun p ↦ ⟨h.1.2 p, h.2.2 p⟩⟩,
    fun h ↦ ⟨⟨h.1, fun p ↦ (h.2 p).1⟩, h.1, fun p ↦ (h.2 p).2⟩⟩

end CobordismProgram.Walls
