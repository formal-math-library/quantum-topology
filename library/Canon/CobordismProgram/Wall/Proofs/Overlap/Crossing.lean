import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.FramedBridge
import Canon.CobordismProgram.DomainWall.Proofs.Transfer

/-!
# The parts and the frame of the crossing interval

The crossing interval consists, in continuous form, of the points with times in the open unit
cube whose first coordinate is the first time less one half, the other positions being zero.  Its
frame has the later coordinate vectors first and the direction of the interval last.

## Main definitions

* `CobordismProgram.Wall.crossingVec n`: the frame of the crossing interval.

## Main results

* `CobordismProgram.Wall.mem_part_sideCrossing`: the points of the crossing interval.
* `CobordismProgram.Wall.value_sideCrossing`: its frame.
-/

open CategoryTheory Simplicial Opposite Set HigherBord Canon.Bordism
open CobordismLow (Opens.value)

noncomputable section

namespace CobordismProgram.Wall

variable (n : ℕ)

/-- The frame of the crossing interval: the vectors of the later times and, last, that of the
first coordinate with the first time. -/
def crossingVec : Fin (n + 1) → Canon.Bordism.Ambient (n + 1) :=
  Fin.snoc (fun j ↦ (0, Pi.single j.succ 1)) (Pi.single 0 1, Pi.single 0 1)

/-- The frame of a coordinate. -/
theorem crossingVec_castSucc (j : Fin n) :
    crossingVec n j.castSucc = (0, Pi.single j.succ 1) :=
  Fin.snoc_castSucc (α := fun _ ↦ Canon.Bordism.Ambient (n + 1)) _ _ j

/-- The direction of the interval. -/
theorem crossingVec_last :
    crossingVec n (Fin.last n) = (Pi.single 0 1, Pi.single 0 1) :=
  Fin.snoc_last (α := fun _ ↦ Canon.Bordism.Ambient (n + 1)) _ _

/-- The vector that the frame of the crossing interval sends to a basis vector. -/
theorem crossingFrame_symm_single (j : Fin (n + 1)) :
    (crossingFrame n).symm (EuclideanSpace.single j (1 : ℝ)) =
      Pi.single (finRotate (n + 1) j) 1 := by
  refine (crossingFrame n).injective ?_
  rw [LinearEquiv.apply_symm_apply]
  ext i
  change _ = (Pi.single (finRotate (n + 1) j) 1 : Fin (n + 1) → ℝ) (finRotate (n + 1) i)
  simp [Pi.single_apply, PiLp.single_apply]

/-- The member of the crossing interval. -/
theorem part_crossing (β : Fin 1) :
    (PBordFrWallGamma.crossing n).1.forget.toFamily.part β =
      paramBundle (Total.toInf '' (PBordSimplex.graphBox (PBordFrWallGamma.crossing n).1.1.1
        (ContinuousLinearMap.proj 0) (1 / 2)).M) := by
  refine congrArg paramBundle ?_
  exact StrSimplex.image_graphInf _

/-- The parts of the crossing interval. -/
theorem mem_part_sideCrossing {β : Fin 1} {q : Point (n + 1) 0} :
    q ∈ (sideCrossing n).1.family.part β ↔
      q.1.1 = Pi.single 0 (q.1.2 0 - 1 / 2) ∧ ∀ i, q.1.2 i ∈ Ioo 0 1 := by
  change (q.1, stdIncl 0 q.2) ∈
    (PBordFrWallGamma.crossing n).1.forget.toFamily.part β ↔ _
  rw [part_crossing]
  have hI : ∀ (i : Fin (n + 1)) (s : ExtSimplex 0) (t : ℝ),
      (((PBordFrWallGamma.crossing n).1.1.1 i).a 0 s < t ∧
        t < ((PBordFrWallGamma.crossing n).1.1.1 i).b (Fin.last _) s) ↔ t ∈ Ioo 0 1 := fun i ↦ by
    cases i using Fin.cases <;> exact fun _ _ ↦ Iff.rfl
  have h0 : ∀ x : Fin 1 → ℝ, extendZero 1 x = Pi.single 0 (x 0) := fun x ↦ funext fun j ↦ by
    rcases eq_or_ne j 0 with rfl | hj
    · simp [extendZero]
    · simp [extendZero, hj]
  constructor
  · rintro ⟨x, ⟨hbox, hx⟩, hxq⟩
    have h2 : x.2.1 = q.1.2 := congrArg (fun y : TotalInf (n + 1) 0 ↦ y.2.1) hxq
    refine ⟨?_, fun i ↦ h2 ▸ (hI i _ _).1 (hbox i)⟩
    have h1 : extendZero 1 x.1 = q.1.1 := congrArg Prod.fst hxq
    rw [← h1, h0, ← h2]
    exact congrArg _ hx
  · rintro ⟨h, hbox⟩
    refine ⟨(fun _ ↦ q.1.2 0 - 1 / 2, q.1.2, stdIncl 0 q.2),
      ⟨fun i ↦ (hI i _ _).2 (hbox i), rfl⟩, Prod.ext ?_ rfl⟩
    exact (h0 _).trans h.symm

/-- The frame of the crossing interval at each point. -/
theorem value_sideCrossing (p : (sideCrossing n).1.family.total) :
    Opens.value (sideCrossing n).1 p = crossingVec n := by
  have hmem : (p.1.1, stdIncl 0 p.1.2) ∈
      (PBordFrWallGamma.crossing n).1.forget.toFamily.total :=
    FramedParamFamily.mem_total_of_mem_pull (g := stdIncl 0) p.2
  change FramedTuple.vec (PBordFrWallGamma.crossing n).1 ⟨_, hmem⟩ = _
  obtain ⟨x, hxM, hxq⟩ : FramedTuple.pointInf (p.1.1, stdIncl 0 p.1.2) ∈ Total.toInf ''
      (PBordSimplex.graphBox (PBordFrWallGamma.crossing n).1.1.1
        (ContinuousLinearMap.proj 0) (1 / 2)).M := by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hmem
    exact (Set.ext_iff.1 (part_crossing n β) _).1 hβ
  rw [FramedTuple.vec_eq _ (β := 0) rfl ⟨x, hxM⟩ hxq]
  funext j
  rw [inclLinear_eq]
  change (extendZero 1 fun _ ↦ (crossingFrame n).symm (EuclideanSpace.single j 1) 0,
    (crossingFrame n).symm (EuclideanSpace.single j 1)) = _
  rw [crossingFrame_symm_single]
  induction j using Fin.lastCases with
  | last =>
    rw [crossingVec_last, finRotate_last]
    refine Prod.ext (funext fun i ↦ ?_) rfl
    rcases eq_or_ne i 0 with rfl | hi
    · simp [extendZero]
    · simp [extendZero, hi]
  | cast j =>
    have hj : finRotate (n + 1) j.castSucc = j.succ := Fin.ext (by
      rw [finRotate_apply, Fin.val_add_one_of_lt (Fin.castSucc_lt_last j), Fin.val_succ,
        Fin.val_castSucc])
    rw [crossingVec_castSucc, hj]
    refine Prod.ext (funext fun i ↦ ?_) rfl
    simp [extendZero, (Fin.succ_ne_zero j).symm]

end CobordismProgram.Wall
