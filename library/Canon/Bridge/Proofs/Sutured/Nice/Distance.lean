/-
The distance from the marked faces that crosses lines of both kinds, and exchanging the kinds.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Walk

/-!
# Distance in a map with fixed lines

The distance of a face counts the edges of both kinds that a path from a marked face crosses,
where no fixed line may be crossed.  Exchanging alpha and beta keeps the faces and the distance.

## Main definitions

* `Sutured.Nice.LineMap.ReachAcross`, `Sutured.Nice.LineMap.distAcross`.
* `Sutured.Nice.LineMap.swap`.

## Main results

* `Sutured.Nice.LineMap.exists_cross`: from a face one can step one nearer.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

namespace Sutured.Nice

/-- The map with the two kinds of edges exchanged. -/
@[reducible]
def swapMap (M : SquareMap) : SquareMap where
  Dart := M.Dart
  sA := M.sB
  sB := M.sA
  fA := M.fB
  fB := M.fA
  parity := M.parity
  marked := M.marked
  sA_sA := M.sB_sB
  sB_sB := M.sA_sA
  fA_fA := M.fB_fB
  fB_fB := M.fA_fA
  fA_fB x := (M.fA_fB x).symm
  sA_fA := M.sB_fB
  sB_fB := M.sA_fA
  parity_sA := M.parity_sB
  parity_sB := M.parity_sA
  parity_fA := M.parity_fB
  parity_fB := M.parity_fA
  sA_ne_fA := M.sB_ne_fB
  sB_ne_fB := M.sA_ne_fA
  fA_ne_fB x := (M.fA_ne_fB x).symm
  marked_sA := M.marked_sB
  marked_sB := M.marked_sA

/-- The faces do not depend on the names of the two kinds. -/
theorem sameFace_swapMap {M : SquareMap} {x y : M.Dart} :
    (swapMap M).SameFace x y ↔ M.SameFace x y :=
  ⟨fun h => Relation.ReflTransGen.mono (fun _ _ => Or.symm) _ _ h,
    fun h => Relation.ReflTransGen.mono (fun _ _ => Or.symm) _ _ h⟩

/-- The sizes of the faces do not depend on the names of the two kinds. -/
theorem half_swapMap (M : SquareMap) (x : M.Dart) : (swapMap M).half x = M.half x := by
  have key : ∀ (k : ℕ) (y : M.Dart), M.rot^[k] ((swapMap M).rot^[k] y) = y := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro y
      rw [iterate_succ_apply' (swapMap M).rot, iterate_succ_apply M.rot]
      conv_rhs => rw [← ih y]
      exact congrArg _ (by simp [SquareMap.rot])
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun k => ?_
  show (swapMap M).rot^[k] x = x ↔ M.rot^[k] x = x
  refine ⟨fun e => ?_, fun e => ?_⟩
  · conv_lhs => rw [← e]
    exact key k x
  · exact ((rot_injective (M := M)).iterate k) ((key k x).trans e.symm)


namespace LineMap

variable {L : LineMap}

/-- The map with alpha and beta exchanged, with their fixed lines. -/
@[reducible]
def swap (L : LineMap) : LineMap := ⟨swapMap L.toMap, L.fixedB, L.fixedA⟩

/-- A face that a path from a marked face reaches with `k` crossings, none of a fixed line. -/
inductive ReachAcross (L : LineMap) : ℕ → L.toMap.Dart → Prop
  | marked {x} : L.toMap.marked x → ReachAcross L 0 x
  | face {k x y} : ReachAcross L k x → L.toMap.SameFace x y → ReachAcross L k y
  | crossA {k x} : ReachAcross L k x → ¬ L.fixedA x → ReachAcross L (k + 1) (L.toMap.fA x)
  | crossB {k x} : ReachAcross L k x → ¬ L.fixedB x → ReachAcross L (k + 1) (L.toMap.fB x)

/-- The least number of crossings from the marked faces. -/
def distAcross (L : LineMap) (x : L.toMap.Dart) : ℕ := sInf {k | L.ReachAcross k x}

/-- Every face is reached without crossing a fixed line. -/
def IsCoveredAcross (L : LineMap) : Prop := ∀ x, ∃ k, L.ReachAcross k x

/-- A face that is reached is at most so far. -/
theorem ReachAcross.distAcross_le {k : ℕ} {x : L.toMap.Dart} (h : L.ReachAcross k x) :
    L.distAcross x ≤ k := Nat.sInf_le h

/-- In a covered map the distance is attained. -/
theorem IsCoveredAcross.reach (h : L.IsCoveredAcross) (x : L.toMap.Dart) :
    L.ReachAcross (L.distAcross x) x := Nat.sInf_mem (h x)

/-- The distance belongs to the face. -/
theorem distAcross_congr {x y : L.toMap.Dart} (h : L.toMap.SameFace x y) :
    L.distAcross x = L.distAcross y :=
  congrArg sInf (Set.ext fun _ => ⟨fun hk => hk.face h, fun hk => hk.face h.symm⟩)

/-- Exchanging alpha and beta keeps what is reached. -/
theorem reachAcross_swap {k : ℕ} {x : L.toMap.Dart} :
    L.swap.ReachAcross k x ↔ L.ReachAcross k x := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · suffices key : ∀ (n : ℕ) (y : L.swap.toMap.Dart), L.swap.ReachAcross n y → L.ReachAcross n y
      from key k x h
    intro n y h
    induction h with
    | marked hm => exact .marked hm
    | face _ hs ih => exact ih.face (sameFace_swapMap.1 hs)
    | crossA _ hx ih => exact ih.crossB hx
    | crossB _ hx ih => exact ih.crossA hx
  · induction h with
    | marked hm => exact .marked hm
    | face _ hs ih => exact ih.face (sameFace_swapMap.2 hs)
    | crossA _ hx ih => exact ih.crossB hx
    | crossB _ hx ih => exact ih.crossA hx

/-- Exchanging alpha and beta keeps the distance. -/
theorem distAcross_swap (x : L.toMap.Dart) : L.swap.distAcross x = L.distAcross x :=
  congrArg sInf (Set.ext fun _ => reachAcross_swap)

/-- An unmarked face has an edge off the fixed lines to a nearer face. -/
theorem exists_cross (hcov : L.IsCoveredAcross) (hlineA : ∀ x, L.fixedA (L.toMap.fA x) ↔ L.fixedA x)
    (hlineB : ∀ x, L.fixedB (L.toMap.fB x) ↔ L.fixedB x) {x : L.toMap.Dart}
    (hx : ¬ L.toMap.marked x) :
    ∃ y, L.toMap.SameFace x y ∧
      (¬ L.fixedA y ∧ L.distAcross (L.toMap.fA y) + 1 = L.distAcross x ∨
        ¬ L.fixedB y ∧ L.distAcross (L.toMap.fB y) + 1 = L.distAcross x) := by
  have hA : ∀ z, ¬ L.fixedA (L.toMap.fA z) →
      L.distAcross z ≤ L.distAcross (L.toMap.fA z) + 1 := fun z hz => by
    simpa using ((hcov.reach _).crossA hz).distAcross_le
  have hB : ∀ z, ¬ L.fixedB (L.toMap.fB z) →
      L.distAcross z ≤ L.distAcross (L.toMap.fB z) + 1 := fun z hz => by
    simpa using ((hcov.reach _).crossB hz).distAcross_le
  suffices key : ∀ k z, L.ReachAcross k z → L.distAcross z = k → ¬ L.toMap.marked z →
      ∃ y, L.toMap.SameFace z y ∧
        (¬ L.fixedA (L.toMap.fA y) ∧ L.distAcross (L.toMap.fA y) + 1 = k ∨
          ¬ L.fixedB (L.toMap.fB y) ∧ L.distAcross (L.toMap.fB y) + 1 = k) from by
    obtain ⟨y, hy, h⟩ := key _ x (hcov.reach x) rfl hx
    exact ⟨y, hy, by rwa [hlineA, hlineB] at h⟩
  intro k z h
  induction h with
  | marked hm => exact fun _ hn => absurd hm hn
  | @face k u v _ hs ih =>
    intro hd hn
    obtain ⟨y, hy, hc⟩ := ih ((distAcross_congr hs).trans hd) (mt hs.marked_iff.1 hn)
    exact ⟨y, hs.symm.trans hy, hc⟩
  | @crossA k u hu hf _ =>
    intro hd _
    refine ⟨L.toMap.fA u, .refl _, Or.inl ⟨by simpa using hf, ?_⟩⟩
    have := hu.distAcross_le
    have := hA (L.toMap.fA u) (by simpa using hf)
    rw [L.toMap.fA_fA] at this ⊢
    omega
  | @crossB k u hu hf _ =>
    intro hd _
    refine ⟨L.toMap.fB u, .refl _, Or.inr ⟨by simpa using hf, ?_⟩⟩
    have := hu.distAcross_le
    have := hB (L.toMap.fB u) (by simpa using hf)
    rw [L.toMap.fB_fB] at this ⊢
    omega

end LineMap

end Sutured.Nice
