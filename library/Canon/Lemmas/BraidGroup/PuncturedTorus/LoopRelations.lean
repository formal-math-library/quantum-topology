/-
The reflection equations of the loops of the last point.
-/
import Canon.Lemmas.BraidGroup.PuncturedTorus.Translations

/-!
# Relations between the standard loops

Translations of different points along one coordinate commute, and the translation of the point
before the last is `T X T`, so the loops of the last point satisfy the reflection equations
`T X T X = X T X T` and `T Y T Y = Y T Y T` (`horizontalLoop_reflection`,
`verticalLoop_reflection`).
-/

namespace PuncturedTorusBraid

variable {hole : Prop} {m : ℕ}

/-- Translations along the second coordinate compose by adding. -/
theorem cls_moveBy_zero_add (k l : Fin (m + 1) → ℤ) :
    cls hole (baseCoord m) (moveBy 0 (k + l) (baseCoord m)) =
      cls hole (baseCoord m) (moveBy 0 l (baseCoord m)) *
        cls hole (baseCoord m) (moveBy 0 k (baseCoord m)) := by
  have hbase : ∀ j : Fin (m + 1) → ℤ, moveBy 0 j (baseCoord m) ∈ xOrdered 1 := fun j => by
    simpa [xOrdered, baseCoord_mem_Ioo] using fun _ _ h => baseCoord_lt h
  have hb : baseCoord m ∈ xOrdered 1 := by simpa using hbase 0
  rw [cls_trans (admissible_xOrdered 1) (convex_xOrdered 1) hb (hbase k) (hbase (k + l)),
    cls_moveBy (admissible_xOrdered 1) (convex_xOrdered 1) (hbase k) (hbase (k + l)) 1 0 (-k),
    moveBy_moveBy, moveBy_moveBy, add_zero, neg_add_cancel, neg_add_cancel_left, moveBy_zero,
    Equiv.Perm.coe_one, Function.comp_id, Function.comp_id]

/-- Translations along the first coordinate compose by adding. -/
theorem cls_moveBy_add_zero (k l : Fin (m + 1) → ℤ) :
    cls hole (baseCoord m) (moveBy (k + l) 0 (baseCoord m)) =
      cls hole (baseCoord m) (moveBy l 0 (baseCoord m)) *
        cls hole (baseCoord m) (moveBy k 0 (baseCoord m)) := by
  have hb : baseCoord m ∈ yOrdered 1 := ⟨baseCoord_mem_Ioo, fun _ _ h => baseCoord_lt h⟩
  have hbase : ∀ j : Fin (m + 1) → ℤ, moveBy j 0 (baseCoord m) ∈ yOrdered 1 := fun j => by
    simpa [yOrdered, xOrdered, flipCoord] using hb
  rw [cls_trans (admissible_yOrdered 1) (convex_yOrdered 1) hb (hbase k) (hbase (k + l)),
    cls_moveBy (admissible_yOrdered 1) (convex_yOrdered 1) (hbase k) (hbase (k + l)) 1 (-k) 0,
    moveBy_moveBy, moveBy_moveBy, add_zero, neg_add_cancel, neg_add_cancel_left, moveBy_zero,
    Equiv.Perm.coe_one, Function.comp_id, Function.comp_id]

/-- The horizontal loop of a point from that of its right neighbour. -/
theorem horizontalLoop_castSucc (i : Fin m) :
    EllipticBraid.horizontalLoop hole i.castSucc = EllipticBraid.exchange hole (n := m + 1) i *
      EllipticBraid.horizontalLoop hole i.succ * EllipticBraid.exchange hole (n := m + 1) i := by
  rw [horizontalLoop_eq_cls, horizontalLoop_eq_cls]
  exact cls_translate_snd_castSucc i

/-- The vertical loop of a point from that of its right neighbour. -/
theorem verticalLoop_castSucc (i : Fin m) :
    EllipticBraid.verticalLoop hole i.castSucc = EllipticBraid.exchange hole (n := m + 1) i *
      EllipticBraid.verticalLoop hole i.succ * EllipticBraid.exchange hole (n := m + 1) i := by
  rw [verticalLoop_eq_cls, verticalLoop_eq_cls]
  exact cls_translate_fst_castSucc i

/-- The reflection equation of the horizontal loop and the exchange of the last two points. -/
theorem horizontalLoop_reflection (i : Fin m) (hi : i.succ = Fin.last m) :
    EllipticBraid.exchange hole (n := m + 1) i * EllipticBraid.horizontalLoop hole (Fin.last m) *
        EllipticBraid.exchange hole (n := m + 1) i *
        EllipticBraid.horizontalLoop hole (Fin.last m) =
      EllipticBraid.horizontalLoop hole (Fin.last m) *
        (EllipticBraid.exchange hole (n := m + 1) i *
          EllipticBraid.horizontalLoop hole (Fin.last m) *
          EllipticBraid.exchange hole (n := m + 1) i) := by
  have h := cls_translate_snd_castSucc (hole := hole) i
  rw [hi, ← horizontalLoop_eq_cls (p := Fin.last m)] at h
  have key : ∀ k l : Fin (m + 1) → ℤ,
      cls hole (baseCoord m) (moveBy 0 k (baseCoord m)) *
          cls hole (baseCoord m) (moveBy 0 l (baseCoord m)) =
        cls hole (baseCoord m) (moveBy 0 l (baseCoord m)) *
          cls hole (baseCoord m) (moveBy 0 k (baseCoord m)) := fun k l => by
    rw [← cls_moveBy_zero_add, ← cls_moveBy_zero_add, add_comm l k]
  rw [← h, horizontalLoop_eq_cls]
  exact key _ _

/-- The reflection equation of the vertical loop and the exchange of the last two points. -/
theorem verticalLoop_reflection (i : Fin m) (hi : i.succ = Fin.last m) :
    EllipticBraid.exchange hole (n := m + 1) i * EllipticBraid.verticalLoop hole (Fin.last m) *
        EllipticBraid.exchange hole (n := m + 1) i *
        EllipticBraid.verticalLoop hole (Fin.last m) =
      EllipticBraid.verticalLoop hole (Fin.last m) *
        (EllipticBraid.exchange hole (n := m + 1) i *
          EllipticBraid.verticalLoop hole (Fin.last m) *
          EllipticBraid.exchange hole (n := m + 1) i) := by
  have h := cls_translate_fst_castSucc (hole := hole) i
  rw [hi, ← verticalLoop_eq_cls (p := Fin.last m)] at h
  have key : ∀ k l : Fin (m + 1) → ℤ,
      cls hole (baseCoord m) (moveBy k 0 (baseCoord m)) *
          cls hole (baseCoord m) (moveBy l 0 (baseCoord m)) =
        cls hole (baseCoord m) (moveBy l 0 (baseCoord m)) *
          cls hole (baseCoord m) (moveBy k 0 (baseCoord m)) := fun k l => by
    rw [← cls_moveBy_add_zero, ← cls_moveBy_add_zero, add_comm l k]
  rw [← h, verticalLoop_eq_cls]
  exact key _ _

end PuncturedTorusBraid
