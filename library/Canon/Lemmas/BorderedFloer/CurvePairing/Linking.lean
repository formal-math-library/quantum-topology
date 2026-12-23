/-
Which pairs of arcs and which ends of runs are linked, read from the sides.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.WordArcs

/-!
# Linking read from the sides

The four sides are in their order on the boundary of the square cut open at the puncture.  Two arcs
without a common side keep a class exactly when their ends alternate.  Two arcs with one common
side keep it exactly when, turning from the common side, the other end of the second arc comes
first; this only depends on the cyclic order.  For two words the runs are their common subwords,
read forwards in the first and in either direction in the second.

## Main statements

* `BorderedFloer.CurvePairing.ArcSystem.zeroEnd_runSystem_iff`: the class at the end of a run.
* `BorderedFloer.CurvePairing.ArcSystem.hasClass_iff_alternate`: the class of two arcs apart.
* `BorderedFloer.CurvePairing.matched_wordSystem_iff`: matched letters of two words.
-/

namespace BorderedFloer.CurvePairing

set_option synthInstance.maxSize 1000 in
/-- A single common side carries a class when the other end of the second arc is nearer. -/
theorem classCoeff_eq_one_iff : ∀ a b c e : Fin 4, a < b → c < e → ∀ σ,
    HasEqualSides a b c e σ → ¬ HasEqualSides a b c e (oppositeSlot σ) →
    (classCoeff (sidePattern a b c e) σ = 1 ↔
      (if σ.2 then c else e) - (if σ.1 then b else a) <
        (if σ.1 then a else b) - (if σ.1 then b else a)) := by
  decide +kernel

set_option synthInstance.maxSize 1000 in
/-- Two arcs without a common side carry a class when their ends alternate. -/
theorem hasClass_sidePattern_iff : ∀ a b c e : Fin 4, a < b → c < e →
    (∀ σ, ¬ HasEqualSides a b c e σ) →
    (HasClass (sidePattern a b c e) ↔ (c - a < b - a ↔ ¬ e - a < b - a)) := by
  decide +kernel

namespace ArcSystem

open CurveClassification

variable {n n' : ℕ} (B : ArcSystem n) (B' : ArcSystem n')

/-- The coefficient of a single slot with equal sides, in terms of the sides. -/
theorem coeffAt_pairAt_eq_one_iff {z : B.Pos × Bool} {z' : B'.Pos × Bool}
    (h : B.side z = B'.side z') (h' : B.side (B.across z) ≠ B'.side (B'.across z')) :
    B.coeffAt B' (B.pairAt B' z z') (B.slotAt B' z z') = 1 ↔
      B'.side (B'.across z') - B.side z < B.side (B.across z) - B.side z := by
  have hσ := (B.isEqualAt_iff B' _ _).1 ((B.isEqualAt_pairAt B' z z').2 h)
  have hσ' : ¬ HasEqualSides _ _ _ _ _ := fun e =>
    h' ((B.isEqualAt_opposite B' z z').1 ((B.isEqualAt_iff B' _ _).2 e))
  rw [coeffAt, pattern_eq, classCoeff_eq_one_iff _ _ _ _ (B.side_lt _) (B'.side_lt _) _ hσ hσ']
  obtain ⟨⟨p, x⟩, rfl⟩ := B.endpoint.surjective z
  obtain ⟨⟨q, y⟩, rfl⟩ := B'.endpoint.surjective z'
  cases x <;> cases y <;> simp [pairAt, slotAt, across]

/-- The class at the end of a run. -/
theorem zeroEnd_runSystem_iff {x : B.Point B'} (h : B.Matched B' x)
    (h' : ¬ B.Matched B' (B.shift B' x)) :
    (B.runSystem B').zeroEnd x ↔ B'.side (B'.across (x.2.1, x.2.2)) - B.side (x.1, true) <
      B.side (B.across (x.1, true)) - B.side (x.1, true) :=
  B.coeffAt_pairAt_eq_one_iff B' h fun e => h' ((B.matched_shift_iff B' x).2 e)

/-- The class at the start of a run. -/
theorem zeroStart_runSystem_iff {x : B.Point B'} (h : B.Matched B' x)
    (h' : ¬ B.Matched B' ((B.shift B').symm x)) :
    (B.runSystem B').zeroStart x ↔ B'.side (B'.across (x.2.1, !x.2.2)) - B.side (x.1, false) <
      B.side (B.across (x.1, false)) - B.side (x.1, false) :=
  B.coeffAt_pairAt_eq_one_iff B' ((B.matched_iff_behind B' x).1 h) fun e =>
    h' ((B.matched_shift_symm_iff B' x).2 e)

/-- Two arcs apart have a class exactly when their ends alternate. -/
theorem hasClass_iff_alternate {P : B.Arc × B'.Arc} (h : ∀ σ, ¬ B.IsEqualAt B' P σ) :
    HasClass (B.pattern B' P) ↔
      (B'.side (B'.endpoint (P.2, false)) - B.side (B.endpoint (P.1, false)) <
          B.side (B.endpoint (P.1, true)) - B.side (B.endpoint (P.1, false)) ↔
        ¬ B'.side (B'.endpoint (P.2, true)) - B.side (B.endpoint (P.1, false)) <
          B.side (B.endpoint (P.1, true)) - B.side (B.endpoint (P.1, false))) := by
  rw [pattern_eq]
  exact hasClass_sidePattern_iff _ _ _ _ (B.side_lt _) (B'.side_lt _) fun σ e =>
    h σ ((B.isEqualAt_iff B' P σ).2 e)

end ArcSystem

section words

open CurveUniqueness

variable {k n k' n' : ℕ} {w : Fin (k + 1) → ZMod 4} {w' : Fin (k' + 1) → ZMod 4}
  (hw : IsReducedWord w) (Φ : GL (Fin n) (ZMod 2)) (hw' : IsReducedWord w')
  (Φ' : GL (Fin n') (ZMod 2))

/-- Letters are matched when they are equal, or opposite if the second word is read backwards. -/
theorem matched_wordSystem_iff (i : Fin (k + 1)) (j : Fin (k' + 1)) (b : Bool) :
    (wordSystem w hw Φ).Matched (wordSystem w' hw' Φ') (i, j, b) ↔
      w i = if b then w' j else w' j + 2 := by
  show inSide (w i) = letterSide w' (j, b) ↔ _
  cases b <;> simp only [letterSide, Bool.false_eq_true, if_false, if_true] <;>
    generalize w i = p <;> generalize w' j = q <;> revert p q <;> decide

/-- A step goes to the next letter of the first word and to a neighbour in the second. -/
theorem shift_wordSystem (i : Fin (k + 1)) (j : Fin (k' + 1)) (b : Bool) :
    (wordSystem w hw Φ).shift (wordSystem w' hw' Φ') (i, j, b) =
      (i + 1, if b then j + 1 else j - 1, b) := by
  show (((wordSystem w hw Φ).across (i, true)).1, ((wordSystem w' hw' Φ').across (j, b)).1, b) = _
  rw [across_wordSystem_true]
  cases b
  · rw [across_wordSystem_false]; rfl
  · rw [across_wordSystem_true]; rfl

/-- A step carries a value along the arcs of the two words. -/
theorem transport_wordSystem (i : Fin (k + 1)) (j : Fin (k' + 1)) (b : Bool)
    (u : Matrix (Fin n) (Fin n') (ZMod 2)) :
    ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).transport (i, j, b) u =
      ((arcMatrix Φ i)⁻¹).1.transpose * u *
        (if b then (arcMatrix Φ' j).1 else ((arcMatrix Φ' (j - 1))⁻¹).1).transpose := by
  show (wordSystem w hw Φ).fromLower _ _ _ ((wordSystem w hw Φ).toLower _ _ _ u) = _
  rw [across_wordSystem_true]
  cases b
  · rw [across_wordSystem_false]
    cases h : isRising w i <;> cases h' : isRising w' (j - 1) <;>
      simp [ArcSystem.fromLower, ArcSystem.toLower, ArcSystem.gauge, letterEnd, h, h',
        transposeUnit, Matrix.mul_assoc]
  · rw [across_wordSystem_true]
    cases h : isRising w i <;> cases h' : isRising w' j <;>
      simp [ArcSystem.fromLower, ArcSystem.toLower, ArcSystem.gauge, letterEnd, h, h',
        transposeUnit, Matrix.mul_assoc]

end words

end BorderedFloer.CurvePairing
