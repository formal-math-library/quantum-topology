/-
The nice structure with the arcs cut into short chords, as a module.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.EdgeMatrix
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Exchange

/-!
# Subdivision of an arc system

Each arc is cut where it would pass a side, which leaves chords of length one joined by arrows of
the differential.  The places along an arc have weights `0, 1, 2, 3`, which the actions and the
differential of the resulting module all raise.

## Main definitions

* `BorderedFloer.CurvePairing.ArcSystem.Cut`: the basis.
* `BorderedFloer.CurvePairing.ArcSystem.subdivision`: the module.
-/

namespace BorderedFloer.CurvePairing

open CurveClassification CurveTwist

/-- The segment of a weight, by its lower side. -/
def weightSegment (w : Fin 4) : Fin 4 :=
  ![2, 1, 1, 0] w

namespace ArcSystem

variable {n : ℕ} (B : ArcSystem n)

/-- The places of a weight are on the arcs that cover its segment. -/
abbrev IsPoint (p : B.Arc) (w : Fin 4) : Prop :=
  B.endSideAt (p, false) ≤ weightSegment w ∧ weightSegment w < B.endSideAt (p, true)

/-- The places of the chords. -/
abbrev Cut : Type := {x : B.Arc × Fin 4 // B.IsPoint x.1 x.2}

/-- The edge to a place, if there is one. -/
def pointEdge (p : B.Arc) (w : Fin 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)) : Edge B.Cut n :=
  if h : B.IsPoint p w then some (⟨(p, w), h⟩, M) else none

/-- An edge to a place only leads to that place. -/
theorem pointEdge_eq_some {p : B.Arc} {w : Fin 4} {M M' : Matrix (Fin n) (Fin n) (ZMod 2)}
    {y : B.Cut} (h : B.pointEdge p w M = some (y, M')) : y.1 = (p, w) ∧ M' = M := by
  rw [pointEdge] at h
  split_ifs at h
  cases h
  exact ⟨rfl, rfl⟩

/-- The weight at an end on one of the middle sides. -/
def endWeight (e : B.Arc × Bool) : Fin 4 :=
  if e.2 then 4 - B.endSideAt e else 2 - B.endSideAt e

/-- The matrix of the last chord of an arc, if it is a chord at the given side. -/
def lastLink (p : B.Arc) (s : Fin 4) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  if B.endSideAt (p, true) = s then (B.link p).1 else 1

/-- The arrows of the differential. -/
def pointStep (x : B.Cut) : Edge B.Cut n :=
  if x.1.2 < 2 then B.pointEdge x.1.1 (x.1.2 + 2) 1 else none

/-- The chords in the top segment end at crossings. -/
def pointStep₁ (x : B.Cut) : Edge B.Cut n :=
  if x.1.2 = 0 then
    B.pointEdge (B.hop 1 (x.1.1, true)).1 (B.endWeight (B.hop 1 (x.1.1, true)))
      (B.link x.1.1).1
  else none

/-- The chords in the middle segment. -/
def pointStep₂ (x : B.Cut) : Edge B.Cut n :=
  if x.1.2 = 1 then B.pointEdge x.1.1 2 (B.lastLink x.1.1 2) else none

/-- The end at the side `2` of the crossing at a place, if the place is one. -/
def crossingEnd (x : B.Cut) : Option (B.Arc × Bool) :=
  if x.1.2 = 0 ∧ B.endSideAt (x.1.1, false) = 2 then some (x.1.1, false)
  else if x.1.2 = 2 ∧ B.endSideAt (x.1.1, true) = 2 then some (x.1.1, true) else none

/-- The chords in the bottom segment start at crossings. -/
def pointStep₃ (x : B.Cut) : Edge B.Cut n :=
  match B.crossingEnd x with
  | none => none
  | some e => B.pointEdge (B.hop 0 e).1 3 (B.lastLink (B.hop 0 e).1 1)

/-- The places before an arrow of the differential. -/
theorem pointStep_eq_some {x y : B.Cut} {M : Matrix (Fin n) (Fin n) (ZMod 2)}
    (h : B.pointStep x = some (y, M)) :
    x.1.2 < 2 ∧ y.1 = (x.1.1, x.1.2 + 2) := by
  rw [pointStep] at h
  split_ifs at h with hx
  exact ⟨hx, (B.pointEdge_eq_some h).1⟩

/-- The places before a chord of the top segment. -/
theorem pointStep₁_eq_some {x y : B.Cut} {M : Matrix (Fin n) (Fin n) (ZMod 2)}
    (h : B.pointStep₁ x = some (y, M)) :
    x.1.2 = 0 ∧ ((y.1.2 = 1 ∧ B.endSideAt (y.1.1, false) = 1) ∨
      (y.1.2 = 3 ∧ B.endSideAt (y.1.1, true) = 1)) := by
  rw [pointStep₁] at h
  split_ifs at h with hx
  refine ⟨hx, ?_⟩
  have hb : B.endSideAt (x.1.1, true) = 3 := by
    have := x.2.2
    rw [hx] at this
    revert this
    generalize B.endSideAt (x.1.1, true) = b
    revert b; decide
  have hs := B.endSideAt_hop (k := 1) (e := (x.1.1, true)) (by rw [hb]; decide)
  rw [(B.pointEdge_eq_some h).1]
  revert hs
  generalize B.hop 1 (x.1.1, true) = e
  obtain ⟨q, _ | _⟩ := e <;> intro hs
  · exact Or.inl ⟨by simp [endWeight, hs], hs⟩
  · exact Or.inr ⟨by simp only [endWeight, hs, if_true]; decide, hs⟩

/-- The places before a chord of the middle segment. -/
theorem pointStep₂_eq_some {x y : B.Cut} {M : Matrix (Fin n) (Fin n) (ZMod 2)}
    (h : B.pointStep₂ x = some (y, M)) : x.1.2 = 1 ∧ y.1.2 = 2 := by
  rw [pointStep₂] at h
  split_ifs at h with hx
  exact ⟨hx, by rw [(B.pointEdge_eq_some h).1]⟩

/-- The places before a chord of the bottom segment. -/
theorem pointStep₃_eq_some {x y : B.Cut} {M : Matrix (Fin n) (Fin n) (ZMod 2)}
    (h : B.pointStep₃ x = some (y, M)) :
    y.1.2 = 3 ∧ ((x.1.2 = 0 ∧ B.endSideAt (x.1.1, false) = 2) ∨
      (x.1.2 = 2 ∧ B.endSideAt (x.1.1, true) = 2)) := by
  rw [pointStep₃] at h
  split at h
  · exact absurd h (by simp)
  · next e he =>
    refine ⟨by rw [(B.pointEdge_eq_some h).1], ?_⟩
    rw [crossingEnd] at he
    split_ifs at he with h₁ h₂
    exacts [Or.inl h₁, Or.inr h₂]

/-- An arrow of the differential and a chord do not compose. -/
theorem pointStep₁_mul_pointStep : edgeMatrix B.pointStep₁ * edgeMatrix B.pointStep = 0 :=
  edgeMatrix_mul_eq_zero fun x y M h => by
    obtain ⟨-, hy⟩ := B.pointStep₁_eq_some h
    rw [pointStep]
    split_ifs with hlt
    · rcases hy with ⟨hy, hs⟩ | ⟨hy, -⟩
      · rw [pointEdge, dif_neg]
        rintro ⟨h₁, -⟩
        rw [hs, hy] at h₁
        revert h₁; decide
      · rw [hy] at hlt
        exact absurd hlt (by decide)
    · rfl

/-- An arrow of the differential and a chord do not compose. -/
theorem pointStep_mul_pointStep₁ : edgeMatrix B.pointStep * edgeMatrix B.pointStep₁ = 0 :=
  edgeMatrix_mul_eq_zero fun x y M h => by
    obtain ⟨hx, hy⟩ := B.pointStep_eq_some h
    rw [pointStep₁, if_neg]
    simp only [hy]
    revert hx
    generalize x.1.2 = w
    revert w; decide

/-- An arrow of the differential and a chord do not compose. -/
theorem pointStep₂_mul_pointStep : edgeMatrix B.pointStep₂ * edgeMatrix B.pointStep = 0 :=
  edgeMatrix_mul_eq_zero fun x y M h => by
    obtain ⟨-, hy⟩ := B.pointStep₂_eq_some h
    rw [pointStep, if_neg]
    rw [hy]; decide

/-- An arrow of the differential and a chord do not compose. -/
theorem pointStep_mul_pointStep₂ : edgeMatrix B.pointStep * edgeMatrix B.pointStep₂ = 0 :=
  edgeMatrix_mul_eq_zero fun x y M h => by
    obtain ⟨hx, hy⟩ := B.pointStep_eq_some h
    rw [pointStep₂, if_neg]
    simp only [hy]
    revert hx
    generalize x.1.2 = w
    revert w; decide

/-- An arrow of the differential and a chord do not compose. -/
theorem pointStep₃_mul_pointStep : edgeMatrix B.pointStep₃ * edgeMatrix B.pointStep = 0 :=
  edgeMatrix_mul_eq_zero fun x y M h => by
    obtain ⟨hy, -⟩ := B.pointStep₃_eq_some h
    rw [pointStep, if_neg]
    rw [hy]; decide

/-- An arrow of the differential and a chord do not compose. -/
theorem pointStep_mul_pointStep₃ : edgeMatrix B.pointStep * edgeMatrix B.pointStep₃ = 0 :=
  edgeMatrix_mul_eq_zero fun x y M h => by
    obtain ⟨hx, hy⟩ := B.pointStep_eq_some h
    have hb := x.2.2
    rw [pointStep₃, show B.crossingEnd y = none from ?_]
    simp only [crossingEnd, hy]
    revert hx hb
    generalize x.1.2 = w
    generalize B.endSideAt (x.1.1, false) = a
    generalize B.endSideAt (x.1.1, true) = b
    intro hx hb
    split_ifs with h₁ h₂
    · obtain ⟨h, -⟩ := h₁; clear hb; revert hx h; revert w; decide
    · clear h₁; revert hx hb h₂; revert w b; decide
    · rfl

/-- The idempotent of a place. -/
def pointIdem (z : B.Cut × Fin n) : ZMod 2 :=
  sideIdem z.1.1.2

/-- The weight of a place. -/
def pointWeight (z : B.Cut × Fin n) : ℕ :=
  z.1.1.2.val

/-- The subdivided arc system as a module. -/
def subdivision : TorusModule (B.Cut × Fin n) where
  idem := B.pointIdem
  d := edgeMatrix B.pointStep
  act₁ := edgeMatrix B.pointStep₁
  act₂ := edgeMatrix B.pointStep₂
  act₃ := edgeMatrix B.pointStep₃
  idem_d a b h := by
    obtain ⟨M, hM⟩ := exists_eq_some_of_edgeMatrix_ne_zero h
    obtain ⟨-, hy⟩ := B.pointStep_eq_some hM
    simp only [pointIdem, hy]
    exact (sideIdem_add_two _).symm
  isSupported₁ a b h := by
    obtain ⟨M, hM⟩ := exists_eq_some_of_edgeMatrix_ne_zero h
    obtain ⟨hx, hy⟩ := B.pointStep₁_eq_some hM
    rcases hy with ⟨hy, -⟩ | ⟨hy, -⟩ <;> simp only [pointIdem, hx, hy] <;> decide
  isSupported₂ a b h := by
    obtain ⟨M, hM⟩ := exists_eq_some_of_edgeMatrix_ne_zero h
    obtain ⟨hx, hy⟩ := B.pointStep₂_eq_some hM
    simp only [pointIdem, hx, hy]
    decide
  isSupported₃ a b h := by
    obtain ⟨M, hM⟩ := exists_eq_some_of_edgeMatrix_ne_zero h
    obtain ⟨hy, hx⟩ := B.pointStep₃_eq_some hM
    rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> simp only [pointIdem, hx, hy] <;> decide
  d_mul_d := edgeMatrix_mul_eq_zero fun x y M h => by
    obtain ⟨hx, hy⟩ := B.pointStep_eq_some h
    rw [pointStep, if_neg]
    simp only [hy]
    revert hx
    generalize x.1.2 = w
    revert w; decide
  d_mul_act₁ := by rw [B.pointStep_mul_pointStep₁, B.pointStep₁_mul_pointStep]
  d_mul_act₂ := by rw [B.pointStep_mul_pointStep₂, B.pointStep₂_mul_pointStep]
  d_mul_act₃ := by rw [B.pointStep_mul_pointStep₃, B.pointStep₃_mul_pointStep]
  act₂_mul_act₁ := edgeMatrix_mul_eq_zero fun x y M h => by
    obtain ⟨-, hy⟩ := B.pointStep₂_eq_some h
    rw [pointStep₁, if_neg]
    rw [hy]; decide
  act₃_mul_act₂ := edgeMatrix_mul_eq_zero fun x y M h => by
    obtain ⟨hy, -⟩ := B.pointStep₃_eq_some h
    rw [pointStep₂, if_neg]
    rw [hy]; decide

/-- The differential and the actions raise the weight. -/
theorem lifts_subdivision :
    Lifts B.pointWeight 1 B.subdivision.d ∧ Lifts B.pointWeight 1 B.subdivision.act₁ ∧
      Lifts B.pointWeight 1 B.subdivision.act₂ ∧ Lifts B.pointWeight 1 B.subdivision.act₃ := by
  refine ⟨fun a b h => ?_, fun a b h => ?_, fun a b h => ?_, fun a b h => ?_⟩ <;>
    obtain ⟨M, hM⟩ := exists_eq_some_of_edgeMatrix_ne_zero h <;> simp only [pointWeight]
  · obtain ⟨hx, hy⟩ := B.pointStep_eq_some hM
    simp only [hy]
    revert hx
    generalize a.1.1.2 = w
    revert w; decide
  · obtain ⟨hx, hy⟩ := B.pointStep₁_eq_some hM
    rcases hy with ⟨hy, -⟩ | ⟨hy, -⟩ <;> rw [hx, hy] <;> decide
  · obtain ⟨hx, hy⟩ := B.pointStep₂_eq_some hM
    rw [hx, hy]; decide
  · obtain ⟨hy, hx⟩ := B.pointStep₃_eq_some hM
    rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> rw [hx, hy] <;> decide

end ArcSystem

end BorderedFloer.CurvePairing
