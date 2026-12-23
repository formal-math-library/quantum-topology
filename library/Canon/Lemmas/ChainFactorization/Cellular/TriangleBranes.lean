/-
A functional on cells with four branes that sees the nodes of a square.
-/
import Canon.Lemmas.ChainFactorization.ConstantTheory.PointCount
import Canon.Lemmas.ChainFactorization.OpenPresentation.Invariance

/-!
# Triangles with three given branes

With four branes, whether a cell of dimension zero has a triangle on the branes `0, 1, 2` in this
cyclic order does not change under the relations.  So it separates the two nodal squares.

* `ChainFactorization.respectsRelations_cornerValue`: the functional respects the relations.
-/

noncomputable section

namespace ChainFactorization

/-- Whether an item is a disc with three slots and the branes `0, 1, 2` in this cyclic order. -/
def corner012 {W CI OI OO : Type} : CellItem (Fin 4) W CI OI OO → Bool
  | .disc [(_, some a), (_, some b), (_, some c)] =>
    decide ((a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1))
  | _ => false

theorem corner012_of_length {W CI OI OO : Type} {w : List (ℕ × Option (Fin 4))}
    (h : w.length ≠ 3) : corner012 (.disc w : CellItem (Fin 4) W CI OI OO) = false := by
  rcases w with _ | ⟨⟨i, _ | a⟩, _ | ⟨⟨j, _ | b⟩, _ | ⟨⟨k, _ | c⟩, _ | q⟩⟩⟩ <;>
    first | rfl | simp at h

theorem corner012_mapSlots {W CI OI OO : Type} (f : ℕ → ℕ) (x : CellItem (Fin 4) W CI OI OO) :
    corner012 (x.mapSlots f) = corner012 x := by
  rcases x with _ | w | _ | _ | _ | _ | _ <;> try rfl
  rcases w with _ | ⟨⟨i, _ | a⟩, _ | ⟨⟨j, _ | b⟩, _ | ⟨⟨k, _ | c⟩, _ | q⟩⟩⟩ <;> rfl

theorem corner012_mapEnds {W CI OI OO : Type} (f : ℕ → ℕ) (x : CellItem (Fin 4) W CI OI OO) :
    corner012 (x.mapEnds f) = corner012 x := by
  rcases x with _ | _ | _ | _ | _ | _ | _ <;> rfl

theorem corner012_rotate {W CI OI OO : Type} (h : ℕ × Option (Fin 4))
    (t : List (ℕ × Option (Fin 4))) :
    corner012 (.disc (t ++ [h]) : CellItem (Fin 4) W CI OI OO) =
      corner012 (.disc (h :: t) : CellItem (Fin 4) W CI OI OO) := by
  by_cases ht : t.length = 2
  · rcases t with _ | ⟨⟨j, b⟩, _ | ⟨⟨k, c⟩, _ | q⟩⟩ <;> simp at ht
    obtain ⟨i, a⟩ := h
    rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;>
      try simp [corner012]
    revert a b c
    decide
  · rw [corner012_of_length (by simp; omega), corner012_of_length (by simp; omega)]

open Classical in
/-- The cells of dimension zero with such a triangle. -/
def cornerValue {α β : OpenClosedBoundary (Fin 4)} (l : CellList α β) : ℚ :=
  if l.degree 0 = 0 ∧ l.any corner012 then 1 else 0

theorem respectsRelations_cornerValue {α β : OpenClosedBoundary (Fin 4)} (hα : α.numClosed = 0) :
    RespectsRelations ℚ 0 (cornerValue : CellList α β → ℚ) := by
  intro l c l' hl h
  have key : l.degree 0 = 0 → c = 1 ∧ l'.any corner012 = l.any corner012 := fun h0 => by
    cases h with
    | rename l f => simp [Function.comp_def, corner012_mapSlots]
    | exchange pre post x y =>
      simp [hl.item_degree_eq_zero h0 (x := x) (by simp), Bool.or_left_comm]
    | rotate pre post a t =>
      have := hl.item_degree_eq_zero h0 (x := .disc (a :: t)) (by simp)
      simp [CellItem.degree, CellItem.cellDim, CellItem.detCount] at this
      simp [CellItem.rotationSign, this, corner012_rotate]
    | reverse pre post a b => simp [corner012]
    | absorbBivalent pre post a b y la lb hy =>
      simp [Function.comp_def, corner012_mapEnds, corner012_of_length]
      rfl
    | absorbUnit pre post a b la lb q r hla hlast =>
      obtain ⟨p, v, rfl, rfl, hw, hlast⟩ := hl.unit_branes hα (a := a) (b := b) (lb := lb)
        (la := la) (w := [q, r]) (by simp) (by simp) (by simp)
      rcases v with _ | ⟨⟨q₀, k⟩, _ | ⟨⟨r₀, k'⟩, _ | _⟩⟩ <;> simp at hw
      obtain ⟨rfl, rfl⟩ := hw
      simp at hlast
      subst hlast
      have hf : corner012 (.disc [(a, some k'), (q₀, some k), (r₀, some k')] :
          CellItem (Fin 4) (Fin β.numClosed) (Fin α.numClosed)
            (Fin α.numOpen) (Fin β.numOpen)) = false := by
        simp [corner012]
        omega
      simp [corner012_of_length, hf]
      simp [corner012]
    | absorbUnitPair pre post a b x lb hlb => simp [corner012]
    | unitAtDisc pre post a b la lb w hw hla hlast =>
      have := hl.item_degree_eq_zero h0 (x := .disc ((a, la) :: w)) (by simp)
      simp [CellItem.degree, CellItem.cellDim, CellItem.detCount] at this
      omega
    | unitAtAnnulus pre post a b la lb e v w hv hla hlast =>
      have := hl.item_degree_eq_zero h0 (x := .annulus e (v ++ (a, la) :: w)) (by simp)
      have := List.length_pos_iff.2 hv
      simp [CellItem.degree, CellItem.cellDim, CellItem.detCount] at *
      omega
  refine ⟨fun _ hd => ?_, fun hn => ?_⟩
  · by_cases h0 : l.degree 0 = 0
    · simp [cornerValue, hd, h0, key h0]
    · simp [cornerValue, hd, h0]
  · obtain rfl : c = 0 := by_contra fun hc => hn ⟨h.isNodal hl hc, h.degree_eq hc⟩
    have : l.degree 0 ≠ 0 := fun h0 => zero_ne_one (key h0).1
    simp [cornerValue, this]

end ChainFactorization

end
