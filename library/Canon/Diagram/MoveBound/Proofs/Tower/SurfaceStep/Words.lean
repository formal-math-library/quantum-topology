/-
The words of the walks of a collapsed surface.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.ShortEdges
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapseFilling

/-!
# The words of a collapsed surface

A collapsed surface has the free group on the edges that stay as group: the value of an edge is
the product over its walk off the free edges.  A closed walk with trivial value contracts, and
modulo two the ends of the letters of a value are the ends of the edge.

## Main definitions

* `LowDimensionalTopology.Tower.collapseValue`: the value of an edge.
* `LowDimensionalTopology.Tower.spineLetters`: the letters of the edges that stay.
* `LowDimensionalTopology.Tower.letterEnds`: the ends of a word mod 2.

## Main results

* `LowDimensionalTopology.Tower.IsCollapse.isCocycle_collapseValue`.
* `LowDimensionalTopology.Tower.exists_movesWithin_of_collapseValue`.
* `LowDimensionalTopology.Tower.letterEnds_collapseValue`.
-/

open Finset Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {α : Type*} [LinearOrder α] {K : Finset (Finset α)} {rank : Finset α → ℕ}
  {free : Finset α → Finset α}

/-- The value of an edge: the product over its walk off the free edges. -/
def collapseValue (K : Finset (Finset α)) (free : Finset α → Finset α) (x y : α) :
    FreeGroup (α × α) :=
  walkProd edgeValue (collapseWalk K free K.card x y)

/-- The letters of the edges that are not free, each from its smaller end. -/
def spineLetters (K : Finset (Finset α)) (free : Finset α → Finset α) : Finset (α × α) :=
  (TriangleSurface.vertices K ×ˢ TriangleSurface.vertices K).filter fun i =>
    i.1 < i.2 ∧ ({i.1, i.2} : Finset α) ∈ edges K \ K.image free

/-- The ends of the letters of a word, mod 2. -/
def letterEnds : FreeGroup (α × α) →* Multiplicative (α → ZMod 2) :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (Pi.single i.1 1 + Pi.single i.2 1)

/-- Off the triangles an edge is its own walk. -/
theorem collapseWalk_of_not_fill {x y : α} (h : ¬ triangleFill K x x y) :
    ∀ n, collapseWalk K free n x y = [x, y]
  | 0 => rfl
  | n + 1 => by
    rw [collapseWalk, dif_neg]
    exact fun ⟨c, hc, _⟩ => h ⟨_, hc, by simp, by simp, by simp⟩

/-- The value of a pair is that of its walk backwards, inverse. -/
theorem IsCollapse.collapseValue_symm (hK : IsCollapse K rank free) (x y : α) :
    collapseValue K free y x = (collapseValue K free x y)⁻¹ := by
  by_cases h : triangleFill K x x y
  · exact hK.walkProd_collapseWalk_symm _ x y h
  · have h' : ¬ triangleFill K y y x := fun ⟨s, hs, hy, _, hx⟩ => h ⟨s, hs, hx, hx, hy⟩
    rw [collapseValue, collapseValue, collapseWalk_of_not_fill h, collapseWalk_of_not_fill h']
    simp [walkProd_cons_cons, walkProd_singleton, edgeValue_symm x y]

/-- **The values are a cocycle.** -/
theorem IsCollapse.isCocycle_collapseValue (hK : IsCollapse K rank free) :
    IsCocycle K (collapseValue K free) := by
  refine ⟨fun x => ?_, fun x y => hK.collapseValue_symm x y, fun t ht x hx y hy z hz =>
    hK.walkProd_collapseWalk_mul ⟨t, ht, hx, hy, hz⟩⟩
  have h : ∀ n, collapseWalk K free n x x = [x, x] := fun n => by
    cases n with
    | zero => rfl
    | succ n =>
      rw [collapseWalk, dif_neg]
      exact fun ⟨c, _, hne, _⟩ => hne rfl
  simp [collapseValue, h, walkProd_cons_cons, walkProd_singleton, edgeValue]

/-- A closed walk with trivial value contracts. -/
theorem exists_movesWithin_of_collapseValue {w : List α} {a : α} (h₀ : w.head? = some a)
    (h₁ : w.getLast? = some a) (hc : w.IsChain fun x y => triangleFill K x x y)
    (h : walkProd (collapseValue K free) w = 1) :
    ∃ n, MovesWithin (triangleFill K) n w [a] :=
  ⟨_, IsCollapse.movesWithin_of_walkProd h₀ h₁ hc h⟩

/-- The ends of the letters of a walk are its first and last vertex. -/
theorem letterEnds_walkProd : ∀ (w : List α) (x y : α), w.head? = some x → w.getLast? = some y →
    letterEnds (walkProd edgeValue w) = Multiplicative.ofAdd (Pi.single x 1 + Pi.single y 1)
  | [], _, _, h, _ => by simp at h
  | [a], x, y, hx, hy => by
    obtain rfl : a = x := by simpa using hx
    obtain rfl : a = y := by simpa using hy
    simp [walkProd_singleton, ZModModule.add_self]
  | a :: b :: w, x, y, hx, hy => by
    obtain rfl : a = x := by simpa using hx
    have hstep : letterEnds (edgeValue a b) =
        Multiplicative.ofAdd (Pi.single a 1 + Pi.single b 1) := by
      rcases eq_or_ne a b with rfl | hne
      · simp [edgeValue, ZModModule.add_self]
      · rcases hne.lt_or_gt with h | h
        · rw [edgeValue, if_neg hne, edgeLetter, if_pos h]
          exact FreeGroup.lift_apply_of
        · rw [edgeValue, if_neg hne, edgeLetter, if_neg h.not_gt,
            show FreeGroup.mk [((b, a), false)] = (FreeGroup.of (b, a))⁻¹ from rfl, map_inv,
            letterEnds, FreeGroup.lift_apply_of, ← ofAdd_neg]
          exact congrArg Multiplicative.ofAdd ((ZModModule.neg_eq_self _).trans (add_comm _ _))
    rw [walkProd_cons_cons, map_mul, hstep, letterEnds_walkProd (b :: w) b y rfl
      (by simpa [List.getLast?_cons_cons] using hy), ← ofAdd_add]
    congr 1
    rw [add_assoc]
    congr 1
    rw [← add_assoc, ZModModule.add_self, zero_add]

/-- **The ends of a value** are the ends of its edge. -/
theorem letterEnds_collapseValue {x y : α} (h : triangleFill K x x y) :
    letterEnds (collapseValue K free x y) =
      Multiplicative.ofAdd (Pi.single x 1 + Pi.single y 1) := by
  obtain ⟨h₀, h₁, -⟩ := IsCollapse.collapseWalk_spec (free := free) K.card x y h
  exact letterEnds_walkProd _ x y h₀ h₁

end LowDimensionalTopology.Tower
