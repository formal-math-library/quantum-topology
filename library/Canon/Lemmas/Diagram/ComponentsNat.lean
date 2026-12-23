/-
The number of components of a diagram code, computed on natural numbers.
-/
import Canon.Lemmas.LinkPoly.JonesTableNat

/-!
# Counting the components of a diagram code on natural numbers

The number of components of a code `D` is the number of cycles of "along an arc, then across the
crossing", halved, plus the number of components without crossings.  With the darts numbered
`4 c + i` and the arcs given by a list, the cycles are counted on natural numbers, which the
kernel evaluates on binary numbers: `Diagram.PD.numComponentsB_eq_componentsNat`.  The
hypothesis, that the list is the table of the arcs of the code, is decided by computation.
-/

namespace Diagram

namespace PD

/-- The number of the dart across the crossing: `4 c + i` goes to `4 c + (i + 2) % 4`. -/
theorem dartNumber_opp (D : PD) (d : D.Dart) : dartNumber (D.opp d) = Nat.xor (dartNumber d) 2 := by
  obtain ⟨c, i⟩ := d
  have hi : ZMod.val i < 4 := ZMod.val_lt i
  have key : ∀ i : ZMod 4, ZMod.val (i + 2) = ZMod.val i ^^^ 2 := by decide
  show 4 * c.val + ZMod.val (i + 2) = (4 * c.val + ZMod.val i) ^^^ 2
  rw [key, four_mul_add_xor _ hi (by omega)]

/-- The number of components of a code, computed on numbers: `T` is the table of the arcs as a
number with `N` digits in base `N`, for the `N` darts, and `l` the number of components without
crossings. -/
def componentsNat (T N l : ℕ) : ℕ :=
  Nat.add (Nat.div (leastCount (fun j => Nat.xor (look T N j) 2) N N) 2) l

/-- The number of components computed from the list `t` of the arcs is the number computed on
natural numbers from the same list. -/
theorem componentsOf_edgeOfTable (D : PD) (t : List (ℕ × ℕ)) :
    D.componentsOf (D.edgeOfTable t) =
      componentsNat (D.arcNat t) (4 * D.numCrossings) D.loops := by
  unfold componentsOf componentsNat
  rw [D.cyclesOf_eq_leastCount _ (fun j => Nat.xor (look (D.arcNat t) (4 * D.numCrossings) j) 2)]
  · rfl
  · intro d
    rw [dartNumber_opp, look_arcNat]

/-- **The number of components of a code from the list of its arcs**, counted on natural
numbers. -/
theorem numComponentsB_eq_componentsNat (D : PD) (t : List (ℕ × ℕ))
    (h : ∀ d, D.edge d = D.edgeOfTable t d) :
    D.numComponentsB = componentsNat (D.arcNat t) (4 * D.numCrossings) D.loops :=
  (D.numComponents_eq_componentsOf h).trans (D.componentsOf_edgeOfTable t)

/-- The number of components of a code is `m` when the list `t` is the table of its arcs and the
count on natural numbers gives `m`; both hypotheses are decided by computation. -/
theorem numComponentsB_eq_of_natTable (D : PD) (t : List (ℕ × ℕ)) (m : ℕ)
    (h : (∀ d, D.edge d = D.edgeOfTable t d) ∧
      componentsNat (D.arcNat t) (4 * D.numCrossings) D.loops = m) :
    D.numComponentsB = m :=
  (D.numComponentsB_eq_componentsNat t h.1).trans h.2

end PD

end Diagram
