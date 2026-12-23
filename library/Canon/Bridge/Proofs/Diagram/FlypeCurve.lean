import Canon.Bridge.Proofs.Diagram.Code
import Canon.Bridge.Proofs.Diagram.FlypeEval
import Canon.Bridge.Proofs.Diagram.FlypeRow

/-!
# The flyping curve of a row

On the code `Diagram.PD` of the closure of a tangle, a crossing and a tangle in a row, the curve
through the crossing and through the two outer joins is a flyping circle, with the crossings of
the second tangle on one side.

## Main results

* `Canon.FlypeRow.isFlypingCircle`
* `Canon.FlypeRow.isFlypeTangle`
-/

namespace Canon

open Sum UnorientedVirtualTangleDiagram

namespace FlypeRow


variable {A C : UnorientedVirtualTangleDiagram 4} {p : Bool}
variable (hN : (before A C p).IsPlanar)

/-- An end is one of the four. -/
theorem four_cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  decide

/-- The code with labelled darts of the closure before the flype. -/
abbrev code : _root_.Diagram.PD := _root_.Diagram.PD.ofUnoriented (before A C p) hN

/-- The crossing between the tangles, as a crossing of the code. -/
def crossMid : (code hN).Crossing := mid A C p

/-- The dart of the crossing between the tangles at its end `i`, as a number. -/
def dartIndex (q : Bool) (i : Fin 4) : ZMod 4 := slot q i

variable (p) in
/-- The dart of the crossing between the tangles at its lower left end. -/
def firstSlot : ZMod 4 := dartIndex p 0

/-- A slot of the left tangle, as a dart of the code. -/
def dartA (z : Fin A.numCrossings × Fin 4) : (code hN).Dart := inA A C p z

/-- A slot of the right tangle, as a dart of the code. -/
def dartC (z : Fin C.numCrossings × Fin 4) : (code hN).Dart := inC A C p z

/-- The dart of the crossing between the tangles at its end `i`. -/
def dartX (i : Fin 4) : (code hN).Dart := atMid A C p i

/-- The lower outer join, read as the dart with which it leaves the right tangle. -/
def pointR₁ : (code hN).Dart := labA A C p (inr 0)

/-- The upper outer join, read as the dart with which it leaves the right tangle. -/
def pointR₂ : (code hN).Dart := labA A C p (inr 3)

/-- The lower outer join, read as the dart with which it enters the left tangle. -/
def pointL₁ : (code hN).Dart := labC A C p (inr 1)

/-- The upper outer join, read as the dart with which it enters the left tangle. -/
def pointL₂ : (code hN).Dart := labC A C p (inr 2)

/-- The crossings of the right tangle, as crossings of the code. -/
def codeRight : Finset (code hN).Crossing := rightCrossings A C p

theorem dartX_one : ((crossMid hN, firstSlot p + 1) : (code hN).Dart) = dartX hN 1 :=
  Prod.ext rfl ((by decide : ∀ q : Bool, dartIndex q 0 + 1 = dartIndex q 1) p)

theorem dartX_two : ((crossMid hN, firstSlot p + 2) : (code hN).Dart) = dartX hN 2 :=
  Prod.ext rfl ((by decide : ∀ q : Bool, dartIndex q 0 + 2 = dartIndex q 2) p)

theorem dartX_three : ((crossMid hN, firstSlot p + 3) : (code hN).Dart) = dartX hN 3 :=
  Prod.ext rfl ((by decide : ∀ q : Bool, dartIndex q 0 + 3 = dartIndex q 3) p)

theorem dartX_across (i : Fin 4) :
    ((crossMid hN, (dartX hN i).2 + 2) : (code hN).Dart) = dartX hN (i + 2) :=
  Prod.ext rfl ((by decide : ∀ (q : Bool) (i : Fin 4),
    dartIndex q i + 2 = dartIndex q (i + 2)) p i)

theorem fst_dartA_ne (z : Fin A.numCrossings × Fin 4) : (dartA hN z).1 ≠ crossMid hN :=
  fst_inA_ne_mid z

theorem fst_dartC_ne (z : Fin C.numCrossings × Fin 4) : (dartC hN z).1 ≠ crossMid hN :=
  fst_inC_ne_mid z

theorem dartA_ne_dartC (z : Fin A.numCrossings × Fin 4) (w : Fin C.numCrossings × Fin 4) :
    dartA hN z ≠ dartC hN w :=
  inA_ne_inC z w

theorem dartA_ne_dartX (z : Fin A.numCrossings × Fin 4) (i : Fin 4) :
    dartA hN z ≠ dartX hN i :=
  inA_ne_atMid z i

theorem dartC_ne_dartX (z : Fin C.numCrossings × Fin 4) (i : Fin 4) :
    dartC hN z ≠ dartX hN i :=
  inC_ne_atMid z i

theorem dartA_inj {z w : Fin A.numCrossings × Fin 4} : dartA hN z = dartA hN w ↔ z = w :=
  ⟨fun h => inA_injective h, congrArg _⟩

theorem dartC_inj {z w : Fin C.numCrossings × Fin 4} : dartC hN z = dartC hN w ↔ z = w :=
  ⟨fun h => inC_injective h, congrArg _⟩

theorem dartX_inj {i k : Fin 4} : dartX hN i = dartX hN k ↔ i = k :=
  ⟨fun h => atMid_injective h, congrArg _⟩

/-- Every dart of the code is of one of the three kinds. -/
theorem code_cases (d : (code hN).Dart) :
    (∃ z, d = dartA hN z) ∨ (∃ z, d = dartC hN z) ∨ ∃ i, d = dartX hN i :=
  before_cases (A := A) (C := C) (p := p) d

/-! ### The two joins -/

theorem pointR₁_arc (h : C.edge (inr 1) = inr 0) : pointR₁ hN = dartX hN 1 := by
  show labA A C p (inr 0) = atMid A C p 1
  simp [labA, h]

theorem pointR₁_slot {w : Fin C.numCrossings × Fin 4} (h : C.edge (inr 1) = inl w) :
    pointR₁ hN = dartC hN w := by
  show labA A C p (inr 0) = inC A C p w
  simp [labA, h]

theorem pointR₂_arc (h : C.edge (inr 2) = inr 3) : pointR₂ hN = dartX hN 2 := by
  show labA A C p (inr 3) = atMid A C p 2
  simp [labA, h]

theorem pointR₂_slot {w : Fin C.numCrossings × Fin 4} (h : C.edge (inr 2) = inl w) :
    pointR₂ hN = dartC hN w := by
  show labA A C p (inr 3) = inC A C p w
  simp [labA, h]

theorem pointL₁_arc (h : A.edge (inr 0) = inr 1) : pointL₁ hN = dartX hN 0 := by
  show labC A C p (inr 1) = atMid A C p 0
  simp [labC, h]

theorem pointL₁_slot {w : Fin A.numCrossings × Fin 4} (h : A.edge (inr 0) = inl w) :
    pointL₁ hN = dartA hN w := by
  show labC A C p (inr 1) = inA A C p w
  simp [labC, h]

theorem pointL₂_arc (h : A.edge (inr 3) = inr 2) : pointL₂ hN = dartX hN 3 := by
  show labC A C p (inr 2) = atMid A C p 3
  simp [labC, h]

theorem pointL₂_slot {w : Fin A.numCrossings × Fin 4} (h : A.edge (inr 3) = inl w) :
    pointL₂ hN = dartA hN w := by
  show labC A C p (inr 2) = inA A C p w
  simp [labC, h]

variable (h : RowShape A C)
include h

theorem pointR₁_cases : (C.edge (inr 1) = inr 0 ∧ pointR₁ hN = dartX hN 1) ∨
    ∃ w, C.edge (inr 1) = inl w ∧ pointR₁ hN = dartC hN w := by
  rcases h.right₀ with ⟨-, e⟩ | ⟨-, w, -, e⟩
  exacts [.inl ⟨e, pointR₁_arc hN e⟩, .inr ⟨w, e, pointR₁_slot hN e⟩]

theorem pointR₂_cases : (C.edge (inr 2) = inr 3 ∧ pointR₂ hN = dartX hN 2) ∨
    ∃ w, C.edge (inr 2) = inl w ∧ pointR₂ hN = dartC hN w := by
  rcases h.right₁ with ⟨e, -⟩ | ⟨w, -, e, -⟩
  exacts [.inl ⟨e, pointR₂_arc hN e⟩, .inr ⟨w, e, pointR₂_slot hN e⟩]

theorem pointL₁_cases : (A.edge (inr 0) = inr 1 ∧ pointL₁ hN = dartX hN 0) ∨
    ∃ w, A.edge (inr 0) = inl w ∧ pointL₁ hN = dartA hN w := by
  rcases h.left₀ with ⟨e, -⟩ | ⟨w, -, e, -⟩
  exacts [.inl ⟨e, pointL₁_arc hN e⟩, .inr ⟨w, e, pointL₁_slot hN e⟩]

theorem pointL₂_cases : (A.edge (inr 3) = inr 2 ∧ pointL₂ hN = dartX hN 3) ∨
    ∃ w, A.edge (inr 3) = inl w ∧ pointL₂ hN = dartA hN w := by
  rcases h.left₁ with ⟨-, e⟩ | ⟨-, w, -, e⟩
  exacts [.inl ⟨e, pointL₂_arc hN e⟩, .inr ⟨w, e, pointL₂_slot hN e⟩]

/-! ### The arcs of the code -/

theorem edge_dartA (z : Fin A.numCrossings × Fin 4) :
    (code hN).edge (dartA hN z) = labA A C p (A.edge (inl z)) :=
  (edge_before h.left₀ h.left₁ h.right₀ h.right₁).1 z

theorem edge_dartC (z : Fin C.numCrossings × Fin 4) :
    (code hN).edge (dartC hN z) = labC A C p (C.edge (inl z)) :=
  (edge_before h.left₀ h.left₁ h.right₀ h.right₁).2.1 z

theorem edge_dartX_zero : (code hN).edge (dartX hN 0) = labA A C p (A.edge (inr 1)) :=
  (edge_before h.left₀ h.left₁ h.right₀ h.right₁).2.2 0

theorem edge_dartX_one : (code hN).edge (dartX hN 1) = labC A C p (C.edge (inr 0)) :=
  (edge_before h.left₀ h.left₁ h.right₀ h.right₁).2.2 1

theorem edge_dartX_two : (code hN).edge (dartX hN 2) = labC A C p (C.edge (inr 3)) :=
  (edge_before h.left₀ h.left₁ h.right₀ h.right₁).2.2 2

theorem edge_dartX_three : (code hN).edge (dartX hN 3) = labA A C p (A.edge (inr 2)) :=
  (edge_before h.left₀ h.left₁ h.right₀ h.right₁).2.2 3

theorem edge_pointR₁ : (code hN).edge (pointR₁ hN) = pointL₁ hN := by
  rcases h.right₀ with ⟨c0, c1⟩ | ⟨u, w, c0, c1⟩
  · rw [pointR₁_arc hN c1, edge_dartX_one hN h, c0]
    rfl
  · rw [pointR₁_slot hN c1, edge_dartC hN h, show C.edge (inl w) = inr 1 by rw [← c1, C.edge_edge]]
    rfl

theorem edge_pointR₂ : (code hN).edge (pointR₂ hN) = pointL₂ hN := by
  rcases h.right₁ with ⟨c2, c3⟩ | ⟨u, w, c2, c3⟩
  · rw [pointR₂_arc hN c2, edge_dartX_two hN h, c3]
    rfl
  · rw [pointR₂_slot hN c2, edge_dartC hN h, show C.edge (inl u) = inr 2 by rw [← c2, C.edge_edge]]
    rfl

theorem pointR₂_ne_pointR₁ : pointR₂ hN ≠ pointR₁ hN := by
  rcases pointR₁_cases hN h with ⟨-, e₁⟩ | ⟨w, c1, e₁⟩ <;>
    rcases pointR₂_cases hN h with ⟨-, e₂⟩ | ⟨v, c2, e₂⟩ <;> rw [e₁, e₂]
  · exact fun e => absurd ((dartX_inj hN).1 e) (by decide)
  · exact dartC_ne_dartX hN _ _
  · exact (dartC_ne_dartX hN _ _).symm
  · intro e
    obtain rfl : v = w := (dartC_inj hN).1 e
    exact absurd (C.edge.injective (c1.trans c2.symm)) (by simp)

theorem pointR₂_ne_edge_pointR₁ : pointR₂ hN ≠ (code hN).edge (pointR₁ hN) := by
  rw [edge_pointR₁ hN h]
  rcases pointR₂_cases hN h with ⟨-, e₂⟩ | ⟨v, -, e₂⟩ <;>
    rcases pointL₁_cases hN h with ⟨-, e₁⟩ | ⟨w, -, e₁⟩ <;> rw [e₁, e₂]
  · exact fun e => absurd ((dartX_inj hN).1 e) (by decide)
  · exact (dartA_ne_dartX hN _ _).symm
  · exact dartC_ne_dartX hN _ _
  · exact (dartA_ne_dartC hN _ _).symm

/-- A dart that is none of the four darts at the two joins. -/
def OffJoins (d : (code hN).Dart) : Prop :=
  d ≠ pointR₁ hN ∧ d ≠ pointL₁ hN ∧ d ≠ pointR₂ hN ∧ d ≠ pointL₂ hN

theorem offJoins_dartA {z : Fin A.numCrossings × Fin 4} (h₀ : A.edge (inl z) ≠ inr 0)
    (h₃ : A.edge (inl z) ≠ inr 3) : OffJoins hN (dartA hN z) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases pointR₁_cases hN h with ⟨-, e⟩ | ⟨w, -, e⟩ <;> rw [e]
    exacts [dartA_ne_dartX hN _ _, dartA_ne_dartC hN _ _]
  · rcases pointL₁_cases hN h with ⟨-, e⟩ | ⟨w, a0, e⟩ <;> rw [e]
    · exact dartA_ne_dartX hN _ _
    · intro hzw
      obtain rfl : z = w := (dartA_inj hN).1 hzw
      exact h₀ (by rw [← a0, A.edge_edge])
  · rcases pointR₂_cases hN h with ⟨-, e⟩ | ⟨w, -, e⟩ <;> rw [e]
    exacts [dartA_ne_dartX hN _ _, dartA_ne_dartC hN _ _]
  · rcases pointL₂_cases hN h with ⟨-, e⟩ | ⟨w, a3, e⟩ <;> rw [e]
    · exact dartA_ne_dartX hN _ _
    · intro hzw
      obtain rfl : z = w := (dartA_inj hN).1 hzw
      exact h₃ (by rw [← a3, A.edge_edge])

theorem offJoins_dartC {z : Fin C.numCrossings × Fin 4} (h₁ : C.edge (inl z) ≠ inr 1)
    (h₂ : C.edge (inl z) ≠ inr 2) : OffJoins hN (dartC hN z) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases pointR₁_cases hN h with ⟨-, e⟩ | ⟨w, c1, e⟩ <;> rw [e]
    · exact dartC_ne_dartX hN _ _
    · intro hzw
      obtain rfl : z = w := (dartC_inj hN).1 hzw
      exact h₁ (by rw [← c1, C.edge_edge])
  · rcases pointL₁_cases hN h with ⟨-, e⟩ | ⟨w, -, e⟩ <;> rw [e]
    exacts [dartC_ne_dartX hN _ _, (dartA_ne_dartC hN _ _).symm]
  · rcases pointR₂_cases hN h with ⟨-, e⟩ | ⟨w, c2, e⟩ <;> rw [e]
    · exact dartC_ne_dartX hN _ _
    · intro hzw
      obtain rfl : z = w := (dartC_inj hN).1 hzw
      exact h₂ (by rw [← c2, C.edge_edge])
  · rcases pointL₂_cases hN h with ⟨-, e⟩ | ⟨w, -, e⟩ <;> rw [e]
    exacts [dartC_ne_dartX hN _ _, (dartA_ne_dartC hN _ _).symm]

/-- A dart of the crossing between the tangles is at a join only when the tangle beside it has a
straight edge there. -/
theorem offJoins_dartX {i : Fin 4} (h₀ : i = 0 → A.edge (inr 0) ≠ inr 1)
    (h₁ : i = 1 → C.edge (inr 1) ≠ inr 0) (h₂ : i = 2 → C.edge (inr 2) ≠ inr 3)
    (h₃ : i = 3 → A.edge (inr 3) ≠ inr 2) : OffJoins hN (dartX hN i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases pointR₁_cases hN h with ⟨c, e⟩ | ⟨w, -, e⟩ <;> rw [e]
    exacts [fun he => h₁ ((dartX_inj hN).1 he) c, (dartC_ne_dartX hN _ _).symm]
  · rcases pointL₁_cases hN h with ⟨c, e⟩ | ⟨w, -, e⟩ <;> rw [e]
    exacts [fun he => h₀ ((dartX_inj hN).1 he) c, (dartA_ne_dartX hN _ _).symm]
  · rcases pointR₂_cases hN h with ⟨c, e⟩ | ⟨w, -, e⟩ <;> rw [e]
    exacts [fun he => h₂ ((dartX_inj hN).1 he) c, (dartC_ne_dartX hN _ _).symm]
  · rcases pointL₂_cases hN h with ⟨c, e⟩ | ⟨w, -, e⟩ <;> rw [e]
    exacts [fun he => h₃ ((dartX_inj hN).1 he) c, (dartA_ne_dartX hN _ _).symm]

omit h

/-! ### The second tangle -/

theorem flypeSide_dartA (z : Fin A.numCrossings × Fin 4) :
    (code hN).flypeSide (crossMid hN) (firstSlot p) (codeRight hN) (dartA hN z) = false := by
  have h₁ : (dartA hN z).1 ∉ codeRight hN := fst_inA_notMem_rightCrossings z
  simp only [_root_.Diagram.PD.flypeSide, dartX_one, dartX_two, decide_eq_false h₁,
    decide_eq_false (dartA_ne_dartX hN z 1), decide_eq_false (dartA_ne_dartX hN z 2), Bool.or_false]

theorem flypeSide_dartC (z : Fin C.numCrossings × Fin 4) :
    (code hN).flypeSide (crossMid hN) (firstSlot p) (codeRight hN) (dartC hN z) = true := by
  have h₁ : (dartC hN z).1 ∈ codeRight hN := mem_rightCrossings z
  simp only [_root_.Diagram.PD.flypeSide, decide_eq_true h₁, Bool.true_or]

theorem flypeSide_dartX (i : Fin 4) :
    (code hN).flypeSide (crossMid hN) (firstSlot p) (codeRight hN) (dartX hN i) =
      decide (i = 1 ∨ i = 2) := by
  have h₁ : (dartX hN i).1 ∉ codeRight hN := mid_notMem_rightCrossings
  simp only [_root_.Diagram.PD.flypeSide, dartX_one, dartX_two, decide_eq_false h₁, dartX_inj,
    Bool.false_or, Bool.decide_or]

include h

/-- An arc from the left tangle off the joins stays on the first side. -/
theorem flypeSide_edge_dartA {z : Fin A.numCrossings × Fin 4}
    (d₁ : dartA hN z ≠ pointL₁ hN) (d₂ : dartA hN z ≠ pointL₂ hN) :
    (code hN).flypeSide (crossMid hN) (firstSlot p) (codeRight hN)
      ((code hN).edge (dartA hN z)) = false := by
  rw [edge_dartA hN h]
  rcases hz : A.edge (inl z) with w | k
  · exact flypeSide_dartA hN w
  · have hk : A.edge (inr k) = inl z := by rw [← hz, A.edge_edge]
    obtain rfl | rfl | rfl | rfl := four_cases k
    · exact absurd (pointL₁_slot hN hk).symm d₁
    · exact flypeSide_dartX hN 0
    · exact flypeSide_dartX hN 3
    · exact absurd (pointL₂_slot hN hk).symm d₂

/-- An arc from the right tangle off the joins stays on the second side. -/
theorem flypeSide_edge_dartC {z : Fin C.numCrossings × Fin 4}
    (d₁ : dartC hN z ≠ pointR₁ hN) (d₂ : dartC hN z ≠ pointR₂ hN) :
    (code hN).flypeSide (crossMid hN) (firstSlot p) (codeRight hN)
      ((code hN).edge (dartC hN z)) = true := by
  rw [edge_dartC hN h]
  rcases hz : C.edge (inl z) with w | k
  · exact flypeSide_dartC hN w
  · have hk : C.edge (inr k) = inl z := by rw [← hz, C.edge_edge]
    obtain rfl | rfl | rfl | rfl := four_cases k
    · exact flypeSide_dartX hN 1
    · exact absurd (pointR₁_slot hN hk).symm d₁
    · exact absurd (pointR₂_slot hN hk).symm d₂
    · exact flypeSide_dartX hN 2

/-- An arc from the crossing between the tangles off the joins stays on its side. -/
theorem flypeSide_edge_dartX {i : Fin 4} (d₁ : dartX hN i ≠ pointR₁ hN)
    (d₂ : dartX hN i ≠ pointR₂ hN) (d₃ : dartX hN i ≠ pointL₁ hN)
    (d₄ : dartX hN i ≠ pointL₂ hN) :
    (code hN).flypeSide (crossMid hN) (firstSlot p) (codeRight hN) ((code hN).edge (dartX hN i)) =
      decide (i = 1 ∨ i = 2) := by
  obtain rfl | rfl | rfl | rfl := four_cases i
  · rcases h.left₀ with ⟨a0, -⟩ | ⟨-, w, -, a1⟩
    · exact absurd (pointL₁_arc hN a0).symm d₃
    · rw [edge_dartX_zero hN h, a1]
      exact flypeSide_dartA hN w
  · rcases h.right₀ with ⟨-, c1⟩ | ⟨w, -, c0, -⟩
    · exact absurd (pointR₁_arc hN c1).symm d₁
    · rw [edge_dartX_one hN h, c0]
      exact flypeSide_dartC hN w
  · rcases h.right₁ with ⟨c2, -⟩ | ⟨-, w, -, c3⟩
    · exact absurd (pointR₂_arc hN c2).symm d₂
    · rw [edge_dartX_two hN h, c3]
      exact flypeSide_dartC hN w
  · rcases h.left₁ with ⟨-, a3⟩ | ⟨w, -, a2, -⟩
    · exact absurd (pointL₂_arc hN a3).symm d₄
    · rw [edge_dartX_three hN h, a2]
      exact flypeSide_dartA hN w

/-- The crossings of the right tangle are the second tangle of the flype. -/
theorem isFlypeTangle :
    (code hN).IsFlypeTangle (crossMid hN) (firstSlot p) (pointR₁ hN) (pointR₂ hN)
      (codeRight hN) := by
  refine ⟨mid_notMem_rightCrossings, fun d d₁ d₂ d₃ d₄ => ?_, ?_⟩
  · rw [edge_pointR₁ hN h] at d₃
    rw [edge_pointR₂ hN h] at d₄
    rcases code_cases hN d with ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨i, rfl⟩
    · rw [flypeSide_edge_dartA hN h d₃ d₄, flypeSide_dartA]
    · rw [flypeSide_edge_dartC hN h d₁ d₂, flypeSide_dartC]
    · rw [flypeSide_edge_dartX hN h d₁ d₂ d₃ d₄, flypeSide_dartX]
  · rw [if_neg (pointR₂_ne_edge_pointR₁ hN h), edge_pointR₁ hN h, edge_pointR₂ hN h]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases pointR₁_cases hN h with ⟨-, e⟩ | ⟨w, -, e⟩ <;> rw [e]
      exacts [flypeSide_dartX hN 1, flypeSide_dartC hN w]
    · rcases pointR₂_cases hN h with ⟨-, e⟩ | ⟨w, -, e⟩ <;> rw [e]
      exacts [flypeSide_dartX hN 2, flypeSide_dartC hN w]
    · rcases pointL₁_cases hN h with ⟨-, e⟩ | ⟨w, -, e⟩ <;> rw [e]
      exacts [flypeSide_dartX hN 0, flypeSide_dartA hN w]
    · rcases pointL₂_cases hN h with ⟨-, e⟩ | ⟨w, -, e⟩ <;> rw [e]
      exacts [flypeSide_dartX hN 3, flypeSide_dartA hN w]

/-! ### The three faces -/

/-- A function that is constant round the faces has one value at both sides of a gap of the left
tangle between linked ends at slots. -/
theorem value_gap_left (hA : A.IsPlanar) (F : (code hN).Dart → ZMod 2)
    (hF : ∀ z, F ((code hN).rot ((code hN).edge z)) = F z) {i : Fin 4}
    {s s' : Fin A.numCrossings × Fin 4} (hs : A.edge (inr i) = inl s)
    (hs' : A.edge (inr (i - 1)) = inl s') (hl : A.Linked i (i - 1)) :
    F ((code hN).edge (dartA hN s')) = F (dartA hN s) := by
  have hFe : ∀ d, F ((code hN).rot d) = F ((code hN).edge d) := fun d => by
    conv_lhs => rw [← (code hN).edge_edge d]
    exact hF _
  have h₁ := face_gap hA hs hs' hl (fun z => F (dartA hN z)) fun z w hzw => by
    have e : (code hN).edge (dartA hN z) = dartA hN w := by
      rw [edge_dartA hN h, hzw]
      rfl
    exact (congrArg F e).symm.trans (hFe _).symm
  exact (hFe _).symm.trans h₁

/-- A function that is constant round the faces has one value at both sides of a gap of the right
tangle between linked ends at slots. -/
theorem value_gap_right (hC : C.IsPlanar) (F : (code hN).Dart → ZMod 2)
    (hF : ∀ z, F ((code hN).rot ((code hN).edge z)) = F z) {i : Fin 4}
    {s s' : Fin C.numCrossings × Fin 4} (hs : C.edge (inr i) = inl s)
    (hs' : C.edge (inr (i - 1)) = inl s') (hl : C.Linked i (i - 1)) :
    F ((code hN).edge (dartC hN s')) = F (dartC hN s) := by
  have hFe : ∀ d, F ((code hN).rot d) = F ((code hN).edge d) := fun d => by
    conv_lhs => rw [← (code hN).edge_edge d]
    exact hF _
  have h₁ := face_gap hC hs hs' hl (fun z => F (dartC hN z)) fun z w hzw => by
    have e : (code hN).edge (dartC hN z) = dartC hN w := by
      rw [edge_dartC hN h, hzw]
      rfl
    exact (congrArg F e).symm.trans (hFe _).symm
  exact (hFe _).symm.trans h₁

/-- The curve runs through three faces. -/
theorem isFlypingCircle (hA : A.IsPlanar) (hC : C.IsPlanar) :
    (code hN).IsFlypingCircle (crossMid hN) (firstSlot p) (pointR₁ hN) (pointR₂ hN) := by
  refine ⟨pointR₂_ne_pointR₁ hN h, ?_, ?_, ?_⟩
  · rw [dartX_one]
    rcases h.right₀ with ⟨-, c1⟩ | ⟨u, w, c0, c1⟩
    · rw [pointR₁_arc hN c1]
    · refine (code hN).sameCycle_face_of_forall fun F hF => ?_
      have h₁ := value_gap_right hN h hC F hF (i := 1) c1 c0 fun χ hχ => (h.linked.1 χ hχ).symm
      have e : (code hN).edge (dartC hN u) = dartX hN 1 := by
        rw [edge_dartC hN h, show C.edge (inl u) = inr 0 by rw [← c0, C.edge_edge]]
        rfl
      rw [e] at h₁
      rw [h₁, pointR₁_slot hN c1]
  · rw [edge_pointR₁ hN h]
    refine (code hN).sameCycle_face_of_forall fun F hF => ?_
    rcases h.outer with ⟨hl, hs⟩ | ⟨hl, hs⟩
    · obtain ⟨z, hz⟩ := hs 0
      obtain ⟨w, hw⟩ := hs 3
      have h₁ := value_gap_left hN h hA F hF (i := 0) hz hw hl
      have e : (code hN).edge (dartA hN w) = pointR₂ hN := by
        rw [edge_dartA hN h, show A.edge (inl w) = inr 3 by rw [← hw, A.edge_edge]]
        rfl
      rw [e] at h₁
      rw [pointL₁_slot hN hz, h₁]
    · obtain ⟨z, hz⟩ := hs 2
      obtain ⟨w, hw⟩ := hs 1
      have h₁ := value_gap_right hN h hC F hF (i := 2) hz hw fun χ hχ => (hl χ hχ).symm
      have e : (code hN).edge (dartC hN w) = pointL₁ hN := by
        rw [edge_dartC hN h, show C.edge (inl w) = inr 1 by rw [← hw, C.edge_edge]]
        rfl
      rw [e] at h₁
      rw [pointR₂_slot hN hz, h₁]
  · rw [dartX_three]
    refine (code hN).sameCycle_face_of_forall fun F hF => ?_
    have e₃ : F (dartX hN 3) = F ((code hN).edge (dartX hN 2)) := by
      have h₁ := hF ((code hN).edge (dartX hN 2))
      rw [(code hN).edge_edge] at h₁
      have e : dartX hN 3 = (code hN).rot (dartX hN 2) :=
        Prod.ext rfl ((by decide : ∀ q : Bool, dartIndex q 3 = dartIndex q 2 + 1) p)
      rw [e]
      exact h₁
    rw [e₃]
    rcases h.right₁ with ⟨c2, -⟩ | ⟨u, w, c2, c3⟩
    · rw [pointR₂_arc hN c2]
    · have h₁ := value_gap_right hN h hC F hF (i := 3) c3 c2 fun χ hχ => (h.linked.2 χ hχ).symm
      have e : (code hN).edge (dartX hN 2) = dartC hN w := by
        rw [edge_dartX_two hN h, c3]
        rfl
      rw [pointR₂_slot hN c2, h₁, e]

end FlypeRow

end Canon
