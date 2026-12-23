/-
Labels of the upper ball on tangles built by twists: the certificate and one crossing.
-/
import Canon.Lemmas.Diagram.Montesinos.TangleColouring
import Mathlib.Data.Finset.Image
import Mathlib.Data.Sym.Sym2
import Mathlib.Logic.Relation

/-!
# Labels of the upper ball on a tangle

A tangle carries three labels at its darts: of the faces, of the state circles and of the nodes of
the upper ball, with their equations at each crossing, read at the slots `0, 1, 2, 3` that begin at
an undercrossing.  Two kinds of twists build the tangles of an admissible Montesinos diagram: one
puts a crossing beside the two ends of one side, the other behind the two ends of the next side.
Both keep a certificate: further labels may be chosen outside any given finite set, and darts with
one pair of node labels are on joined strands.

Route: Futer–Kalfagianni–Purcell, chapter 8.  Departure: the staircases of the upper polyhedron
are replaced by an induction over the crossings of a tangle.

## Main definitions

* `SkeinStructure.Guts.UpperTangle.Labels`, `SkeinStructure.Guts.UpperTangle.Joined`
* `SkeinStructure.Guts.UpperTangle.IsCertified`: the certificate for all boundary labels.

## Main results

* `SkeinStructure.Guts.UpperTangle.isCertified_single`: one crossing.
-/

namespace SkeinStructure.Guts.UpperTangle

open Diagram Relation Sum

/-- The dart that is the slot `j` of a crossing with strand `b` on top. -/
def slotIndex (b : Bool) (j : ZMod 4) : ZMod 4 :=
  if b then j else j + 1

/-- The slot of a dart. -/
def slotOf (b : Bool) (i : ZMod 4) : ZMod 4 :=
  if b then i else i - 1

/-- The slot of the dart of a slot. -/
theorem slotOf_slotIndex (b : Bool) (j : ZMod 4) : slotOf b (slotIndex b j) = j := by
  cases b <;> simp [slotOf, slotIndex]

/-- The dart of the slot of a dart. -/
theorem slotIndex_slotOf (b : Bool) (i : ZMod 4) : slotIndex b (slotOf b i) = i := by
  cases b <;> simp [slotOf, slotIndex]

/-- The four slots. -/
theorem slot_cases : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide

variable {T : TangleB.PD 2 2}

/-- The dart at a slot of a crossing. -/
def slot (T : TangleB.PD 2 2) (c : Fin T.numCrossings) (j : ZMod 4) : T.Dart :=
  inl (c, slotIndex (T.oddOver c) j)

/-- An over slot. -/
def IsOver (T : TangleB.PD 2 2) (x : T.Dart) : Prop :=
  ∃ c j, (j = 1 ∨ j = 3) ∧ x = slot T c j

/-- One step round a face: an edge and a turn to the slot before. -/
inductive FaceStep (T : TangleB.PD 2 2) : T.Dart → T.Dart → Prop
  | turn (c j) : FaceStep T (T.edge (slot T c j)) (slot T c (j - 1))

/-- One step along a state circle. -/
inductive CircleStep (T : TangleB.PD 2 2) : T.Dart → T.Dart → Prop
  | edge (x) : CircleStep T x (T.edge x)
  | arc (c) : CircleStep T (slot T c 1) (slot T c 0)
  | arc' (c) : CircleStep T (slot T c 3) (slot T c 2)

/-- Darts on one face. -/
def FaceJoined (T : TangleB.PD 2 2) : T.Dart → T.Dart → Prop :=
  EqvGen (FaceStep T)

/-- Darts on one state circle. -/
def CircleJoined (T : TangleB.PD 2 2) : T.Dart → T.Dart → Prop :=
  EqvGen (CircleStep T)

/-- Three labels at the darts, read as the darts leave their crossings or ends. -/
structure Labels (T : TangleB.PD 2 2) where
  /-- The face on the left. -/
  face : T.Dart → ℕ
  /-- The circle. -/
  circle : T.Dart → ℕ
  /-- The node of the upper ball. -/
  value : T.Dart → ℕ

/-- The equations of labels at the crossings. -/
structure Labels.IsValid (f : Labels T) : Prop where
  /-- An edge lies on one circle. -/
  circle_edge : ∀ x, f.circle (T.edge x) = f.circle x
  /-- The first arc of the smoothing. -/
  circle_arc : ∀ c, f.circle (slot T c 1) = f.circle (slot T c 0)
  /-- The second arc of the smoothing. -/
  circle_arc' : ∀ c, f.circle (slot T c 3) = f.circle (slot T c 2)
  /-- A face turns to the slot before. -/
  face_edge : ∀ c j, f.face (T.edge (slot T c j)) = f.face (slot T c (j - 1))
  /-- Arriving by slot `1` the node goes on. -/
  value_edge : ∀ c, f.value (T.edge (slot T c 1)) = f.value (slot T c 0)
  /-- The band of slot `3` joins it to slot `0`. -/
  value_band : ∀ c, f.value (slot T c 0) = f.value (slot T c 3)
  /-- Arriving by slot `3` the node goes on. -/
  value_edge' : ∀ c, f.value (T.edge (slot T c 3)) = f.value (slot T c 2)
  /-- The band of slot `1` joins it to slot `2`. -/
  value_band' : ∀ c, f.value (slot T c 2) = f.value (slot T c 1)

/-- The node labels at the two ends of the edge of a dart. -/
def Labels.pair (f : Labels T) (d : T.Dart) : Sym2 ℕ :=
  s(f.value d, f.value (T.edge d))

/-- Two over slots `(c, j)` and `(c', j')` bound a bigon that is kept by all further labels: they
are on one face, the circle at either is by `R` the one over the band of the other, and one label
of the second is private. -/
structure IsBigon (f : Labels T) (Fr : Finset ℕ) (R : T.Dart → T.Dart → Prop)
    (c : Fin T.numCrossings) (j : ZMod 4) (c' : Fin T.numCrossings) (j' : ZMod 4) : Prop where
  /-- The first slot is over. -/
  isOver : j = 1 ∨ j = 3
  /-- The second slot is over. -/
  isOver' : j' = 1 ∨ j' = 3
  /-- They are on one face. -/
  face_joined : FaceJoined T (slot T c j) (slot T c' j')
  /-- The circle of the second is over the band of the first. -/
  circle_joined : R (slot T c' j') (slot T c (3 - j))
  /-- The circle of the first is over the band of the second. -/
  circle_joined' : R (slot T c' (3 - j')) (slot T c j)
  /-- A label of the second is private. -/
  mem : f.face (slot T c' j') ∈ Fr ∨ f.circle (slot T c' j') ∈ Fr
  /-- No other over slot has the labels of the second. -/
  unique : ∀ z, IsOver T z → f.face z = f.face (slot T c' j') →
    f.circle z = f.circle (slot T c' j') → z = slot T c' j'

/-- One step along the strands and bigons. -/
inductive Step (f : Labels T) (Fr : Finset ℕ) (R : T.Dart → T.Dart → Prop) :
    T.Dart → T.Dart → Prop
  | edge (x) : Step f Fr R x (T.edge x)
  | straightOn (c) : Step f Fr R (slot T c 1) (slot T c 3)
  | bigon {c j c' j'} : IsBigon f Fr R c j c' j' →
      Step f Fr R (slot T c (3 - j)) (slot T c' (3 - j'))

/-- Darts on joined strands. -/
def Joined (f : Labels T) (Fr : Finset ℕ) (R : T.Dart → T.Dart → Prop) : T.Dart → T.Dart → Prop :=
  EqvGen (Step f Fr R)

/-- The labels given at the boundary: the nodes that leave and arrive by the first and the third
end, the nodes that leave by the other two, four faces and two circles, in the cyclic order of
the four ends. -/
structure Boundary where
  /-- The node that leaves by the first end and arrives by the second. -/
  first : ℕ
  /-- The node that leaves by the third end and arrives by the fourth. -/
  third : ℕ
  /-- The node that arrives by the first end. -/
  firstIn : ℕ
  /-- The node that arrives by the third end. -/
  thirdIn : ℕ
  /-- The node that leaves by the second end. -/
  secondOut : ℕ
  /-- The node that leaves by the fourth end. -/
  fourthOut : ℕ
  /-- The face from the fourth end to the first. -/
  faceN : ℕ
  /-- The face from the first end to the second. -/
  faceW : ℕ
  /-- The face from the second end to the third. -/
  faceS : ℕ
  /-- The face from the third end to the fourth. -/
  faceE : ℕ
  /-- The circle of the first two ends. -/
  circleL : ℕ
  /-- The circle of the last two ends. -/
  circleR : ℕ

/-- The four patterns of the nodes that leave by the second and the fourth end. -/
inductive Shape
  /-- All crossings are beside. -/
  | parallel
  /-- The last crossing is beside, some crossing is behind. -/
  | mixed
  /-- The last crossing is behind, and only that one. -/
  | series
  /-- The last crossing is behind, and there is another. -/
  | general

/-- The equalities among the nodes of the boundary in a pattern. -/
def Boundary.Ties (B : Boundary) : Shape → Prop
  | .parallel => B.secondOut = B.third ∧ B.fourthOut = B.first
  | .mixed => B.fourthOut = B.first
  | .series => B.fourthOut = B.secondOut
  | .general => True

/-- The nodes of the boundary that differ in a pattern. -/
def Boundary.nodes (B : Boundary) : Shape → List ℕ
  | .parallel => [B.first, B.third, B.firstIn, B.thirdIn]
  | .mixed => [B.first, B.third, B.firstIn, B.thirdIn, B.secondOut]
  | .series => [B.first, B.third, B.firstIn, B.thirdIn, B.secondOut]
  | .general => [B.first, B.third, B.firstIn, B.thirdIn, B.secondOut, B.fourthOut]

/-- The labels of a boundary are known and different where it matters. -/
structure Boundary.Fits (B : Boundary) (s : Shape) (A : Finset ℕ) : Prop where
  /-- They are all in `A`. -/
  subset : ∀ v ∈ [B.first, B.third, B.firstIn, B.thirdIn, B.secondOut, B.fourthOut, B.faceN,
    B.faceW, B.faceS, B.faceE, B.circleL, B.circleR], v ∈ A
  /-- The pattern holds. -/
  ties : B.Ties s
  /-- The nodes differ. -/
  nodup : (B.nodes s).Nodup
  /-- The faces above and below differ. -/
  faces_ne : B.faceN ≠ B.faceS
  /-- The two circles differ. -/
  circles_ne : B.circleL ≠ B.circleR

/-- A label inside or at the outgoing ends. -/
def Near (B : Boundary) (Fr : Finset ℕ) (v : ℕ) : Prop :=
  v ∈ Fr ∨ v = B.first ∨ v = B.third ∨ v = B.secondOut ∨ v = B.fourthOut

/-- The labels at the ends `E` are those of the boundary `B`. -/
structure HasEnds (E : Fin 4 → Fin 2 ⊕ Fin 2) (B : Boundary) (f : Labels T) : Prop where
  value_in : f.value (inr (E 0)) = B.firstIn ∧ f.value (inr (E 1)) = B.first ∧
    f.value (inr (E 2)) = B.thirdIn ∧ f.value (inr (E 3)) = B.third
  value_out : f.value (T.edge (inr (E 0))) = B.first ∧
    f.value (T.edge (inr (E 1))) = B.secondOut ∧ f.value (T.edge (inr (E 2))) = B.third ∧
    f.value (T.edge (inr (E 3))) = B.fourthOut
  face_in : f.face (inr (E 0)) = B.faceN ∧ f.face (inr (E 1)) = B.faceW ∧
    f.face (inr (E 2)) = B.faceS ∧ f.face (inr (E 3)) = B.faceE
  face_out : f.face (T.edge (inr (E 0))) = B.faceW ∧ f.face (T.edge (inr (E 1))) = B.faceS ∧
    f.face (T.edge (inr (E 2))) = B.faceE ∧ f.face (T.edge (inr (E 3))) = B.faceN
  circle_end : f.circle (inr (E 0)) = B.circleL ∧ f.circle (inr (E 1)) = B.circleL ∧
    f.circle (inr (E 2)) = B.circleR ∧ f.circle (inr (E 3)) = B.circleR

/-- The certificate of a tangle with the ends `E` for the boundary `B`. -/
structure IsCertificate (E : Fin 4 → Fin 2 ⊕ Fin 2) (A : Finset ℕ) (B : Boundary)
    (f : Labels T) (Fr : Finset ℕ) : Prop extends HasEnds E B f where
  valid : f.IsValid
  disjoint : Disjoint Fr A
  mem : ∀ d, f.face d ∈ A ∪ Fr ∧ f.circle d ∈ A ∪ Fr ∧ f.value d ∈ A ∪ Fr
  face_round : FaceJoined T (T.edge (inr (E 3))) (inr (E 0))
  circle_round : CircleJoined T (inr (E 0)) (inr (E 1)) ∧ CircleJoined T (inr (E 2)) (inr (E 3))
  ne : ∀ d, f.value d ≠ f.value (T.edge d)
  spectrum : ∀ d, f.pair d = s(B.firstIn, B.first) ∨ f.pair d = s(B.thirdIn, B.third) ∨
    Near B Fr (f.value d) ∧ Near B Fr (f.value (T.edge d))
  middle : ∀ d, f.pair d = s(B.first, B.third) → B.fourthOut = B.first
  joined : ∀ d e, f.pair d = f.pair e → Joined f Fr (CircleJoined T) d e
  overLabels : ∀ z, IsOver T z → f.face z ∈ Fr ∨ f.circle z ∈ Fr ∨
    (f.face z = B.faceN ∧ f.circle z = B.circleR ∧ f.value z = B.fourthOut) ∨
    (f.face z = B.faceS ∧ f.circle z = B.circleL ∧ f.value z = B.secondOut)
  determined : ∀ z z', IsOver T z → IsOver T z' → f.face z = f.face z' →
    f.circle z = f.circle z' → f.value z = f.value z'
  top : B.fourthOut = B.first → ∃ c j, (j = 1 ∨ j = 3) ∧ f.face (slot T c j) = B.faceN ∧
    f.circle (slot T c j) = B.circleR ∧ FaceJoined T (slot T c j) (inr (E 0)) ∧
    CircleJoined T (slot T c j) (inr (E 3)) ∧ CircleJoined T (slot T c (3 - j)) (inr (E 0)) ∧
    Joined f Fr (CircleJoined T) (slot T c (3 - j)) (inr (E 0)) ∧
    ∀ z, IsOver T z → f.face z = B.faceN → f.circle z = B.circleR → z = slot T c j
  bottom : B.secondOut = B.third → ∃ c j, (j = 1 ∨ j = 3) ∧ f.face (slot T c j) = B.faceS ∧
    f.circle (slot T c j) = B.circleL ∧ FaceJoined T (slot T c j) (inr (E 2)) ∧
    CircleJoined T (slot T c j) (inr (E 1)) ∧ CircleJoined T (slot T c (3 - j)) (inr (E 2)) ∧
    Joined f Fr (CircleJoined T) (slot T c (3 - j)) (inr (E 2))

/-- Certificates exist for all boundaries of a pattern and all labels to be avoided. -/
def IsCertified (T : TangleB.PD 2 2) (E : Fin 4 → Fin 2 ⊕ Fin 2) (s : Shape) : Prop :=
  ∀ (A : Finset ℕ) (B : Boundary), B.Fits s A →
    ∃ (f : Labels T) (Fr : Finset ℕ), IsCertificate E A B f Fr

/-- An over slot with no private label has one of the two named pairs of labels. -/
theorem IsCertificate.over_named {E : Fin 4 → Fin 2 ⊕ Fin 2} {A : Finset ℕ} {B : Boundary}
    {f : Labels T} {Fr : Finset ℕ} (hf : IsCertificate E A B f Fr) {z : T.Dart} (hz : IsOver T z)
    (hF : f.face z ∈ A) (hC : f.circle z ∈ A) :
    (f.face z = B.faceN ∧ f.circle z = B.circleR ∧ f.value z = B.fourthOut) ∨
      (f.face z = B.faceS ∧ f.circle z = B.circleL ∧ f.value z = B.secondOut) := by
  rcases hf.overLabels z hz with h | h | h | h
  · exact absurd hF (Finset.disjoint_left.1 hf.disjoint h)
  · exact absurd hC (Finset.disjoint_left.1 hf.disjoint h)
  exacts [.inl h, .inr h]

section Single

variable {E : Fin 4 → Fin 2 ⊕ Fin 2}

/-- **One crossing.** -/
theorem isCertified_single (hT : T.numCrossings = 1) (hE : Function.Bijective E)
    (h : ∀ c, T.edge (slot T c 0) = inr (E 0) ∧ T.edge (slot T c 1) = inr (E 1) ∧
      T.edge (slot T c 2) = inr (E 2) ∧ T.edge (slot T c 3) = inr (E 3)) :
    IsCertified T E .parallel := by
  intro A B hB
  obtain ⟨hx, hy⟩ := hB.ties
  have hA := hB.subset
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hA
  obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10, hA11, hA12⟩ := hA
  have hn := hB.nodup
  simp only [Boundary.nodes, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hn
  obtain ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ := hn
  have : Subsingleton (Fin T.numCrossings) := by rw [hT]; infer_instance
  let c₀ : Fin T.numCrossings := ⟨0, by omega⟩
  let lab := fun (a0 a1 a2 a3 i0 i1 i2 i3 : ℕ) (d : T.Dart) =>
    Sum.elim (fun p : Fin T.numCrossings × ZMod 4 =>
      if slotOf (T.oddOver c₀) p.2 = 0 then a0 else if slotOf (T.oddOver c₀) p.2 = 1 then a1
      else if slotOf (T.oddOver c₀) p.2 = 2 then a2 else a3)
      (fun z => if z = E 0 then i0 else if z = E 1 then i1 else if z = E 2 then i2 else i3) d
  let f : Labels T :=
    { face := lab B.faceW B.faceS B.faceE B.faceN B.faceN B.faceW B.faceS B.faceE
      circle := lab B.circleL B.circleL B.circleR B.circleR B.circleL B.circleL B.circleR B.circleR
      value := lab B.first B.third B.third B.first B.firstIn B.first B.thirdIn B.third }
  have hs : ∀ a0 a1 a2 a3 i0 i1 i2 i3 c,
      lab a0 a1 a2 a3 i0 i1 i2 i3 (slot T c 0) = a0 ∧
      lab a0 a1 a2 a3 i0 i1 i2 i3 (slot T c 1) = a1 ∧
      lab a0 a1 a2 a3 i0 i1 i2 i3 (slot T c 2) = a2 ∧
      lab a0 a1 a2 a3 i0 i1 i2 i3 (slot T c 3) = a3 := by
    intro a0 a1 a2 a3 i0 i1 i2 i3 c
    obtain rfl : c = c₀ := Subsingleton.elim _ _
    obtain ⟨d10, d20, d21, d30, d31, d32⟩ : (1 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ 0 ∧
        (2 : ZMod 4) ≠ 1 ∧ (3 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 1 ∧ (3 : ZMod 4) ≠ 2 := by decide
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [lab, slot, slotOf_slotIndex, d10, d20, d21, d30, d31, d32]
  have he : ∀ a0 a1 a2 a3 i0 i1 i2 i3,
      lab a0 a1 a2 a3 i0 i1 i2 i3 (inr (E 0)) = i0 ∧
      lab a0 a1 a2 a3 i0 i1 i2 i3 (inr (E 1)) = i1 ∧
      lab a0 a1 a2 a3 i0 i1 i2 i3 (inr (E 2)) = i2 ∧
      lab a0 a1 a2 a3 i0 i1 i2 i3 (inr (E 3)) = i3 := by
    intro a0 a1 a2 a3 i0 i1 i2 i3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [lab, hE.injective.eq_iff]
  obtain ⟨e0, e1, e2, e3⟩ := h c₀
  have g0 : T.edge (inr (E 0)) = slot T c₀ 0 := by rw [← e0, T.edge_edge]
  have g1 : T.edge (inr (E 1)) = slot T c₀ 1 := by rw [← e1, T.edge_edge]
  have g2 : T.edge (inr (E 2)) = slot T c₀ 2 := by rw [← e2, T.edge_edge]
  have g3 : T.edge (inr (E 3)) = slot T c₀ 3 := by rw [← e3, T.edge_edge]
  have hdart : ∀ d, d = slot T c₀ 0 ∨ d = slot T c₀ 1 ∨ d = slot T c₀ 2 ∨ d = slot T c₀ 3 ∨
      d = inr (E 0) ∨ d = inr (E 1) ∨ d = inr (E 2) ∨ d = inr (E 3) := by
    rintro (⟨c, i⟩ | z)
    · obtain rfl : c = c₀ := Subsingleton.elim _ _
      rcases slot_cases (slotOf (T.oddOver c₀) i) with e | e | e | e <;>
        simp [slot, ← e, slotIndex_slotOf]
    · obtain ⟨j, rfl⟩ := hE.surjective z
      fin_cases j <;> simp
  have hover : ∀ z, IsOver T z → z = slot T c₀ 1 ∨ z = slot T c₀ 3 := by
    rintro z ⟨c, j, hj, rfl⟩
    obtain rfl : c = c₀ := Subsingleton.elim _ _
    rcases hj with rfl | rfl
    exacts [.inl rfl, .inr rfl]
  have hf0 : FaceJoined T (slot T c₀ 3) (inr (E 0)) := by
    have := FaceStep.turn c₀ 0
    rw [e0, show (0 - 1 : ZMod 4) = 3 by decide] at this
    exact .symm _ _ (.rel _ _ this)
  have hf2 : FaceJoined T (slot T c₀ 1) (inr (E 2)) := by
    have := FaceStep.turn c₀ 2
    rw [e2, show (2 - 1 : ZMod 4) = 1 by decide] at this
    exact .symm _ _ (.rel _ _ this)
  refine ⟨f, ∅, ?_⟩
  constructor
  case valid =>
    constructor
    · intro d
      rcases hdart d with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [f, hs, he, e0, e1, e2, e3, g0, g1, g2, g3]
    · intro c; simp [f, hs]
    · intro c; simp [f, hs]
    · intro c j
      obtain rfl : c = c₀ := Subsingleton.elim _ _
      rcases slot_cases j with rfl | rfl | rfl | rfl
      · rw [show (0 - 1 : ZMod 4) = 3 by decide]; simp [f, hs, he, e0]
      · rw [show (1 - 1 : ZMod 4) = 0 by decide]; simp [f, hs, he, e1]
      · rw [show (2 - 1 : ZMod 4) = 1 by decide]; simp [f, hs, he, e2]
      · rw [show (3 - 1 : ZMod 4) = 2 by decide]; simp [f, hs, he, e3]
    all_goals
      intro c
      obtain rfl : c = c₀ := Subsingleton.elim _ _
      simp [f, hs, he, e1, e3]
  case disjoint => simp
  case mem =>
    intro d
    rcases hdart d with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [f, *]
  case toHasEnds =>
    constructor <;> simp [f, hs, he, g0, g1, g2, g3, hx, hy]
  case face_round => exact g3 ▸ hf0
  case circle_round =>
    constructor
    · exact (EqvGen.rel _ _ (CircleStep.edge (inr (E 0)))).trans _ _ _
        (g0 ▸ (EqvGen.rel _ _ (CircleStep.arc c₀)).symm _ _ |>.trans _ _ _
          (e1 ▸ .rel _ _ (CircleStep.edge (slot T c₀ 1))))
    · exact (EqvGen.rel _ _ (CircleStep.edge (inr (E 2)))).trans _ _ _
        (g2 ▸ (EqvGen.rel _ _ (CircleStep.arc' c₀)).symm _ _ |>.trans _ _ _
          (e3 ▸ .rel _ _ (CircleStep.edge (slot T c₀ 3))))
  case ne =>
    intro d
    rcases hdart d with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [f, hs, he, e0, e1, e2, e3, g0, g1, g2, g3, h12, h13, h24, Ne.symm h12, Ne.symm h13,
        Ne.symm h24]
  case spectrum =>
    intro d
    rcases hdart d with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Labels.pair, f, hs, he, e0, e1, e2, e3, g0, g1, g2, g3, Near, Sym2.eq_swap]
  case middle => exact fun _ _ => hy
  case joined =>
    let key : T.Dart → T.Dart := fun d => if f.pair d = s(B.firstIn, B.first) then slot T c₀ 0
      else if f.pair d = s(B.thirdIn, B.third) then slot T c₀ 2 else slot T c₀ 1
    have hkey : ∀ d, Joined f ∅ (CircleJoined T) d (key d) := by
      have hed : ∀ (k : Fin 4) (j : ZMod 4), T.edge (inr (E k)) = slot T c₀ j →
          Joined f ∅ (CircleJoined T) (inr (E k)) (slot T c₀ j) := fun k j e =>
        e ▸ .rel _ _ (.edge _)
      have hstr : Joined f ∅ (CircleJoined T) (slot T c₀ 3) (slot T c₀ 1) :=
        .symm _ _ (.rel _ _ (.straightOn _))
      intro d
      rcases hdart d with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [key, Labels.pair, f, hs, he, e0, e1, e2, e3, g0, g1, g2, g3, h12, h13, h14, h23, h24,
          Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h24, Ne.symm h34]
      all_goals first
        | exact EqvGen.refl _
        | exact hed _ _ g0
        | exact hed _ _ g1
        | exact hed _ _ g2
        | exact hstr
        | exact (hed _ _ g3).trans _ _ _ hstr
    intro d e hde
    have : key d = key e := by simp only [key, hde]
    exact (hkey d).trans _ _ _ (this ▸ (hkey e).symm _ _)
  case overLabels =>
    intro z hz
    rcases hover z hz with rfl | rfl <;> simp [f, hs, hx, hy]
  case determined =>
    intro z z' hz hz'
    rcases hover z hz with rfl | rfl <;> rcases hover z' hz' with rfl | rfl <;>
      simp [f, hs, hB.faces_ne, hB.faces_ne.symm]
  case top =>
    refine fun _ => ⟨c₀, 3, .inr rfl, ?_, ?_, hf0, ?_, ?_, ?_, ?_⟩
    · simp [f, hs]
    · simp [f, hs]
    · exact e3 ▸ .rel _ _ (CircleStep.edge _)
    · rw [sub_self]
      exact e0 ▸ .rel _ _ (CircleStep.edge _)
    · rw [sub_self]
      exact e0 ▸ .rel _ _ (Step.edge _)
    · intro z hz hF _
      rcases hover z hz with rfl | rfl
      · simp [f, hs, hB.faces_ne.symm] at hF
      · rfl
  case bottom =>
    refine fun _ => ⟨c₀, 1, .inl rfl, ?_, ?_, hf2, ?_, ?_, ?_⟩
    · simp [f, hs]
    · simp [f, hs]
    · exact e1 ▸ .rel _ _ (CircleStep.edge _)
    · rw [show (3 - 1 : ZMod 4) = 2 by decide]
      exact e2 ▸ .rel _ _ (CircleStep.edge _)
    · rw [show (3 - 1 : ZMod 4) = 2 by decide]
      exact e2 ▸ .rel _ _ (Step.edge _)

end Single

end SkeinStructure.Guts.UpperTangle
