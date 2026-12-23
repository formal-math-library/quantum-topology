/-
Strands of diagrams that are longer than another way.
-/
import Canon.JonesUnknot.Proofs.Halves.Profiles

/-!
# Strands that are too long

A strand of a knot diagram passes above some crossings in a row, and another way from the arc before
them to the arc behind them crosses fewer arcs.  Then the diagram has more crossings than it needs.
Strand and way are given by the numbers of their darts, so that this can be checked.

## Main definitions

* `RefinedNotions.JonesUnknot.TellsArcs`: functions that tell arcs of a diagram.
* `RefinedNotions.JonesUnknot.isTooLong`: a strand and a shorter way are given.

## Main result

* `RefinedNotions.JonesUnknot.TellsArcs.false_of_isTooLong`: a diagram with the least number of
  crossings has no such strand.
-/

open Diagram
open scoped Manifold

namespace RefinedNotions.JonesUnknot

/-- The dart `i` places behind the dart `d`, counterclockwise. -/
def turnDart (i d : ℕ) : ℕ := Nat.add (Nat.mul 4 (Nat.div d 4)) (Nat.mod (Nat.add d i) 4)

section Check

variable (arc : ℕ → ℕ → Bool) (upper : ℕ → Bool)

/-- From the corner at the dart `z` a way leads through the corners at the darts of a list to a
corner at the arc of the dart `y`, and it crosses at most `n` arcs. -/
def goesAlong (y : ℕ) (l : List ℕ) : ℕ → ℕ → Bool :=
  l.rec (fun _ z => or (Nat.beq z y) (Nat.beq z (turnDart 1 y))) fun z' _ g n z =>
    cond (or (Nat.beq z' (turnDart 1 z)) (Nat.beq z (turnDart 1 z')))
      (and (Nat.ble 1 n) (g (Nat.sub n 1) z'))
      (and (or (arc (turnDart 3 z') z) (arc (turnDart 3 z) z')) (g n z'))

/-- A strand enters a crossing at the dart `x`, and then further ones at the darts of a list, it
passes above all of them, or below, and `f` holds for its last dart. -/
def passesAlong (f : ℕ → Bool) (b : Bool) (l : List ℕ) : ℕ → Bool :=
  l.rec (fun x => and (upper x == b) (f (turnDart 2 x))) fun x' _ g x =>
    and (upper x == b) (and (arc (turnDart 2 x) x') (g x'))

/-- The list of the last `n` digits of `q` to the base `256`, beginning with the last one. -/
def lastDigits (n : ℕ) : ℕ → List ℕ :=
  n.rec (fun _ => []) fun _ g q => Nat.mod q 256 :: g (Nat.shiftRight q 8)

/-- The digits of `q` are the darts at which a strand enters `n + 1` crossings, followed by those of
the `k + 1` corners of a way.  The strand passes above all the crossings, or below all of them, and
the way leads from the arc before them to the arc behind them and crosses at most `n` arcs. -/
def isTooLong (n k q : ℕ) : Bool :=
  and (or (Nat.beq (Nat.mod (Nat.shiftRight q (Nat.mul 8 (Nat.add n 1))) 256) (Nat.mod q 256))
    (Nat.beq (Nat.mod (Nat.shiftRight q (Nat.mul 8 (Nat.add n 1))) 256)
      (turnDart 1 (Nat.mod q 256)))) <|
  passesAlong arc upper (fun y => goesAlong arc y
      (lastDigits k (Nat.shiftRight q (Nat.mul 8 (Nat.add n 2)))) n
      (Nat.mod (Nat.shiftRight q (Nat.mul 8 (Nat.add n 1))) 256))
    (upper (Nat.mod q 256)) (lastDigits n (Nat.shiftRight q 8)) (Nat.mod q 256)

end Check

/-- The functions `arc` and `upper` tell arcs of a diagram and its upper strands, where `φ` gives
the places of the darts in the set `S`. -/
structure TellsArcs (P : PD) (φ : ℕ → P.Dart) (S : Set ℕ) (arc : ℕ → ℕ → Bool) (upper : ℕ → Bool) :
    Prop where
  /-- The set contains whole crossings. -/
  mem_of_div_eq : ∀ {x y}, x ∈ S → y / 4 = x / 4 → y ∈ S
  /-- Arcs of the diagram. -/
  edge : ∀ {x y}, arc x y = true → x ∈ S ∧ y ∈ S ∧ P.edge (φ x) = φ y
  /-- The darts of a crossing follow each other. -/
  rot : ∀ {x}, x ∈ S → φ (turnDart 1 x) = P.rot (φ x)
  /-- The upper strands. -/
  isOver : ∀ {x}, x ∈ S → P.isOver (φ x) = upper x

variable {P : PD} {φ : ℕ → P.Dart} {S : Set ℕ} {arc : ℕ → ℕ → Bool} {upper : ℕ → Bool}

theorem turnDart_eq (i d : ℕ) : turnDart i d = 4 * (d / 4) + (d + i) % 4 := rfl

theorem turnDart_div (i d : ℕ) : turnDart i d / 4 = d / 4 := by
  rw [turnDart_eq]
  omega

/-- The corners of a list lead across few arcs. -/
theorem TellsArcs.exists_le (h : TellsArcs P φ S arc upper) {y : ℕ} :
    ∀ {l : List ℕ} {n z : ℕ}, z ∈ S → goesAlong arc y l n z = true →
      ∃ t, (t = φ y ∨ t = P.edge (φ y)) ∧ ∀ f, IsHeight P f → f t ≤ f (φ z) + n
  | [], n, z, hz, hg => by
    change (Nat.beq z y || Nat.beq z (turnDart 1 y)) = true at hg
    simp only [Bool.or_eq_true, Nat.beq_eq] at hg
    rcases hg with rfl | rfl
    · exact ⟨_, Or.inl rfl, fun f _ => by omega⟩
    · refine ⟨_, Or.inr rfl, fun f hf => ?_⟩
      rw [h.rot (h.mem_of_div_eq hz (turnDart_div 1 y).symm), ← hf.edge_eq]
      omega
  | z' :: l, n, z, hz, hg => by
    change (cond (Nat.beq z' (turnDart 1 z) || Nat.beq z (turnDart 1 z'))
      (Nat.ble 1 n && goesAlong arc y l (n - 1) z')
      ((arc (turnDart 3 z') z || arc (turnDart 3 z) z') && goesAlong arc y l n z')) = true at hg
    cases hc : Nat.beq z' (turnDart 1 z) || Nat.beq z (turnDart 1 z') with
    | false =>
      rw [hc, cond_false, Bool.and_eq_true] at hg
      have key : ∀ {z z' : ℕ}, arc (turnDart 3 z') z = true → z' ∈ S ∧
          ∀ f, IsHeight P f → f (φ z') = f (φ z) := fun {z z'} ha => by
        obtain ⟨h1, -, h2⟩ := h.edge ha
        refine ⟨h.mem_of_div_eq h1 (turnDart_div 3 z').symm, fun f hf => ?_⟩
        rw [← h2, hf.edge_eq, ← h.rot h1]
        congr 2
        simp only [turnDart_eq]
        omega
      have h1 : z' ∈ S ∧ ∀ f, IsHeight P f → f (φ z') = f (φ z) := by
        rcases Bool.or_eq_true_iff.1 hg.1 with ha | ha
        · exact key ha
        · exact ⟨(h.edge ha).2.1, fun f hf => ((key ha).2 f hf).symm⟩
      obtain ⟨t, ht, h2⟩ := h.exists_le h1.1 hg.2
      exact ⟨t, ht, fun f hf => h1.2 f hf ▸ h2 f hf⟩
    | true =>
      rw [hc, cond_true, Bool.and_eq_true, Nat.ble_eq] at hg
      rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at hc
      have h3 : z' ∈ S := h.mem_of_div_eq hz <| by
        rcases hc with rfl | rfl
        · exact turnDart_div 1 z
        · exact (turnDart_div 1 z').symm
      obtain ⟨t, ht, h2⟩ := h.exists_le h3 hg.2
      refine ⟨t, ht, fun f hf => (h2 f hf).trans ?_⟩
      have h4 : f (φ z') ≤ f (φ z) + 1 := by
        rcases hc with rfl | rfl
        · rw [h.rot hz, ← hf.edge_eq]
          exact hf.edge_le _
        · rw [h.rot h3, ← hf.edge_eq]
          simpa [P.edge_edge] using hf.edge_le (P.edge (φ z'))
      omega

/-- The opposite dart. -/
theorem TellsArcs.opp (h : TellsArcs P φ S arc upper) {x : ℕ} (hx : x ∈ S) :
    φ (turnDart 2 x) = P.opp (φ x) := by
  have h1 : turnDart 2 x = turnDart 1 (turnDart 1 x) := by
    simp only [turnDart_eq]
    omega
  rw [h1, h.rot (h.mem_of_div_eq hx (turnDart_div 1 x)), h.rot hx]
  exact Prod.ext rfl (add_assoc _ 1 1)

/-- The darts of a list are a strand. -/
theorem TellsArcs.exists_passes (h : TellsArcs P φ S arc upper) {f : ℕ → Bool} {b : Bool} :
    ∀ {l : List ℕ} {x : ℕ}, x ∈ S → passesAlong arc upper f b l x = true →
      ∃ y, f y = true ∧ Passes P b (P.edge (φ x)) (l.length + 1) (φ y)
  | [], x, hx, hp => by
    change (upper x == b && f (turnDart 2 x)) = true at hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    refine ⟨_, hp.2, ?_⟩
    rw [h.opp hx]
    exact passes_one ((h.isOver hx).trans hp.1)
  | x' :: l, x, hx, hp => by
    change (upper x == b && (arc (turnDart 2 x) x' && passesAlong arc upper f b l x')) = true at hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    obtain ⟨-, h4, h5⟩ := h.edge h2
    obtain ⟨y, hy, h6⟩ := h.exists_passes h4 h3
    refine ⟨y, hy, ?_⟩
    have h7 := passes_one (P := P) ((h.isOver hx).trans h1)
    rw [← h.opp hx, ← P.edge_edge (φ (turnDart 2 x)), h5] at h7
    rw [List.length_cons, add_comm]
    exact h7.trans h6

/-- There are so many digits. -/
theorem length_lastDigits : ∀ n q : ℕ, (lastDigits n q).length = n
  | 0, _ => rfl
  | n + 1, _ => congrArg Nat.succ (length_lastDigits n _)

/-- The darts of a strand with a shorter way belong to the set. -/
theorem TellsArcs.mem_of_passesAlong (h : TellsArcs P φ S arc upper) {b : Bool} {l l' : List ℕ}
    {x z : ℕ} (hz : z = x ∨ z = turnDart 1 x)
    (hp : passesAlong arc upper (fun y => goesAlong arc y l' l.length z) b l x = true) : x ∈ S := by
  rcases l with _ | ⟨x', l⟩
  · change (_ && goesAlong arc (turnDart 2 x) l' 0 z) = true at hp
    rw [Bool.and_eq_true] at hp
    have hx : z ∈ S → x ∈ S := fun h1 => h.mem_of_div_eq h1 <| by
      rcases hz with rfl | rfl
      · rfl
      · exact (turnDart_div 1 x).symm
    rcases l' with _ | ⟨z', l'⟩
    · have h1 := hp.2
      change (Nat.beq z _ || Nat.beq z _) = true at h1
      simp only [Bool.or_eq_true, Nat.beq_eq, turnDart_eq] at h1 hz
      omega
    · have h1 := hp.2
      change (cond _ (Nat.ble 1 0 && _)
        ((arc (turnDart 3 z') z || arc (turnDart 3 z) z') && _)) = true at h1
      rw [show Nat.ble 1 0 = false from rfl, Bool.false_and, Bool.cond_false_left,
        Bool.and_eq_true, Bool.and_eq_true] at h1
      refine hx ?_
      rcases Bool.or_eq_true_iff.1 h1.2.1 with ha | ha
      · exact (h.edge ha).2.1
      · exact h.mem_of_div_eq (h.edge ha).1 (turnDart_div 3 z).symm
  · change (_ && (arc (turnDart 2 x) x' && _)) = true at hp
    simp only [Bool.and_eq_true] at hp
    exact h.mem_of_div_eq (h.edge hp.2.1).1 (turnDart_div 2 x).symm

/-- **In a diagram with the least number of crossings no strand has a shorter way.** -/
theorem TellsArcs.false_of_isTooLong
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {o : P.Orientation}
    (h : TellsArcs P φ S arc upper) (hK : P.IsDiagramOfSphere o K)
    (hmin : ∀ (Q : PD) (q : Q.Orientation), Q.IsDiagramOfSphere q K →
      P.numCrossings ≤ Q.numCrossings) {n k q : ℕ}
    (hp : isTooLong arc upper n k q = true) : False := by
  rw [isTooLong, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at hp
  generalize Nat.mod (Nat.shiftRight q (Nat.mul 8 (Nat.add n 1))) 256 = z at hp
  generalize Nat.mod q 256 = x at hp
  obtain ⟨hz, hp⟩ := hp
  nth_rw 2 [← length_lastDigits n (Nat.shiftRight q 8)] at hp
  have hx := h.mem_of_passesAlong hz hp
  obtain ⟨y, hy, h1⟩ := h.exists_passes hx hp
  obtain ⟨t, ht, h2⟩ := h.exists_le (h.mem_of_div_eq hx (by
    rcases hz with rfl | rfl
    · rfl
    · exact turnDart_div 1 x)) hy
  obtain ⟨s, hs, h3⟩ : ∃ s, (s = P.edge (φ x) ∨ s = P.edge (P.edge (φ x))) ∧
      ∀ f, IsHeight P f → f (φ z) = f s := by
    rcases hz with rfl | rfl
    · exact ⟨_, Or.inr rfl, fun f _ => by rw [P.edge_edge]⟩
    · exact ⟨_, Or.inl rfl, fun f hf => by rw [h.rot hx, ← hf.edge_eq]⟩
  have := h1.le hK hmin hs ht fun f hf => h3 f hf ▸ h2 f hf
  omega

end RefinedNotions.JonesUnknot
