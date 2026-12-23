import Canon.Diagram.Basic
import Canon.Lemmas.Braid.PlatPlanar

/-!
# The plat closure of a braid word

A braid word on `2n` strands is drawn from top to bottom, one crossing for each letter. Its plat
closure joins the upper ends of the strands in pairs by caps and the lower ends in pairs by cups,
the first strand with the second, the third with the fourth, and so on. The result is recorded as
a combinatorial link diagram `Diagram.PD`.

## Main definitions

* `Braid.platClosure n w`: the plat closure of the word `w` on `2n` strands, as a diagram.

The arcs of the diagram are found by following each strand from one end of a crossing to the next
end of a crossing (`Braid.platStrand`). That this rule pairs the ends of the crossings, for every
word, is the theorem `Braid.PlatSanity.platStrand_spec` of `Canon.Braid.Plat.Sanity`. That the
arcs so found can be drawn in the plane is `Braid.faceCount_platEdge`: it is proved in
`Canon/Lemmas/Braid/PlatPlanar.lean` for the same rule stated in the namespace `Braid.PlatModel`,
and `Braid.platStrand_eq_model` identifies the two. The ends of the crossings are placed on the
lines by `Braid.platDart`, which `Canon/Lemmas/Braid/PlatStrand.lean` defines for both.
-/

namespace Braid

/-- Follow a strand through a list of half-edges. Starting at the half-edge `x`, as long as `x`
is not an end of a crossing, move to the other end `β x` of the piece of strand that `x` begins,
pass to the half-edge `α (β x)` on the other side of the point reached, and go on from there. The
walk stops at the first end of a crossing, or when the number `k` of remaining steps is zero. -/
def follow {H : Type*} (α β : H → H) (isDart : H → Bool) : ℕ → H → H
  | 0, x => x
  | Nat.succ k, x => if isDart x then x else follow α β isDart k (α (β x))

/-- The position joined to the position `p` by a cap or a cup: positions `2k` and `2k + 1` are
partners. -/
def platMate (p : ℕ) : ℕ :=
  if p % 2 = 0 then p + 1 else p - 1

section

variable {n : ℕ} (w : List (Fin (2 * n - 1) × Bool))

/-- Whether the letter at level `l` of the word crosses the strand in position `p`. Levels count
from the top and positions from the left, both starting at `0`; the letter `i` crosses the strands
in positions `i` and `i + 1`. -/
def platTouches (l p : ℕ) : Bool :=
  match w[l]? with
  | some x => p == x.1.val || p == x.1.val + 1
  | none => false

/-- Whether a half-edge is an end of a crossing. A half-edge `(l, p, s)` is the germ of strand at
the point in position `p` on the horizontal line `l`, below the line if `s` is `true` and above it
if `s` is `false`. Line `l` lies just above the letter at level `l`, and the last line lies below
the whole word. The half-edge is an end of a crossing when the letter next to the line on the
side of the half-edge crosses the position `p`. -/
def platIsDart : ℕ × ℕ × Bool → Bool
  | (l, p, true) => platTouches w l p
  | (l, p, false) => l != 0 && platTouches w (l - 1) p

/-- The half-edge at the same point on the other side of the line. -/
def platFlip : ℕ × ℕ × Bool → ℕ × ℕ × Bool
  | (l, p, s) => (l, p, !s)

/-- The other end of the piece of strand that begins at a half-edge which is not an end of a
crossing: the piece is a vertical segment to the neighbouring line, or a cup below the last line,
or a cap above the first line. -/
def platAcross : ℕ × ℕ × Bool → ℕ × ℕ × Bool
  | (l, p, true) => if l < w.length then (l + 1, p, false) else (l, platMate p, true)
  | (l, p, false) => if 0 < l then (l - 1, p, true) else (l, platMate p, false)

/-- The level of the crossing and the number of the end that a half-edge is, when it is an end of
a crossing. -/
def platSlot : ℕ × ℕ × Bool → ℕ × ZMod 4
  | (l, p, true) => (l, if (w[l]?).map (fun x => x.1.val) = some p then 2 else 1)
  | (l, p, false) => (l - 1, if (w[l - 1]?).map (fun x => x.1.val) = some p then 3 else 0)

/-- The end of a crossing at which the strand that leaves the end `d` of a crossing next arrives,
after running along vertical segments, caps and cups, given by the level of its crossing and its
number. -/
def platStrand (d : Fin w.length × ZMod 4) : ℕ × ZMod 4 :=
  platSlot w (follow platFlip (platAcross w) (platIsDart w) (4 * n * (w.length + 1))
    (platFlip (platDart w d)))

/-- Following a strand is the walk of the same name in the namespace `Braid.PlatModel`: the two
recursions are stated alike. -/
theorem follow_eq_model {H : Type*} (α β : H → H) (isDart : H → Bool) (k : ℕ) (x : H) :
    follow α β isDart k x = PlatModel.follow α β isDart k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [follow, PlatModel.follow, ih]

/-- The rule that follows the strands is the rule for which
`Canon/Lemmas/Braid/PlatPlanar.lean` proves that the arcs can be drawn in the plane: the two are
stated alike, letter for letter. -/
theorem platStrand_eq_model (d : Fin w.length × ZMod 4) :
    platStrand w d = PlatModel.platStrand w d := by
  unfold platStrand PlatModel.platStrand
  rw [follow_eq_model]
  rfl

/-- The arcs of the plat closure: the end `d` of a crossing is joined to the end of a crossing
where the strand that leaves `d` arrives. The rule `platStrand w` always leads to an end of a
crossing of the word, different from `d`, from which the strand leads back to `d`; the second
branch, which joins the ends `i` and `3 - i` of each crossing, only serves to make this
definition independent of that fact. -/
def platEdge (d : Fin w.length × ZMod 4) : Fin w.length × ZMod 4 :=
  if h : ∀ e : Fin w.length × ZMod 4, ∃ h : (platStrand w e).1 < w.length,
      platStrand w (⟨(platStrand w e).1, h⟩, (platStrand w e).2) = (e.1.val, e.2) ∧
        platStrand w e ≠ (e.1.val, e.2) then
    (⟨(platStrand w d).1, (h d).elim fun hlt _ => hlt⟩, (platStrand w d).2)
  else (d.1, 3 - d.2)

/-- Following an arc of the plat closure from its second end leads back to its first end. -/
theorem platEdge_platEdge (d : Fin w.length × ZMod 4) : platEdge w (platEdge w d) = d := by
  have h4 : ∀ i : ZMod 4, 3 - (3 - i) = i := by decide
  by_cases h : ∀ e : Fin w.length × ZMod 4, ∃ h : (platStrand w e).1 < w.length,
      platStrand w (⟨(platStrand w e).1, h⟩, (platStrand w e).2) = (e.1.val, e.2) ∧
        platStrand w e ≠ (e.1.val, e.2)
  · obtain ⟨hlt, hinv, -⟩ := h d
    have e1 : ∀ e, platEdge w e =
        (⟨(platStrand w e).1, (h e).elim fun hlt _ => hlt⟩, (platStrand w e).2) :=
      fun e => dif_pos h
    have h1 : (platStrand w (⟨(platStrand w d).1, hlt⟩, (platStrand w d).2)).1 = d.1.val :=
      congrArg Prod.fst hinv
    have h2 : (platStrand w (⟨(platStrand w d).1, hlt⟩, (platStrand w d).2)).2 = d.2 :=
      congrArg Prod.snd hinv
    rw [e1 d, e1]
    exact Prod.ext (Fin.ext h1) h2
  · have e1 : ∀ e, platEdge w e = (e.1, 3 - e.2) := fun e => dif_neg h
    rw [e1 d, e1]
    exact Prod.ext rfl (h4 d.2)

/-- The two ends of an arc of the plat closure are different ends of crossings. -/
theorem platEdge_ne (d : Fin w.length × ZMod 4) : platEdge w d ≠ d := by
  have h4 : ∀ i : ZMod 4, 3 - i ≠ i := by decide
  by_cases h : ∀ e : Fin w.length × ZMod 4, ∃ h : (platStrand w e).1 < w.length,
      platStrand w (⟨(platStrand w e).1, h⟩, (platStrand w e).2) = (e.1.val, e.2) ∧
        platStrand w e ≠ (e.1.val, e.2)
  · obtain ⟨-, -, hne⟩ := h d
    have e1 : platEdge w d =
        (⟨(platStrand w d).1, (h d).elim fun hlt _ => hlt⟩, (platStrand w d).2) := dif_pos h
    rw [e1]
    intro e
    have h1 : (platStrand w d).1 = d.1.val :=
      congrArg (fun x : Fin w.length × ZMod 4 => x.1.val) e
    have h2 : (platStrand w d).2 = d.2 := congrArg Prod.snd e
    exact hne (Prod.ext h1 h2)
  · have e1 : platEdge w d = (d.1, 3 - d.2) := dif_neg h
    rw [e1]
    exact fun e => h4 d.2 (congrArg Prod.snd e)

/-- The arcs of the plat closure satisfy Euler's formula for the sphere: the faces that they cut
out number two more than the crossings in each connected piece. -/
theorem faceCount_platEdge :
    Diagram.faceCount (platEdge w) (platEdge_platEdge w) =
      w.length + 2 * Diagram.pieceCount (platEdge w) := by
  by_cases h : ∀ e : Fin w.length × ZMod 4, ∃ h : (platStrand w e).1 < w.length,
      platStrand w (⟨(platStrand w e).1, h⟩, (platStrand w e).2) = (e.1.val, e.2) ∧
        platStrand w e ≠ (e.1.val, e.2)
  · exact PlatModel.faceCount_of_platStrand w
      (fun d => by rw [← platStrand_eq_model, platEdge, dif_pos h])
      (platEdge_platEdge w) (platEdge_ne w)
  · have e1 : platEdge w = fun d => (d.1, 3 - d.2) := funext fun d => dif_neg h
    simp only [e1]
    exact PlatModel.faceCount_three_sub _ _

end

/-- The plat closure of a braid word on `2n` strands, as a combinatorial link diagram. The word
is drawn from top to bottom with one crossing for each letter, the letter `i` crossing the strands
in positions `i` and `i + 1`, where positions count from the left starting at `0`. Above the word
the strands in positions `2k` and `2k + 1` are joined by a cap, and below the word by a cup. The
crossings of the diagram are the letters. The ends of the crossing of a letter are numbered
counterclockwise: `0` lower right, `1` upper right, `2` upper left, `3` lower left. The arc at an
end of a crossing is found by following the strand through vertical segments, caps and cups up to
the next end of a crossing. The components without crossings are the pairs of positions `2k`,
`2k + 1` that no letter crosses.

See more: aharonov-jones-landau p.8
Convention: the flag `true` (a generator) marks the crossing whose strand from upper right to lower left is over, which is positive when both strands point down; `false` marks the opposite crossing. The second branch of `platEdge` is never reached. -/
def platClosure (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)) : Diagram.PD where
  numCrossings := w.length
  edge := platEdge w
  edge_edge := platEdge_platEdge w
  edge_ne := platEdge_ne w
  isOver := Diagram.PD.overOfOdd fun c => (w.get c).2
  isOver_rot := Diagram.PD.overOfOdd_rot _
  loops := ((List.range n).filter fun k =>
    w.all fun x => x.1.val + 1 != 2 * k && x.1.val != 2 * k && x.1.val != 2 * k + 1).length
  planar := ⟨⟨platEdge_platEdge w, faceCount_platEdge w⟩⟩

end Braid
