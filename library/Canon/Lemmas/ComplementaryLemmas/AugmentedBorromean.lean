import Canon.Braid.ClosureDiagram
import Canon.Diagram.ReidemeisterEquivalence
import Canon.Lemmas.Diagram.MoveForms
import Canon.Lemmas.Lescop.BorromeanTopSum
import Canon.Topology.Knot.TwistRegion
import Mathlib.Data.Fin.VecNotation

/-!
# Crossing circles and the Borromean rings

The diagram of a double twist knot with an even number of crossings in both twist regions has the
Borromean rings as its augmented link: two parallel strands close up to an unknot, and the two
crossing circles around them are linked with it as in the Borromean rings.  This file moves the
diagram with the two crossing circles to the closure of the braid `(σ₀⁻¹ σ₁)³`, by six Reidemeister
moves.

## Main definitions

* `ComplementaryLemmas.BorromeanAugmented.twoCircles`: the unknot with the two crossing circles.

## Main results

* `ComplementaryLemmas.BorromeanAugmented.reidemeisterEquivalent`: it is a diagram of the Borromean rings.
-/

open Diagram

namespace ComplementaryLemmas.BorromeanAugmented

/-- An unknot drawn with two maxima and two minima, with a crossing circle around its two middle
strands and another one around its two strands on the left. -/
def twoCircles : List (List Elementary) :=
  [[.max], [.id, .id, .max]] ++ crossingCircle.map (Sliced.pad 1 1) ++
    crossingCircle.map (Sliced.pad 0 2) ++ [[.id, .min, .id], [.min]]

/-- The augmented diagram with one strand pushed over another one. -/
def ringsOne : PD where
  numCrossings := 10
  edge d := (![
    ![(3, 3), (8, 2), (4, 2), (3, 0)], ![(2, 3), (2, 2), (7, 1), (9, 0)],
    ![(3, 2), (6, 1), (1, 1), (1, 0)], ![(0, 3), (5, 2), (2, 0), (0, 0)],
    ![(7, 3), (5, 3), (0, 2), (8, 1)], ![(6, 3), (6, 2), (3, 1), (4, 1)],
    ![(7, 2), (2, 1), (5, 1), (5, 0)], ![(9, 1), (1, 2), (6, 0), (4, 0)],
    ![(9, 2), (4, 3), (0, 1), (9, 3)], ![(1, 3), (7, 0), (8, 0), (8, 3)]] :
      Fin 10 → Fin 4 → Fin 10 × ZMod 4) d.1 d.2
  edge_edge := by decide +kernel
  edge_ne := by decide +kernel
  isOver := PD.overOfOdd (fun _ => true)
  isOver_rot := PD.overOfOdd_rot _
  loops := 0
  planar := ⟨by decide +kernel⟩

/-- One triangle later. -/
def ringsTwo : PD where
  numCrossings := 10
  edge d := (![
    ![(4, 0), (9, 2), (7, 3), (8, 0)], ![(2, 3), (2, 2), (7, 1), (9, 0)],
    ![(3, 2), (6, 1), (1, 1), (1, 0)], ![(8, 2), (5, 2), (2, 0), (4, 2)],
    ![(0, 0), (8, 3), (3, 3), (9, 3)], ![(6, 3), (6, 2), (3, 1), (8, 1)],
    ![(7, 2), (2, 1), (5, 1), (5, 0)], ![(9, 1), (1, 2), (6, 0), (0, 2)],
    ![(0, 3), (5, 3), (3, 0), (4, 1)], ![(1, 3), (7, 0), (0, 1), (4, 3)]] :
      Fin 10 → Fin 4 → Fin 10 × ZMod 4) d.1 d.2
  edge_edge := by decide +kernel
  edge_ne := by decide +kernel
  isOver := PD.overOfOdd (fun _ => true)
  isOver_rot := PD.overOfOdd_rot _
  loops := 0
  planar := ⟨by decide +kernel⟩

/-- Two triangles later. -/
def ringsThree : PD where
  numCrossings := 10
  edge d := (![
    ![(4, 0), (9, 2), (7, 3), (3, 0)], ![(2, 3), (2, 2), (7, 1), (9, 0)],
    ![(8, 2), (6, 1), (1, 1), (1, 0)], ![(0, 3), (6, 3), (8, 0), (5, 0)],
    ![(0, 0), (5, 3), (5, 2), (9, 3)], ![(3, 3), (8, 3), (4, 2), (4, 1)],
    ![(7, 2), (2, 1), (8, 1), (3, 1)], ![(9, 1), (1, 2), (6, 0), (0, 2)],
    ![(3, 2), (6, 2), (2, 0), (5, 1)], ![(1, 3), (7, 0), (0, 1), (4, 3)]] :
      Fin 10 → Fin 4 → Fin 10 × ZMod 4) d.1 d.2
  edge_edge := by decide +kernel
  edge_ne := by decide +kernel
  isOver := PD.overOfOdd (fun _ => true)
  isOver_rot := PD.overOfOdd_rot _
  loops := 0
  planar := ⟨by decide +kernel⟩

/-- A bigon is removed. -/
def ringsFour : PD where
  numCrossings := 8
  edge d := (![
    ![(3, 3), (7, 2), (5, 3), (3, 0)], ![(2, 3), (2, 2), (5, 1), (7, 0)],
    ![(6, 2), (4, 1), (1, 1), (1, 0)], ![(0, 3), (4, 3), (6, 0), (0, 0)],
    ![(5, 2), (2, 1), (6, 1), (3, 1)], ![(7, 1), (1, 2), (4, 0), (0, 2)],
    ![(3, 2), (4, 2), (2, 0), (7, 3)], ![(1, 3), (5, 0), (0, 1), (6, 3)]] :
      Fin 8 → Fin 4 → Fin 8 × ZMod 4) d.1 d.2
  edge_edge := by decide +kernel
  edge_ne := by decide +kernel
  isOver := PD.overOfOdd (fun _ => true)
  isOver_rot := PD.overOfOdd_rot _
  loops := 0
  planar := ⟨by decide +kernel⟩

/-- One more triangle later: a bigon away from the closed braid. -/
def ringsFive : PD where
  numCrossings := 8
  edge d := (![
    ![(3, 3), (7, 2), (5, 3), (3, 0)], ![(4, 1), (6, 2), (5, 1), (7, 0)],
    ![(3, 2), (3, 1), (6, 0), (4, 3)], ![(0, 3), (2, 1), (2, 0), (0, 0)],
    ![(6, 3), (1, 0), (7, 3), (2, 3)], ![(7, 1), (1, 2), (6, 1), (0, 2)],
    ![(2, 2), (5, 2), (1, 1), (4, 0)], ![(1, 3), (5, 0), (0, 1), (4, 2)]] :
      Fin 8 → Fin 4 → Fin 8 × ZMod 4) d.1 d.2
  edge_edge := by decide +kernel
  edge_ne := by decide +kernel
  isOver := PD.overOfOdd (fun _ => true)
  isOver_rot := PD.overOfOdd_rot _
  loops := 0
  planar := ⟨by decide +kernel⟩

theorem step1 : PD.AddsBigon (Sliced.toPD twoCircles) ringsOne := by
  refine ⟨((8 : Fin 10), 3), ((9 : Fin 10), 2), by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel,
    fun c => ⟨c.val, by have := c.isLt; exact this.trans_le (by decide +kernel)⟩, fun _ => 0, ?_⟩
  decide +kernel

theorem step2 : PD.FlipsTriangle ringsOne ringsTwo := by
  refine ⟨((0 : Fin 10), 1), ((4 : Fin 10), 2), ((8 : Fin 10), 1), by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, rfl, Equiv.refl _,
    fun _ => 0, ?_, ?_⟩ <;> decide +kernel

theorem step3 : PD.FlipsTriangle ringsTwo ringsThree := by
  refine ⟨((3 : Fin 10), 0), ((5 : Fin 10), 2), ((8 : Fin 10), 1), by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, rfl, Equiv.refl _,
    fun _ => 0, ?_, ?_⟩ <;> decide +kernel

theorem step4 : PD.AddsBigon ringsFour ringsThree := by
  refine ⟨((4 : Fin 10), 1), ((5 : Fin 10), 2), by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel,
    fun c => ⟨[0, 1, 2, 3, 6, 7, 8, 9].getD c.val 0, by revert c; decide +kernel⟩,
    fun _ => 0, ?_⟩
  decide +kernel

theorem step5 : PD.FlipsTriangle ringsFour ringsFive := by
  refine ⟨((2 : Fin 8), 0), ((4 : Fin 8), 1), ((6 : Fin 8), 1), by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, rfl, Equiv.refl _,
    fun _ => 0, ?_, ?_⟩ <;> decide +kernel

theorem step6 : PD.AddsBigon (Braid.closureDiagram Lescop.borromeanWord) ringsFive := by
  refine ⟨((2 : Fin 8), 0), ((3 : Fin 8), 1), by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel,
    fun c => ⟨[0, 6, 5, 1, 7, 4].getD c.val 0, by revert c; decide +kernel⟩,
    fun c => (([3, 2, 1, 0, 3, 0].getD c.val 0 : ℕ) : ZMod 4), ?_⟩
  decide +kernel

/-- **The unknot with the two crossing circles is the Borromean rings.** -/
theorem reidemeisterEquivalent :
    (Sliced.toPD twoCircles).ReidemeisterEquivalent
      (Braid.closureDiagram Lescop.borromeanWord) := by
  have h₂ : ∀ {E E' : PD}, E.AddsBigon E' ∨ E'.AddsBigon E → E.ReidemeisterEquivalent E' :=
    fun h => .single (.inr (.inr (.inl ⟨h, PD.sameGenus _ _⟩)))
  have h₃ : ∀ {E E' : PD}, E.FlipsTriangle E' → E.ReidemeisterEquivalent E' :=
    fun h => .single (.inr (.inr (.inr (.inl h))))
  exact (h₂ (.inl step1)).trans <| (h₃ step2).trans <| (h₃ step3).trans <|
    (h₂ (.inr step4)).trans <| (h₃ step5).trans (h₂ (.inr step6))

end ComplementaryLemmas.BorromeanAugmented
