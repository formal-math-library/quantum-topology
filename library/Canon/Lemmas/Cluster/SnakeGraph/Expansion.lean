/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.SnakeGraph.Strip
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# The snake sum as a sum over height vectors

Each matching of the snake graph of a strip is determined by the set of tiles that it encloses
with the minimal matching, that is by a Boolean for each tile.  A turn `false` forbids an enclosed
tile to be followed by one that is not, a turn `true` the opposite.  The snake sum is the sum over
the allowed vectors of the products of the edge weights and of the tile coefficients.

## Main definitions

* `Cluster.Farey.stripPaths`, `stripWeight`: the allowed vectors and their weights.

## Main results

* `Cluster.Farey.stripSum_eq_sum_paths`: the snake sum as a sum over these vectors.
* `Cluster.Farey.mem_stripPaths`: which vectors are allowed.
-/

namespace Cluster.Farey

variable {D R : Type*}

/-- The allowed vectors for the tiles after one that has the height `g`. -/
def stripPaths : List Bool → Bool → List (List Bool)
  | [], _ => [[]]
  | b :: l, g =>
    if g = b then
      (stripPaths l false).map (false :: ·) ++ (stripPaths l true).map (true :: ·)
    else (stripPaths l g).map (g :: ·)

/-- Whether a vector is allowed after a tile of height `g`. -/
def IsStripPath : List Bool → Bool → List Bool → Prop
  | [], _, h => h = []
  | _ :: _, _, [] => False
  | b :: l, g, g' :: h => (g' = g ∨ g = b) ∧ IsStripPath l g' h

/-- The listed vectors are the allowed ones. -/
theorem mem_stripPaths (l : List Bool) (g : Bool) (h : List Bool) :
    h ∈ stripPaths l g ↔ IsStripPath l g h := by
  induction l generalizing g h with
  | nil => simp [stripPaths, IsStripPath]
  | cons b l ih =>
    cases h with
    | nil => cases b <;> cases g <;> simp [stripPaths, IsStripPath]
    | cons g' h => cases b <;> cases g <;> cases g' <;> simp [stripPaths, IsStripPath, ih]

/-- The listed vectors are different. -/
theorem nodup_stripPaths (l : List Bool) (g : Bool) : (stripPaths l g).Nodup := by
  induction l generalizing g with
  | nil => simp [stripPaths]
  | cons b l ih =>
    have hc : ∀ c : Bool, Function.Injective (fun h : List Bool => c :: h) := fun c a a' h =>
      (List.cons.inj h).2
    rw [stripPaths]
    split
    · refine List.nodup_append.2 ⟨(ih false).map (hc _), (ih true).map (hc _), ?_⟩
      simp
    · exact (ih g).map (hc _)

variable [CommSemiring R]

/-- The edge that completes the last triangle for a tile of height `g`. -/
def stripOuter (rot : D → D) (x : D → R) (e : D) (g : Bool) : R :=
  bif g then x (rot e) else x (rot (rot e))

/-- The weight of an allowed vector after a tile of height `g` at the entering dart `e`. -/
def stripWeight (rot glue : D → D) (x y : D → R) :
    D → List Bool → Bool → List Bool → R
  | e, b :: l, g, g' :: h =>
    (if g' = g ∧ g = b then x e else stripOuter rot x e g) *
      (bif g' then y (stripNext rot glue e b) else 1) *
      stripWeight rot glue x y (stripNext rot glue e b) l g' h
  | e, _, g, _ => stripOuter rot x e g

/-- The snake sum is the sum of the weights of the allowed vectors. -/
theorem stripSum_eq_sum_paths (rot glue : D → D) (x y : D → R) (e : D) (l : List Bool)
    (s : R × R) :
    stripSum rot glue x y e l s =
      s.1 * ((stripPaths l false).map (stripWeight rot glue x y e l false)).sum +
        s.2 * ((stripPaths l true).map (stripWeight rot glue x y e l true)).sum := by
  induction l generalizing e s with
  | nil => simp [stripSum, stripPaths, stripWeight, stripOuter, mul_comm]
  | cons b l ih =>
    cases b <;>
      simp [stripSum, stripPaths, ih, stripWeight, stripOuter, Function.comp_def] <;>
      simp only [List.sum_map_mul_left] <;> ring

end Cluster.Farey
