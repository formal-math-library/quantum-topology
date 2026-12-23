/-
Convex cocompact subgroups and combinations of them along acylindrical trees.
-/
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index

/-!
# Combinations in a class of subgroups

Let a group act on a median graph. A class of subgroups admits combinations when it contains
every convex cocompact subgroup splitting over an acylindrical tree with members as vertex groups
(combination theorem for virtually special groups).
-/

open MulAction

universe u

namespace CubeComplex.Agol

variable {G V P : Type u} [Group G] [MulAction G V]

/-- A subgroup acts with finitely many orbits on some nonempty convex set of vertices. -/
def IsConvexCocompact (X : HalfspaceSystem V P) (H : Subgroup G) : Prop :=
  ∃ C : Set V, C.Nonempty ∧ (∀ g ∈ H, ∀ v ∈ C, g • v ∈ C) ∧
    (∀ v ∈ C, ∀ w ∈ C, ∀ u l l', X.IsPath v l u → X.IsPath u l' w → (l ++ l').Nodup → u ∈ C) ∧
    ∃ F : Set V, F.Finite ∧ ∀ v ∈ C, ∃ g ∈ H, g • v ∈ F

/-- The stabiliser in a subgroup of a point on which the subgroup acts, as a subgroup of the
whole group. -/
def stabilizerIn (H : Subgroup G) {α : Type u} [MulAction H α] (a : α) : Subgroup G :=
  (stabilizer H a).map H.subtype

/-- A convex cocompact subgroup that acts cofinitely without inversions on an acylindrical tree
with members as stabilisers of nodes is a member. -/
def HasCombinations (X : HalfspaceSystem V P) (Good : Subgroup G → Prop) : Prop :=
  ∀ H : Subgroup G, IsConvexCocompact X H →
    ∀ (α : Type u) [MulAction H α] (T : SimpleGraph α), T.IsTree →
      (∀ (h : H) (a b : α), T.Adj a b → T.Adj (h • a) (h • b)) →
      (∀ (h : H) (a b : α), T.Adj a b → h • a = b → h • b ≠ a) →
      Finite (orbitRel.Quotient H α) →
      (∀ a : α, ∃ B : Set α, B.Finite ∧ ∀ b, T.Adj a b → ∃ h : H, h • a = a ∧ h • b ∈ B) →
      (∀ a : α, Good (stabilizerIn H a) ∧ IsConvexCocompact X (stabilizerIn H a)) →
      (∀ a b : α, T.Adj a b → IsConvexCocompact X (stabilizerIn H a ⊓ stabilizerIn H b)) →
      (∀ a b c : α, T.Adj a b → T.Adj a c → b ≠ c →
        ((stabilizerIn H a ⊓ stabilizerIn H b ⊓ stabilizerIn H c : Subgroup G) : Set G).Finite) →
      Good H

end CubeComplex.Agol
