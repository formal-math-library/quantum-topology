/-
Systems prepared for deep fillings.
-/
import Canon.Lemmas.CubeComplex.Filling.Convex
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index

/-!
# Systems prepared for deep fillings

A group acts on a halfspace system and on an index set of convex cores, and the hyperplanes are
divided into classes. The system is prepared, with constants `δ`, `B` and `R`, when the action is
free and cofinite, the graph satisfies the four-point condition with `δ`, the cores are cofinite
under their stabilisers, almost malnormal and overlap one another and the hyperplanes missing
them by at most `B`, a hyperplane whose stabiliser shares an infinite set with that of a core
crosses it, hyperplanes of one class are more than `R` apart, and every element moves every
vertex across an even number of hyperplanes of each class.

## Main definitions

* `CubeComplex.Filling.Setting`, `Setting.IsPrepared`: the system and its properties.
* `CubeComplex.Filling.Setting.IsDeep`: equivariant finite-index subgroups of the core
  stabilisers with translation at least `L`.
-/

open MulAction

universe u

namespace CubeComplex.Filling

/-- A halfspace system with cores indexed by `ι` and classes of hyperplanes. -/
structure Setting (V P ι : Type u) where
  /-- The halfspace system. -/
  X : HalfspaceSystem V P
  /-- The core of an index. -/
  core : ι → Set V
  /-- The class of a hyperplane. -/
  cls : P → ℕ

namespace Setting

variable {G V P ι : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G ι]
  (S : Setting V P ι)

/-- A hyperplane crosses a core when the core has vertices on both its sides. -/
def CutsCore (p : P) (i : ι) : Prop :=
  ∃ v ∈ S.core i, ∃ w ∈ S.core i, S.X.side p v ≠ S.X.side p w

variable (G) in
/-- The properties of a prepared system. -/
structure IsPrepared (δ B R : ℕ) : Prop where
  /-- The action carries steps to steps. -/
  smul_step : ∀ (g : G) {v p w}, S.X.Step v p w → S.X.Step (g • v) (g • p) (g • w)
  /-- There is a vertex. -/
  nonempty : Nonempty V
  /-- There are finitely many orbits of vertices. -/
  finite_orbits : Finite (orbitRel.Quotient G V)
  /-- The graph is locally finite. -/
  finite_next : ∀ v, {p | ∃ w, S.X.Step v p w}.Finite
  /-- The action on the vertices is free. -/
  free : ∀ (g : G) (v : V), g • v = v → g = 1
  /-- The graph satisfies the four-point condition. -/
  fourPoint : ∀ x y z w : V, S.X.graph.dist x z + S.X.graph.dist y w ≤
    max (S.X.graph.dist x y + S.X.graph.dist z w)
      (S.X.graph.dist x w + S.X.graph.dist y z) + δ
  /-- There are finitely many orbits of cores. -/
  finite_cores : Finite (orbitRel.Quotient G ι)
  /-- The action permutes the cores. -/
  smul_mem_core : ∀ (g : G) i, ∀ v ∈ S.core i, g • v ∈ S.core (g • i)
  /-- Cores are convex. -/
  convex_core : ∀ i, S.X.IsConvex (S.core i)
  /-- Cores are not empty. -/
  core_nonempty : ∀ i, (S.core i).Nonempty
  /-- The stabiliser of a core has finitely many orbits on it. -/
  core_cofinite : ∀ i, ∃ F : Set V, F.Finite ∧
    ∀ v ∈ S.core i, ∃ g ∈ stabilizer G i, g • v ∈ F
  /-- The stabilisers of two different indices meet in a finite set. -/
  malnormal : ∀ i j : ι, i ≠ j → ((stabilizer G i ⊓ stabilizer G j : Subgroup G) : Set G).Finite
  /-- A hyperplane with infinitely much stabiliser in common with a core crosses it. -/
  thick : ∀ (p : P) i,
    ((stabilizer G p ⊓ stabilizer G i : Subgroup G) : Set G).Infinite → S.CutsCore p i
  /-- Different cores project boundedly on one another. -/
  overlap_core : ∀ i j, i ≠ j → ∀ v ∈ S.core j, ∀ w ∈ S.core j, ∀ g g',
    S.X.IsGate (S.core i) v g → S.X.IsGate (S.core i) w g' → S.X.graph.dist g g' ≤ B
  /-- The carrier of a hyperplane missing a core projects boundedly on it. -/
  overlap_carrier : ∀ i p, ¬S.CutsCore p i → ∀ v v' w w', S.X.Step v p v' → S.X.Step w p w' →
    ∀ g g', S.X.IsGate (S.core i) v g → S.X.IsGate (S.core i) w g' → S.X.graph.dist g g' ≤ B
  /-- The action preserves classes. -/
  cls_smul : ∀ (g : G) p, S.cls (g • p) = S.cls p
  /-- Hyperplanes of one class are far apart. -/
  far : ∀ p q, p ≠ q → S.cls p = S.cls q → ∀ v v' w w', S.X.Step v p v' → S.X.Step w q w' →
    R < S.X.graph.dist v w
  /-- Translations cross each class an even number of times. -/
  even : ∀ (g : G) (v : V) (n : ℕ),
    Even {p | S.cls p = n ∧ S.X.side p v ≠ S.X.side p (g • v)}.ncard

/-- The radius is large compared with the other constants. -/
def IsRadius (δ B R : ℕ) : Prop :=
  1000 * (δ + B + 1) ≤ R

variable (G) in
/-- Equivariant finite-index subgroups of the core stabilisers that move each core vertex at
least `L`. -/
structure IsDeep (N : ι → Subgroup G) (L : ℕ) : Prop where
  /-- The subgroup of an index fixes it. -/
  le_stabilizer : ∀ i, N i ≤ stabilizer G i
  /-- The family is equivariant. -/
  conj_mem : ∀ (g : G) i, ∀ h ∈ N i, g * h * g⁻¹ ∈ N (g • i)
  /-- It has finite index. -/
  relIndex_ne_zero : ∀ i, (N i).relIndex (stabilizer G i) ≠ 0
  /-- Its translation is large. -/
  le_dist : ∀ i, ∀ h ∈ N i, h ≠ 1 → ∀ v ∈ S.core i, L ≤ S.X.graph.dist v (h • v)

end Setting

end CubeComplex.Filling
