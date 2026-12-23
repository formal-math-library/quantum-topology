/-
Cubes of graded spaces with the dimensions of the double covers of the smoothings.
-/
import Canon.Lemmas.Diagram.CrossingDependency
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Field.ZMod

/-!
# Cubes of graded spaces over the states of a diagram

The homologies of the branched double covers of the smoothings of a diagram, with the maps along
the edges, have few properties that the invariance of Floer homology gives: each is graded with
binomial dimensions, the maps are homogeneous, onto at merges and one to one at splits, they
commute, and the squares have the dimensions of the covers of unlinks.  These properties
identify the cube with the reduced Khovanov cube.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Propositions 6.1
and 6.2.

## Main definitions

* `FloerAnalysis.Rigidity.Interlace`: two crossings interlace on the one circle of a state.
* `FloerAnalysis.Rigidity.IsShift`: a homogeneous map.
* `FloerAnalysis.Rigidity.IsGradedCube`: the properties.
* `FloerAnalysis.Rigidity.IsNormal`: merges keep degrees and splits raise them by one.
-/

namespace FloerAnalysis.Rigidity

open Diagram Diagram.PD Module

/-- The number of circles of a state. -/
noncomputable abbrev circles {E : PD} (s : E.State) : ℕ :=
  Fintype.card (E.Circle s)

/-- At a state with one circle: changing the first crossing separates the circles at the
second. -/
def Interlace {E : PD} (s : E.State) (a b : E.Crossing) : Prop :=
  a ≠ b ∧ ¬ E.IsSelfMeet (toggle s a) b

/-- The map raises degrees by `σ`. -/
def IsShift {M N : Type*} [AddCommGroup M] [Module (ZMod 2) M] [AddCommGroup N] [Module (ZMod 2) N]
    (F : M →ₗ[ZMod 2] N) (P : ℤ → Submodule (ZMod 2) M) (Q : ℤ → Submodule (ZMod 2) N) (σ : ℤ) :
    Prop :=
  ∀ j, (P j).map F ≤ Q (j + σ)

variable {E : PD} {V : E.State → Type} [∀ s, AddCommGroup (V s)] [∀ s, Module (ZMod 2) (V s)]

/-- **The properties of the cube of the double covers.**  Only the maps from a state `s` to
`toggle s c` with `s c = false`, the edges of the cube, enter. -/
structure IsGradedCube (part : ∀ s, ℤ → Submodule (ZMod 2) (V s))
    (F : ∀ s t, V s →ₗ[ZMod 2] V t) : Prop where
  /-- The spaces are finite dimensional. -/
  finite : ∀ s, Module.Finite (ZMod 2) (V s)
  /-- A space is the sum of its degrees. -/
  internal : ∀ s, DirectSum.IsInternal (part s)
  /-- The degrees are those of a connected sum of copies of `S² × S¹`. -/
  finrank_part : ∀ s j, finrank (ZMod 2) (part s j) =
    if 0 ≤ j then (circles s - 1).choose j.toNat else 0
  /-- The maps are homogeneous. -/
  homogeneous : ∀ s c, s c = false →
    ∃ σ, IsShift (F s (toggle s c)) (part s) (part (toggle s c)) σ
  /-- A merge is onto. -/
  surjective : ∀ s c, s c = false → ¬ E.IsSelfMeet s c → Function.Surjective (F s (toggle s c))
  /-- A split is one to one. -/
  injective : ∀ s c, s c = false → E.IsSelfMeet s c → Function.Injective (F s (toggle s c))
  /-- The squares commute. -/
  comm : ∀ s a b, s a = false → s b = false → a ≠ b →
    F (toggle s a) (toggle (toggle s a) b) ∘ₗ F s (toggle s a) =
      F (toggle s b) (toggle (toggle s a) b) ∘ₗ F s (toggle s b)
  /-- Two merges that do not become parallel: the common kernel. -/
  finrank_ker_inf : ∀ s a b, s a = false → s b = false → a ≠ b → ¬ E.IsSelfMeet s a →
    ¬ E.IsSelfMeet s b → ¬ E.IsSelfMeet (toggle s a) b →
      finrank (ZMod 2) ↥(LinearMap.ker (F s (toggle s a)) ⊓ LinearMap.ker (F s (toggle s b))) =
        2 ^ (circles s - 3)
  /-- Two splits that do not interlace: the sum of the images. -/
  finrank_range_sup : ∀ s a b, s a = false → s b = false → a ≠ b → E.IsSelfMeet s a →
    E.IsSelfMeet s b → E.IsSelfMeet (toggle s a) b →
      finrank (ZMod 2) ↥(LinearMap.range (F (toggle s a) (toggle (toggle s a) b)) ⊔
          LinearMap.range (F (toggle s b) (toggle (toggle s a) b))) = 3 * 2 ^ (circles s - 1)
  /-- Interlacing splits of one circle: the composite vanishes. -/
  zero_comp : ∀ s a b, s a = false → s b = false → circles s = 1 → Interlace s a b →
    F (toggle s a) (toggle (toggle s a) b) ∘ₗ F s (toggle s a) = 0
  /-- Interlacing splits of one circle: the two ways have the same shift. -/
  shift_square : ∀ s a b, s a = false → s b = false → circles s = 1 → Interlace s a b →
    ∀ σ τ σ' τ' : ℤ, IsShift (F s (toggle s a)) (part s) (part (toggle s a)) σ →
      IsShift (F (toggle s a) (toggle (toggle s a) b)) (part (toggle s a))
        (part (toggle (toggle s a) b)) τ →
      IsShift (F s (toggle s b)) (part s) (part (toggle s b)) σ' →
      IsShift (F (toggle s b) (toggle (toggle s a) b)) (part (toggle s b))
        (part (toggle (toggle s a) b)) τ' → σ + τ = σ' + τ'

/-- Merges keep degrees and splits raise them by one. -/
structure IsNormal (part : ∀ s, ℤ → Submodule (ZMod 2) (V s))
    (F : ∀ s t, V s →ₗ[ZMod 2] V t) : Prop where
  /-- A merge keeps degrees. -/
  merge : ∀ s c, s c = false → ¬ E.IsSelfMeet s c →
    IsShift (F s (toggle s c)) (part s) (part (toggle s c)) 0
  /-- A split raises them by one. -/
  split : ∀ s c, s c = false → E.IsSelfMeet s c →
    IsShift (F s (toggle s c)) (part s) (part (toggle s c)) 1

end FloerAnalysis.Rigidity
