/-
Lifting standard generators to a once-punctured surface.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.Surface.Wajnryb
import Canon.TopManifold.Closed
import Canon.TopManifold.Orientation
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Lifting standard generators

The statement that standard generators of the group of a closed surface come from a free basis of
the group of a once-punctured surface in which the loop about the puncture is the product of
commutators.
-/

universe u

namespace Export.Manifold

open FundamentalGroup
open scoped commutatorElement

/-- Let `S` be a closed orientable surface, `g ≥ 2`, `x` a point and `a`, `b` families of `g`
elements of `π₁(S, x)` which present it with the relation `[a₁, b₁] ⋯ [a_g, b_g] = 1`.  There are
a point `y`, an open embedding `e` of the plane with `e 0 = y`, points `x'`, `x''` of `S ∖ {y}`,
an isomorphism `θ` of the free group on `αᵢ`, `βᵢ` with `π₁(S ∖ {y}, x')`, a path `c` in `S` from
`x` to `x'` and a path `w` in `S ∖ {y}` from `x'` to `x''`, such that `θ` sends the product of
commutators to the class of `w · l · w⁻¹` for the loop `l t = e (cos 2πt, sin 2πt)` at `x''` and,
in `π₁(S, x')`, `θ αᵢ` and `θ βᵢ` become the transports of `aᵢ` and `bᵢ` along `c`.
Products of classes are concatenations in the order written.

Catalogue: qt-thm-w-export-exists-puncturedmarking -/
theorem exists_puncturedMarking {S : Type u} [TopologicalSpace S]
    (hS : TopManifold.IsClosedManifold 2 S) (ho : Nonempty (TopManifold.Orientation 2 S))
    {g : ℕ} (hg : 2 ≤ g) {x : S} (a b : Fin g → Concat S x)
    (hab : (FreeGroup.lift (Sum.elim a b)).IsPresentation
      {(List.ofFn fun i : Fin g =>
        ⁅(FreeGroup.of (Sum.inl i) : FreeGroup (Fin g ⊕ Fin g)),
          FreeGroup.of (Sum.inr i)⁆).prod}) :
    ∃ (y : S) (e : EuclideanSpace ℝ (Fin 2) → S), Topology.IsOpenEmbedding e ∧ e 0 = y ∧
      ∃ (x' x'' : ({y}ᶜ : Set S))
        (θ : FreeGroup (Fin g ⊕ Fin g) ≃* Concat ({y}ᶜ : Set S) x')
        (c : Path x (x' : S)) (w : Path x' x'') (l : Path x'' x''),
        (∀ t : unitInterval, (l t : S) =
          e !₂[Real.cos (2 * Real.pi * (t : ℝ)), Real.sin (2 * Real.pi * (t : ℝ))]) ∧
        θ (List.ofFn fun i : Fin g =>
          ⁅(FreeGroup.of (Sum.inl i) : FreeGroup (Fin g ⊕ Fin g)),
            FreeGroup.of (Sum.inr i)⁆).prod = Concat.mk (w.trans (l.trans w.symm)) ∧
        (∀ i, Concat.map (⟨Subtype.val, continuous_subtype_val⟩ : C(({y}ᶜ : Set S), S))
            (rfl : (x' : S) = (x' : S)) (θ (FreeGroup.of (Sum.inl i))) =
              Concat.basepointChange c (a i)) ∧
        (∀ i, Concat.map (⟨Subtype.val, continuous_subtype_val⟩ : C(({y}ᶜ : Set S), S))
            (rfl : (x' : S) = (x' : S)) (θ (FreeGroup.of (Sum.inr i))) =
              Concat.basepointChange c (b i)) := sorry

end Export.Manifold
