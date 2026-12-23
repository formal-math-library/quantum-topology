/-
Invariance of Khovanov homology under the second Reidemeister move: statement.
-/
import Canon.Diagram.Reidemeister
import Canon.Khovanov.DifferentialComponent
import Canon.Khovanov.Resolution
import Canon.Khovanov.SplitOff
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Khovanov homology and the second Reidemeister move

A second Reidemeister move pushes one strand of a diagram over another and creates two crossings
`a` and `b`, the corners of a face with two sides.  Lee's proof that Khovanov homology does not
change splits the chain complex of the new diagram `D'` into three subcomplexes `X₁`, `X₂`, `X₃`,
of which the last two are acyclic, and identifies the first with the chain complex of the old
diagram, which is `D'` with `a` given the 0-smoothing and `b` the 1-smoothing.

The statement is in terms of the chains `EnhancedState D' → R` of `D'`, with the differential
`KhovanovB.differential R D'` and the parts `KhovanovB.bracketPiece R D' i j` of height `i` and
degree `j`.  The chains of `D'` with `a` and `b` smoothed are chains of `D'` through
`KhovanovB.resolveIncl`, the component of the differential between two parts is
`KhovanovB.differentialComponent`, and `y ⊗ 1` is `KhovanovB.splitOff`.
-/

namespace KhovanovB

open Diagram

universe u

/-- **Invariance of Khovanov homology under the second Reidemeister move.**  Let `D'` be a planar
diagram in which the crossings `b`, the first one, and `a`, the second one, are the corners of a
face with two sides: the arc leaving the crossing of the dart `a` at the next dart ends at the
dart `b`, and the arc leaving the crossing of `b` at the next dart ends at `a`; the strand
through `a` is the over strand at both crossings.  Let `D` be `D'` with the crossing of `b`
replaced by its 1-smoothing and the crossing of `a` by its 0-smoothing, and let `D` and `D'`
carry orientations `o` and `o'` that agree at the crossings of `D`, so that the oriented diagram
`(D', o')` is obtained from `(D, o)` by a second Reidemeister move, of any oriented form `m`.

Write `d'` for the differential of the chains of `D'`, `ι₀₀`, `ι₀₁`, `ι₁₁` for the inclusions of
the chains of `D'` with `a` and `b` smoothed (first index for `a`, second for `b`), `κ` for the
component of `d'` from the chains with the 0-smoothing at `a` to the chains with the 1-smoothing
at `a` (on the part `01` it is the component `d'_{01→11}` of `d'` from the part `01` to the part
`11`) and `t` for the map `y ↦ y ⊗ 1` that labels by `1` the small circle through the dart `a`
which appears when `b` is changed from the 1-smoothing to the 0-smoothing.  Then there are
submodules `X₁`, `X₂`, `X₃` of the chains of `D'` such that:

* `X₁` is the set of the `ι₀₁ z - (κ (ι₀₁ z)) ⊗ 1`, `X₂` the set of the `z + d' y` with `z`, `y`
  in the part `00`, and `X₃` the set of the `z + y ⊗ 1` with `z`, `y` in the part `11`;
* each of them is stable under `d'` and is the sum of its parts of fixed height and degree;
* the chains of `D'` are the direct sum of `X₁`, `X₂` and `X₃`;
* `X₂` and `X₃` are acyclic: a cycle of height `i` and degree `j` is the differential of an
  element of height `i - 1` and degree `j` of the same subcomplex;
* for all `i`, `j` the map `z ↦ (-1) ^ i (ι₀₁ z - (κ (ι₀₁ z)) ⊗ 1)` sends cycles to cycles and
  induces an isomorphism from the Khovanov homology `H^{i,j}` of `(D, o)` onto that of
  `(D', o')`; here `i` is the homological degree of these groups.

Catalogue: qt-prop-invariance-of-khovanov-homology-under-reidemeister-move-ii

First proved or stated (we believe): Khovanov (2000), A categorification of the Jones polynomial.
See more: lee-endomorphism-khovanov, §2.2.2

Convention: the source orders the crossings I, a, b and its signs count the 1-smoothings after a crossing; the library counts those before, so the order is read backwards: b is crossing 0, a is crossing 1, and crossing k of D is crossing k + 2 of D'. -/
theorem homology_reidemeisterII (R : Type u) [CommRing R] (D' : PD)
    (a b : Fin D'.numCrossings × ZMod 4) (hab : D'.edge (a.1, a.2 + 1) = b)
    (hba : D'.edge (b.1, b.2 + 1) = a) (hoa : D'.isOver a = true) (hob : D'.isOver b = false)
    (hb : (b.1 : ℕ) = 0) (ha : (a.1 : ℕ) = 1)
    (a' : Fin (D'.resolve b.1 true).numCrossings) (ha' : (a' : ℕ) = 0)
    (o' : D'.Orientation) (o : ((D'.resolve b.1 true).resolve a' false).Orientation)
    (ho : ∀ (k : Fin ((D'.resolve b.1 true).resolve a' false).numCrossings)
      (k' : Fin D'.numCrossings) (r : ZMod 4), (k' : ℕ) = k + 2 →
      o.out ((k, r) : Fin _ × ZMod 4) = o'.out ((k', r) : Fin _ × ZMod 4))
    (m : Bool × Bool)
    (hm : PD.IsOrientedReidemeisterMove (.inr (.inl m))
      ⟨(D'.resolve b.1 true).resolve a' false, o⟩ ⟨D', o'⟩)
    (ι₀₀ : (EnhancedState ((D'.resolve b.1 false).resolve a' false) → R) →ₗ[R]
      (EnhancedState D' → R))
    (h₀₀ : ι₀₀ = resolveIncl R D' b.1 false ∘ₗ resolveIncl R (D'.resolve b.1 false) a' false)
    (ι₀₁ : (EnhancedState ((D'.resolve b.1 true).resolve a' false) → R) →ₗ[R]
      (EnhancedState D' → R))
    (h₀₁ : ι₀₁ = resolveIncl R D' b.1 true ∘ₗ resolveIncl R (D'.resolve b.1 true) a' false)
    (ι₁₁ : (EnhancedState ((D'.resolve b.1 true).resolve a' true) → R) →ₗ[R]
      (EnhancedState D' → R))
    (h₁₁ : ι₁₁ = resolveIncl R D' b.1 true ∘ₗ resolveIncl R (D'.resolve b.1 true) a' true)
    (d' κ t : (EnhancedState D' → R) →ₗ[R] (EnhancedState D' → R))
    (hd' : d' = differential R D') (hκ : κ = differentialComponent R D' a.1)
    (ht : t = splitOff R D' b.1 a false) :
    ∃ X₁ X₂ X₃ : Submodule R (EnhancedState D' → R),
      X₁ = LinearMap.range (ι₀₁ - t ∘ₗ κ ∘ₗ ι₀₁) ∧
      X₂ = LinearMap.range ι₀₀ ⊔ (LinearMap.range ι₀₀).map d' ∧
      X₃ = LinearMap.range ι₁₁ ⊔ (LinearMap.range ι₁₁).map t ∧
      (∀ k : Fin 3, ![X₁, X₂, X₃] k ≤ (![X₁, X₂, X₃] k).comap d' ∧
        ![X₁, X₂, X₃] k = ⨆ p : ℤ × ℤ, ![X₁, X₂, X₃] k ⊓ bracketPiece R D' p.1 p.2) ∧
      DirectSum.IsInternal ![X₁, X₂, X₃] ∧
      (∀ i j : ℤ, ∀ x ∈ X₂ ⊓ bracketPiece R D' i j, d' x = 0 →
        ∃ y ∈ X₂ ⊓ bracketPiece R D' (i - 1) j, d' y = x) ∧
      (∀ i j : ℤ, ∀ x ∈ X₃ ⊓ bracketPiece R D' i j, d' x = 0 →
        ∃ y ∈ X₃ ⊓ bracketPiece R D' (i - 1) j, d' y = x) ∧
      ∀ i j : ℤ, ∃ e : homology R ((D'.resolve b.1 true).resolve a' false) o i j ≃ₗ[R]
          homology R D' o' i j,
        ∀ z : ↥(LinearMap.ker (differential R ((D'.resolve b.1 true).resolve a' false)) ⊓
            bracketPiece R ((D'.resolve b.1 true).resolve a' false) _ _),
          ∃ h, e (Submodule.Quotient.mk z) = Submodule.Quotient.mk
            ⟨(i.negOnePow : ℤ) • (ι₀₁ z.1 - t (κ (ι₀₁ z.1))), h⟩ :=
  sorry

end KhovanovB
