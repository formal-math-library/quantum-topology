/-
Invariance of Khovanov homology under the third Reidemeister move: statement.
-/
import Canon.Diagram.Reidemeister
import Canon.Diagram.TriangleMove
import Canon.Khovanov.EdgeMap
import Canon.Khovanov.LabelAt
import Canon.Khovanov.Resolution
import Canon.Khovanov.SplitOff
import Canon.StatementNotions.TriangleIdentification
import Mathlib.Algebra.DirectSum.Module

/-!
# Khovanov homology and the third Reidemeister move

A third Reidemeister move carries a strand of a diagram across the crossing of two other
strands.  Khovanov homology does not change.  Lee's proof, for the configuration in which the
three crossings `a`, `b`, `c` of the move come last and the 0-smoothing of `c` leaves a face with
two sides at `a` and `b`, splits the chain complexes of the two diagrams `D` and `D'` into three
subcomplexes each.  Two of them are acyclic: the chains `x + d y` with `x`, `y` in the part where
`a`, `b`, `c` are smoothed by `0`, `0`, `0`, and the chains `α x + d (α y)` with `x`, `y` in the
part `1`, `1`, `0` and `α` the map that labels a small circle by `1`.  The remaining ones are
identified; they consist of the chains `x + β x + y` with `x` in the part where `a`, `b`, `c` are
smoothed by `1`, `0`, `0` (in `D'`: by `0`, `1`, `0`) and `y` in the part where `c` is smoothed by
`1`.

The statement is in terms of the chains `EnhancedState D → R` with the differential
`KhovanovB.differential R D` and the parts `KhovanovB.bracketPiece R D i j` of height `i` and
degree `j`.  The chains of a diagram with crossings smoothed are chains of the diagram through
`KhovanovB.resolveIncl`, the edge maps without signs are `KhovanovB.edgeMap`, labelling a small
circle by `1` is `KhovanovB.splitOff`, and the labels of an enhanced state are read at the points
of the diagram by `KhovanovB.EnhancedState.labelAt`.  The move of the second part is performed at
a triangle of the code, with the correspondence of the two diagrams named:
`Diagram.PD.IsOmega3At`; the planar isotopies of the smoothed diagrams identify chains of `D` with
chains of `D'` through `StatementNotions.triangleIdentification`.
-/

namespace KhovanovB

open Diagram

universe u

/-- **Invariance of Khovanov homology under the third Reidemeister move.**  Let the oriented
planar diagram `(D', o')` be obtained from the oriented planar diagram `(D, o)` by a third
Reidemeister move.

(1) For all `i`, `j` the Khovanov homology groups `H^{i,j}` of the two diagrams, with
coefficients in any commutative ring `R`, are isomorphic.

(2) Let the last three crossings of `D` be `a`, `b`, `c`, in this order, and let `D'` be `D`
after the third move at the triangle with corners at the darts `x`, `y`, `z`
(`Diagram.PD.IsOmega3At`), where `x` lies at `b` on the over strand and `y`, `z` at `a` and `c`
(in either order) on the under strands, so that the strand through `a` and `b` passes over both
or under both.  In the move the crossing `k` of `D` becomes the crossing `e k` of `D'`, where `e`
keeps the order of the crossings except that it exchanges `a` and `b` (so that `a' = e b`,
`b' = e a`, `c' = e c` are the last three crossings of `D'`), its darts are turned by `r k`,
which is `0` at the crossings other than `a`, `b`, `c`, and an end `u` of an arc of `D` becomes
the end `Ψ u` of an arc of `D'`; the dart of `a'` opposite to the one that `x` becomes is `x'`.
Then `D` with `a`, `b`, `c` smoothed by `1`, `0`, `0` and `D'` with `a'`, `b'`, `c'` smoothed by
`0`, `1`, `0` are the same diagram.

Write `d`, `d'` for the differentials, `P i j` for the chains of `D` with `a`, `b`, `c` smoothed by
`i`, `j`, `0` and `P₁` for those with `c` smoothed by `1`, and `Q i j`, `Q₁` for the chains of `D'`
with `a'`, `b'`, `c'` smoothed in these ways, all as chains of `D` and `D'`.  Let `δ` be the map of
the edges of the cube of `D` that change `b`, without signs (on `P 1 0` it is the edge map from the
part `100` to the part `110`), `t` the map that changes `a` from the 1-smoothing to the
0-smoothing and labels by `1` the small circle through `x` that appears (on `P 1 1` it is the
source's `α`), and `β = t ∘ δ`; let `δ'` be the map of the edges of `D'` that change `a'`, without
signs, `t'` the map that changes `b'` to the 0-smoothing and labels by `1` the small circle
through `x'`, and `β' = t' ∘ δ'`.  Let `J` be the identification of the chains by the planar
isotopies of the smoothed diagrams (`StatementNotions.triangleIdentification`).  Then there are
submodules `X 0`, `X 1`, `X 2` of the chains of `D` (the source's `X₁`, `X₂`, `X₃`), submodules
`Y 0`, `Y 1`, `Y 2` of the chains of `D'` and a linear map `ρ` from the chains of `D` to those of
`D'` such that:

* `X 0` is the set of the `v + β v + w` with `v` in `P 1 0` and `w` in `P₁`, and `Y 0` the set of
  the `v + β' v + w` with `v` in `Q 0 1` and `w` in `Q₁`;
* `X 1` is the set of the `v + d w` with `v`, `w` in `P 0 0`, and `X 2` the set of the
  `t v + d (t w)` with `v`, `w` in `P 1 1`; `Y 1` is the set of the `v + d' w` with `v`, `w` in
  `Q 0 0`, and `Y 2` the set of the `t' v + d' (t' w)` with `v`, `w` in `Q 1 1`;
* each of the six submodules is stable under the differential and is the sum of its parts of
  fixed height and degree; the chains of `D` are the direct sum of the `X k` and those of `D'`
  the direct sum of the `Y k`;
* `X 1`, `X 2`, `Y 1`, `Y 2` are acyclic: every cycle in one of them is the differential of an
  element of it;
* `J` identifies `P 1 0` with `Q 0 1` and `P₁` with `Q₁`: it maps each onto the other one, and
  carries every enhanced state `S` of these parts (those with the 1-smoothing at `c`, or with the
  1-smoothing at `a` and the 0-smoothing at `b`) to the enhanced state `S'` that agrees with `S`
  outside the triangle.  The smoothing of `S'` at `e k` is that of `S` at `k`, except that for `S`
  in `P₁` the smoothings of `S'` at `a'` and `b'` are those of `S` at `a` and `b`.  For an end `u`
  of an arc of `D` that is not an end of a side of the triangle, `S'` gives to the circle through
  `Ψ u` the label that `S` gives to the circle through `u`; each component without crossings has
  the same label in `S` and `S'`;
* `ρ` sends `v + β v + w` to `J v + β' (J v) + J w`, maps `X 0` bijectively onto `Y 0`, keeps
  height and degree, and commutes with the differentials on `X 0`.

Catalogue: qt-prop-invariance-of-khovanov-homology-under-reidemeister-move-iii

First proved or stated (we believe): Khovanov (2000), A categorification of the Jones polynomial.
See more: lee-endomorphism-khovanov, §2.2.2

Convention: the coefficients are any commutative ring; in (2) the move is taken at a triangle of the code, a planar isotopy inside the disc being an equality of codes or of labels at the points off the triangle; the other configuration of the move is covered by (1) only, as in the source. -/
theorem homology_reidemeisterIII (R : Type u) [CommRing R] (D D' : PD) (o : D.Orientation)
    (o' : D'.Orientation) (m : Bool × Bool × Bool)
    (hm : PD.IsOrientedReidemeisterMove (.inr (.inr m)) ⟨D, o⟩ ⟨D', o'⟩) :
    (∀ i j : ℤ, Nonempty (homology R D o i j ≃ₗ[R] homology R D' o' i j)) ∧
    ∀ (a b c : Fin D.numCrossings) (_ : (a : ℕ) + 3 = D.numCrossings)
      (_ : (b : ℕ) + 2 = D.numCrossings) (_ : (c : ℕ) + 1 = D.numCrossings)
      (x y z : Fin D.numCrossings × ZMod 4) (hx : x.1 = b)
      (hyz : y.1 = a ∧ z.1 = c ∨ y.1 = c ∧ z.1 = a)
      (hxo : D.isOver x = true) (hyo : D.isOver y = false) (hzo : D.isOver z = false)
      (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
      (_ : ∀ k, (e k : ℕ) = if k = a then (b : ℕ) else if k = b then (a : ℕ) else (k : ℕ))
      (a' b' c' : Fin D'.numCrossings) (ha' : a' = e b) (hb' : b' = e a) (hc' : c' = e c)
      (r : Fin D.numCrossings → ZMod 4) (_ : ∀ k, k ≠ a → k ≠ b → k ≠ c → r k = 0)
      (Ψ : Fin D.numCrossings × ZMod 4 → Fin D'.numCrossings × ZMod 4)
      (hmove : D.IsOmega3At D' x y z e r Ψ)
      (x' : Fin D'.numCrossings × ZMod 4) (_ : x' = (a', x.2 + 2 + r b))
      (b₁ : Fin (D.resolve c false).numCrossings) (_ : (b₁ : ℕ) = b)
      (a₂ : ∀ j, Fin ((D.resolve c false).resolve b₁ j).numCrossings) (_ : ∀ j, (a₂ j : ℕ) = a)
      (b₁' : Fin (D'.resolve c' false).numCrossings) (_ : (b₁' : ℕ) = b')
      (a₂' : ∀ j, Fin ((D'.resolve c' false).resolve b₁' j).numCrossings)
      (_ : ∀ j, (a₂' j : ℕ) = a')
      (P : Bool → Bool → Submodule R (EnhancedState D → R)) (P₁ : Submodule R (EnhancedState D → R))
      (_ : ∀ i j, P i j = LinearMap.range (resolveIncl R D c false ∘ₗ
        resolveIncl R (D.resolve c false) b₁ j ∘ₗ
        resolveIncl R ((D.resolve c false).resolve b₁ j) (a₂ j) i))
      (_ : P₁ = LinearMap.range (resolveIncl R D c true))
      (Q : Bool → Bool → Submodule R (EnhancedState D' → R))
      (Q₁ : Submodule R (EnhancedState D' → R))
      (_ : ∀ i j, Q i j = LinearMap.range (resolveIncl R D' c' false ∘ₗ
        resolveIncl R (D'.resolve c' false) b₁' j ∘ₗ
        resolveIncl R ((D'.resolve c' false).resolve b₁' j) (a₂' j) i))
      (_ : Q₁ = LinearMap.range (resolveIncl R D' c' true))
      (d δ t : (EnhancedState D → R) →ₗ[R] (EnhancedState D → R))
      (_ : d = differential R D) (_ : δ = edgeMap R D b) (_ : t = splitOff R D a x false)
      (d' δ' t' : (EnhancedState D' → R) →ₗ[R] (EnhancedState D' → R))
      (_ : d' = differential R D') (_ : δ' = edgeMap R D' a')
      (_ : t' = splitOff R D' b' x' false)
      (J : (EnhancedState D → R) →ₗ[R] (EnhancedState D' → R))
      (_ : J = StatementNotions.triangleIdentification R hx hyz hxo hyo hzo ha' hb' hc' hmove),
      ((D.resolve c false).resolve b₁ false).resolve (a₂ false) true =
        ((D'.resolve c' false).resolve b₁' true).resolve (a₂' true) false ∧
      ∃ (X : Fin 3 → Submodule R (EnhancedState D → R))
        (Y : Fin 3 → Submodule R (EnhancedState D' → R))
        (ρ : (EnhancedState D → R) →ₗ[R] (EnhancedState D' → R)),
        X 0 = (P true false).map (LinearMap.id + t ∘ₗ δ) ⊔ P₁ ∧
        X 1 = P false false ⊔ (P false false).map d ∧
        X 2 = (P true true).map t ⊔ ((P true true).map t).map d ∧
        Y 0 = (Q false true).map (LinearMap.id + t' ∘ₗ δ') ⊔ Q₁ ∧
        Y 1 = Q false false ⊔ (Q false false).map d' ∧
        Y 2 = (Q true true).map t' ⊔ ((Q true true).map t').map d' ∧
        (∀ k, X k ≤ (X k).comap d ∧ X k = ⨆ p : ℤ × ℤ, X k ⊓ bracketPiece R D p.1 p.2) ∧
        (∀ k, Y k ≤ (Y k).comap d' ∧ Y k = ⨆ p : ℤ × ℤ, Y k ⊓ bracketPiece R D' p.1 p.2) ∧
        DirectSum.IsInternal X ∧ DirectSum.IsInternal Y ∧
        (∀ k, k ≠ 0 → ∀ v ∈ X k, d v = 0 → ∃ w ∈ X k, d w = v) ∧
        (∀ k, k ≠ 0 → ∀ v ∈ Y k, d' v = 0 → ∃ w ∈ Y k, d' w = v) ∧
        (P true false).map J = Q false true ∧ P₁.map J = Q₁ ∧
        (∀ S : EnhancedState D, S.state c = true ∨ S.state a = true ∧ S.state b = false →
          ∃ S' : EnhancedState D', J (Pi.single S 1) = Pi.single S' 1 ∧
            (∀ k, S'.state (e k) =
              S.state (if S.state c = true then Equiv.swap a b k else k : Fin D.numCrossings)) ∧
            (∀ u, u ≠ x → u ≠ y → u ≠ z → D.edge u ≠ x → D.edge u ≠ y → D.edge u ≠ z →
              S'.labelAt (.inl (Ψ u)) = S.labelAt (.inl u)) ∧
            ∀ (l : Fin D.loops) (l' : Fin D'.loops), (l' : ℕ) = l →
              S'.labelAt (.inr l') = S.labelAt (.inr l)) ∧
        (∀ v ∈ P true false, ∀ w ∈ P₁, ρ (v + t (δ v) + w) = J v + t' (δ' (J v)) + J w) ∧
        (X 0).map ρ = Y 0 ∧ (∀ v ∈ X 0, ρ v = 0 → v = 0) ∧
        (∀ i j : ℤ, ∀ v ∈ X 0 ⊓ bracketPiece R D i j, ρ v ∈ bracketPiece R D' i j) ∧
        ∀ v ∈ X 0, ρ (d v) = d' (ρ v) :=
  sorry

end KhovanovB
