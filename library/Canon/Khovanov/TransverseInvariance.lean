/-
Khovanov's isomorphisms along transverse moves of closed braid diagrams.
-/
import Canon.Braid.ClosureDiagram
import Canon.Diagram.Reidemeister
import Canon.Diagram.TransverseMove
import Canon.Diagram.TriangleMove
import Canon.Khovanov.CircleTensor
import Canon.Khovanov.CycleClass
import Canon.Khovanov.DifferentialComponent
import Canon.Khovanov.EdgeMap
import Canon.Khovanov.LabelAt
import Canon.Khovanov.Resolution
import Canon.Khovanov.SplitOff
import Canon.Lemmas.Khovanov.CubeRelabel
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Invariance maps of transverse moves

Positive Markov moves on braid words give planar isotopies and transverse Reidemeister moves
(`Diagram.PD.IsTransverseReidemeisterMove`) of the closed braid diagrams.  Each comes with the
isomorphism of integral Khovanov homology that the proof of invariance constructs, given there on
cycles by a formula.  The formula names a place in the diagram, the curl at the last crossing, the
bigon at the first two, the triangle at the last three; a relabelling carries a diagram to such a
position.

## Main definitions

* `KhovanovB.IsTransverseInvarianceMap`: a composite of these isomorphisms along a sequence of
  closed braid diagrams.
-/

open Diagram TensorProduct

noncomputable section

namespace KhovanovB

/-- Isomorphisms between the integral Khovanov homologies of two oriented diagrams in all
bidegrees. -/
abbrev HomologyIso (X Y : Σ D : PD, D.Orientation) : Type :=
  ∀ i j : ℤ, homology ℤ X.1 X.2 i j ≃ₗ[ℤ] homology ℤ Y.1 Y.2 i j

/-- The composite of isomorphisms in all bidegrees. -/
def HomologyIso.trans {X Y Z : Σ D : PD, D.Orientation} (f : HomologyIso X Y)
    (g : HomologyIso Y Z) : HomologyIso X Z :=
  fun i j => (f i j).trans (g i j)

/-- The inverse isomorphisms. -/
def HomologyIso.symm {X Y : Σ D : PD, D.Orientation} (f : HomologyIso X Y) : HomologyIso Y X :=
  fun i j => (f i j).symm

/-- The isomorphisms `e` are induced by the relation `R` of chains: in each bidegree every class
has a representative cycle related to some cycle of the same bidegree, and related cycles have
classes corresponding under `e`. -/
def IsInducedBy {X Y : Σ D : PD, D.Orientation}
    (R : ℤ → (EnhancedState X.1 → ℤ) → (EnhancedState Y.1 → ℤ) → Prop) (e : HomologyIso X Y) :
    Prop :=
  ∀ i j : ℤ,
    (∀ c : homology ℤ X.1 X.2 i j, ∃ (z : shiftedCycles ℤ X.1 X.2 i j)
        (z' : shiftedCycles ℤ Y.1 Y.2 i j), R i z.1 z'.1 ∧ cycleClass ℤ X.1 X.2 i j z = c) ∧
      ∀ (z : shiftedCycles ℤ X.1 X.2 i j) (z' : shiftedCycles ℤ Y.1 Y.2 i j), R i z.1 z'.1 →
        e i j (cycleClass ℤ X.1 X.2 i j z) = cycleClass ℤ Y.1 Y.2 i j z'

/-- The isomorphisms of a planar isotopy: a relabelling of crossings, darts and components
without crossings that keeps the directions.  A chain goes to the chain that takes at the image
`S'` of an enhanced state `S` the value at `S`, times the sign by which the crossings smoothed by
`1` in `S` change their order. -/
def IsRelabellingMap {X Y : Σ D : PD, D.Orientation} (e : HomologyIso X Y) : Prop :=
  ∃ (f : X.1.Crossing ≃ Y.1.Crossing) (r : X.1.Crossing → ZMod 4)
    (σ : Fin X.1.loops ≃ Fin Y.1.loops),
    (∀ c k, Y.1.edge (f c, k + r c) =
      (f (X.1.edge (c, k)).1, (X.1.edge (c, k)).2 + r (X.1.edge (c, k)).1)) ∧
    (∀ c k, Y.1.isOver (f c, k + r c) = X.1.isOver (c, k)) ∧
    (∀ c k, Y.2.out (f c, k + r c) = X.2.out (c, k)) ∧
    IsInducedBy (fun _ z z' => ∀ (S : EnhancedState X.1) (S' : EnhancedState Y.1),
      (∀ c, S'.state (f c) = S.state c) →
      (∀ c k, S'.labelAt (.inl (f c, k + r c)) = S.labelAt (.inl (c, k))) →
      (∀ l, S'.labelAt (.inr (σ l)) = S.labelAt (.inr l)) →
        z' S' = CubeRelabel.reorderSign f S.state * z S) e

/-- The isomorphisms `Φ` are the given ones between `X` and `Y`, preceded and followed by
relabellings that bring `A` to `X` and `Y` to `B`. -/
def IsBetweenRelabellings {A B X Y : Σ D : PD, D.Orientation} (μ : HomologyIso X Y)
    (Φ : HomologyIso A B) : Prop :=
  ∃ (ρ : HomologyIso A X) (ρ' : HomologyIso Y B),
    IsRelabellingMap ρ ∧ IsRelabellingMap ρ' ∧ Φ = ρ.trans (μ.trans ρ')

/-- The place of a first move: the crossing `a` of `D'` is the last one, is the crossing of a
curl, and is positive; `o` gives the diagram without the curl the directions of `o'`. -/
def IsCurlPosition (D' : PD) (o' : D'.Orientation) (a : D'.Crossing)
    (o : (D'.resolve a true).Orientation) : Prop :=
  (∀ c, c ≤ a) ∧ PD.AddsCurl true (D'.resolve a true) D' ∧ D'.sign o' a = 1 ∧
    ∀ k r, o.out (k, r) = o'.out (PD.skip a k, r)

/-- The darts `b`, at the first crossing of `D'`, and `a`, at the second, are the corners of a
bigon, `a` on the over strand, whose two sides run in the same direction; `a'` is the crossing of
`a` once `b` is smoothed, and `o` gives the diagram without the bigon the directions of `o'`. -/
def IsParallelBigonPosition (D' : PD) (o' : D'.Orientation) (a b : D'.Dart)
    (a' : (D'.resolve b.1 true).Crossing)
    (o : ((D'.resolve b.1 true).resolve a' false).Orientation) : Prop :=
  D'.edge (a.1, a.2 + 1) = b ∧ D'.edge (b.1, b.2 + 1) = a ∧
    D'.isOver a = true ∧ D'.isOver b = false ∧
    (b.1 : ℕ) = 0 ∧ (a.1 : ℕ) = 1 ∧ (a' : ℕ) = 0 ∧
    (∀ (k : ((D'.resolve b.1 true).resolve a' false).Crossing) (k' : D'.Crossing) (r : ZMod 4),
      (k' : ℕ) = k + 2 → o.out (k, r) = o'.out (k', r)) ∧
    o'.out a ≠ o'.out b

/-- The darts `x`, `y`, `z` lie at the last three crossings `a`, `b`, `c` of `D`, `x` at `b` on
the over strand and the others on under strands, and `c` is negative. -/
def IsTrianglePosition (D : PD) (o : D.Orientation) (a b c : D.Crossing) (x y z : D.Dart) : Prop :=
  (a : ℕ) + 3 = D.numCrossings ∧ (b : ℕ) + 2 = D.numCrossings ∧ (c : ℕ) + 1 = D.numCrossings ∧
    x.1 = b ∧ (y.1 = a ∧ z.1 = c ∨ y.1 = c ∧ z.1 = a) ∧
    D.isOver x = true ∧ D.isOver y = false ∧ D.isOver z = false ∧ D.sign o c = -1

/-- The relation of chains of a positive curl at the crossing `a` of `D'`: the chain `z` of the
diagram without the curl goes to a chain `y ⊗ 1 + z ⊗ x` on its sum with the circle of the curl,
read in `D'`. -/
def curlRelation {D' : PD} (a : D'.Crossing)
    (h : D'.resolve a false = (D'.resolve a true).addLoop)
    (z : EnhancedState (D'.resolve a true) → ℤ) (z' : EnhancedState D' → ℤ) : Prop :=
  ∃ y, z' = resolveIncl ℤ D' a false
    (h ▸ circleTensor ℤ (D'.resolve a true) (y ⊗ₜ[ℤ] 1 + z ⊗ₜ[ℤ] DualNumber.eps))

/-- The relation of chains of a bigon with corners `a` and `b` in degree `i`: the chain `z` of the
diagram without the bigon goes to `(-1)^i (z - d_a(z) ⊗ 1)`, read in `D'`. -/
def bigonRelation {D' : PD} (a b : D'.Dart) (a' : (D'.resolve b.1 true).Crossing) (i : ℤ)
    (z : EnhancedState ((D'.resolve b.1 true).resolve a' false) → ℤ)
    (z' : EnhancedState D' → ℤ) : Prop :=
  z' = (i.negOnePow : ℤ) •
    (resolveIncl ℤ D' b.1 true (resolveIncl ℤ (D'.resolve b.1 true) a' false z) -
      splitOff ℤ D' b.1 a false (differentialComponent ℤ D' a.1
        (resolveIncl ℤ D' b.1 true (resolveIncl ℤ (D'.resolve b.1 true) a' false z))))

/-- Khovanov's isomorphisms `ρ₁` of a transverse first move, between relabellings.  The curl is at
the last crossing `a` of `D'`; its `0`-smoothing is the diagram `D` without the curl together with
a circle, and the subcomplex that carries the homology of `D'` is the kernel of the merging with
that circle: a cycle `z` of `D` corresponds to the cycle `y ⊗ 1 + z ⊗ x` in it, read in `D'`,
whatever the chain `y` is for which this is a cycle (so `x ↦ x ⊗ x` and `1 ↦ 1 ⊗ x - x ⊗ 1` on
the circle of the curl). -/
def IsPositiveCurlMap {A B : Σ D : PD, D.Orientation} (Φ : HomologyIso A B) : Prop :=
  ∃ (D' : PD) (o' : D'.Orientation) (a : D'.Crossing) (o : (D'.resolve a true).Orientation)
    (h : D'.resolve a false = (D'.resolve a true).addLoop)
    (μ : HomologyIso ⟨D'.resolve a true, o⟩ ⟨D', o'⟩),
    PD.IsTransverseReidemeisterMove ⟨D'.resolve a true, o⟩ ⟨D', o'⟩ ∧
    IsCurlPosition D' o' a o ∧
    IsInducedBy (fun _ => curlRelation a h) μ ∧
    IsBetweenRelabellings μ Φ

/-- Khovanov's isomorphisms `ρ₂` of a transverse second move, in either of its two versions,
between relabellings.  In `D'` the bigon has its corners at the darts `b`, at
the first crossing, and `a`, at the second, `a` on the over strand; `D` is `D'` with `b` given
the `1`- and `a` the `0`-smoothing; a cycle `z` of homological degree `i` of `D` corresponds to
`(-1)^i (z - d_a(z) ⊗ 1)`, read in `D'`. -/
def IsParallelBigonMap {A B : Σ D : PD, D.Orientation} (Φ : HomologyIso A B) : Prop :=
  ∃ (D' : PD) (o' : D'.Orientation) (a b : D'.Dart) (a' : (D'.resolve b.1 true).Crossing)
    (o : ((D'.resolve b.1 true).resolve a' false).Orientation)
    (μ : HomologyIso ⟨(D'.resolve b.1 true).resolve a' false, o⟩ ⟨D', o'⟩),
    PD.IsTransverseReidemeisterMove ⟨(D'.resolve b.1 true).resolve a' false, o⟩ ⟨D', o'⟩ ∧
    IsParallelBigonPosition D' o' a b a' o ∧
    IsInducedBy (bigonRelation a b a') μ ∧
    IsBetweenRelabellings μ Φ

/-- The linear map `J` is the identification by planar isotopies of the chains of `D` and `D'`
away from a triangle: an enhanced state with the `1`-smoothing at `c`, or the `1`-smoothing at
`a` and the `0`-smoothing at `b`, goes to the enhanced state with the corresponding smoothings
and with the same labels at all points off the triangle. -/
def IsTriangleIdentification (D D' : PD) (a b c : D.Crossing) (x y z : D.Dart)
    (f : D.Crossing ≃ D'.Crossing) (Ψ : D.Dart → D'.Dart)
    (J : (EnhancedState D → ℤ) →ₗ[ℤ] (EnhancedState D' → ℤ)) : Prop :=
  ∀ S : EnhancedState D, S.state c = true ∨ S.state a = true ∧ S.state b = false →
    ∃ S' : EnhancedState D', J (Pi.single S 1) = Pi.single S' 1 ∧
      (∀ k, S'.state (f k) =
        S.state (if S.state c = true then Equiv.swap a b k else k : D.Crossing)) ∧
      (∀ u, u ≠ x → u ≠ y → u ≠ z → D.edge u ≠ x → D.edge u ≠ y → D.edge u ≠ z →
        S'.labelAt (.inl (Ψ u)) = S.labelAt (.inl u)) ∧
      ∀ (l : Fin D.loops) (l' : Fin D'.loops), (l' : ℕ) = l →
        S'.labelAt (.inr l') = S.labelAt (.inr l)

/-- The dart opposite to the image `(f x.1, x.2 + r x.1)` of the corner `x`, for crossings
numbered by `f` and darts turned by `r`. -/
def oppositeCorner {D D' : PD} (f : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4)
    (x : D.Dart) : D'.Dart :=
  (f x.1, x.2 + 2 + r x.1)

/-- The relation of chains of a third move: `v + β v + w`, with `v` on the smoothing `100` of
`a`, `b`, `c` and `w` on the smoothing `1` of `c`, goes to `J v + β' (J v) + J w`, where `J` is the
identification of the chains away from the triangle. -/
def triangleRelation (D D' : PD) (a b c : D.Crossing) (x y z : D.Dart)
    (f : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4) (Ψ : D.Dart → D'.Dart)
    (b₁ : (D.resolve c false).Crossing) (a₂ : ((D.resolve c false).resolve b₁ false).Crossing)
    (ζ : EnhancedState D → ℤ) (ζ' : EnhancedState D' → ℤ) : Prop :=
  ∃ (J : (EnhancedState D → ℤ) →ₗ[ℤ] (EnhancedState D' → ℤ)) (v w : EnhancedState D → ℤ),
    IsTriangleIdentification D D' a b c x y z f Ψ J ∧
    v ∈ LinearMap.range (resolveIncl ℤ D c false ∘ₗ resolveIncl ℤ (D.resolve c false) b₁ false
      ∘ₗ resolveIncl ℤ ((D.resolve c false).resolve b₁ false) a₂ true) ∧
    w ∈ LinearMap.range (resolveIncl ℤ D c true) ∧
    ζ = v + splitOff ℤ D a x false (edgeMap ℤ D b v) + w ∧
    ζ' = J v + splitOff ℤ D' (f a) (oppositeCorner f r x) false (edgeMap ℤ D' (f b) (J v)) + J w

/-- Khovanov's isomorphisms `ρ₃` of a transverse third move in the version of the proof of
invariance, between relabellings.  The triangle has its corners at the
last three crossings `a`, `b`, `c` of `D`, the dart `x` at `b` on the over strand, and `c` is
negative, so that no two of the three strands run against each other.  A cycle `v + β v + w`,
with `v` on the smoothing `100` of `a`, `b`, `c` and `w` on the smoothing `1` of `c`, corresponds
to `J v + β' (J v) + J w`. -/
def IsTriangleMap {A B : Σ D : PD, D.Orientation} (Φ : HomologyIso A B) : Prop :=
  ∃ (D D' : PD) (o : D.Orientation) (o' : D'.Orientation) (a b c : D.Crossing) (x y z : D.Dart)
    (f : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4) (Ψ : D.Dart → D'.Dart)
    (b₁ : (D.resolve c false).Crossing) (a₂ : ((D.resolve c false).resolve b₁ false).Crossing)
    (μ : HomologyIso ⟨D, o⟩ ⟨D', o'⟩),
    PD.IsTransverseReidemeisterMove ⟨D, o⟩ ⟨D', o'⟩ ∧
    IsTrianglePosition D o a b c x y z ∧
    (∀ k, (f k : ℕ) = if k = a then (b : ℕ) else if k = b then (a : ℕ) else (k : ℕ)) ∧
    (∀ k, k ≠ a → k ≠ b → k ≠ c → r k = 0) ∧
    D.IsOmega3At D' x y z f r Ψ ∧
    (∀ k i, o'.out (f k, i + r k) = o.out (k, i)) ∧
    (b₁ : ℕ) = b ∧ (a₂ : ℕ) = a ∧
    IsInducedBy (fun _ => triangleRelation D D' a b c x y z f r Ψ b₁ a₂) μ ∧
    IsBetweenRelabellings μ Φ

/-- One transverse move, or a planar isotopy, between closed braid diagrams. -/
def IsTransverseStepMap {A B : Σ D : PD, D.Orientation} (Φ : HomologyIso A B) : Prop :=
  IsRelabellingMap Φ ∨ IsPositiveCurlMap Φ ∨ IsParallelBigonMap Φ ∨ IsTriangleMap Φ

/-- The **invariance isomorphisms of transverse moves**: the isomorphisms of integral Khovanov
homology from the closure diagram of the word `w` on `n` strands to that of the word `w'` on `m`
strands that are composites, along a sequence of closure diagrams of braid words, of the
isomorphisms of planar isotopies and of the transverse Reidemeister moves (a positive curl, a
bigon between parallel strands, a triangle) and of their inverses.  The isomorphism of a bigon
sends cycles to cycles because of the edge's sign; as in the source, the other versions of the
third move are composites of its one version with second moves.

See more: plamenevskaya-transverse-knots-khovanov p.8
See more: lee-endomorphism-khovanov, §2.2.2
See more: plamenevskaya-transverse-knots-khovanov p.7
Convention: `ρ₁`, `ρ₂`, `ρ₃` are Khovanov's formulas, written out; one version of the third move has its own map, the others are composites; the page's `x + ι(d_e x)` is `z - d_a(z) ⊗ 1`, `ι` carrying the edge's sign; isotopy is relabelling, signed by reordering; loops match in any way; moves go either way. -/
inductive IsTransverseInvarianceMap :
    ∀ {n m : ℕ} (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (m - 1) × Bool)),
      (∀ i j : ℤ, homology ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) i j ≃ₗ[ℤ]
        homology ℤ (Braid.closureDiagram w') (Braid.closureOrientation w') i j) → Prop
  | refl {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
      IsTransverseInvarianceMap w w fun _ _ => LinearEquiv.refl ℤ _
  | step {n m k : ℕ} {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (m - 1) × Bool)}
      {w'' : List (Fin (k - 1) × Bool)}
      {f : ∀ i j : ℤ, homology ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) i j ≃ₗ[ℤ]
        homology ℤ (Braid.closureDiagram w') (Braid.closureOrientation w') i j}
      {g : HomologyIso ⟨Braid.closureDiagram w', Braid.closureOrientation w'⟩
        ⟨Braid.closureDiagram w'', Braid.closureOrientation w''⟩} :
      IsTransverseInvarianceMap w w' f → (IsTransverseStepMap g ∨ IsTransverseStepMap g.symm) →
        IsTransverseInvarianceMap w w'' fun i j => (f i j).trans (g i j)

end KhovanovB
